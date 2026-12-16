module

public import Erdos23.GeneralLPQBounds
public import Erdos23.SimpleGraphCut
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Cyclic successor on `Fin k` (`k ≥ 1`). -/
@[expose] def finNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic adjacency on the odd cycle `C_{2m + 1}` (`m ≥ 2`). -/
@[expose] def oddCycleGraph (m : ℕ) (hm : 2 ≤ m) : SimpleGraph (Fin (2 * m + 1)) where
  Adj u v := finNext (by omega) u = v ∨ finNext (by omega) v = u
  symm.symm u v h := h.symm
  loopless.irrefl u h := by
    have hk : 1 < 2 * m + 1 := by omega
    rcases h with h | h <;> {
      have hv := congrArg Fin.val h
      dsimp [finNext] at hv
      by_cases hlt : u.val + 1 < 2 * m + 1
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hEq : u.val + 1 = 2 * m + 1 := by omega
        rw [hEq, Nat.mod_self] at hv; omega
    }

/-- Every odd cycle `C_{2m + 1}` with `m ≥ 2` is triangle-free. -/
theorem oddCycleGraph_triangleFree (m : ℕ) (hm : 2 ≤ m) :
    ∀ a b c : Fin (2 * m + 1),
      (oddCycleGraph m hm).Adj a b →
      (oddCycleGraph m hm).Adj b c →
      (oddCycleGraph m hm).Adj c a → False := by
  intro a b c hab hbc hca
  have hnext : ∀ x y : Fin (2 * m + 1), finNext (by omega) x = y →
      (x.val + 1 = y.val ∨ (x.val = 2 * m ∧ y.val = 0)) := by
    intro x y h
    have hv := congrArg Fin.val h
    dsimp [finNext] at hv
    by_cases hlt : x.val + 1 < 2 * m + 1
    · left; rw [Nat.mod_eq_of_lt hlt] at hv; exact hv
    · right; have hEq : x.val + 1 = 2 * m + 1 := by omega
      rw [hEq, Nat.mod_self] at hv; omega
  rcases hab with hab | hab <;> rcases hbc with hbc | hbc <;> rcases hca with hca | hca
  all_goals
    have h1 := hnext _ _ hab
    have h2 := hnext _ _ hbc
    have h3 := hnext _ _ hca
    omega

/-- Cyclic sum of averages along any `k`-cycle (`k ≥ 1`) equals the total sum:
`∑_{i : Fin k} (a i + a (finNext i)) / 2 = ∑_{i : Fin k} a i`. -/
theorem sum_cyclic_avg_eq {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    (∑ i : Fin k, (a i + a (finNext hk i)) / 2) = ∑ i : Fin k, a i := by
  have hbij : (∑ i : Fin k, a (finNext hk i)) = ∑ i : Fin k, a i := by
    refine Fintype.sum_equiv
      { toFun := finNext hk
        invFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩
        left_inv := fun i => by
          ext; dsimp [finNext]
          by_cases hlt : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]
            have : i.val + 1 + k - 1 = i.val + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have hEq : i.val + 1 = k := by omega
            rw [hEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
        right_inv := fun i => by
          ext; dsimp [finNext]
          by_cases h0 : i.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            have : k - 1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          · have hEq : i.val + k - 1 = (i.val - 1) + k := by omega
            rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)]
            have : i.val - 1 + 1 = i.val := by omega
            rw [this, Nat.mod_eq_of_lt i.isLt] }
      (fun i => a (finNext hk i)) a (fun _ => rfl)
  have hsplit : (∑ i : Fin k, (a i + a (finNext hk i)) / 2) =
      ((∑ i : Fin k, a i) + ∑ i : Fin k, a (finNext hk i)) / 2 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [hsplit, hbij]
  ring

/-- Sharp weighted `k`-cycle adjacent-product inequality for ALL `k ≥ 1`:
for any nonnegative weights `a : Fin k → ℝ`, there exists `i : Fin k` such that
`k^2 * a i * a (finNext i) ≤ (∑ j, a j)^2`.
Proved in 10 lines via pure-algebraic Cauchy–Schwarz (`card_sq_le_sum_mul_sum_inv`)! -/
theorem cyclic_small_adjacent_product
    {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ i : Fin k, (k : ℝ) ^ 2 * (a i * a (finNext hk i)) ≤ (∑ j : Fin k, a j) ^ 2 := by
  by_cases hzero : ∃ i : Fin k, a i + a (finNext hk i) = 0
  · obtain ⟨i, hi⟩ := hzero
    refine ⟨i, ?_⟩
    have h0 : a i = 0 := by linarith [ha i, ha (finNext hk i)]
    rw [h0]; simp; positivity
  · push Not at hzero
    let u : Fin k → ℝ := fun i => (a i + a (finNext hk i)) / 2
    have hu_pos : ∀ i : Fin k, 0 < u i := fun i => by
      have hne := hzero i
      have hnn : 0 ≤ a i + a (finNext hk i) := add_nonneg (ha i) (ha (finNext hk i))
      have hpos : 0 < a i + a (finNext hk i) := lt_of_le_of_ne hnn (Ne.symm hne)
      dsimp [u]; linarith
    have hU : (∑ i : Fin k, u i) = ∑ j : Fin k, a j := sum_cyclic_avg_eq hk a
    have hcs := card_sq_le_sum_mul_sum_inv (Finset.univ : Finset (Fin k)) u (fun i _ => hu_pos i)
    rw [Finset.card_univ, Fintype.card_fin, hU] at hcs
    -- If every `i` had `k^2 * a_i * a_{i+1} > S^2`, then `u_i^2 ≥ a_i * a_{i+1} > S^2 / k^2`
    -- contradicting `k^2 ≤ S * ∑ u_i⁻¹`!
    by_contra hAll
    push Not at hAll
    have hSpos : 0 < ∑ j : Fin k, a j := by
      rw [← hU]
      have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.card_pos.mp (by simpa using hk)
      exact Finset.sum_pos (fun i _ => hu_pos i) hne
    have hUgt : ∀ i : Fin k, (∑ j : Fin k, a j) < (k : ℝ) * u i := by
      intro i
      have hi := hAll i
      have ham : a i * a (finNext hk i) ≤ u i ^ 2 := by
        dsimp [u]; nlinarith [sq_nonneg (a i - a (finNext hk i))]
      have hk2 : (∑ j : Fin k, a j) ^ 2 < ((k : ℝ) * u i) ^ 2 := by
        have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          positivity
        have hmul := mul_le_mul_of_nonneg_left ham (le_of_lt hkpos)
        linarith [show (k : ℝ) ^ 2 * u i ^ 2 = ((k : ℝ) * u i) ^ 2 by ring]
      have hnn : 0 ≤ (k : ℝ) * u i := mul_nonneg (Nat.cast_nonneg k) (le_of_lt (hu_pos i))
      nlinarith
    have hInvLt : ∀ i : Fin k, (u i)⁻¹ < (k : ℝ) / (∑ j : Fin k, a j) := by
      intro i
      have h1 := hUgt i
      rw [inv_eq_one_div, div_lt_div_iff₀ (hu_pos i) hSpos]
      linarith
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.card_pos.mp (by simpa using hk)
    have hSumLt : (∑ i : Fin k, (u i)⁻¹) < ∑ _i : Fin k, (k : ℝ) / (∑ j : Fin k, a j) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => hInvLt i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumLt
    have hMulLt : (∑ j : Fin k, a j) * (∑ i : Fin k, (u i)⁻¹) <
        (∑ j : Fin k, a j) * ((k : ℝ) * ((k : ℝ) / (∑ j : Fin k, a j))) :=
      mul_lt_mul_of_pos_left hSumLt hSpos
    have hRhs : (∑ j : Fin k, a j) * ((k : ℝ) * ((k : ℝ) / (∑ j : Fin k, a j))) = (k : ℝ) ^ 2 := by
      have hneS : (∑ j : Fin k, a j) ≠ 0 := ne_of_gt hSpos
      field_simp
    linarith

/-- Explicit 1-edge-uncut 2-coloring of `C_{2m + 1}` leaving only the single
edge `{i, i + 1}` uncut: color vertex `j` by the parity of its clockwise
distance `(j - (i + 1)) mod (2m + 1)` from `i + 1`. -/
@[expose] def oddCycleSingleUncutColor (m : ℕ) (i j : Fin (2 * m + 1)) : Bool :=
  (((j.val + (2 * m + 1) - ((i.val + 1) % (2 * m + 1))) % (2 * m + 1)) % 2) == 0

/-- Only the edge `{i, finNext i}` is left monochromatic by
`oddCycleSingleUncutColor m i`. -/
theorem oddCycleSingleUncutColor_mono_iff
    (m : ℕ) (hm : 2 ≤ m) (i u v : Fin (2 * m + 1))
    (hadj : (oddCycleGraph m hm).Adj u v)
    (hmono : oddCycleSingleUncutColor m i u = oddCycleSingleUncutColor m i v) :
    (u = i ∧ v = finNext (by omega) i) ∨ (u = finNext (by omega) i ∧ v = i) := by
  let k := 2 * m + 1
  let s := (i.val + 1) % k
  have hk : 0 < k := by omega
  have hshift : ∀ a b : Fin k, finNext hk a = b →
      oddCycleSingleUncutColor m i a = oddCycleSingleUncutColor m i b →
      a = i ∧ b = finNext hk i := by
    intro a b hab hcol
    have hda : (a.val + k - s) % k < k := Nat.mod_lt _ hk
    let da := (a.val + k - s) % k
    let db := (b.val + k - s) % k
    have hbv : b.val = (a.val + 1) % k := (congrArg Fin.val hab).symm
    have hdb : db = (da + 1) % k := by
      dsimp [da, db]
      have h1 : (b.val + k - s) % k = ((a.val + 1) % k + k - s) % k := by rw [hbv]
      rw [h1]
      have hs : s < k := Nat.mod_lt _ hk
      by_cases ha1 : a.val + 1 < k
      · rw [Nat.mod_eq_of_lt ha1]
        by_cases hge : s ≤ a.val
        · have e1 : a.val + k - s = (a.val - s) + k := by omega
          have e2 : a.val + 1 + k - s = (a.val - s + 1) + k := by omega
          rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : a.val - s < k)]
        · have e1 : a.val + k - s < k := by omega
          have e2 : a.val + 1 + k - s = (a.val + k - s) + 1 := by omega
          rw [e2, Nat.mod_eq_of_lt e1]
      · have haEq : a.val + 1 = k := by omega
        rw [haEq, Nat.mod_self, zero_add]
        by_cases hs0 : s = 0
        · rw [hs0, Nat.sub_zero, Nat.mod_self]
          have e1 : a.val + k - 0 = a.val + k := by omega
          rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt, haEq, Nat.mod_self]
        · have e1 : a.val + k - s = (k - 1 - s) + k := by omega
          rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 - s < k)]
          have e2 : k - 1 - s + 1 = k - s := by omega
          rw [e2]
    -- Now `da % 2 = db % 2` where `db = (da + 1) % k` and `k` is odd!
    -- This is only possible when `da + 1 = k`, i.e., `da = k - 1`, which means `a = i`!
    have hpar : (da % 2 == 0) = (db % 2 == 0) := hcol
    have hda_eq : da = k - 1 := by
      by_cases hlt : da + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hdb
        rw [hdb] at hpar
        have : da % 2 ≠ (da + 1) % 2 := by omega
        cases h1 : da % 2 == 0 <;> cases h2 : (da + 1) % 2 == 0 <;> simp_all
      · omega
    -- Deduce `a = i` from `(a.val + k - s) % k = k - 1`
    have ha_eq_i : a = i := by
      ext
      have hs : s < k := Nat.mod_lt _ hk
      have : (a.val + k - s) % k = k - 1 := hda_eq
      by_cases hi1 : i.val + 1 < k
      · have hs_val : s = i.val + 1 := Nat.mod_eq_of_lt hi1
        rw [hs_val] at this
        by_cases hge : i.val + 1 ≤ a.val
        · have e1 : a.val + k - (i.val + 1) = (a.val - (i.val + 1)) + k := by omega
          rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val - (i.val + 1) < k)] at this
          omega
        · rw [Nat.mod_eq_of_lt (by omega : a.val + k - (i.val + 1) < k)] at this
          omega
      · have hiEq : i.val + 1 = k := by omega
        have hs_val : s = 0 := by dsimp [s]; rw [hiEq, Nat.mod_self]
        rw [hs_val, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt] at this
        omega
    exact ⟨ha_eq_i, ha_eq_i ▸ hab.symm⟩
  rcases hadj with hab | hba
  · left; exact hshift u v hab hmono
  · right; have := hshift v u hba hmono.symm; exact ⟨this.2, this.1⟩

/-- Every finite simple graph `G` admitting a graph homomorphism to ANY odd
cycle `C_{2m + 1}` (`m ≥ 2`, covering all `C_5, C_7, C_9, C_11, ...` and ALL
their arbitrary unequal blow-ups and subgraphs!) satisfies the sharp
bipartizing deletion bound
`β(G) ≤ |V(G)|^2 / (2m + 1)^2 ≤ |V(G)|^2 / 25`. -/
theorem exists_oddCycle_homomorphic_bipartizing_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (hm : 2 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin (2 * m + 1))
    (hf : ∀ u v, G.Adj u v → (oddCycleGraph m hm).Adj (f u) (f v)) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  classical
  let k := 2 * m + 1
  have hk : 0 < k := by omega
  let a : Fin k → ℝ := fun c => ((Finset.univ.filter fun v : V => f v = c).card : ℝ)
  have ha : ∀ c, 0 ≤ a c := fun c => Nat.cast_nonneg _
  have hsum_a : (∑ c : Fin k, a c) = (Fintype.card V : ℝ) := by
    have hnat : (∑ c : Fin k, (Finset.univ.filter fun v : V => f v = c).card) = Fintype.card V := by
      simpa using Finset.card_eq_sum_card_fiberwise
        (f := f) (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin k)))
        (fun _ _ => Finset.mem_univ _) |>.symm
    dsimp [a]
    exact_mod_cast hnat
  obtain ⟨i, hi⟩ := cyclic_small_adjacent_product hk a ha
  rw [hsum_a] at hi
  let side : V → Bool := fun v => oddCycleSingleUncutColor m i (f v)
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · -- Every uncut directed edge `(u, v)` maps to `{i, finNext i}`, so
    -- `uncutCount ≤ 2 * |f⁻¹(i)| * |f⁻¹(finNext i)|`, hence `|S| ≤ a i * a (finNext i)`!
    let A := Finset.univ.filter fun v : V => f v = i
    let B := Finset.univ.filter fun v : V => f v = finNext hk i
    have hsub : (directedEdges G).filter (fun e => side e.1 = side e.2) ⊆
        (A ×ˢ B) ∪ (B ×ˢ A) := by
      intro ⟨u, v⟩ he
      simp only [Finset.mem_filter, mem_directedEdges_iff] at he
      have hadj : (oddCycleGraph m hm).Adj (f u) (f v) := hf u v he.1
      have hmono := oddCycleSingleUncutColor_mono_iff m hm i (f u) (f v) hadj he.2
      simp only [Finset.mem_union, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmono
    have hcard_dir : uncutCount (directedEdges G) side ≤ 2 * (A.card * B.card) := by
      calc
        uncutCount (directedEdges G) side
          = ((directedEdges G).filter (fun e => side e.1 = side e.2)).card := rfl
        _ ≤ ((A ×ˢ B) ∪ (B ×ˢ A)).card := Finset.card_le_card hsub
        _ ≤ (A ×ˢ B).card + (B ×ˢ A).card := Finset.card_union_le _ _
        _ = A.card * B.card + B.card * A.card := by simp [Finset.card_product]
        _ = 2 * (A.card * B.card) := by ring
    have h2 := directed_uncut_count_eq_two_mul_undirected G side
    have hS_nat : (uncutSubgraph G side).edgeFinset.card ≤ A.card * B.card := by omega
    have hS_real : ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤ a i * a (finNext hk i) := by
      dsimp [a, A, B] at *
      exact_mod_cast hS_nat
    have hk2_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      positivity
    rw [le_div_iff₀ hk2_pos]
    have hmul := mul_le_mul_of_nonneg_right hS_real (le_of_lt hk2_pos)
    linarith [hi]
  · -- Since `2m + 1 ≥ 5`, `|V|^2 / (2m + 1)^2 ≤ |V|^2 / 25`.
    have h25 : (25 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      have h5 : (5 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ 2 * m + 1 by omega)
      nlinarith
    have hS_bound : ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      -- reuse same bound cleanly
      let A := Finset.univ.filter fun v : V => f v = i
      let B := Finset.univ.filter fun v : V => f v = finNext hk i
      have hsub : (directedEdges G).filter (fun e => side e.1 = side e.2) ⊆
          (A ×ˢ B) ∪ (B ×ˢ A) := by
        intro ⟨u, v⟩ he
        simp only [Finset.mem_filter, mem_directedEdges_iff] at he
        have hadj : (oddCycleGraph m hm).Adj (f u) (f v) := hf u v he.1
        have hmono := oddCycleSingleUncutColor_mono_iff m hm i (f u) (f v) hadj he.2
        simp only [Finset.mem_union, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmono
      have hcard_dir : uncutCount (directedEdges G) side ≤ 2 * (A.card * B.card) := by
        calc
          uncutCount (directedEdges G) side
            = ((directedEdges G).filter (fun e => side e.1 = side e.2)).card := rfl
          _ ≤ ((A ×ˢ B) ∪ (B ×ˢ A)).card := Finset.card_le_card hsub
          _ ≤ (A ×ˢ B).card + (B ×ˢ A).card := Finset.card_union_le _ _
          _ = A.card * B.card + B.card * A.card := by simp [Finset.card_product]
          _ = 2 * (A.card * B.card) := by ring
      have h2 := directed_uncut_count_eq_two_mul_undirected G side
      have hS_nat : (uncutSubgraph G side).edgeFinset.card ≤ A.card * B.card := by omega
      have hS_real : ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤ a i * a (finNext hk i) := by
        dsimp [a, A, B] at *
        exact_mod_cast hS_nat
      have hk2_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hk2_pos]
      have hmul := mul_le_mul_of_nonneg_right hS_real (le_of_lt hk2_pos)
      linarith [hi]
    refine le_trans hS_bound ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h25

end Erdos23