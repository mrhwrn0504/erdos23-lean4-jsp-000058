module

public import Erdos23.Blowup
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- General (possibly unequal-class) independent blow-up of `G`, replacing
each vertex `v` with an independent class of size `m v`. -/
@[expose] def generalBlowupGraph {V : Type*} (G : SimpleGraph V) (m : V → ℕ) :
    SimpleGraph (Σ v : V, Fin (m v)) where
  Adj p q := G.Adj p.1 q.1
  symm.symm _ _ h := G.symm.symm _ _ h
  loopless.irrefl p h := G.loopless.irrefl p.1 h

instance generalBlowupGraphDecidableRel {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : V → ℕ) :
    DecidableRel (generalBlowupGraph G m).Adj :=
  fun p q => inferInstanceAs (Decidable (G.Adj p.1 q.1))

/-- General independent blow-up preserves triangle-freeness. -/
theorem generalBlowupGraph_triangleFree {V : Type*} (G : SimpleGraph V) (m : V → ℕ)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∀ a b c : Σ v : V, Fin (m v),
      (generalBlowupGraph G m).Adj a b →
      (generalBlowupGraph G m).Adj b c →
      (generalBlowupGraph G m).Adj c a → False :=
  fun a b c hab hbc hca => hTriangle a.1 b.1 c.1 hab hbc hca

/-- Dependent coordinate-evaluation sum over a finite Pi type. -/
theorem sum_pi_eval {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (u : V) (h : α u → ℚ) :
    (∑ f : ∀ v, α v, h (f u)) =
      (Fintype.card (∀ v : {x : V // x ≠ u}, α v.val) : ℚ) * ∑ a : α u, h a := by
  classical
  let e := Equiv.piSplitAt u α
  calc
    _ = ∑ p : α u × (∀ v : {x : V // x ≠ u}, α v.val), h p.1 :=
      Equiv.sum_comp e (fun p => h p.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]

/-- Dependent two-coordinate evaluation sum over a finite Pi type. -/
theorem sum_pi_eval_pair {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (u v : V) (huv : u ≠ v)
    (h : α u → α v → ℚ) :
    (∑ f : ∀ x, α x, h (f u) (f v)) =
      (Fintype.card (∀ x : {y : {z : V // z ≠ u} // y ≠ ⟨v, Ne.symm huv⟩}, α x.val.val) : ℚ) *
        (∑ a : α u, ∑ b : α v, h a b) := by
  classical
  let e := Equiv.piSplitAt u α
  let v' : {z : V // z ≠ u} := ⟨v, Ne.symm huv⟩
  calc
    _ = ∑ p : α u × (∀ y : {z : V // z ≠ u}, α y.val), h p.1 (p.2 v') :=
      Equiv.sum_comp e (fun p => h p.1 (p.2 v'))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [sum_pi_eval v']
      rw [Finset.mul_sum]

/-- Splitting out two distinct coordinates factors `|∀ x, α x|` by `|α u| * |α v|`. -/
theorem card_pi_split_two_dep {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (u v : V) (huv : u ≠ v) :
    (Fintype.card (∀ x : {y : {z : V // z ≠ u} // y ≠ ⟨v, Ne.symm huv⟩}, α x.val.val) : ℚ) *
        ((Fintype.card (α u) : ℚ) * (Fintype.card (α v) : ℚ)) =
      (Fintype.card (∀ x, α x) : ℚ) := by
  classical
  let v' : {z : V // z ≠ u} := ⟨v, Ne.symm huv⟩
  let e1 : (∀ x, α x) ≃ α u × (∀ y : {z : V // z ≠ u}, α y.val) :=
    Equiv.piSplitAt u α
  let e2 : (∀ y : {z : V // z ≠ u}, α y.val) ≃
      α v × (∀ x : {y : {z : V // z ≠ u} // y ≠ v'}, α x.val.val) :=
    Equiv.piSplitAt v' (fun y => α y.val)
  have h1 : Fintype.card (∀ x, α x) =
      Fintype.card (α u) * Fintype.card (∀ y : {z : V // z ≠ u}, α y.val) := by
    rw [Fintype.card_congr e1, Fintype.card_prod]
  have h2 : Fintype.card (∀ y : {z : V // z ≠ u}, α y.val) =
      Fintype.card (α v) *
        Fintype.card (∀ x : {y : {z : V // z ≠ u} // y ≠ v'}, α x.val.val) := by
    rw [Fintype.card_congr e2, Fintype.card_prod]
  have hnat :
      Fintype.card (∀ x : {y : {z : V // z ≠ u} // y ≠ v'}, α x.val.val) *
          (Fintype.card (α u) * Fintype.card (α v)) =
        Fintype.card (∀ x, α x) := by
    rw [h1, h2]
    ring
  have hq :
      ((Fintype.card (∀ x : {y : {z : V // z ≠ u} // y ≠ v'}, α x.val.val) *
          (Fintype.card (α u) * Fintype.card (α v)) : ℕ) : ℚ) =
        (Fintype.card (∀ x, α x) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq
  exact hq

/-- Pulling back a base cut to an unequal-class blow-up turns unit blow-up
edge mass into class-size weighted base edge mass. -/
theorem directedMonoMass_generalBlowup_pullback {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℕ) (baseSide : V → Bool) :
    directedMonoMass (generalBlowupGraph G m) (fun _ => 1) (fun p => baseSide p.1) =
      directedMonoMass G (fun v => (m v : ℚ)) baseSide := by
  classical
  unfold directedMonoMass
  simp only [generalBlowupGraph, Fintype.sum_sigma, mul_one]
  apply Finset.sum_congr rfl
  intro u _
  calc
    (∑ _a : Fin (m u), ∑ v : V, ∑ _b : Fin (m v),
        if G.Adj u v ∧ baseSide u = baseSide v then (1 : ℚ) else 0) =
      ∑ _a : Fin (m u), ∑ v : V,
        (m v : ℚ) * (if G.Adj u v ∧ baseSide u = baseSide v then (1 : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro _a _
      apply Finset.sum_congr rfl
      intro v _
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (m u : ℚ) * ∑ v : V,
          (m v : ℚ) * (if G.Adj u v ∧ baseSide u = baseSide v then (1 : ℚ) else 0) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ v : V, if G.Adj u v ∧ baseSide u = baseSide v then (m u : ℚ) * (m v : ℚ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj u v ∧ baseSide u = baseSide v <;> simp [h]

/-- Exact averaging identity for unequal-class blow-ups: summing the class-size
weighted base cut cost over all fiber-representative selections recovers the
blow-up cut cost multiplied by `|∀ v, Fin (m v)|`. -/
theorem sum_directedMonoMass_generalBlowup_sample {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℕ)
    (side : (Σ v : V, Fin (m v)) → Bool) :
    (∑ f : ∀ v, Fin (m v),
        directedMonoMass G (fun v => (m v : ℚ)) (fun u => side ⟨u, f u⟩)) =
      (Fintype.card (∀ v, Fin (m v)) : ℚ) *
        directedMonoMass (generalBlowupGraph G m) (fun _ => 1) side := by
  classical
  have hterm : ∀ u v : V,
      (∑ f : ∀ x, Fin (m x),
          if G.Adj u v ∧ side ⟨u, f u⟩ = side ⟨v, f v⟩ then (m u : ℚ) * (m v : ℚ) else 0) =
      (Fintype.card (∀ x, Fin (m x)) : ℚ) *
        (∑ a : Fin (m u), ∑ b : Fin (m v),
          if G.Adj u v ∧ side ⟨u, a⟩ = side ⟨v, b⟩ then (1 : ℚ) else 0) := by
    intro u v
    by_cases hadj : G.Adj u v
    · have huv : u ≠ v := G.ne_of_adj hadj
      simp only [hadj, true_and]
      rw [sum_pi_eval_pair (α := fun x => Fin (m x)) u v huv
        (fun a b => if side ⟨u, a⟩ = side ⟨v, b⟩ then (m u : ℚ) * (m v : ℚ) else 0)]
      have hpull :
          (∑ a : Fin (m u), ∑ b : Fin (m v),
              if side ⟨u, a⟩ = side ⟨v, b⟩ then (m u : ℚ) * (m v : ℚ) else 0) =
            ((m u : ℚ) * (m v : ℚ)) *
              (∑ a : Fin (m u), ∑ b : Fin (m v),
                if side ⟨u, a⟩ = side ⟨v, b⟩ then (1 : ℚ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : side ⟨u, a⟩ = side ⟨v, b⟩ <;> simp [h]
      rw [hpull]
      have hcard := card_pi_split_two_dep (α := fun x => Fin (m x)) u v huv
      simp only [Fintype.card_fin] at hcard
      calc
        (Fintype.card (∀ x : {y : {z : V // z ≠ u} // y ≠ ⟨v, Ne.symm huv⟩}, Fin (m x.val.val)) : ℚ) *
            (((m u : ℚ) * (m v : ℚ)) *
              (∑ a : Fin (m u), ∑ b : Fin (m v),
                if side ⟨u, a⟩ = side ⟨v, b⟩ then (1 : ℚ) else 0)) =
        ((Fintype.card (∀ x : {y : {z : V // z ≠ u} // y ≠ ⟨v, Ne.symm huv⟩}, Fin (m x.val.val)) : ℚ) *
            ((m u : ℚ) * (m v : ℚ))) *
              (∑ a : Fin (m u), ∑ b : Fin (m v),
                if side ⟨u, a⟩ = side ⟨v, b⟩ then (1 : ℚ) else 0) := by ring
        _ = (Fintype.card (∀ x, Fin (m x)) : ℚ) *
              (∑ a : Fin (m u), ∑ b : Fin (m v),
                if side ⟨u, a⟩ = side ⟨v, b⟩ then (1 : ℚ) else 0) := by rw [hcard]
    · simp [hadj]
  have hblow :
      directedMonoMass (generalBlowupGraph G m) (fun _ => 1) side =
        ∑ u : V, ∑ v : V, ∑ a : Fin (m u), ∑ b : Fin (m v),
          if G.Adj u v ∧ side ⟨u, a⟩ = side ⟨v, b⟩ then (1 : ℚ) else 0 := by
    unfold directedMonoMass
    simp only [generalBlowupGraph, Fintype.sum_sigma, mul_one]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
  rw [hblow]
  unfold directedMonoMass
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (∀ v, Fin (m v))))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact hterm u v

/-- Fiber-constant optimality for unequal-class blow-ups: when all classes are
nonempty, every cut of `generalBlowupGraph G m` has uncut mass at least that of
some fiber-constant cut. -/
theorem exists_base_cut_le_generalBlowup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℕ)
    (hm : ∀ v, 0 < m v) (side : (Σ v : V, Fin (m v)) → Bool) :
    ∃ baseSide : V → Bool,
      directedMonoMass G (fun v => (m v : ℚ)) baseSide ≤
        directedMonoMass (generalBlowupGraph G m) (fun _ => 1) side := by
  classical
  have hne : (Finset.univ : Finset (∀ v, Fin (m v))).Nonempty :=
    ⟨fun v => ⟨0, hm v⟩, Finset.mem_univ _⟩
  have hsum := sum_directedMonoMass_generalBlowup_sample G m side
  by_contra! h
  have hlt : ∀ f ∈ (Finset.univ : Finset (∀ v, Fin (m v))),
      directedMonoMass (generalBlowupGraph G m) (fun _ => 1) side <
        directedMonoMass G (fun v => (m v : ℚ)) (fun u => side ⟨u, f u⟩) :=
    fun f _ => h (fun u => side ⟨u, f u⟩)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  linarith

/-- Any unequal-class blow-up of a `C_5`-homomorphic graph satisfies Erdős #23. -/
theorem exists_generalBlowup_fiveCycle_bipartizing_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin 5)
    (hadj : ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u)
    (m : V → ℕ) :
    ∃ S : Finset (Sym2 (Σ v : V, Fin (m v))),
      ((generalBlowupGraph G m).deleteEdges (S : Set (Sym2 (Σ v : V, Fin (m v))))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Σ v : V, Fin (m v)) : ℚ) ^ 2 / 25 := by
  classical
  obtain ⟨baseSide, hbase⟩ :=
    exists_weighted_fiveCycle_cut G c hadj (fun v => (m v : ℚ)) (fun v => Nat.cast_nonneg _)
  let side : (Σ v : V, Fin (m v)) → Bool := fun p => baseSide p.1
  refine ⟨(uncutSubgraph (generalBlowupGraph G m) side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph (generalBlowupGraph G m) side).edgeFinset :
          Finset (Sym2 (Σ v : V, Fin (m v)))) : Set (Sym2 (Σ v : V, Fin (m v)))) =
        (uncutSubgraph (generalBlowupGraph G m) side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite (generalBlowupGraph G m) side
  · have hpull := directedMonoMass_generalBlowup_pullback G m baseSide
    rw [directedMonoMass_unit_eq] at hpull
    have hcard : (Fintype.card (Σ v : V, Fin (m v)) : ℚ) = ∑ v : V, (m v : ℚ) := by
      rw [Fintype.card_sigma]
      simp [Nat.cast_sum]
    rw [hcard]
    have hdiv : ((∑ v : V, (m v : ℚ)) / 5) ^ 2 = (∑ v : V, (m v : ℚ)) ^ 2 / 25 := by ring
    rw [hdiv] at hbase
    dsimp [side]
    linarith

/-- The 5-cycle graph `C_5` on `Fin 5`. -/
@[expose] def fiveCycleGraph : SimpleGraph (Fin 5) where
  Adj u v := u + 1 = v ∨ v + 1 = u
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := by revert u; decide

instance fiveCycleGraphDecidableRel : DecidableRel fiveCycleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u + 1 = v ∨ v + 1 = u))

theorem fiveCycleGraph_triangleFree :
    ∀ a b c : Fin 5, fiveCycleGraph.Adj a b → fiveCycleGraph.Adj b c →
      fiveCycleGraph.Adj c a → False := by
  decide

/-- Every two-coloring of `C_5` leaves at least one undirected edge uncut. -/
theorem fiveCycleGraph_uncut_ge_one (side : Fin 5 → Bool) :
    1 ≤ (uncutSubgraph fiveCycleGraph side).edgeFinset.card := by
  obtain ⟨i, hi⟩ := fiveCycle_has_uncut_pair side
  have hmem : s(i, i + 1) ∈ (uncutSubgraph fiveCycleGraph side).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨Or.inl rfl, hi⟩
  exact Finset.card_pos.mpr ⟨s(i, i + 1), hmem⟩

/-- Extremal sharpness of Erdős #23: for every `k ≥ 1`, the uniform `k`-fold
blow-up of `C_5` is a triangle-free graph on `5k` vertices whose minimum
bipartizing deletion size is **exactly** `k^2 = (5k)^2 / 25`. -/
theorem fiveCycle_uniform_blowup_sharp (k : ℕ) (hk : 1 ≤ k) :
    (∀ a b c : Fin 5 × Fin k,
      (blowupGraph (T := Fin k) fiveCycleGraph).Adj a b →
      (blowupGraph (T := Fin k) fiveCycleGraph).Adj b c →
      (blowupGraph (T := Fin k) fiveCycleGraph).Adj c a → False) ∧
    (∃ S : Finset (Sym2 (Fin 5 × Fin k)),
      ((blowupGraph (T := Fin k) fiveCycleGraph).deleteEdges
        (S : Set (Sym2 (Fin 5 × Fin k)))).IsBipartite ∧
      (S.card : ℚ) = (Fintype.card (Fin 5 × Fin k) : ℚ) ^ 2 / 25) ∧
    (∀ S : Finset (Sym2 (Fin 5 × Fin k)),
      ((blowupGraph (T := Fin k) fiveCycleGraph).deleteEdges
        (S : Set (Sym2 (Fin 5 × Fin k)))).IsBipartite →
      (Fintype.card (Fin 5 × Fin k) : ℚ) ^ 2 / 25 ≤ (S.card : ℚ)) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hlower : ∀ S : Finset (Sym2 (Fin 5 × Fin k)),
      ((blowupGraph (T := Fin k) fiveCycleGraph).deleteEdges
        (S : Set (Sym2 (Fin 5 × Fin k)))).IsBipartite →
      (Fintype.card (Fin 5 × Fin k) : ℚ) ^ 2 / 25 ≤ (S.card : ℚ) := by
    intro S hBip
    obtain ⟨side, hsub⟩ :=
      exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion
        (blowupGraph (T := Fin k) fiveCycleGraph) S hBip
    obtain ⟨baseSide, hle⟩ := exists_base_uncut_le_blowup (T := Fin k) fiveCycleGraph side
    have hbase1 : 1 ≤ (uncutSubgraph fiveCycleGraph baseSide).edgeFinset.card :=
      fiveCycleGraph_uncut_ge_one baseSide
    have hcardS : k ^ 2 ≤ S.card := by
      have h1 : k ^ 2 ≤ (Fintype.card (Fin k)) ^ 2 *
          (uncutSubgraph fiveCycleGraph baseSide).edgeFinset.card := by
        rw [Fintype.card_fin]
        exact Nat.le_mul_of_pos_right (k ^ 2) hbase1
      exact (h1.trans hle).trans (Finset.card_le_card hsub)
    have hcardVT : (Fintype.card (Fin 5 × Fin k) : ℚ) ^ 2 / 25 = (k : ℚ) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      ring
    rw [hcardVT]
    exact_mod_cast hcardS
  refine ⟨blowupGraph_triangleFree fiveCycleGraph fiveCycleGraph_triangleFree, ?_, hlower⟩
  have hupper : ∃ S : Finset (Sym2 (Fin 5 × Fin k)),
      ((blowupGraph (T := Fin k) fiveCycleGraph).deleteEdges
        (S : Set (Sym2 (Fin 5 × Fin k)))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Fin 5 × Fin k) : ℚ) ^ 2 / 25 := by
    rw [blowup_bipartizing_deletion_iff]
    exact exists_fiveCycle_bipartizing_deletion fiveCycleGraph id (fun _ _ h => h)
  obtain ⟨S, hBip, hle⟩ := hupper
  exact ⟨S, hBip, le_antisymm hle (hlower S hBip)⟩

end Erdos23
