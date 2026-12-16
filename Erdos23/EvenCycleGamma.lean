module

public import Erdos23.SimpleGraphCut
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Undirected edges of a finite simple graph crossing a vertex-set cut `S`. -/
@[expose] noncomputable def cutEdgeBoundaryFinset
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => pairSeparatedBy S e)

/-- Clockwise step on `Fin (2 * k)`. -/
def cyclicStep (k : ℕ) (u : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if u.val + 1 < 2 * k then u.val + 1 else 0, by
    have hu := u.isLt
    split_ifs <;> omega⟩

/-- The even cycle graph `C_{2k}` on `Fin (2 * k)` for `k ≥ 2`. -/
def evenCycleGraph (k : ℕ) (hk : 2 ≤ k) : SimpleGraph (Fin (2 * k)) where
  Adj u v := cyclicStep k u = v ∨ cyclicStep k v = u
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := by
    have hu := u.isLt
    rcases h with h | h <;>
    · have hv := congrArg Fin.val h
      dsimp [cyclicStep] at hv
      split_ifs at hv <;> omega

instance evenCycleGraphDecidableRel (k : ℕ) (hk : 2 ≤ k) :
    DecidableRel (evenCycleGraph k hk).Adj :=
  fun u v => inferInstanceAs (Decidable (cyclicStep k u = v ∨ cyclicStep k v = u))

/-- Clockwise cyclic offset from `u` to `v` in `C_{2k}` (in `0, ..., 2k - 1`). -/
@[expose] def cyclicOffset (k : ℕ) (u v : Fin (2 * k)) : ℕ :=
  if u.val ≤ v.val then v.val - u.val else v.val + 2 * k - u.val

/-- Shortest cyclic distance between `u` and `v` in `C_{2k}`. -/
@[expose] def cyclicDist (k : ℕ) (u v : Fin (2 * k)) : ℕ :=
  min (cyclicOffset k u v) (cyclicOffset k v u)

/-- Half-cycle interval cut starting at `j` of length `k` in `C_{2k}`. -/
def halfCycleCut (k : ℕ) (j : Fin (2 * k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun u => cyclicOffset k j u < k

theorem cyclicDist_symm (k : ℕ) (u v : Fin (2 * k)) :
    cyclicDist k u v = cyclicDist k v u :=
  min_comm _ _

theorem cyclicDist_le_k (k : ℕ) (u v : Fin (2 * k)) :
    cyclicDist k u v ≤ k := by
  unfold cyclicDist cyclicOffset
  have hu := u.isLt
  have hv := v.isLt
  split_ifs <;> omega

/-- Every half-cycle interval cut in `C_{2k}` has edge boundary of size at most 2. -/
theorem halfCycleCut_boundary_card_le_two (k : ℕ) (hk : 2 ≤ k) (j : Fin (2 * k)) :
    (cutEdgeBoundaryFinset (evenCycleGraph k hk) (halfCycleCut k j)).card ≤ 2 := by
  classical
  let a1 : Fin (2 * k) := ⟨if j.val + k - 1 < 2 * k then j.val + k - 1 else j.val + k - 1 - 2 * k, by
    have hj := j.isLt; split_ifs <;> omega⟩
  let b1 : Fin (2 * k) := ⟨if j.val + k < 2 * k then j.val + k else j.val + k - 2 * k, by
    have hj := j.isLt; split_ifs <;> omega⟩
  let a2 : Fin (2 * k) := ⟨if 0 < j.val then j.val - 1 else 2 * k - 1, by
    have hj := j.isLt; split_ifs <;> omega⟩
  let b2 : Fin (2 * k) := j
  have hsub : cutEdgeBoundaryFinset (evenCycleGraph k hk) (halfCycleCut k j) ⊆
      {s(a1, b1), s(a2, b2)} := by
    intro e he
    obtain ⟨u, v⟩ := e
    unfold cutEdgeBoundaryFinset at he
    obtain ⟨heAdj, hsep⟩ := Finset.mem_filter.mp he
    have huv : (evenCycleGraph k hk).Adj u v := by
      simpa [SimpleGraph.mem_edgeFinset] using heAdj
    have hcross : (cyclicOffset k j u < k) ≠ (cyclicOffset k j v < k) := by
      simpa [pairSeparatedBy, Sym2.lift_mk, halfCycleCut] using hsep
    have hcross' : (cyclicOffset k j u < k ∧ ¬ cyclicOffset k j v < k) ∨
        (¬ cyclicOffset k j u < k ∧ cyclicOffset k j v < k) := by
      by_cases h1 : cyclicOffset k j u < k <;> by_cases h2 : cyclicOffset k j v < k <;> simp_all
    have hj := j.isLt; have hu := u.isLt; have hv := v.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    rcases huv with huv | hvu
    · have hv_eq := congrArg Fin.val huv
      dsimp [cyclicStep] at hv_eq
      have hcase : cyclicOffset k j u = k - 1 ∨ cyclicOffset k j u = 2 * k - 1 := by
        unfold cyclicOffset at hcross' ⊢
        split_ifs at hv_eq hcross' ⊢ <;> omega
      rcases hcase with h1 | h2
      · left; left
        constructor
        · ext; unfold cyclicOffset at h1; dsimp [a1]; split_ifs at h1 ⊢ <;> omega
        · ext; unfold cyclicOffset at h1; dsimp [b1]; split_ifs at h1 hv_eq ⊢ <;> omega
      · right; left
        constructor
        · ext; unfold cyclicOffset at h2; dsimp [a2]; split_ifs at h2 ⊢ <;> omega
        · ext; unfold cyclicOffset at h2; dsimp [b2]; split_ifs at h2 hv_eq ⊢ <;> omega
    · have hu_eq := congrArg Fin.val hvu
      dsimp [cyclicStep] at hu_eq
      have hcase : cyclicOffset k j v = k - 1 ∨ cyclicOffset k j v = 2 * k - 1 := by
        unfold cyclicOffset at hcross' ⊢
        split_ifs at hu_eq hcross' ⊢ <;> omega
      rcases hcase with h1 | h2
      · left; right
        constructor
        · ext; unfold cyclicOffset at h1; dsimp [b1]; split_ifs at h1 hu_eq ⊢ <;> omega
        · ext; unfold cyclicOffset at h1; dsimp [a1]; split_ifs at h1 ⊢ <;> omega
      · right; right
        constructor
        · ext; unfold cyclicOffset at h2; dsimp [b2]; split_ifs at h2 hu_eq ⊢ <;> omega
        · ext; unfold cyclicOffset at h2; dsimp [a2]; split_ifs at h2 ⊢ <;> omega
  calc
    (cutEdgeBoundaryFinset (evenCycleGraph k hk) (halfCycleCut k j)).card ≤
        ({s(a1, b1), s(a2, b2)} : Finset (Sym2 (Fin (2 * k)))).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Exact number of half-cycle cuts separating `u` and `v` in `C_{2k}` is
`2 * cyclicDist k u v`. -/
theorem halfCycleCut_separation_count (k : ℕ) (hk : 2 ≤ k) (u v : Fin (2 * k)) :
    (Finset.univ.filter (fun j : Fin (2 * k) =>
      decide ((u ∈ halfCycleCut k j) ≠ (v ∈ halfCycleCut k j)))).card =
      2 * cyclicDist k u v := by
  classical
  suffices hmain : ∀ x y : Fin (2 * k), cyclicOffset k x y ≤ k →
      (Finset.univ.filter (fun j : Fin (2 * k) =>
        decide ((x ∈ halfCycleCut k j) ≠ (y ∈ halfCycleCut k j)))).card =
        2 * cyclicOffset k x y by
    by_cases hle : cyclicOffset k u v ≤ k
    · have hd : cyclicDist k u v = cyclicOffset k u v := by
        unfold cyclicDist cyclicOffset at hle ⊢
        have hu := u.isLt; have hv := v.isLt
        split_ifs at hle ⊢ <;> omega
      rw [hd]
      exact hmain u v hle
    · have hle' : cyclicOffset k v u ≤ k := by
        unfold cyclicOffset at hle ⊢
        have hu := u.isLt; have hv := v.isLt
        split_ifs at hle ⊢ <;> omega
      have hd : cyclicDist k u v = cyclicOffset k v u := by
        unfold cyclicDist cyclicOffset at hle ⊢
        have hu := u.isLt; have hv := v.isLt
        split_ifs at hle ⊢ <;> omega
      rw [hd, ← hmain v u hle']
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ne_comm
  intro x y hδ
  let δ := cyclicOffset k x y
  let shift : Fin (2 * k) ≃ Fin (2 * k) :=
    { toFun := fun j => ⟨cyclicOffset k j x, by
        unfold cyclicOffset; have hj := j.isLt; have hx := x.isLt; split_ifs <;> omega⟩
      invFun := fun a => ⟨cyclicOffset k a x, by
        unfold cyclicOffset; have ha := a.isLt; have hx := x.isLt; split_ifs <;> omega⟩
      left_inv := fun j => by
        ext; simp only [cyclicOffset]
        have hj := j.isLt; have hx := x.isLt
        split_ifs <;> omega
      right_inv := fun a => by
        ext; simp only [cyclicOffset]
        have ha := a.isLt; have hx := x.isLt
        split_ifs <;> omega }
  let A : Finset (Fin (2 * k)) := Finset.univ.filter fun a => k - δ ≤ a.val ∧ a.val < k
  let B : Finset (Fin (2 * k)) := Finset.univ.filter fun a => 2 * k - δ ≤ a.val ∧ a.val < 2 * k
  have hbij :
      (Finset.univ.filter (fun j : Fin (2 * k) =>
        decide ((x ∈ halfCycleCut k j) ≠ (y ∈ halfCycleCut k j)))).card = (A ∪ B).card := by
    refine Finset.card_bij (fun j _ => shift j) ?_ ?_ ?_
    · intro j hj
      have hsep : (cyclicOffset k j x < k) ≠ (cyclicOffset k j y < k) := by
        simpa [halfCycleCut] using hj
      have hsep' : (cyclicOffset k j x < k ∧ ¬ cyclicOffset k j y < k) ∨
          (¬ cyclicOffset k j x < k ∧ cyclicOffset k j y < k) := by
        by_cases h1 : cyclicOffset k j x < k <;> by_cases h2 : cyclicOffset k j y < k <;> simp_all
      have hx := x.isLt; have hy := y.isLt; have hjlt := j.isLt
      have hor : (k - δ ≤ (shift j).val ∧ (shift j).val < k) ∨
          (2 * k - δ ≤ (shift j).val ∧ (shift j).val < 2 * k) := by
        simp only [shift, Equiv.coe_fn_mk, Fin.val_mk, δ, cyclicOffset] at hsep' hδ ⊢
        split_ifs at hsep' hδ ⊢ <;> omega
      rcases hor with hA | hB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
    · intro j1 _ j2 _ heq
      exact shift.injective heq
    · intro a ha
      refine ⟨shift.symm a, ?_, shift.apply_symm_apply a⟩
      have ha' : (k - δ ≤ a.val ∧ a.val < k) ∨ (2 * k - δ ≤ a.val ∧ a.val < 2 * k) := by
        rcases Finset.mem_union.mp ha with hA | hB
        · left; exact (Finset.mem_filter.mp hA).2
        · right; exact (Finset.mem_filter.mp hB).2
      have hsep : (cyclicOffset k (shift.symm a) x < k) ≠ (cyclicOffset k (shift.symm a) y < k) := by
        have hx := x.isLt; have hy := y.isLt; have halt := a.isLt
        intro heq
        have heq' : (cyclicOffset k (shift.symm a) x < k ∧ cyclicOffset k (shift.symm a) y < k) ∨
            (¬ cyclicOffset k (shift.symm a) x < k ∧ ¬ cyclicOffset k (shift.symm a) y < k) := by
          by_cases h1 : cyclicOffset k (shift.symm a) x < k <;>
            by_cases h2 : cyclicOffset k (shift.symm a) y < k <;> simp_all
        simp only [shift, Equiv.coe_fn_symm_mk, Fin.val_mk, δ, cyclicOffset] at hδ ha' heq'
        split_ifs at hδ ha' heq' <;> omega
      simpa [halfCycleCut] using hsep
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a hA hB
    have h1 := (Finset.mem_filter.mp hA).2
    have h2 := (Finset.mem_filter.mp hB).2
    omega
  have hcardA : A.card = δ := by
    have hmap : A.card = (Finset.Ico (k - δ) k).card := by
      refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2
      · intro a1 _ a2 _ h; exact Fin.ext h
      · intro m hm
        have h := Finset.mem_Ico.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    rw [hmap, Nat.card_Ico]
    omega
  have hcardB : B.card = δ := by
    have hmap : B.card = (Finset.Ico (2 * k - δ) (2 * k)).card := by
      refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp ha).2
      · intro a1 _ a2 _ h; exact Fin.ext h
      · intro m hm
        have h := Finset.mem_Ico.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    rw [hmap, Nat.card_Ico]
    omega
  rw [hbij, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
  omega

/-- Every walk in `C_{2k}` has length at least the cyclic distance between its
endpoints. -/
theorem cyclicDist_le_walk_length (k : ℕ) (hk : 2 ≤ k) {u v : Fin (2 * k)}
    (p : (evenCycleGraph k hk).Walk u v) :
    cyclicDist k u v ≤ p.length := by
  induction p with
  | nil =>
    unfold cyclicDist cyclicOffset
    simp
  | @cons x y z hxy tail ih =>
    have hstep : cyclicDist k x z ≤ cyclicDist k y z + 1 := by
      unfold cyclicDist cyclicOffset
      have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
      rcases hxy with h | h
      · have hval := congrArg Fin.val h
        dsimp [cyclicStep] at hval
        split_ifs at hval ⊢ <;> omega
      · have hval := congrArg Fin.val h
        dsimp [cyclicStep] at hval
        split_ifs at hval ⊢ <;> omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Iterating `cyclicStep` `m` times gives a walk of length `m`. -/
theorem exists_walk_iter_step (k : ℕ) (hk : 2 ≤ k) (u : Fin (2 * k)) :
    ∀ m : ℕ, ∃ p : (evenCycleGraph k hk).Walk u ((cyclicStep k)^[m] u), p.length = m := by
  intro m
  induction m with
  | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih
    rw [Function.iterate_succ_apply']
    have hadj : (evenCycleGraph k hk).Adj ((cyclicStep k)^[m] u)
        (cyclicStep k ((cyclicStep k)^[m] u)) := Or.inl rfl
    exact ⟨p.concat hadj, by simp [hp]⟩

/-- Stepping `m` times clockwise advances `u.val` by `m` modulo `2 * k` when `m < 2 * k`. -/
theorem cyclicStep_iterate_val (k : ℕ) (u : Fin (2 * k)) :
    ∀ m : ℕ, m ≤ 2 * k →
      ((cyclicStep k)^[m] u).val =
        if u.val + m < 2 * k then u.val + m else u.val + m - 2 * k := by
  intro m hm
  induction m with
  | zero =>
    have hu := u.isLt
    simp [hu]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have ihm := ih (by omega)
    have hu := u.isLt
    dsimp [cyclicStep]
    rw [ihm]
    split_ifs <;> omega

/-- The true shortest-walk distance in `C_{2k}` equals `cyclicDist k u v`. -/
theorem evenCycle_graphWalkDistance_eq_cyclicDist (k : ℕ) (hk : 2 ≤ k)
    (u v : Fin (2 * k)) :
    graphWalkDistance (evenCycleGraph k hk) u v = cyclicDist k u v := by
  classical
  have hex : ∃ p : (evenCycleGraph k hk).Walk u v, p.length = cyclicDist k u v := by
    by_cases hle : cyclicOffset k u v ≤ k
    · have hd : cyclicDist k u v = cyclicOffset k u v := by
        unfold cyclicDist cyclicOffset at hle ⊢
        have hu := u.isLt; have hv := v.isLt; split_ifs at hle ⊢ <;> omega
      obtain ⟨p, hp⟩ := exists_walk_iter_step k hk u (cyclicOffset k u v)
      have heq : (cyclicStep k)^[cyclicOffset k u v] u = v := by
        ext
        rw [cyclicStep_iterate_val k u (cyclicOffset k u v) (by omega)]
        unfold cyclicOffset
        have hu := u.isLt; have hv := v.isLt
        split_ifs <;> omega
      exact ⟨p.copy rfl heq, by simp [hp, hd]⟩
    · have hd : cyclicDist k u v = cyclicOffset k v u := by
        unfold cyclicDist cyclicOffset at hle ⊢
        have hu := u.isLt; have hv := v.isLt; split_ifs at hle ⊢ <;> omega
      have hle' : cyclicOffset k v u ≤ 2 * k := by
        unfold cyclicOffset; have hu := u.isLt; have hv := v.isLt; split_ifs <;> omega
      obtain ⟨p, hp⟩ := exists_walk_iter_step k hk v (cyclicOffset k v u)
      have heq : (cyclicStep k)^[cyclicOffset k v u] v = u := by
        ext
        rw [cyclicStep_iterate_val k v (cyclicOffset k v u) hle']
        unfold cyclicOffset
        have hu := u.isLt; have hv := v.isLt
        split_ifs <;> omega
      exact ⟨(p.copy rfl heq).reverse, by simp [hp, hd]⟩
  obtain ⟨p, hp⟩ := hex
  have hconn : Nonempty ((evenCycleGraph k hk).Walk u v) := ⟨p⟩
  rw [graphWalkDistance, dite_eq_left hconn]
  obtain ⟨q, hq⟩ := exists_walk_attaining_shortestWalkLength (evenCycleGraph k hk) u v hconn
  have hle1 : shortestWalkLength (evenCycleGraph k hk) u v hconn ≤ cyclicDist k u v := by
    rw [← hp]
    exact shortestWalkLength_le_length (evenCycleGraph k hk) p
  have hle2 : cyclicDist k u v ≤ shortestWalkLength (evenCycleGraph k hk) u v hconn := by
    rw [← hq]
    exact cyclicDist_le_walk_length k hk q
  exact le_antisymm hle1 hle2

/-- Eligible ordered pairs in `C_{2k}` (those at shortest-walk distance at least 4). -/
abbrev evenCycleEligiblePairs (k : ℕ) (hk : 2 ≤ k) :=
  {p : Fin (2 * k) × Fin (2 * k) // 4 ≤ graphWalkDistance (evenCycleGraph k hk) p.1 p.2}

/-- End-to-end even-cycle LP-Q Γ bound: for every `k ≥ 2`, any nonnegative
demand vector on eligible pairs of `C_{2k}` satisfying all vertex-set cut
constraints has shifted-square objective at most `(2k)^2`. -/
theorem evenCycle_all_cut_lpq_gamma_bound (k : ℕ) (hk : 2 ≤ k)
    (x : evenCycleEligiblePairs k hk → ℝ)
    (hx : ∀ p, 0 ≤ x p)
    (hcut : ∀ S : Finset (Fin (2 * k)),
      (∑ p : evenCycleEligiblePairs k hk,
        (if decide ((p.1.1 ∈ S) ≠ (p.1.2 ∈ S)) then x p else 0)) ≤
          (cutEdgeBoundaryFinset (evenCycleGraph k hk) S).card) :
    (∑ p : evenCycleEligiblePairs k hk,
      ((graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x p) ≤
        ((2 * k : ℕ) : ℝ) ^ 2 := by
  classical
  by_cases hk4 : 4 ≤ k
  · have hsum_cuts :
        (∑ j : Fin (2 * k), ∑ p : evenCycleEligiblePairs k hk,
          if decide ((p.1.1 ∈ halfCycleCut k j) ≠ (p.1.2 ∈ halfCycleCut k j)) then x p else 0) ≤
          ∑ _j : Fin (2 * k), (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have h1 := hcut (halfCycleCut k j)
      have h2 : ((cutEdgeBoundaryFinset (evenCycleGraph k hk) (halfCycleCut k j)).card : ℝ) ≤ 2 := by
        exact_mod_cast halfCycleCut_boundary_card_le_two k hk j
      exact h1.trans h2
    have hswap :
        (∑ j : Fin (2 * k), ∑ p : evenCycleEligiblePairs k hk,
          if decide ((p.1.1 ∈ halfCycleCut k j) ≠ (p.1.2 ∈ halfCycleCut k j)) then x p else 0) =
        ∑ p : evenCycleEligiblePairs k hk,
          (2 * (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ)) * x p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      have hsep :
          (∑ j : Fin (2 * k),
            if decide ((p.1.1 ∈ halfCycleCut k j) ≠ (p.1.2 ∈ halfCycleCut k j)) then x p else 0) =
          ((Finset.univ.filter (fun j : Fin (2 * k) =>
            decide ((p.1.1 ∈ halfCycleCut k j) ≠ (p.1.2 ∈ halfCycleCut k j)))).card : ℝ) * x p := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hsep, halfCycleCut_separation_count k hk p.1.1 p.1.2,
        ← evenCycle_graphWalkDistance_eq_cyclicDist k hk p.1.1 p.1.2]
      push_cast
      ring
    have hmoment :
        (∑ p : evenCycleEligiblePairs k hk,
          (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) * x p) ≤
          ((2 * k : ℕ) : ℝ) := by
      rw [hswap] at hsum_cuts
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_cuts
      have h2 :
          (∑ p : evenCycleEligiblePairs k hk,
            (2 * (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ)) * x p) =
          2 * ∑ p : evenCycleEligiblePairs k hk,
            (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) * x p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [h2] at hsum_cuts
      linarith
    have hpoint : ∀ p : evenCycleEligiblePairs k hk,
        ((graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) + 1) ^ 2 ≤
          ((2 * k : ℕ) : ℝ) * (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) := by
      intro p
      have hd4 : (4 : ℝ) ≤ (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) := by
        exact_mod_cast p.2
      have hdk : (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) ≤ (k : ℝ) := by
        rw [evenCycle_graphWalkDistance_eq_cyclicDist]
        exact_mod_cast cyclicDist_le_k k p.1.1 p.1.2
      have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
      rw [h2k]
      nlinarith
    calc
      (∑ p : evenCycleEligiblePairs k hk,
          ((graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x p) ≤
        ∑ p : evenCycleEligiblePairs k hk,
          (((2 * k : ℕ) : ℝ) * (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ)) * x p := by
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_right (hpoint p) (hx p)
      _ = ((2 * k : ℕ) : ℝ) * ∑ p : evenCycleEligiblePairs k hk,
          (graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) * x p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ ((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hmoment (Nat.cast_nonneg _)
      _ = ((2 * k : ℕ) : ℝ) ^ 2 := by ring
  · have hempty : ∀ p : evenCycleEligiblePairs k hk, False := by
      intro p
      have h1 := p.2
      rw [evenCycle_graphWalkDistance_eq_cyclicDist] at h1
      have h2 := cyclicDist_le_k k p.1.1 p.1.2
      omega
    have hzero :
        (∑ p : evenCycleEligiblePairs k hk,
          ((graphWalkDistance (evenCycleGraph k hk) p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x p) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      exact False.elim (hempty p)
    rw [hzero]
    positivity

end Erdos23
