module

public import Erdos23.NeighborhoodCut
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Neighborhood finset of a vertex `v`. -/
@[expose] def neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj v u

/-- Directed cross-edge count between two vertex sets `A` and `B`. -/
@[expose] def directedCrossCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℚ :=
  ∑ x : V, ∑ y : V,
    if G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) then (1 : ℚ) else 0

/-- Placing an independent set `I` on one side and `V \ I` on the other in a
triangle-free graph leaves at most `(|V| - |I|)^2 / 4` uncut edges (via
Mantel's theorem on the induced subgraph on `V \ I`). -/
theorem exists_indepSet_cut_mantel_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (I : Finset V) (hIndep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    ∃ side : V → Bool,
      4 * ((uncutSubgraph G side).edgeFinset.card : ℚ) ≤
        ((Fintype.card V - I.card : ℕ) : ℚ) ^ 2 := by
  classical
  let side : V → Bool := fun v => decide (v ∈ I)
  refine ⟨side, ?_⟩
  let R := {v : V // v ∉ I}
  let GR : SimpleGraph R := G.induce {v : V | v ∉ I}
  have hTriR : ∀ a b c : R, GR.Adj a b → GR.Adj b c → GR.Adj c a → False :=
    fun a b c hab hbc hca => hTriangle a.val b.val c.val hab hbc hca
  have hMantel := mantel_edge_bound GR hTriR
  have hcardR : Fintype.card R = Fintype.card V - I.card := by
    have h1 : Fintype.card R = Fintype.card V - Fintype.card {v : V // v ∈ I} :=
      Fintype.card_subtype_compl (fun v : V => v ∈ I)
    rw [h1, Fintype.card_coe]
  have hmass :
      directedMonoMass G (fun _ => 1) side = 2 * (GR.edgeFinset.card : ℚ) := by
    rw [← sum_ratDegree_eq_two_mul_edges GR]
    unfold directedMonoMass ratDegree
    simp only [mul_one]
    have houter :
        (∑ u : V, ∑ v : V, if G.Adj u v ∧ side u = side v then (1 : ℚ) else 0) =
          ∑ u : R, ∑ v : V, if G.Adj u.val v ∧ side u.val = side v then (1 : ℚ) else 0 := by
      have hsub :
          (∑ u : V, ∑ v : V, if G.Adj u v ∧ side u = side v then (1 : ℚ) else 0) =
            ∑ u ∈ Finset.univ.filter (fun x : V => x ∉ I),
              ∑ v : V, if G.Adj u v ∧ side u = side v then (1 : ℚ) else 0 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro u _ hu
        have huI : u ∈ I := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
          exact hu
        apply Finset.sum_eq_zero
        intro v _
        have hnot : ¬ (G.Adj u v ∧ side u = side v) := by
          rintro ⟨huv, hside⟩
          have hvI : v ∈ I := by simpa [side, huI] using hside.symm
          exact hIndep u huI v hvI huv
        simp [hnot]
      rw [hsub]
      exact Finset.sum_subtype (Finset.univ.filter fun x : V => x ∉ I)
        (fun x => by simp)
        (fun u => ∑ v : V, if G.Adj u v ∧ side u = side v then (1 : ℚ) else 0)
    rw [houter]
    apply Finset.sum_congr rfl
    intro u _
    have hinner :
        (∑ v : V, if G.Adj u.val v ∧ side u.val = side v then (1 : ℚ) else 0) =
          ∑ v ∈ Finset.univ.filter (fun x : V => x ∉ I),
            if G.Adj u.val v ∧ side u.val = side v then (1 : ℚ) else 0 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v _ hv
      have hvI : v ∈ I := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
        exact hv
      have hnot : ¬ (G.Adj u.val v ∧ side u.val = side v) := by
        rintro ⟨_, hside⟩
        have huI : u.val ∈ I := by simpa [side, hvI] using hside
        exact u.property huI
      simp [hnot]
    rw [hinner]
    rw [Finset.sum_subtype (p := fun x : V => x ∉ I)
      (Finset.univ.filter fun x : V => x ∉ I) (fun x => by simp)]
    apply Finset.sum_congr rfl
    intro v _
    have hsideEq : side u.val = side v.val := by simp [side, u.property, v.property]
    simp [GR, hsideEq]
  rw [directedMonoMass_unit_eq] at hmass
  rw [hcardR] at hMantel
  linarith

/-- Large independent set case of Erdős #23: any triangle-free graph containing
an independent set of size at least `3|V|/5` admits a bipartizing deletion of
size at most `|V|^2 / 25`. -/
theorem exists_bipartizing_deletion_of_large_indep_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (I : Finset V) (hIndep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hLarge : 3 * (Fintype.card V : ℚ) ≤ 5 * (I.card : ℚ)) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  classical
  obtain ⟨side, hside⟩ := exists_indepSet_cut_mantel_bound G hTriangle I hIndep
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · have hIle : I.card ≤ Fintype.card V := Finset.card_le_univ I
    have hsub : ((Fintype.card V - I.card : ℕ) : ℚ) =
        (Fintype.card V : ℚ) - (I.card : ℚ) := by
      exact Nat.cast_sub hIle
    rw [hsub] at hside
    have hnn : (0 : ℚ) ≤ (Fintype.card V : ℚ) - (I.card : ℚ) := by
      have : (I.card : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hIle
      linarith
    have hle : (Fintype.card V : ℚ) - (I.card : ℚ) ≤ 2 * (Fintype.card V : ℚ) / 5 := by
      linarith
    have hsq : ((Fintype.card V : ℚ) - (I.card : ℚ)) ^ 2 ≤
        (2 * (Fintype.card V : ℚ) / 5) ^ 2 := by
      nlinarith
    linarith

/-- Large maximum degree case of Erdős #23: if a triangle-free graph has a
vertex of degree at least `3|V|/5`, then it admits a bipartizing deletion of
size at most `|V|^2 / 25`. -/
theorem exists_bipartizing_deletion_of_large_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (v : V) (hdeg : 3 * (Fintype.card V : ℚ) ≤ 5 * ratDegree G v) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  have hIndep : ∀ x ∈ neighborFinset G v, ∀ y ∈ neighborFinset G v, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
    have hvy : G.Adj v y := (Finset.mem_filter.mp hy).2
    exact hTriangle v x y hvx hxy (G.symm.symm _ _ hvy)
  have hcard : ((neighborFinset G v).card : ℚ) = ratDegree G v := by
    unfold neighborFinset ratDegree
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : G.Adj v x <;> simp [h]
  exact exists_bipartizing_deletion_of_large_indep_set G hTriangle (neighborFinset G v) hIndep
    (by rw [hcard]; exact hdeg)

/-- Neighborhood-cut degree-product bound: in a triangle-free graph with minimum
degree at least `δ`, if some vertex `v` satisfies
`e(G) - deg(v) * δ ≤ |V|^2 / 25`, then the neighborhood cut of `v` gives a
bipartizing deletion of size at most `|V|^2 / 25`. -/
theorem exists_bipartizing_deletion_of_deg_product {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (δ : ℚ) (hmin : ∀ u : V, δ ≤ ratDegree G u)
    (v : V) (hbound : (G.edgeFinset.card : ℚ) - ratDegree G v * δ ≤
      (Fintype.card V : ℚ) ^ 2 / 25) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  classical
  have hid := neighborCut_directedMonoMass_add G hTriangle v
  rw [directedMonoMass_unit_eq] at hid
  have hsum_ge : ratDegree G v * δ ≤ ∑ x : V, if G.Adj v x then ratDegree G x else 0 := by
    calc
      ratDegree G v * δ = ∑ x : V, (if G.Adj v x then (1 : ℚ) else 0) * δ := by
        unfold ratDegree
        rw [Finset.sum_mul]
      _ = ∑ x : V, if G.Adj v x then δ else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : G.Adj v x <;> simp [h]
      _ ≤ ∑ x : V, if G.Adj v x then ratDegree G x else 0 := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : G.Adj v x
        · simp [h, hmin x]
        · simp [h]
  refine ⟨(uncutSubgraph G (neighborCut G v)).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G (neighborCut G v)).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G (neighborCut G v)).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G (neighborCut G v)
  · linarith

/-- Seeded randomized cut for two disjoint independent sets `A, B`: fixing `A`
on side `true`, `B` on side `false`, and coloring `V \ (A ∪ B)` uniformly at
random produces a cut whose uncut edge count is at most
`(e(G) - e(A, B)) / 2`, strictly beating the unseeded random cut `e(G) / 2`
by half the cross-edge count between `A` and `B`. -/
theorem exists_seeded_disjoint_indep_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hDisj : Disjoint A B)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    ∃ side : V → Bool,
      4 * ((uncutSubgraph G side).edgeFinset.card : ℚ) ≤
        2 * (G.edgeFinset.card : ℚ) - directedCrossCount G A B := by
  classical
  let seedCut : (V → Bool) → V → Bool := fun r x =>
    if x ∈ A then true else if x ∈ B then false else r x
  have hpair : ∀ x y : V, G.Adj x y →
      (∑ r : V → Bool, if seedCut r x = seedCut r y then (1 : ℚ) else 0) * 2 =
        (Fintype.card (V → Bool) : ℚ) *
          (if (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) then (0 : ℚ) else 1) := by
    intro x y hxy
    have hne : x ≠ y := G.ne_of_adj hxy
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Finset.disjoint_left.mp hDisj hxA
      have hyA : y ∉ A := fun hyA => hA x hxA y hyA hxy
      by_cases hyB : y ∈ B
      · simp [seedCut, hxA, hyA, hyB]
      · -- y is free: flip r at y
        let flip : (V → Bool) ≃ (V → Bool) :=
          { toFun := fun r z => if z = y then !(r z) else r z
            invFun := fun r z => if z = y then !(r z) else r z
            left_inv := fun r => by funext z; by_cases hz : z = y <;> simp [hz]
            right_inv := fun r => by funext z; by_cases hz : z = y <;> simp [hz] }
        have hf : ∀ r : V → Bool,
            (if seedCut r x = seedCut r y then (1 : ℚ) else 0) +
              (if seedCut (flip r) x = seedCut (flip r) y then (1 : ℚ) else 0) = 1 := by
          intro r
          simp only [seedCut, flip, Equiv.coe_fn_mk, hxA, hyA, hyB, ite_true, ite_false]
          cases r y <;> simp
        have he := Equiv.sum_comp flip (fun r : V → Bool => if seedCut r x = seedCut r y then (1 : ℚ) else 0)
        have hh := Finset.sum_congr rfl (fun r (_ : r ∈ (Finset.univ : Finset (V → Bool))) => hf r)
        rw [Finset.sum_add_distrib, he] at hh
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
        simp only [hxA, hxB, hyA, hyB, and_false, or_self, ite_false, mul_one]
        linarith
    · by_cases hxB : x ∈ B
      · have hyB : y ∉ B := fun hyB => hB x hxB y hyB hxy
        by_cases hyA : y ∈ A
        · simp [seedCut, hxA, hxB, hyA]
        · let flip : (V → Bool) ≃ (V → Bool) :=
            { toFun := fun r z => if z = y then !(r z) else r z
              invFun := fun r z => if z = y then !(r z) else r z
              left_inv := fun r => by funext z; by_cases hz : z = y <;> simp [hz]
              right_inv := fun r => by funext z; by_cases hz : z = y <;> simp [hz] }
          have hf : ∀ r : V → Bool,
              (if seedCut r x = seedCut r y then (1 : ℚ) else 0) +
                (if seedCut (flip r) x = seedCut (flip r) y then (1 : ℚ) else 0) = 1 := by
            intro r
            simp only [seedCut, flip, Equiv.coe_fn_mk, hxA, hxB, hyA, hyB, ite_true, ite_false]
            cases r y <;> simp
          have he := Equiv.sum_comp flip (fun r : V → Bool => if seedCut r x = seedCut r y then (1 : ℚ) else 0)
          have hh := Finset.sum_congr rfl (fun r (_ : r ∈ (Finset.univ : Finset (V → Bool))) => hf r)
          rw [Finset.sum_add_distrib, he] at hh
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
          simp only [hxA, hxB, hyA, hyB, and_false, or_self, ite_false, mul_one]
          linarith
      · -- x is free: flip r at x (and y ≠ x so seedCut (flip r) y = seedCut r y)
        let flip : (V → Bool) ≃ (V → Bool) :=
          { toFun := fun r z => if z = x then !(r z) else r z
            invFun := fun r z => if z = x then !(r z) else r z
            left_inv := fun r => by funext z; by_cases hz : z = x <;> simp [hz]
            right_inv := fun r => by funext z; by_cases hz : z = x <;> simp [hz] }
        have hf : ∀ r : V → Bool,
            (if seedCut r x = seedCut r y then (1 : ℚ) else 0) +
              (if seedCut (flip r) x = seedCut (flip r) y then (1 : ℚ) else 0) = 1 := by
          intro r
          have hyx : y ≠ x := Ne.symm hne
          have hsy : seedCut (flip r) y = seedCut r y := by
            simp [seedCut, flip, hyx]
          have hsx : seedCut (flip r) x = !(seedCut r x) := by
            simp [seedCut, flip, hxA, hxB]
          rw [hsy, hsx]
          cases seedCut r x <;> cases seedCut r y <;> simp
        have he := Equiv.sum_comp flip (fun r : V → Bool => if seedCut r x = seedCut r y then (1 : ℚ) else 0)
        have hh := Finset.sum_congr rfl (fun r (_ : r ∈ (Finset.univ : Finset (V → Bool))) => hf r)
        rw [Finset.sum_add_distrib, he] at hh
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
        simp only [hxA, hxB, false_and, or_self, ite_false, mul_one]
        linarith
  have hsum :
      (∑ r : V → Bool, directedMonoMass G (fun _ => 1) (seedCut r)) * 2 =
        (Fintype.card (V → Bool) : ℚ) * (2 * (G.edgeFinset.card : ℚ) - directedCrossCount G A B) := by
    have hdiff :
        2 * (G.edgeFinset.card : ℚ) - directedCrossCount G A B =
          ∑ x : V, ∑ y : V,
            if G.Adj x y then
              (if (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) then (0 : ℚ) else 1)
            else 0 := by
      rw [← sum_ratDegree_eq_two_mul_edges G]
      unfold ratDegree directedCrossCount
      simp_rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      by_cases hxy : G.Adj x y
      · by_cases hcr : (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) <;> simp [hxy, hcr]
      · simp [hxy]
    rw [hdiff]
    unfold directedMonoMass
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (V → Bool)))]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    by_cases hxy : G.Adj x y
    · simpa [hxy, mul_one] using hpair x y hxy
    · simp [hxy]
  by_contra! h
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := Finset.univ_nonempty
  have hlt : ∀ r ∈ (Finset.univ : Finset (V → Bool)),
      2 * (G.edgeFinset.card : ℚ) - directedCrossCount G A B <
        directedMonoMass G (fun _ => 1) (seedCut r) * 2 := by
    intro r _
    have hr := h (seedCut r)
    rw [directedMonoMass_unit_eq]
    linarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt
  rw [← Finset.sum_mul] at hsum_lt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  linarith

/-- Edge-neighborhood seeded cut in a triangle-free graph: for any edge `u ~ v`,
`N(u)` and `N(v)` are disjoint independent sets, so seeding them on opposite
sides gives a bipartizing deletion of size at most
`(e(G) - e(N(u), N(v))) / 2`, pushing into the mid-density band whenever
`2 e(G) - directedCrossCount G (N(u)) (N(v)) ≤ 4 |V|^2 / 25`. -/
theorem exists_bipartizing_deletion_of_edge_seeded_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (u v : V) (huv : G.Adj u v)
    (hbound : 2 * (G.edgeFinset.card : ℚ) -
        directedCrossCount G (neighborFinset G u) (neighborFinset G v) ≤
      4 * (Fintype.card V : ℚ) ^ 2 / 25) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  classical
  have hDisj : Disjoint (neighborFinset G u) (neighborFinset G v) := by
    rw [Finset.disjoint_left]
    intro w hwu hwv
    have huw : G.Adj u w := (Finset.mem_filter.mp hwu).2
    have hvw : G.Adj v w := (Finset.mem_filter.mp hwv).2
    exact hTriangle u v w huv hvw (G.symm.symm _ _ huw)
  have hA : ∀ x ∈ neighborFinset G u, ∀ y ∈ neighborFinset G u, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hTriangle u x y (Finset.mem_filter.mp hx).2 hxy
      (G.symm.symm _ _ (Finset.mem_filter.mp hy).2)
  have hB : ∀ x ∈ neighborFinset G v, ∀ y ∈ neighborFinset G v, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hTriangle v x y (Finset.mem_filter.mp hx).2 hxy
      (G.symm.symm _ _ (Finset.mem_filter.mp hy).2)
  obtain ⟨side, hside⟩ :=
    exists_seeded_disjoint_indep_cut G (neighborFinset G u) (neighborFinset G v) hDisj hA hB
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · linarith

end Erdos23
