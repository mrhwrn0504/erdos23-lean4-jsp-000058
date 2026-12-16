module
public import Erdos23.WeightedHalfCut
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public section
namespace Erdos23

/-- Uniform independent blow-up of a simple graph `G`, replacing each vertex
with an independent fiber indexed by `T`. -/
def blowupGraph {V T : Type*} (G : SimpleGraph V) : SimpleGraph (V × T) where
  Adj p q := G.Adj p.1 q.1
  symm.symm _ _ h := G.symm.symm _ _ h
  loopless.irrefl p h := G.loopless.irrefl p.1 h

instance blowupGraphDecidableRel {V T : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (blowupGraph (T := T) G).Adj :=
  fun p q => inferInstanceAs (Decidable (G.Adj p.1 q.1))

/-- Uniform blow-up preserves triangle-freeness. -/
theorem blowupGraph_triangleFree {V T : Type*} (G : SimpleGraph V)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∀ a b c : V × T,
      (blowupGraph (T := T) G).Adj a b →
      (blowupGraph (T := T) G).Adj b c →
      (blowupGraph (T := T) G).Adj c a → False :=
  fun a b c hab hbc hca => hTriangle a.1 b.1 c.1 hab hbc hca

theorem sum_function_eval {V T : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] (u : V) (h : T → ℚ) :
    (∑ f : V → T, h (f u)) =
      (Fintype.card ({v : V // v ≠ u} → T) : ℚ) * ∑ a, h a := by
  classical
  let e := Equiv.piSplitAt u (fun _ : V => T)
  calc
    _ = ∑ p : T × ({v : V // v ≠ u} → T), h p.1 := by
      exact Equiv.sum_comp e (fun p => h p.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]

/-- Sum of a statistic on two distinct coordinates of a uniform tuple. -/
theorem sum_function_eval_pair {V T : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] (u v : V) (huv : u ≠ v) (h : T → T → ℚ) :
    (∑ f : V → T, h (f u) (f v)) =
      (Fintype.card ({x : {y : V // y ≠ u} // x ≠ ⟨v, Ne.symm huv⟩} → T) : ℚ) *
        (∑ a : T, ∑ b : T, h a b) := by
  classical
  let e := Equiv.piSplitAt u (fun _ : V => T)
  let v' : {y : V // y ≠ u} := ⟨v, Ne.symm huv⟩
  calc
    _ = ∑ p : T × ({y : V // y ≠ u} → T), h p.1 (p.2 v') := by
      exact Equiv.sum_comp e (fun p => h p.1 (p.2 v'))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [sum_function_eval v']
      rw [Finset.mul_sum]

/-- Splitting out two distinct coordinates factors `|V → T|` by `|T|^2`. -/
theorem card_pi_split_two {V T : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] (u v : V) (huv : u ≠ v) :
    (Fintype.card ({x : {y : V // y ≠ u} // x ≠ ⟨v, Ne.symm huv⟩} → T) : ℚ) *
        (Fintype.card T : ℚ) ^ 2 =
      (Fintype.card (V → T) : ℚ) := by
  classical
  let v' : {y : V // y ≠ u} := ⟨v, Ne.symm huv⟩
  let e1 : (V → T) ≃ T × ({y : V // y ≠ u} → T) :=
    Equiv.piSplitAt u (fun _ : V => T)
  let e2 : ({y : V // y ≠ u} → T) ≃
      T × ({x : {y : V // y ≠ u} // x ≠ v'} → T) :=
    Equiv.piSplitAt v' (fun _ : {y : V // y ≠ u} => T)
  have h1 : Fintype.card (V → T) =
      Fintype.card T * Fintype.card ({y : V // y ≠ u} → T) := by
    rw [Fintype.card_congr e1, Fintype.card_prod]
  have h2 : Fintype.card ({y : V // y ≠ u} → T) =
      Fintype.card T * Fintype.card ({x : {y : V // y ≠ u} // x ≠ v'} → T) := by
    rw [Fintype.card_congr e2, Fintype.card_prod]
  have hnat :
      Fintype.card ({x : {y : V // y ≠ u} // x ≠ v'} → T) *
          (Fintype.card T * Fintype.card T) =
        Fintype.card (V → T) := by
    rw [h1, h2]
    ring
  have hq :
      ((Fintype.card ({x : {y : V // y ≠ u} // x ≠ v'} → T) *
          (Fintype.card T * Fintype.card T) : ℕ) : ℚ) =
        (Fintype.card (V → T) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq
  linarith [hq, show (Fintype.card T : ℚ) ^ 2 = (Fintype.card T : ℚ) * (Fintype.card T : ℚ) by ring]

/-- Pulling back a base cut to the uniform blow-up multiplies the directed
monochromatic edge mass by `|T|^2`. -/
theorem directedMonoMass_blowup_pullback {V T : Type*} [Fintype V] [Fintype T]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℚ) (baseSide : V → Bool) :
    directedMonoMass (blowupGraph (T := T) G) (fun p => w p.1) (fun p => baseSide p.1) =
      (Fintype.card T : ℚ) ^ 2 * directedMonoMass G w baseSide := by
  classical
  unfold directedMonoMass
  simp only [blowupGraph, Fintype.sum_prod_type]
  calc
    (∑ u : V, ∑ _a : T, ∑ v : V, ∑ _b : T,
        if G.Adj u v ∧ baseSide u = baseSide v then w u * w v else 0) =
      ∑ u : V, ∑ _a : T, ∑ v : V,
        (Fintype.card T : ℚ) *
          (if G.Adj u v ∧ baseSide u = baseSide v then w u * w v else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro _a _
      apply Finset.sum_congr rfl
      intro v _
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ u : V, (Fintype.card T : ℚ) *
          (∑ v : V, (Fintype.card T : ℚ) *
            (if G.Adj u v ∧ baseSide u = baseSide v then w u * w v else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card T : ℚ) ^ 2 *
          (∑ u : V, ∑ v : V,
            if G.Adj u v ∧ baseSide u = baseSide v then w u * w v else 0) := by
      simp_rw [← Finset.mul_sum]
      ring

/-- Exact averaging identity: summing the base cut cost over all uniform
fiber-representative selections `f : V → T` recovers the blow-up cut cost. -/
theorem sum_directedMonoMass_fiber_sample {V T : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℚ)
    (side : V × T → Bool) :
    (∑ f : V → T, directedMonoMass G w (fun u => side (u, f u))) *
        (Fintype.card T : ℚ) ^ 2 =
      (Fintype.card (V → T) : ℚ) *
        directedMonoMass (blowupGraph (T := T) G) (fun p => w p.1) side := by
  classical
  have hterm : ∀ u v : V,
      (∑ f : V → T,
          if G.Adj u v ∧ side (u, f u) = side (v, f v) then w u * w v else 0) *
        (Fintype.card T : ℚ) ^ 2 =
      (Fintype.card (V → T) : ℚ) *
        (∑ a : T, ∑ b : T,
          if G.Adj u v ∧ side (u, a) = side (v, b) then w u * w v else 0) := by
    intro u v
    by_cases hadj : G.Adj u v
    · have huv : u ≠ v := G.ne_of_adj hadj
      simp only [hadj, true_and]
      rw [sum_function_eval_pair u v huv
        (fun a b => if side (u, a) = side (v, b) then w u * w v else 0)]
      have hcard := card_pi_split_two (T := T) u v huv
      calc
        ((Fintype.card ({x : {y : V // y ≠ u} // x ≠ ⟨v, Ne.symm huv⟩} → T) : ℚ) *
            (∑ a : T, ∑ b : T, if side (u, a) = side (v, b) then w u * w v else 0)) *
          (Fintype.card T : ℚ) ^ 2 =
        ((Fintype.card ({x : {y : V // y ≠ u} // x ≠ ⟨v, Ne.symm huv⟩} → T) : ℚ) *
          (Fintype.card T : ℚ) ^ 2) *
            (∑ a : T, ∑ b : T, if side (u, a) = side (v, b) then w u * w v else 0) := by
          ring
        _ = (Fintype.card (V → T) : ℚ) *
            (∑ a : T, ∑ b : T, if side (u, a) = side (v, b) then w u * w v else 0) := by
          rw [hcard]
    · simp [hadj]
  have hblow :
      directedMonoMass (blowupGraph (T := T) G) (fun p => w p.1) side =
        ∑ u : V, ∑ v : V, ∑ a : T, ∑ b : T,
          if G.Adj u v ∧ side (u, a) = side (v, b) then w u * w v else 0 := by
    unfold directedMonoMass
    simp only [blowupGraph, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : G.Adj u v ∧ side (u, a) = side (v, b) <;> simp [h]
  rw [hblow]
  unfold directedMonoMass
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (V → T)))]
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact hterm u v

/-- Every cut of a uniform blow-up dominates `|T|^2` times some base cut. -/
theorem exists_base_cut_le_blowup {V T : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [Nonempty T] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℚ) (side : V × T → Bool) :
    ∃ baseSide : V → Bool,
      (Fintype.card T : ℚ) ^ 2 * directedMonoMass G w baseSide ≤
        directedMonoMass (blowupGraph (T := T) G) (fun p => w p.1) side := by
  classical
  have hsum := sum_directedMonoMass_fiber_sample G w side
  by_contra! h
  have hlt : ∀ f ∈ (Finset.univ : Finset (V → T)),
      directedMonoMass (blowupGraph (T := T) G) (fun p => w p.1) side <
        directedMonoMass G w (fun u => side (u, f u)) * (Fintype.card T : ℚ) ^ 2 := by
    intro f _
    have hf := h (fun u => side (u, f u))
    linarith
  have hne : (Finset.univ : Finset (V → T)).Nonempty := Finset.univ_nonempty
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt
  rw [← Finset.sum_mul] at hsum_lt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  linarith

/-- In undirected edge counts, every cut of a uniform blow-up has at least
`|T|^2` times the uncut edge count of some base cut. -/
theorem exists_base_uncut_le_blowup {V T : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] [Nonempty T] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V × T → Bool) :
    ∃ baseSide : V → Bool,
      (Fintype.card T) ^ 2 * (uncutSubgraph G baseSide).edgeFinset.card ≤
        (uncutSubgraph (blowupGraph (T := T) G) side).edgeFinset.card := by
  obtain ⟨baseSide, hle⟩ := exists_base_cut_le_blowup G (fun _ => 1) side
  rw [directedMonoMass_unit_eq, directedMonoMass_unit_eq] at hle
  refine ⟨baseSide, ?_⟩
  have hq :
      ((Fintype.card T ^ 2 * (uncutSubgraph G baseSide).edgeFinset.card : ℕ) : ℚ) ≤
        ((uncutSubgraph (blowupGraph (T := T) G) side).edgeFinset.card : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

/-- Uniform blow-up invariance of the Erdős #23 bipartization bound: a uniform
nonempty blow-up of `G` satisfies the `N^2 / 25` deletion bound if and only if
`G` itself does. -/
theorem blowup_bipartizing_deletion_iff {V T : Type*} [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] [Nonempty T] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ S : Finset (Sym2 (V × T)),
        ((blowupGraph (T := T) G).deleteEdges (S : Set (Sym2 (V × T)))).IsBipartite ∧
        (S.card : ℚ) ≤ (Fintype.card (V × T) : ℚ) ^ 2 / 25) ↔
      (∃ S : Finset (Sym2 V),
        (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
        (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25) := by
  classical
  have hTpos : (0 : ℚ) < (Fintype.card T : ℚ) ^ 2 := by
    have hpos : 0 < Fintype.card T := Fintype.card_pos
    have hposq : (0 : ℚ) < (Fintype.card T : ℚ) := by exact_mod_cast hpos
    positivity
  have hcardVT : (Fintype.card (V × T) : ℚ) =
      (Fintype.card V : ℚ) * (Fintype.card T : ℚ) := by
    rw [Fintype.card_prod]
    push_cast
    rfl
  constructor
  · rintro ⟨S, hBip, hcard⟩
    obtain ⟨side, hsub⟩ :=
      exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion
        (blowupGraph (T := T) G) S hBip
    obtain ⟨baseSide, hle⟩ := exists_base_uncut_le_blowup G side
    refine ⟨(uncutSubgraph G baseSide).edgeFinset, ?_, ?_⟩
    · have he : (((uncutSubgraph G baseSide).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
          (uncutSubgraph G baseSide).edgeSet := by simp
      rw [he, delete_uncutSubgraph_eq_cutSubgraph]
      exact cutSubgraph_isBipartite G baseSide
    · have hsubcard :
          ((uncutSubgraph (blowupGraph (T := T) G) side).edgeFinset.card : ℚ) ≤
            (S.card : ℚ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hleq :
          (Fintype.card T : ℚ) ^ 2 *
              ((uncutSubgraph G baseSide).edgeFinset.card : ℚ) ≤
            ((uncutSubgraph (blowupGraph (T := T) G) side).edgeFinset.card : ℚ) := by
        exact_mod_cast hle
      have hmul :
          (Fintype.card T : ℚ) ^ 2 *
              ((uncutSubgraph G baseSide).edgeFinset.card : ℚ) ≤
            (Fintype.card T : ℚ) ^ 2 * ((Fintype.card V : ℚ) ^ 2 / 25) := by
        calc
          _ ≤ (S.card : ℚ) := hleq.trans hsubcard
          _ ≤ (Fintype.card (V × T) : ℚ) ^ 2 / 25 := hcard
          _ = (Fintype.card T : ℚ) ^ 2 * ((Fintype.card V : ℚ) ^ 2 / 25) := by
            rw [hcardVT]
            ring
      exact le_of_mul_le_mul_left hmul hTpos
  · rintro ⟨S, hBip, hcard⟩
    obtain ⟨baseSide, hsub⟩ :=
      exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion G S hBip
    let side : V × T → Bool := fun p => baseSide p.1
    refine ⟨(uncutSubgraph (blowupGraph (T := T) G) side).edgeFinset, ?_, ?_⟩
    · have he : (((uncutSubgraph (blowupGraph (T := T) G) side).edgeFinset :
            Finset (Sym2 (V × T))) : Set (Sym2 (V × T))) =
          (uncutSubgraph (blowupGraph (T := T) G) side).edgeSet := by simp
      rw [he, delete_uncutSubgraph_eq_cutSubgraph]
      exact cutSubgraph_isBipartite (blowupGraph (T := T) G) side
    · have hpull := directedMonoMass_blowup_pullback (T := T) G (fun _ => 1) baseSide
      rw [directedMonoMass_unit_eq, directedMonoMass_unit_eq] at hpull
      have hsubcard :
          ((uncutSubgraph G baseSide).edgeFinset.card : ℚ) ≤ (S.card : ℚ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hbase :
          ((uncutSubgraph G baseSide).edgeFinset.card : ℚ) ≤
            (Fintype.card V : ℚ) ^ 2 / 25 :=
        hsubcard.trans hcard
      have huncut :
          ((uncutSubgraph (blowupGraph (T := T) G) side).edgeFinset.card : ℚ) =
            (Fintype.card T : ℚ) ^ 2 *
              ((uncutSubgraph G baseSide).edgeFinset.card : ℚ) := by
        dsimp [side]
        linarith
      rw [huncut, hcardVT]
      calc
        (Fintype.card T : ℚ) ^ 2 *
            ((uncutSubgraph G baseSide).edgeFinset.card : ℚ) ≤
          (Fintype.card T : ℚ) ^ 2 * ((Fintype.card V : ℚ) ^ 2 / 25) :=
          mul_le_mul_of_nonneg_left hbase (le_of_lt hTpos)
        _ = ((Fintype.card V : ℚ) * (Fintype.card T : ℚ)) ^ 2 / 25 := by ring

end Erdos23
