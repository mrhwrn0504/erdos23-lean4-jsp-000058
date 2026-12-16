import Erdos23.Loc6Coverage
import Erdos23.IndependentSampling
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

namespace Erdos23
noncomputable section

abbrev Loc6Slots := Fin 6 ⊕ (Fin 2 ⊕ Fin 2)

def loc6MatchSlot (m : Fin 3) : Fin 2 ⊕ Fin 2 → Fin 4
  | .inl i => if i = 0 then (loc6MatchingPairEdges m).1.1 else (loc6MatchingPairEdges m).1.2
  | .inr i => if i = 0 then (loc6MatchingPairEdges m).2.1 else (loc6MatchingPairEdges m).2.2

def loc6Slot (o : Loc6PairOutcome) : Loc6Slots → Fin 10
  | .inl i => o.1.val.orderEmbOfFin o.1.property i
  | .inr j => loc6RemainingVertex o.1 (loc6MatchSlot o.2 j)

theorem loc6_slot_bijective (o : Loc6PairOutcome) : Function.Bijective (loc6Slot o) := by
  have hm : ∀ m i j, loc6MatchSlot m i = loc6MatchSlot m j → i = j := by decide
  have hne (i : Fin 6) (j : Fin 2 ⊕ Fin 2) :
      loc6Slot o (.inl i) ≠ loc6Slot o (.inr j) := by
    intro h
    have hi : loc6Slot o (.inl i) ∈ o.1.val :=
      o.1.val.orderEmbOfFin_mem o.1.property i
    rw [h] at hi
    exact (Finset.mem_sdiff.mp
      (loc6_remaining_vertex_mem_complement o.1 (loc6MatchSlot o.2 j))).2 hi
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Loc6Slots]⟩
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl ((o.1.val.orderEmbOfFin o.1.property).injective h)
  · exact (hne i j h).elim
  · exact (hne j i h.symm).elim
  · exact congrArg Sum.inr (hm o.2 i j ((loc6_remaining_vertex_strictMono o.1).injective h))

variable {V : Type*}
theorem iid_comap_trianglefree (G : SimpleGraph V) (ht : G.CliqueFree 3)
    {α : Type*} (f : α → V) : (G.comap f).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact ht {f a,f b,f c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)

variable [Fintype V]

theorem iid_tuple_normalized {I : Type*} [Fintype I] [DecidableEq I]
    (w : V → ℚ) (hw : ∑ v, w v = 1) :
    ∑ f : I → V, finiteIidTupleWeight w f = 1 := by
  simpa only [finiteIidTupleWeight,hw,Finset.prod_const_one] using
    (Fintype.prod_sum (fun (_ : I) (v : V) => w v)).symm

theorem loc6_split (o : Loc6PairOutcome) (w : V → ℚ) (F : (Fin 6 → V) → ℚ)
    (H : (Fin 2 ⊕ Fin 2 → V) → ℚ) :
    (∑ f : Fin 10 → V, finiteIidTupleWeight w f *
      F (fun i => f (loc6Slot o (.inl i))) *
      H (fun j => f (loc6Slot o (.inr j)))) =
    (∑ a : Fin 6 → V, finiteIidTupleWeight w a * F a) *
    (∑ b : Fin 2 ⊕ Fin 2 → V, finiteIidTupleWeight w b * H b) := by
  let e := Equiv.ofBijective _ (loc6_slot_bijective o)
  rw [← finite_iid_split_expectation_factorizes]
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl V)) _ _ ?_
  intro f
  have he : finiteIidTupleWeight w (fun i => f (e i)) = finiteIidTupleWeight w f :=
    e.prod_comp (fun i => w (f i))
  exact congrArg (fun z => z * F (fun i => f (loc6Slot o (.inl i))) *
    H (fun j => f (loc6Slot o (.inr j)))) he.symm

def loc6EdgeBit (G : SimpleGraph V) (a : Fin 2 → V) : ℚ := by
  classical
  exact if G.Adj (a 0) (a 1) then 1 else 0

def loc6EdgeMean (G : SimpleGraph V) (w : V → ℚ) :=
  ∑ a : Fin 2 → V, finiteIidTupleWeight w a * loc6EdgeBit G a

def loc6RootHit (G : SimpleGraph V) (r : Loc6RootId) (a : Fin 6 → V) : ℚ := by
  classical
  exact if Nonempty (G.comap a ≃g loc6RootGraph r) then 1 else 0

def loc6RootMass (G : SimpleGraph V) (w : V → ℚ) (r : Loc6RootId) :=
  ∑ a : Fin 6 → V, finiteIidTupleWeight w a * loc6RootHit G r a

theorem loc6_root_mass_nonneg (G : SimpleGraph V) (w : V → ℚ)
    (hw : ∀ v, 0 ≤ w v) (r : Loc6RootId) : 0 ≤ loc6RootMass G w r := by
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => hw (a i))) (by
    unfold loc6RootHit; split <;> norm_num)


private theorem loc6_shift_mean (G : SimpleGraph V) (w : V → ℚ) (hw : ∑ v, w v = 1)
    (u : ℚ) :
    (∑ a : Fin 2 → V, finiteIidTupleWeight w a * (loc6EdgeBit G a-u)) =
    loc6EdgeMean G w - u := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    iid_tuple_normalized w hw,one_mul,loc6EdgeMean]

/-- The exact normalized sum for one induced six-vertex type. -/
def loc6ShiftRow (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (r : Loc6RootId) (u v : ℚ) :=
  (∑ o : Loc6Group G ht r,
    (loc6GraphPairX G o.val-u)*(loc6GraphPairY G o.val-v))/630

theorem loc6_shift_row_expansion (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (r : Loc6RootId) (u v : ℚ) :
    loc6ShiftRow G ht r u v =
      (∑ o : Loc6PairOutcome, loc6RootHit G r (o.1.val.orderEmbOfFin o.1.property) *
        ((loc6GraphPairX G o-u)*(loc6GraphPairY G o-v)))/630 := by
  classical
  let F := fun o : Loc6PairOutcome => (loc6GraphPairX G o-u)*(loc6GraphPairY G o-v)
  let P := fun o : Loc6PairOutcome => loc6SampledId G ht o.1 = r
  have hs : (∑ o : Loc6Group G ht r, F o.val) =
      ∑ o ∈ Finset.univ.filter P, F o := by
    symm
    apply Finset.sum_subtype
    intro o
    simp [P]
  change (∑ o : Loc6Group G ht r, F o.val)/630 = _
  rw [hs, Finset.sum_filter]
  apply congrArg (fun z : ℚ => z/630)
  apply Finset.sum_congr rfl
  intro o _
  simp only [loc6_sampled_id_iff, loc6SampledGraph, loc6RootHit, F, ite_mul, one_mul, zero_mul]

private theorem loc6_split_shift (G : SimpleGraph V) (w : V → ℚ) (hw : ∑ v, w v = 1)
    (o : Loc6PairOutcome) (r : Loc6RootId) (u v : ℚ) :
    (∑ f : Fin 10 → V, finiteIidTupleWeight w f *
      (loc6RootHit (G.comap f) r (o.1.val.orderEmbOfFin o.1.property) *
      ((loc6GraphPairX (G.comap f) o-u)*(loc6GraphPairY (G.comap f) o-v)))) =
      loc6RootMass G w r * ((loc6EdgeMean G w-u)*(loc6EdgeMean G w-v)) := by
  let F := loc6RootHit G r
  let X := fun a => loc6EdgeBit G a-u
  let Y := fun a => loc6EdgeBit G a-v
  let H := fun b : Fin 2 ⊕ Fin 2 → V =>
    X (fun i => b (.inl i)) * Y (fun j => b (.inr j))
  have hH : (∑ b : Fin 2 ⊕ Fin 2 → V, finiteIidTupleWeight w b * H b) =
      (loc6EdgeMean G w-u)*(loc6EdgeMean G w-v) := by
    simp only [H, ← mul_assoc]
    rw [finite_iid_split_expectation_factorizes w X Y, loc6_shift_mean G w hw u,
      loc6_shift_mean G w hw v]
  rw [← hH]
  refine Eq.trans ?_ (loc6_split o w F H)
  apply Finset.sum_congr rfl
  intro f _
  rw [mul_assoc]
  rfl

theorem loc6_shift_expectation (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (w : V → ℚ) (hw : ∑ v, w v = 1)
    (r : Loc6RootId) (u v : ℚ) :
    (∑ f : Fin 10 → V, finiteIidTupleWeight w f *
      loc6ShiftRow (G.comap f) (iid_comap_trianglefree G ht f) r u v) =
      loc6RootMass G w r * ((loc6EdgeMean G w-u)*(loc6EdgeMean G w-v)) := by
  simp only [loc6_shift_row_expansion, div_eq_mul_inv]
  simp only [← mul_assoc _ _ ((630:ℚ)⁻¹)]
  rw [← Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [loc6_split_shift G w hw, Finset.sum_const, Finset.card_univ,
    loc6_pair_outcome_card, nsmul_eq_mul]
  ring


inductive Loc6Kind
  | ll | hh | lh
  deriving DecidableEq

def loc6ExactW (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (r : Loc6RootId) (lo hi : ℚ) (kind : Loc6Kind) : ℚ :=
  let x := fun o : Loc6Group G ht r => loc6GraphPairX G o.val
  let y := fun o : Loc6Group G ht r => loc6GraphPairY G o.val
  let C := loc6PairCountC (A := Loc6Group G ht r)
  let E := loc6PairCountE x y
  let P := loc6PairCountP x y
  match kind with
  | .ll => (P-lo*E+lo^2*C)/630
  | .hh => (P-hi*E+hi^2*C)/630
  | .lh => (((hi+lo)/2)*E-P-lo*hi*C)/630

def loc6BandFactor (lo hi z : ℚ) : Loc6Kind → ℚ
  | .ll => (z-lo)^2
  | .hh => (z-hi)^2
  | .lh => (z-lo)*(hi-z)

theorem loc6_exact_mixed (G : SimpleGraph (Fin 10)) (ht : G.CliqueFree 3)
    (r : Loc6RootId) (lo hi : ℚ) :
    loc6ExactW G ht r lo hi .lh =
      -(loc6ShiftRow G ht r lo hi + loc6ShiftRow G ht r hi lo)/2 := by
  refine (loc6_group_scalar_rows G ht r lo hi).2.2.trans ?_
  unfold loc6ShiftRow
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have aux (x y : ℚ) : (x-lo)*(hi-y)+(y-lo)*(hi-x) =
      -((x-lo)*(y-hi)+(x-hi)*(y-lo)) := by ring
  simp only [aux,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  ring

/-- Exact semantics of the package scalar tables for iid sampling with
replacement. The graph need not have ten distinct vertices. -/
theorem loc6_exact_expectation (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (w : V → ℚ) (hw : ∑ v, w v = 1)
    (r : Loc6RootId) (lo hi : ℚ) (k : Loc6Kind) :
    (∑ f : Fin 10 → V, finiteIidTupleWeight w f *
      loc6ExactW (G.comap f) (iid_comap_trianglefree G ht f) r lo hi k) =
      loc6RootMass G w r * loc6BandFactor lo hi (loc6EdgeMean G w) k := by
  cases k with
  | ll =>
    have he (H : SimpleGraph (Fin 10)) (h : H.CliqueFree 3) :
        loc6ExactW H h r lo hi .ll = loc6ShiftRow H h r lo lo :=
      (loc6_group_scalar_rows H h r lo hi).1
    simp only [he,loc6_shift_expectation G ht w hw,loc6BandFactor,sq]
  | hh =>
    have he (H : SimpleGraph (Fin 10)) (h : H.CliqueFree 3) :
        loc6ExactW H h r lo hi .hh = loc6ShiftRow H h r hi hi :=
      (loc6_group_scalar_rows H h r lo hi).2.1
    simp only [he,loc6_shift_expectation G ht w hw,loc6BandFactor,sq]
  | lh =>
    simp only [loc6_exact_mixed, div_eq_mul_inv, ← mul_assoc _ _ ((2:ℚ)⁻¹),
      mul_neg, mul_add, ← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      loc6_shift_expectation G ht w hw, loc6BandFactor]
    ring

theorem loc6_exact_expected_nonneg (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (w : V → ℚ) (hw : ∑ v, w v = 1) (hw0 : ∀ v, 0 ≤ w v)
    (r : Loc6RootId) (lo hi : ℚ) (k : Loc6Kind)
    (hl : lo ≤ loc6EdgeMean G w) (hu : loc6EdgeMean G w ≤ hi) :
    0 ≤ ∑ f : Fin 10 → V, finiteIidTupleWeight w f *
      loc6ExactW (G.comap f) (iid_comap_trianglefree G ht f) r lo hi k := by
  rw [loc6_exact_expectation G ht w hw]
  apply mul_nonneg (loc6_root_mass_nonneg G w hw0 r)
  cases k with
  | ll => exact sq_nonneg _
  | hh => exact sq_nonneg _
  | lh => exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)

end
end Erdos23
