module

public import Erdos23.IndependentSampling
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp

public section
noncomputable section

namespace Erdos23

/-- Isomorphism classes of graphs on a fixed finite vertex type. -/
def finiteGraphIsoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro G
      exact ⟨RelIso.refl G.Adj⟩
    · intro G H h
      rcases h with ⟨i⟩
      exact ⟨i.symm⟩
    · intro G H K hGH hHK
      rcases hGH with ⟨i⟩
      rcases hHK with ⟨j⟩
      exact ⟨i.trans j⟩

/-- The finite type of unlabelled graphs on `n` vertices. -/
abbrev finiteUnlabeledGraph (n : ℕ) := Quotient (finiteGraphIsoSetoid n)

noncomputable instance finiteUnlabeledGraphFinite (n : ℕ) :
    Finite (finiteUnlabeledGraph n) :=
  Finite.of_surjective (Quotient.mk (finiteGraphIsoSetoid n)) Quotient.mk_surjective

noncomputable instance finiteUnlabeledGraphFintype (n : ℕ) :
    Fintype (finiteUnlabeledGraph n) := Fintype.ofFinite _

/-- Reindex the complement of one vertex by `Fin n`. -/
noncomputable def finSkipPivotComplementEquiv {n : ℕ}
    (pivot : Fin (n + 1)) : Fin n ≃ {v : Fin (n + 1) // v ≠ pivot} :=
  Equiv.ofBijective
    (fun i => ⟨pivot.succAbove i, Fin.succAbove_ne pivot i⟩)
    (by
      constructor
      · intro i j h
        have hval : pivot.succAbove i = pivot.succAbove j := congrArg Subtype.val h
        exact Fin.succAbove_right_inj.mp hval
      · intro x
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq x.property
        exact ⟨i, Subtype.ext hi⟩)

/-- The labeled induced graph left after deleting one vertex, with the
remaining vertices reindexed in increasing order. -/
def finiteGraphDeletion {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (deleted : Fin (n + 1)) : SimpleGraph (Fin n) :=
  G.comap deleted.succAbove

/-- Isomorphisms of source graphs induce isomorphisms after deleting
corresponding vertices. -/
noncomputable def finiteGraphDeletionIso
    {n : ℕ} {G G' : SimpleGraph (Fin (n + 1))}
    (f : G ≃g G') (deleted : Fin (n + 1)) :
    finiteGraphDeletion G deleted ≃g finiteGraphDeletion G' (f deleted) := by
  classical
  let s : Set (Fin (n + 1)) := {v | v ≠ deleted}
  let t : Set (Fin (n + 1)) := {v | v ≠ f deleted}
  have hbij : Set.BijOn f s t := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change x ≠ deleted at hx
      change f x ≠ f deleted
      intro h
      exact hx (f.injective h)
    · intro x hx y hy hxy
      exact f.injective hxy
    · intro y hy
      change y ≠ f deleted at hy
      refine ⟨f.symm y, ?_, by simp⟩
      change f.symm y ≠ deleted
      intro h
      apply hy
      calc
        y = f (f.symm y) := by simp
        _ = f deleted := congrArg f h
  have hleft : finiteGraphDeletion G deleted =
      (G.induce s).comap (finSkipPivotComplementEquiv deleted) := by
    ext i j
    rfl
  have hright : finiteGraphDeletion G' (f deleted) =
      (G'.induce t).comap (finSkipPivotComplementEquiv (f deleted)) := by
    ext i j
    rfl
  let i₁ := SimpleGraph.Iso.comap
    (finSkipPivotComplementEquiv deleted) (G.induce s)
  let i₂ := f.induce hbij
  let i₃ := SimpleGraph.Iso.comap
    (finSkipPivotComplementEquiv (f deleted)) (G'.induce t)
  simpa [hleft, hright] using i₁.trans (i₂.trans i₃.symm)

/-- The Boolean adjacency table of a labeled finite simple graph. -/
def finiteGraphAdjPattern {n : ℕ} (H : SimpleGraph (Fin n)) :
    Fin n → Fin n → Bool := by
  classical
  exact fun i j => decide (H.Adj i j)

/-- Conditional likelihood that an iid vertex sample induces one of the
labeled graph representatives in an unlabelled graph class. Edge indicators
are integrated out using the finite edge kernel. -/
def finiteUnlabeledGraphPatternLikelihood
    {V : Type*} {n : ℕ} [Fintype V]
    (edgeKernel : V → V → ℚ) (label : finiteUnlabeledGraph n)
    (sample : Fin n → V) : ℚ := by
  classical
  exact ∑ H : SimpleGraph (Fin n),
    if Quotient.mk (finiteGraphIsoSetoid n) H = label then
      finiteInducedPatternLikelihood edgeKernel (finiteGraphAdjPattern H) sample
    else 0

/-- Finite with-replacement sampling consistency for an unlabelled induced
graph class. Averaging over every coordinate deleted from an `(n+1)` iid
sample gives `(n+1)` times the `n`-vertex class density. For a symmetric
kernel with values in `[0,1]`, this is exactly the random-graphon marginal
identity underlying the unlabelled deletion transition. -/
theorem finite_unlabeled_graph_pattern_deletion_consistency
    {V : Type*} {n : ℕ} [Fintype V]
    (vertexWeight : V → ℚ) (hweight : ∑ v, vertexWeight v = 1)
    (edgeKernel : V → V → ℚ) (label : finiteUnlabeledGraph n) :
    (∑ pivot : Fin (n + 1),
      ∑ sample : Fin (n + 1) → V,
        finiteIidTupleWeight vertexWeight sample *
          finiteUnlabeledGraphPatternLikelihood edgeKernel label
            (fun i => sample (pivot.succAbove i))) =
      (Fintype.card (Fin (n + 1) : Type) : ℚ) *
        (∑ root : Fin n → V,
          finiteIidTupleWeight vertexWeight root *
            finiteUnlabeledGraphPatternLikelihood edgeKernel label root) := by
  exact finite_iid_average_skip_marginal_expectation vertexWeight hweight
    (finiteUnlabeledGraphPatternLikelihood edgeKernel label)

/-- The exact deletion multiplicity of a label among all one-vertex deletions
of a finite graph. To represent unlabelled graph classes, the supplied
classifier must additionally be proved invariant under graph isomorphism. -/
def finiteDeletionClassCount {n : ℕ} {α : Type*} [Fintype α]
    (classify : SimpleGraph (Fin n) → α)
    (G : SimpleGraph (Fin (n + 1))) (label : α) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun deleted =>
      classify (finiteGraphDeletion G deleted) = label).card

/-- The probability transition from an order-(n+1) labeled graph to a
class label of its uniformly chosen vertex deletion. -/
def finiteDeletionClassProbability {n : ℕ} {α : Type*} [Fintype α]
    (classify : SimpleGraph (Fin n) → α)
    (G : SimpleGraph (Fin (n + 1))) (label : α) : ℚ := by
  classical
  exact ∑ deleted, if classify (finiteGraphDeletion G deleted) = label
    then (1 : ℚ) / (n + 1 : ℚ) else 0

/-- The transition probability is the exact deletion multiplicity divided by
the number of vertices. This is the rational interpretation of the cache's
integer-tenths entries at order ten. -/
theorem finite_deletion_class_probability_eq_count_div
    {n : ℕ} {α : Type*} [Fintype α]
    (classify : SimpleGraph (Fin n) → α)
    (G : SimpleGraph (Fin (n + 1))) (label : α) :
    finiteDeletionClassProbability classify G label =
      (finiteDeletionClassCount classify G label : ℚ) / (n + 1 : ℚ) := by
  classical
  unfold finiteDeletionClassProbability finiteDeletionClassCount
  let p : Fin (n + 1) → Prop := fun deleted =>
    classify (finiteGraphDeletion G deleted) = label
  have hsum : (∑ deleted, if p deleted then (1 : ℚ) else 0) =
      ((Finset.univ.filter p).card : ℚ) := by
    simp [p]
  calc
    (∑ deleted, if p deleted then (1 : ℚ) / (n + 1 : ℚ) else 0) =
        ∑ deleted, (if p deleted then (1 : ℚ) else 0) *
          ((n + 1 : ℚ)⁻¹) := by
            apply Finset.sum_congr rfl
            intro deleted hdeleted
            by_cases hp : p deleted <;> simp [hp, div_eq_mul_inv]
    _ = (∑ deleted, if p deleted then (1 : ℚ) else 0) *
          ((n + 1 : ℚ)⁻¹) := by rw [Finset.sum_mul]
    _ = (∑ deleted, if p deleted then (1 : ℚ) else 0) /
          (n + 1 : ℚ) := by rw [div_eq_mul_inv]
    _ = ((Finset.univ.filter p).card : ℚ) / (n + 1 : ℚ) := by rw [hsum]

/-- No deletion class can occur more times than there are vertices. -/
theorem finite_deletion_class_count_le
    {n : ℕ} {α : Type*} [Fintype α]
    (classify : SimpleGraph (Fin n) → α)
    (G : SimpleGraph (Fin (n + 1))) (label : α) :
    finiteDeletionClassCount classify G label ≤ n + 1 := by
  classical
  unfold finiteDeletionClassCount
  calc
    (Finset.univ.filter fun deleted =>
      classify (finiteGraphDeletion G deleted) = label).card ≤
        Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n + 1 := by simp

/-- Every exact deletion-transition coefficient lies in `[0,1]`. -/
theorem finite_deletion_class_probability_mem_unitInterval
    {n : ℕ} {α : Type*} [Fintype α]
    (classify : SimpleGraph (Fin n) → α)
    (G : SimpleGraph (Fin (n + 1))) (label : α) :
    0 ≤ finiteDeletionClassProbability classify G label ∧
      finiteDeletionClassProbability classify G label ≤ 1 := by
  have hcount := finite_deletion_class_count_le classify G label
  have hcast : (finiteDeletionClassCount classify G label : ℚ) ≤
      (n + 1 : ℚ) := by exact_mod_cast hcount
  have hden : (0 : ℚ) < (n + 1 : ℚ) := by
    exact_mod_cast Nat.succ_pos n
  constructor
  · rw [finite_deletion_class_probability_eq_count_div]
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
  · rw [finite_deletion_class_probability_eq_count_div]
    exact (div_le_one₀ hden).2 hcast

/-- At order ten, the unlabelled deletion-transition entry has exactly the
integer-tenths form stored in the cache. -/
theorem finite_order10_deletion_probability_eq_count_over_ten
    {α : Type*} [Fintype α]
    (classify : SimpleGraph (Fin 9) → α)
    (G : SimpleGraph (Fin 10)) (label : α) :
    finiteDeletionClassProbability classify G label =
      (finiteDeletionClassCount classify G label : ℚ) / 10 := by
  have h := finite_deletion_class_probability_eq_count_div
    (n := 9) classify G label
  norm_num at h ⊢
  exact h

/-- Each row of the finite vertex-deletion transition has total mass one.
For n = 9, this is the exact mathematical normalization encoded by the
package's order-10 to order-9 matrix D; individual cache entries still
require the separate exact data replay. -/
theorem finite_deletion_class_probability_sum
    {n : ℕ} {α : Type*} [Fintype α]
    (classify : SimpleGraph (Fin n) → α)
    (G : SimpleGraph (Fin (n + 1))) :
    (∑ label, finiteDeletionClassProbability classify G label) = 1 := by
  classical
  unfold finiteDeletionClassProbability
  rw [Finset.sum_comm]
  calc
    (∑ deleted, ∑ label, if classify (finiteGraphDeletion G deleted) = label
      then (1 : ℚ) / (n + 1 : ℚ) else 0) =
        ∑ deleted, (1 : ℚ) / (n + 1 : ℚ) := by
          apply Finset.sum_congr rfl
          intro deleted hdeleted
          simp
    _ = 1 := by
      simp
      have hn : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp

/-- The exact deletion transition on isomorphism classes is a probability
distribution. This removes the arbitrary-classifier premise from the abstract
finite formulation; matching its quotient labels to the cache's row indices
is a separate finite-data obligation. -/
theorem finite_unlabeled_deletion_probability_sum
    {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    (∑ label : finiteUnlabeledGraph n,
      finiteDeletionClassProbability
        (fun H => Quotient.mk (finiteGraphIsoSetoid n) H) G label) = 1 := by
  exact finite_deletion_class_probability_sum
    (fun H => Quotient.mk (finiteGraphIsoSetoid n) H) G

/-- The deletion multiplicity of an unlabelled class is invariant under
isomorphism of the source graph. -/
theorem finite_unlabeled_deletion_count_source_iso_invariant
    {n : ℕ} {G G' : SimpleGraph (Fin (n + 1))}
    (i : G ≃g G') (label : finiteUnlabeledGraph n) :
    finiteDeletionClassCount
      (fun H => Quotient.mk (finiteGraphIsoSetoid n) H) G label =
    finiteDeletionClassCount
      (fun H => Quotient.mk (finiteGraphIsoSetoid n) H) G' label := by
  classical
  let s := Finset.univ.filter (fun deleted =>
    Quotient.mk (finiteGraphIsoSetoid n) (finiteGraphDeletion G deleted) = label)
  let t := Finset.univ.filter (fun deleted =>
    Quotient.mk (finiteGraphIsoSetoid n) (finiteGraphDeletion G' deleted) = label)
  have hst : ∀ deleted, deleted ∈ s ↔ i deleted ∈ t := by
    intro deleted
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and]
    have hrel : (finiteGraphIsoSetoid n).r
        (finiteGraphDeletion G deleted) (finiteGraphDeletion G' (i deleted)) :=
      ⟨finiteGraphDeletionIso i deleted⟩
    have hclass := Quotient.sound hrel
    constructor <;> intro h <;> simpa [hclass] using h
  have hcard : s.card = t.card := Finset.card_equiv i.toEquiv hst
  simpa [finiteDeletionClassCount, s, t] using hcard

/-- The unlabelled deletion transition is independent of the chosen labeled
representative of its source graph class. -/
theorem finite_unlabeled_deletion_probability_source_iso_invariant
    {n : ℕ} {G G' : SimpleGraph (Fin (n + 1))}
    (i : G ≃g G') (label : finiteUnlabeledGraph n) :
    finiteDeletionClassProbability
      (fun H => Quotient.mk (finiteGraphIsoSetoid n) H) G label =
    finiteDeletionClassProbability
      (fun H => Quotient.mk (finiteGraphIsoSetoid n) H) G' label := by
  rw [finite_deletion_class_probability_eq_count_div,
    finite_deletion_class_probability_eq_count_div,
    finite_unlabeled_deletion_count_source_iso_invariant i label]

/-- The exact one-vertex deletion matrix on unlabelled graph classes. Its
source and target indices are both graph-isomorphism classes, so its value is
independent of the selected labeled source representative. -/
noncomputable def finiteUnlabeledDeletionTransition {n : ℕ}
    (source : finiteUnlabeledGraph (n + 1))
    (target : finiteUnlabeledGraph n) : ℚ :=
  Quotient.liftOn source
    (fun G => finiteDeletionClassProbability
      (fun H => Quotient.mk (finiteGraphIsoSetoid n) H) G target)
    (by
      intro G G' h
      rcases h with ⟨i⟩
      exact finite_unlabeled_deletion_probability_source_iso_invariant i target)

/-- Every column of the abstract unlabelled deletion matrix has total mass
one. This is the precise matrix normalization behind the recovered cache. -/
theorem finite_unlabeled_deletion_transition_column_sum
    {n : ℕ} (source : finiteUnlabeledGraph (n + 1)) :
    (∑ target : finiteUnlabeledGraph n,
      finiteUnlabeledDeletionTransition source target) = 1 := by
  refine Quotient.inductionOn source ?_
  intro G
  exact finite_unlabeled_deletion_probability_sum G

/-- Applying the exact unlabelled deletion matrix to any finite source
distribution preserves its total mass. -/
theorem finite_unlabeled_deletion_transition_preserves_mass
    {n : ℕ} (mass : finiteUnlabeledGraph (n + 1) → ℚ) :
    (∑ target : finiteUnlabeledGraph n,
      ∑ source : finiteUnlabeledGraph (n + 1),
        finiteUnlabeledDeletionTransition source target * mass source) =
      ∑ source : finiteUnlabeledGraph (n + 1), mass source := by
  calc
    (∑ target, ∑ source,
        finiteUnlabeledDeletionTransition source target * mass source) =
      ∑ source, (∑ target,
        finiteUnlabeledDeletionTransition source target) * mass source := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro source hsource
          rw [← Finset.sum_mul]
    _ = ∑ source, mass source := by
      apply Finset.sum_congr rfl
      intro source hsource
      rw [finite_unlabeled_deletion_transition_column_sum]
      simp

/-- For representatives on ten and nine vertices, a matrix entry is exactly
the number of vertex deletions landing in the target isomorphism class divided
by ten. -/
theorem finite_unlabeled_deletion_transition_order10_entry
    (source : SimpleGraph (Fin 10)) (target : SimpleGraph (Fin 9)) :
    finiteUnlabeledDeletionTransition
        (Quotient.mk (finiteGraphIsoSetoid 10) source)
        (Quotient.mk (finiteGraphIsoSetoid 9) target) =
      (finiteDeletionClassCount
        (fun H => Quotient.mk (finiteGraphIsoSetoid 9) H)
        source (Quotient.mk (finiteGraphIsoSetoid 9) target) : ℚ) / 10 := by
  simpa [finiteUnlabeledDeletionTransition] using
    (finite_order10_deletion_probability_eq_count_over_ten
      (fun H => Quotient.mk (finiteGraphIsoSetoid 9) H)
      source (Quotient.mk (finiteGraphIsoSetoid 9) target))

end Erdos23
