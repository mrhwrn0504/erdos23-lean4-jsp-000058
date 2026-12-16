module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring

public section

noncomputable section

namespace Erdos23

/-- Product weight of a finite tuple under a common coordinate weight. If the
coordinate weights are a probability distribution, this is the iid sample
law. -/
def finiteIidTupleWeight {V ι : Type*} [Fintype ι]
    (vertexWeight : V → ℚ) (sample : ι → V) : ℚ :=
  ∏ i, vertexWeight (sample i)

/-- Reordering the coordinates preserves their product weight. -/
theorem finite_iid_tuple_weight_permutation
    {V ι : Type*} [Fintype ι]
    (vertexWeight : V → ℚ) (sample : ι → V) (σ : Equiv.Perm ι) :
    finiteIidTupleWeight vertexWeight (fun i => sample (σ i)) =
      finiteIidTupleWeight vertexWeight sample := by
  classical
  simpa [finiteIidTupleWeight] using
    (σ.prod_comp Finset.univ (fun i => vertexWeight (sample i)) (by simp))

/-- Product-weighted expectations are invariant under permuting sample
positions. With probability weights, this is the exchangeability step needed
to compare ordered vertex partitions in a flag-count matrix. -/
theorem finite_iid_expectation_permutation_invariant
    {V ι : Type*} [Fintype V] [Fintype ι] [Fintype (ι → V)]
    (vertexWeight : V → ℚ) (statistic : (ι → V) → ℚ) (σ : Equiv.Perm ι) :
    (∑ sample, finiteIidTupleWeight vertexWeight sample *
      statistic (fun i => sample (σ i))) =
    ∑ sample, finiteIidTupleWeight vertexWeight sample * statistic sample := by
  classical
  let e : (ι → V) ≃ (ι → V) :=
    { toFun := fun sample i => sample (σ i)
      invFun := fun sample i => sample (σ.symm i)
      left_inv := by
        intro sample
        funext i
        simp
      right_inv := by
        intro sample
        funext i
        simp }
  have hweight : ∀ sample,
      finiteIidTupleWeight vertexWeight sample =
        finiteIidTupleWeight vertexWeight (e sample) := by
    intro sample
    exact (finite_iid_tuple_weight_permutation vertexWeight sample σ).symm
  calc
    (∑ sample, finiteIidTupleWeight vertexWeight sample * statistic (e sample)) =
        ∑ sample, finiteIidTupleWeight vertexWeight (e sample) * statistic (e sample) := by
      apply Finset.sum_congr rfl
      intro sample hsample
      rw [hweight sample]
    _ = ∑ sample, finiteIidTupleWeight vertexWeight sample * statistic sample := by
      exact Equiv.sum_comp e (fun sample =>
        finiteIidTupleWeight vertexWeight sample * statistic sample)

/-- An iid sample indexed by a disjoint union splits into independent samples
on the two coordinate sets. This is the sample-space form of the product
expectation identity, with the shared vertex weight made explicit. -/
theorem finite_iid_split_expectation_factorizes
    {V A B : Type*} [Fintype V] [Fintype A] [Fintype B]
    [Fintype (A ⊕ B → V)] [Fintype (A → V)] [Fintype (B → V)]
    (vertexWeight : V → ℚ) (leftStatistic : (A → V) → ℚ)
    (rightStatistic : (B → V) → ℚ) :
    (∑ sample : A ⊕ B → V,
      finiteIidTupleWeight vertexWeight sample *
        leftStatistic (fun a => sample (Sum.inl a)) *
        rightStatistic (fun b => sample (Sum.inr b))) =
      (∑ left : A → V,
        finiteIidTupleWeight vertexWeight left * leftStatistic left) *
      (∑ right : B → V,
        finiteIidTupleWeight vertexWeight right * rightStatistic right) := by
  classical
  let leftWeight : (A → V) → ℚ := finiteIidTupleWeight vertexWeight
  let rightWeight : (B → V) → ℚ := finiteIidTupleWeight vertexWeight
  let split : (A ⊕ B → V) ≃ (A → V) × (B → V) :=
    Equiv.sumArrowEquivProdArrow A B V
  have hweight : ∀ sample : A ⊕ B → V,
      finiteIidTupleWeight vertexWeight sample =
        leftWeight (fun a => sample (Sum.inl a)) *
          rightWeight (fun b => sample (Sum.inr b)) := by
    intro sample
    simp [leftWeight, rightWeight, finiteIidTupleWeight,
      Fintype.prod_sum_type]
  calc
    (∑ sample : A ⊕ B → V,
        finiteIidTupleWeight vertexWeight sample *
          leftStatistic (fun a => sample (Sum.inl a)) *
          rightStatistic (fun b => sample (Sum.inr b))) =
      ∑ sample : A ⊕ B → V,
        leftWeight (fun a => sample (Sum.inl a)) *
          leftStatistic (fun a => sample (Sum.inl a)) *
          (rightWeight (fun b => sample (Sum.inr b)) *
            rightStatistic (fun b => sample (Sum.inr b))) := by
      apply Finset.sum_congr rfl
      intro sample hsample
      rw [hweight sample]
      ring
    _ = ∑ pair : (A → V) × (B → V),
        (leftWeight pair.1 * leftStatistic pair.1) *
          (rightWeight pair.2 * rightStatistic pair.2) := by
      exact Equiv.sum_comp split (fun pair =>
        (leftWeight pair.1 * leftStatistic pair.1) *
          (rightWeight pair.2 * rightStatistic pair.2))
    _ = (∑ left : A → V, leftWeight left * leftStatistic left) *
        (∑ right : B → V, rightWeight right * rightStatistic right) := by
      rw [Fintype.sum_prod_type]
      rw [← Finset.sum_mul_sum Finset.univ Finset.univ
        (fun left : A → V => leftWeight left * leftStatistic left)
        (fun right : B → V => rightWeight right * rightStatistic right)]

/-- Total product weight of all iid samples indexed by `Fin n` equals the
total vertex weight raised to the number of coordinates. -/
theorem finite_iid_fin_tuple_weight_sum
    {V : Type*} {n : ℕ} [Fintype V]
    (vertexWeight : V → ℚ) :
    ∑ sample : Fin n → V, finiteIidTupleWeight vertexWeight sample =
      (∑ v, vertexWeight v) ^ n := by
  simpa [finiteIidTupleWeight] using
    (Fintype.sum_pow vertexWeight n).symm

/-- Under normalized vertex weights, restricting an iid sample on a disjoint
sum of coordinate blocks to the left block preserves every expectation. This
is the exact finite marginal-consistency identity behind sampling a rooted
configuration from a larger iid graphon sample. -/
theorem finite_iid_left_marginal_expectation
    {A V : Type*} {m : ℕ} [Fintype A] [DecidableEq A] [Fintype V]
    (vertexWeight : V → ℚ) (hweight : ∑ v, vertexWeight v = 1)
    (statistic : (A → V) → ℚ) :
    (∑ sample : A ⊕ Fin m → V,
      finiteIidTupleWeight vertexWeight sample *
        statistic (fun a => sample (Sum.inl a))) =
      ∑ left : A → V,
        finiteIidTupleWeight vertexWeight left * statistic left := by
  have hright :
      (∑ right : Fin m → V,
        finiteIidTupleWeight vertexWeight right) = 1 := by
    calc
      _ = (∑ v, vertexWeight v) ^ m :=
        finite_iid_fin_tuple_weight_sum (n := m) vertexWeight
      _ = 1 := by rw [hweight]; simp
  calc
    _ =
      (∑ left : A → V,
        finiteIidTupleWeight vertexWeight left * statistic left) *
      (∑ right : Fin m → V,
        finiteIidTupleWeight vertexWeight right * (1 : ℚ)) := by
      simpa using
        (finite_iid_split_expectation_factorizes
          vertexWeight statistic (fun _ : Fin m → V => (1 : ℚ)))
    _ = ∑ left : A → V,
        finiteIidTupleWeight vertexWeight left * statistic left := by
      rw [show (∑ right : Fin m → V,
        finiteIidTupleWeight vertexWeight right * (1 : ℚ)) = 1 by simpa using hright]
      ring

/-- Equivalence that lists all coordinates except `pivot`, followed by the
omitted coordinate itself. -/
def finSkipPivotEquiv {n : ℕ} (pivot : Fin (n + 1)) :
    Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
  Equiv.ofBijective
    (Sum.elim pivot.succAbove (fun _ => pivot))
    (by
      constructor
      · intro a b h
        cases a with
        | inl i =>
          cases b with
          | inl j =>
            simp only [Sum.elim_inl] at h
            exact congrArg Sum.inl (Fin.succAbove_right_inj.mp h)
          | inr u =>
            have h' : pivot.succAbove i = pivot := by
              simpa only [Sum.elim_inl, Sum.elim_inr] using h
            exact False.elim ((Fin.succAbove_ne pivot i) h')
        | inr u =>
          cases b with
          | inl i =>
            have h' : pivot = pivot.succAbove i := by
              simpa only [Sum.elim_inl, Sum.elim_inr] using h
            exact False.elim ((Fin.ne_succAbove pivot i) h')
          | inr v =>
            exact congrArg Sum.inr (Subsingleton.elim u v)
      · intro x
        by_cases hx : x = pivot
        · exact ⟨Sum.inr 0, by simp [hx]⟩
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx
          exact ⟨Sum.inl i, by simpa using hi⟩)

/-- For an iid sample, omitting any fixed coordinate has the same marginal
expectation as a standard smaller iid sample. The coordinate order after
omission is the order-preserving `Fin.succAbove` embedding. -/
theorem finite_iid_skip_marginal_expectation
    {V : Type*} {n : ℕ} [Fintype V]
    (vertexWeight : V → ℚ) (hweight : ∑ v, vertexWeight v = 1)
    (pivot : Fin (n + 1)) (statistic : (Fin n → V) → ℚ) :
    (∑ sample : Fin (n + 1) → V,
      finiteIidTupleWeight vertexWeight sample *
        statistic (fun i => sample (pivot.succAbove i))) =
      ∑ root : Fin n → V,
        finiteIidTupleWeight vertexWeight root * statistic root := by
  classical
  let e := finSkipPivotEquiv pivot
  let tupleEquiv : (Fin n ⊕ Fin 1 → V) ≃ (Fin (n + 1) → V) :=
    { toFun := fun sample x => sample (e.symm x)
      invFun := fun sample x => sample (e x)
      left_inv := by intro sample; funext x; simp
      right_inv := by intro sample; funext x; simp }
  have hweight_reindex (sample : Fin n ⊕ Fin 1 → V) :
      finiteIidTupleWeight vertexWeight (tupleEquiv sample) =
        finiteIidTupleWeight vertexWeight sample := by
    change (∏ x : Fin (n + 1), vertexWeight (sample (e.symm x))) =
      ∏ x : Fin n ⊕ Fin 1, vertexWeight (sample x)
    exact e.symm.prod_comp (fun i => vertexWeight (sample i))
  have hsum :
      (∑ sample : Fin (n + 1) → V,
        finiteIidTupleWeight vertexWeight sample *
          statistic (fun i => sample (pivot.succAbove i))) =
      ∑ sample : Fin n ⊕ Fin 1 → V,
        finiteIidTupleWeight vertexWeight sample *
          statistic (fun i => sample (Sum.inl i)) := by
    symm
    calc
      (∑ sample : Fin n ⊕ Fin 1 → V,
        finiteIidTupleWeight vertexWeight sample *
          statistic (fun i => sample (Sum.inl i))) =
        ∑ sample : Fin n ⊕ Fin 1 → V,
          finiteIidTupleWeight vertexWeight (tupleEquiv sample) *
            statistic (fun i => (tupleEquiv sample) (pivot.succAbove i)) := by
              apply Finset.sum_congr rfl
              intro sample hs
              rw [hweight_reindex]
              congr 1
              exact congrArg statistic (by
                funext i
                have he : e (Sum.inl i) = pivot.succAbove i := rfl
                calc
                  sample (Sum.inl i) = sample (e.symm (e (Sum.inl i))) :=
                    congrArg sample (e.symm_apply_apply (Sum.inl i)).symm
                  _ = sample (e.symm (pivot.succAbove i)) := by rw [he])
      _ = ∑ sample : Fin (n + 1) → V,
          finiteIidTupleWeight vertexWeight sample *
            statistic (fun i => sample (pivot.succAbove i)) := by
              exact Equiv.sum_comp tupleEquiv
                (fun sample => finiteIidTupleWeight vertexWeight sample *
                  statistic (fun i => sample (pivot.succAbove i)))
  rw [hsum]
  exact finite_iid_left_marginal_expectation
    (A := Fin n) (m := 1) vertexWeight hweight statistic

/-- Averaging the marginal over every possible omitted coordinate gives the
same iid expectation as the standard lower-order sample. This is the sampling
identity represented by the package's vertex-deletion lift. -/
theorem finite_iid_average_skip_marginal_expectation
    {V : Type*} {n : ℕ} [Fintype V]
    (vertexWeight : V → ℚ) (hweight : ∑ v, vertexWeight v = 1)
    (statistic : (Fin n → V) → ℚ) :
    (∑ pivot : Fin (n + 1),
      ∑ sample : Fin (n + 1) → V,
        finiteIidTupleWeight vertexWeight sample *
          statistic (fun i => sample (pivot.succAbove i))) =
      (Fintype.card (Fin (n + 1) : Type) : ℚ) *
        (∑ root : Fin n → V,
          finiteIidTupleWeight vertexWeight root * statistic root) := by
  classical
  calc
    (∑ pivot : Fin (n + 1),
      ∑ sample : Fin (n + 1) → V,
        finiteIidTupleWeight vertexWeight sample *
          statistic (fun i => sample (pivot.succAbove i))) =
      ∑ pivot : Fin (n + 1),
        (∑ root : Fin n → V,
          finiteIidTupleWeight vertexWeight root * statistic root) := by
      apply Finset.sum_congr rfl
      intro pivot hp
      exact finite_iid_skip_marginal_expectation
        vertexWeight hweight pivot statistic
    _ =
      (Fintype.card (Fin (n + 1) : Type) : ℚ) *
        (∑ root : Fin n → V,
          finiteIidTupleWeight vertexWeight root * statistic root) := by
      simp

/-- Conditional likelihood of a labelled induced graph pattern under an edge
kernel, given the sampled vertices. For a graphon kernel with values in
[0,1], this is the product of the required edge and nonedge probabilities. -/
def finiteInducedPatternLikelihood
    {V : Type*} {n : ℕ}
    (edgeKernel : V → V → ℚ) (pattern : Fin n → Fin n → Bool)
    (sample : Fin n → V) : ℚ :=
  ∏ i : Fin n, ∏ j : Fin n,
    if i < j then
      if pattern i j then edgeKernel (sample i) (sample j)
      else 1 - edgeKernel (sample i) (sample j)
    else 1

/-- Induced-pattern version of the average deletion identity. This is the
with-replacement graphon sampling consistency statement: averaging over every
deleted coordinate in an `(n+1)`-sample gives the `n`-vertex induced-pattern
density. -/
theorem finite_iid_induced_pattern_deletion_consistency
    {V : Type*} {n : ℕ} [Fintype V]
    (vertexWeight : V → ℚ) (hweight : ∑ v, vertexWeight v = 1)
    (edgeKernel : V → V → ℚ) (pattern : Fin n → Fin n → Bool) :
    (∑ pivot : Fin (n + 1),
      ∑ sample : Fin (n + 1) → V,
        finiteIidTupleWeight vertexWeight sample *
          finiteInducedPatternLikelihood edgeKernel pattern
            (fun i => sample (pivot.succAbove i))) =
      (Fintype.card (Fin (n + 1) : Type) : ℚ) *
        (∑ root : Fin n → V,
          finiteIidTupleWeight vertexWeight root *
            finiteInducedPatternLikelihood edgeKernel pattern root) := by
  exact finite_iid_average_skip_marginal_expectation vertexWeight hweight
    (finiteInducedPatternLikelihood edgeKernel pattern)

/-- Expectations of functions on disjoint coordinates factor under a finite
product distribution. This is the finite probability identity behind the
disjoint-vertex-set factorizations used by localized graphon rows. -/
theorem finite_product_expectation_factorizes
    {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℚ) (r : B → ℚ) (f : A → ℚ) (g : B → ℚ) :
    (∑ a, ∑ b, p a * r b * f a * g b) =
      (∑ a, p a * f a) * (∑ b, r b * g b) := by
  calc
    (∑ a, ∑ b, p a * r b * f a * g b) =
        ∑ a, ∑ b, (p a * f a) * (r b * g b) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = (∑ a, p a * f a) * (∑ b, r b * g b) := by
      rw [← Fintype.sum_mul_sum]

/-- The same product expectation identity for three independent coordinate
blocks. This form covers a root event together with two edge events whose
sampled endpoint sets are disjoint. -/
theorem finite_product_expectation_factorizes_three
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : A → ℚ) (r : B → ℚ) (s : C → ℚ)
    (f : A → ℚ) (g : B → ℚ) (h : C → ℚ) :
    (∑ a, ∑ b, ∑ c, p a * r b * s c * f a * g b * h c) =
      (∑ a, p a * f a) * (∑ b, r b * g b) * (∑ c, s c * h c) := by
  let rPair : B × C → ℚ := fun z => r z.1 * s z.2
  let gPair : B × C → ℚ := fun z => g z.1 * h z.2
  have hPair :
      (∑ z : B × C, rPair z * gPair z) =
        (∑ b, r b * g b) * (∑ c, s c * h c) := by
    simpa [rPair, gPair, Fintype.sum_prod_type, mul_assoc, mul_left_comm,
      mul_comm] using
        (finite_product_expectation_factorizes r s g h)
  calc
    (∑ a, ∑ b, ∑ c, p a * r b * s c * f a * g b * h c) =
        (∑ a, p a * f a) * (∑ z : B × C, rPair z * gPair z) := by
      simpa [rPair, gPair, Fintype.sum_prod_type, mul_assoc, mul_left_comm,
        mul_comm] using
          (finite_product_expectation_factorizes p rPair f gPair)
    _ = (∑ a, p a * f a) * (∑ b, r b * g b) * (∑ c, s c * h c) := by
      rw [hPair]
      ring

end Erdos23

end
