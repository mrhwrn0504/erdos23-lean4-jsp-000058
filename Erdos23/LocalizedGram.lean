module

public import Erdos23.MomentMatrix
public import Erdos23.IndependentSampling

public section

namespace Erdos23

/-- Finite independent-sample form of a localized flag-moment matrix. The
root/flag vector depends only on `a`; the localizing edge factor depends only
on the independent sample `b`. -/
def productLocalizedGramEntry {A B I : Type*} [Fintype A] [Fintype B]
    (rootWeight rootEvent : A → ℚ) (edgeWeight edgeLocalizer : B → ℚ)
    (x : A → I → ℚ) (i j : I) : ℚ :=
  ∑ a, ∑ b,
    rootWeight a * rootEvent a * edgeWeight b * edgeLocalizer b *
      x a i * x a j

/-- Independence factors each localized matrix entry into the root Gram
matrix times the mean localizing edge factor. -/
theorem product_localized_gram_entry_factorizes
    {A B I : Type*} [Fintype A] [Fintype B]
    (rootWeight rootEvent : A → ℚ) (edgeWeight edgeLocalizer : B → ℚ)
    (x : A → I → ℚ) (i j : I) :
    productLocalizedGramEntry rootWeight rootEvent edgeWeight edgeLocalizer x i j =
      (∑ a, rootWeight a * rootEvent a * x a i * x a j) *
      (∑ b, edgeWeight b * edgeLocalizer b) := by
  simpa [productLocalizedGramEntry, mul_assoc, mul_left_comm, mul_comm] using
    (finite_product_expectation_factorizes
      (fun a => rootWeight a * rootEvent a) edgeWeight
      (fun a => x a i * x a j) edgeLocalizer)

/-- A finite localized Gram matrix is positive semidefinite whenever the
root weights and the mean of the independent localizing factor are
nonnegative. This is the matrix-valued counterpart of the scalar
independence step used by the package's localization cuts. -/
theorem product_localized_gram_psd
    {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (rootWeight rootEvent : A → ℚ) (edgeWeight edgeLocalizer : B → ℚ)
    (x : A → I → ℚ)
    (hroot : ∀ a, 0 ≤ rootWeight a)
    (hevent : ∀ a, 0 ≤ rootEvent a)
    (hedge : 0 ≤ ∑ b, edgeWeight b * edgeLocalizer b) :
    ∀ v : I → ℚ,
      0 ≤ ∑ i, ∑ j,
        v i * productLocalizedGramEntry rootWeight rootEvent
          edgeWeight edgeLocalizer x i j * v j := by
  intro v
  let edgeMass := ∑ b, edgeWeight b * edgeLocalizer b
  have hmass : 0 ≤ edgeMass := by simpa [edgeMass] using hedge
  have hcopositive : ∀ a,
      0 ≤ ∑ i, ∑ j, x a i * (v i * v j) * x a j := by
    intro a
    calc
      0 ≤ (∑ i, x a i * v i) ^ 2 := sq_nonneg _
      _ = ∑ i, ∑ j, x a i * (v i * v j) * x a j := by
        rw [pow_two, Fintype.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hmoment := weighted_copositive_moment_nonneg
    (q := fun a => edgeMass * (rootWeight a * rootEvent a))
    (x := x) (H := fun i j => v i * v j)
    (hq := fun a => mul_nonneg hmass (mul_nonneg (hroot a) (hevent a)))
    hcopositive
  have hentry : ∀ i j,
      v i * productLocalizedGramEntry rootWeight rootEvent
          edgeWeight edgeLocalizer x i j * v j =
        (v i * v j) *
          (∑ a, (edgeMass * (rootWeight a * rootEvent a)) *
            x a i * x a j) := by
    intro i j
    rw [product_localized_gram_entry_factorizes]
    calc
      v i * ((∑ a, rootWeight a * rootEvent a * x a i * x a j) * edgeMass) * v j =
          (v i * v j) *
            (edgeMass * (∑ a, rootWeight a * rootEvent a * x a i * x a j)) := by ring
      _ = (v i * v j) *
            (∑ a, (edgeMass * (rootWeight a * rootEvent a)) * x a i * x a j) := by
          rw [Finset.mul_sum]
          apply congrArg
          apply Finset.sum_congr rfl
          intro a ha
          ring
  calc
    0 ≤ ∑ i, ∑ j, (v i * v j) *
          (∑ a, (edgeMass * (rootWeight a * rootEvent a)) * x a i * x a j) := hmoment
    _ = ∑ i, ∑ j,
        v i * productLocalizedGramEntry rootWeight rootEvent
          edgeWeight edgeLocalizer x i j * v j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      symm
      exact hentry i j

/-- Conditional expectation of one flag coordinate under a finite extension
sample, for a fixed root sample. -/
def conditionalFlagMean {A B I : Type*} [Fintype B]
    (extensionWeight : A → B → ℚ) (flag : A → B → I → ℚ)
    (a : A) (i : I) : ℚ :=
  ∑ b, extensionWeight a b * flag a b i

/-- Matrix entry obtained from two product-weight extension coordinates of
the same rooted flag family, together with an independent localizing sample.
When the extension weights are probability distributions, these coordinates
represent conditionally independent samples. -/
def independentFlagLocalizedPairEntry {A B E I : Type*}
    [Fintype A] [Fintype B] [Fintype E]
    (rootWeight rootEvent : A → ℚ) (extensionWeight : A → B → ℚ)
    (edgeWeight edgeLocalizer : E → ℚ)
    (flag : A → B → I → ℚ) (i j : I) : ℚ :=
  ∑ a, ∑ e, rootWeight a * rootEvent a * edgeWeight e * edgeLocalizer e *
    (∑ b, ∑ c, extensionWeight a b * extensionWeight a c *
      flag a b i * flag a c j)

/-- The pair-coordinate sum factors into the Gram matrix of weighted
conditional feature means. This is the algebraic identity behind the
Cauchy-Schwarz blocks in `locblocks.py`; probability semantics additionally
requires normalized nonnegative extension weights. -/
theorem independent_flag_localized_pair_entry_eq_gram
    {A B E I : Type*} [Fintype A] [Fintype B] [Fintype E]
    (rootWeight rootEvent : A → ℚ) (extensionWeight : A → B → ℚ)
    (edgeWeight edgeLocalizer : E → ℚ)
    (flag : A → B → I → ℚ) (i j : I) :
    independentFlagLocalizedPairEntry rootWeight rootEvent extensionWeight
      edgeWeight edgeLocalizer flag i j =
    productLocalizedGramEntry rootWeight rootEvent edgeWeight edgeLocalizer
      (conditionalFlagMean extensionWeight flag) i j := by
  unfold independentFlagLocalizedPairEntry productLocalizedGramEntry
    conditionalFlagMean
  simp_rw [fun a => finite_product_expectation_factorizes
    (extensionWeight a) (extensionWeight a)
    (fun b => flag a b i) (fun c => flag a c j)]
  simp [mul_assoc, mul_left_comm, mul_comm]

/-- The actual two-extension flag-pair matrix is PSD after multiplication by
an independent localizer of nonnegative mean. -/
theorem independent_flag_localized_pair_psd
    {A B E I : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype I]
    (rootWeight rootEvent : A → ℚ) (extensionWeight : A → B → ℚ)
    (edgeWeight edgeLocalizer : E → ℚ)
    (flag : A → B → I → ℚ)
    (hroot : ∀ a, 0 ≤ rootWeight a)
    (hevent : ∀ a, 0 ≤ rootEvent a)
    (hedge : 0 ≤ ∑ e, edgeWeight e * edgeLocalizer e) :
    ∀ v : I → ℚ,
      0 ≤ ∑ i, ∑ j,
        v i * independentFlagLocalizedPairEntry rootWeight rootEvent
          extensionWeight edgeWeight edgeLocalizer flag i j * v j := by
  intro v
  simpa [independent_flag_localized_pair_entry_eq_gram] using
    (product_localized_gram_psd rootWeight rootEvent edgeWeight edgeLocalizer
      (conditionalFlagMean extensionWeight flag) hroot hevent hedge v)

/-- Lower-band localizing matrices are PSD in the finite independent-sample
model whenever the edge sampler has mean density `rho ≥ lo`. This matches the
`(e_ab - lo)` factor in `fa10/locblocks.py`; the code-to-sample identification
is a separate obligation. -/
theorem localized_lower_gram_psd
    {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (rootWeight rootEvent : A → ℚ) (edgeWeight : B → ℚ)
    (edgeKernel : B → ℚ) (x : A → I → ℚ) (rho lo : ℚ)
    (hroot : ∀ a, 0 ≤ rootWeight a)
    (hevent : ∀ a, 0 ≤ rootEvent a)
    (hweight : (∑ b, edgeWeight b) = 1)
    (hdensity : (∑ b, edgeWeight b * edgeKernel b) = rho)
    (hlo : lo ≤ rho) :
    ∀ v : I → ℚ,
      0 ≤ ∑ i, ∑ j,
        v i * productLocalizedGramEntry rootWeight rootEvent edgeWeight
          (fun b => edgeKernel b - lo) x i j * v j := by
  have hlocalizer :
      (∑ b, edgeWeight b * (edgeKernel b - lo)) = rho - lo := by
    calc
      (∑ b, edgeWeight b * (edgeKernel b - lo)) =
          (∑ b, edgeWeight b * edgeKernel b) -
            (∑ b, edgeWeight b * lo) := by
        calc
          (∑ b, edgeWeight b * (edgeKernel b - lo)) =
              ∑ b, (edgeWeight b * edgeKernel b - edgeWeight b * lo) := by
            apply Finset.sum_congr rfl
            intro b hb
            ring
          _ = (∑ b, edgeWeight b * edgeKernel b) -
                (∑ b, edgeWeight b * lo) := by
            rw [Finset.sum_sub_distrib]
      _ = rho - lo := by
        rw [hdensity, ← Finset.sum_mul, hweight]
        ring
  have hlocalizer_nonneg : 0 ≤ ∑ b, edgeWeight b * (edgeKernel b - lo) := by
    rw [hlocalizer]
    exact sub_nonneg.mpr hlo
  exact product_localized_gram_psd rootWeight rootEvent edgeWeight
    (fun b => edgeKernel b - lo) x hroot hevent hlocalizer_nonneg

/-- Upper-band localizing matrices are PSD in the finite independent-sample
model whenever the edge sampler has mean density `rho ≤ hi`. -/
theorem localized_upper_gram_psd
    {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (rootWeight rootEvent : A → ℚ) (edgeWeight : B → ℚ)
    (edgeKernel : B → ℚ) (x : A → I → ℚ) (rho hi : ℚ)
    (hroot : ∀ a, 0 ≤ rootWeight a)
    (hevent : ∀ a, 0 ≤ rootEvent a)
    (hweight : (∑ b, edgeWeight b) = 1)
    (hdensity : (∑ b, edgeWeight b * edgeKernel b) = rho)
    (hhi : rho ≤ hi) :
    ∀ v : I → ℚ,
      0 ≤ ∑ i, ∑ j,
        v i * productLocalizedGramEntry rootWeight rootEvent edgeWeight
          (fun b => hi - edgeKernel b) x i j * v j := by
  have hlocalizer :
      (∑ b, edgeWeight b * (hi - edgeKernel b)) = hi - rho := by
    calc
      (∑ b, edgeWeight b * (hi - edgeKernel b)) =
          (∑ b, edgeWeight b * hi) -
            (∑ b, edgeWeight b * edgeKernel b) := by
        calc
          (∑ b, edgeWeight b * (hi - edgeKernel b)) =
              ∑ b, (edgeWeight b * hi - edgeWeight b * edgeKernel b) := by
            apply Finset.sum_congr rfl
            intro b hb
            ring
          _ = (∑ b, edgeWeight b * hi) -
                (∑ b, edgeWeight b * edgeKernel b) := by
            rw [Finset.sum_sub_distrib]
      _ = hi - rho := by
        rw [← Finset.sum_mul, hweight, hdensity]
        ring
  have hlocalizer_nonneg : 0 ≤ ∑ b, edgeWeight b * (hi - edgeKernel b) := by
    rw [hlocalizer]
    exact sub_nonneg.mpr hhi
  exact product_localized_gram_psd rootWeight rootEvent edgeWeight
    (fun b => hi - edgeKernel b) x hroot hevent hlocalizer_nonneg

/-- The second-order S-lemma localization also gives a PSD matrix in the
finite product model. It uses two independent edge samples and the product
localizer `(e₁ - lo) * (hi - e₂)` from `fa10/localize.py`. -/
theorem localized_slemma_gram_psd
    {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
    (rootWeight rootEvent : A → ℚ)
    (edgeWeight₁ : B → ℚ) (edgeKernel₁ : B → ℚ)
    (edgeWeight₂ : C → ℚ) (edgeKernel₂ : C → ℚ)
    (x : A → I → ℚ) (rho lo hi : ℚ)
    (hroot : ∀ a, 0 ≤ rootWeight a)
    (hevent : ∀ a, 0 ≤ rootEvent a)
    (hweight₁ : (∑ b, edgeWeight₁ b) = 1)
    (hdensity₁ : (∑ b, edgeWeight₁ b * edgeKernel₁ b) = rho)
    (hweight₂ : (∑ c, edgeWeight₂ c) = 1)
    (hdensity₂ : (∑ c, edgeWeight₂ c * edgeKernel₂ c) = rho)
    (hlo : lo ≤ rho) (hhi : rho ≤ hi) :
    ∀ v : I → ℚ,
      0 ≤ ∑ i, ∑ j,
        v i * productLocalizedGramEntry rootWeight rootEvent
          (fun z : B × C => edgeWeight₁ z.1 * edgeWeight₂ z.2)
          (fun z => (edgeKernel₁ z.1 - lo) * (hi - edgeKernel₂ z.2))
          x i j * v j := by
  have hlocalizer₁ :
      (∑ b, edgeWeight₁ b * (edgeKernel₁ b - lo)) = rho - lo := by
    calc
      (∑ b, edgeWeight₁ b * (edgeKernel₁ b - lo)) =
          (∑ b, edgeWeight₁ b * edgeKernel₁ b) -
            (∑ b, edgeWeight₁ b * lo) := by
        calc
          (∑ b, edgeWeight₁ b * (edgeKernel₁ b - lo)) =
              ∑ b, (edgeWeight₁ b * edgeKernel₁ b - edgeWeight₁ b * lo) := by
            apply Finset.sum_congr rfl
            intro b hb
            ring
          _ = (∑ b, edgeWeight₁ b * edgeKernel₁ b) -
                (∑ b, edgeWeight₁ b * lo) := by rw [Finset.sum_sub_distrib]
      _ = rho - lo := by rw [hdensity₁, ← Finset.sum_mul, hweight₁]; ring
  have hlocalizer₂ :
      (∑ c, edgeWeight₂ c * (hi - edgeKernel₂ c)) = hi - rho := by
    calc
      (∑ c, edgeWeight₂ c * (hi - edgeKernel₂ c)) =
          (∑ c, edgeWeight₂ c * hi) -
            (∑ c, edgeWeight₂ c * edgeKernel₂ c) := by
        calc
          (∑ c, edgeWeight₂ c * (hi - edgeKernel₂ c)) =
              ∑ c, (edgeWeight₂ c * hi - edgeWeight₂ c * edgeKernel₂ c) := by
            apply Finset.sum_congr rfl
            intro c hc
            ring
          _ = (∑ c, edgeWeight₂ c * hi) -
                (∑ c, edgeWeight₂ c * edgeKernel₂ c) := by rw [Finset.sum_sub_distrib]
      _ = hi - rho := by rw [← Finset.sum_mul, hweight₂, hdensity₂]; ring
  have hlocalizer_product :
      (∑ z : B × C,
        (edgeWeight₁ z.1 * edgeWeight₂ z.2) *
          ((edgeKernel₁ z.1 - lo) * (hi - edgeKernel₂ z.2))) =
        (rho - lo) * (hi - rho) := by
    calc
      _ = (∑ b, edgeWeight₁ b * (edgeKernel₁ b - lo)) *
          (∑ c, edgeWeight₂ c * (hi - edgeKernel₂ c)) := by
        simpa [Fintype.sum_prod_type, mul_assoc, mul_left_comm, mul_comm] using
          (finite_product_expectation_factorizes edgeWeight₁ edgeWeight₂
            (fun b => edgeKernel₁ b - lo) (fun c => hi - edgeKernel₂ c))
      _ = (rho - lo) * (hi - rho) := by rw [hlocalizer₁, hlocalizer₂]
  have hlocalizer_nonneg :
      0 ≤ ∑ z : B × C,
        (edgeWeight₁ z.1 * edgeWeight₂ z.2) *
          ((edgeKernel₁ z.1 - lo) * (hi - edgeKernel₂ z.2)) := by
    rw [hlocalizer_product]
    exact mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  exact product_localized_gram_psd rootWeight rootEvent
    (fun z : B × C => edgeWeight₁ z.1 * edgeWeight₂ z.2)
    (fun z => (edgeKernel₁ z.1 - lo) * (hi - edgeKernel₂ z.2))
    x hroot hevent hlocalizer_nonneg

end Erdos23
