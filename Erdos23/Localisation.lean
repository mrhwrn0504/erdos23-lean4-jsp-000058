module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Erdos23.IndependentSampling

public section

/-!
Exact scalar algebra behind the localized rows in `fa10/localize.py`.
The graphon interpretation additionally uses independence of events on
disjoint sampled vertex sets; this file verifies the resulting algebra once
those factorisations are established.
-/

namespace Erdos23

/-- Lower and upper band rows, and their second-order product, are
nonnegative when the global density lies in the band. -/
theorem localized_band_scalars
    (p lo rho hi : ℚ)
    (hp : 0 ≤ p)
    (hlo : lo ≤ rho)
    (hhi : rho ≤ hi) :
    0 ≤ p * (rho - lo) ∧
    0 ≤ p * (hi - rho) ∧
    0 ≤ p * (rho - lo) * (hi - rho) := by
  constructor
  · exact mul_nonneg hp (sub_nonneg.mpr hlo)
  constructor
  · exact mul_nonneg hp (sub_nonneg.mpr hhi)
  · exact mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hlo)) (sub_nonneg.mpr hhi)

/-- Expansion of the order-two localized row used in the package:
`hi E[1_G e_ab] - E[1_G e_ab e_cd] - lo hi P(G) + lo E[1_G e_cd]`.
Under disjoint-set independence its value is `P(G)(rho-lo)(hi-rho)`. -/
theorem localized_slemma_expansion
    (p lo rho hi : ℚ) :
    hi * (p * rho) - p * rho ^ 2 - lo * hi * p + lo * (p * rho) =
      p * (rho - lo) * (hi - rho) := by
  ring

/-- The second-order localized row reduces to the scalar S-lemma expression
once the root event and the two disjoint edge events factor as independent
samples. The three factorisations are explicit hypotheses here; this theorem
does not assert the underlying graphon probability argument. -/
theorem localized_slemma_from_disjoint_factorizations
    (p lo rho hi edge₁ edge₂ edge_pair : ℚ)
    (h₁ : edge₁ = p * rho)
    (h₂ : edge₂ = p * rho)
    (hpair : edge_pair = p * rho ^ 2) :
    hi * edge₁ - edge_pair - lo * hi * p + lo * edge₂ =
      p * (rho - lo) * (hi - rho) := by
  rw [h₁, h₂, hpair]
  exact localized_slemma_expansion p lo rho hi

/-- A concrete finite-product sampling interface for the localized S-lemma.
The root block and the two edge blocks are sampled independently; each edge
block has mean `rho`. The resulting one-edge and two-edge rows therefore
reduce to the scalar S-lemma row. -/
theorem localized_slemma_from_finite_product_sampling
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (rootWeight : A → ℚ) (edgeWeight₁ : B → ℚ) (edgeWeight₂ : C → ℚ)
    (rootEvent : A → ℚ) (edgeEvent₁ : B → ℚ) (edgeEvent₂ : C → ℚ)
    (rootMass rho lo hi : ℚ)
    (hroot : (∑ a, rootWeight a * rootEvent a) = rootMass)
    (hedge₁ : (∑ b, edgeWeight₁ b * edgeEvent₁ b) = rho)
    (hedge₂ : (∑ c, edgeWeight₂ c * edgeEvent₂ c) = rho) :
    hi * (∑ a, ∑ b,
      rootWeight a * edgeWeight₁ b * rootEvent a * edgeEvent₁ b) -
      (∑ a, ∑ b, ∑ c,
        rootWeight a * edgeWeight₁ b * edgeWeight₂ c *
          rootEvent a * edgeEvent₁ b * edgeEvent₂ c) -
      lo * hi * rootMass +
      lo * (∑ a, ∑ c,
        rootWeight a * edgeWeight₂ c * rootEvent a * edgeEvent₂ c) =
      rootMass * (rho - lo) * (hi - rho) := by
  have h₁ :
      (∑ a, ∑ b,
        rootWeight a * edgeWeight₁ b * rootEvent a * edgeEvent₁ b) =
        rootMass * rho := by
    rw [finite_product_expectation_factorizes, hroot, hedge₁]
  have h₂ :
      (∑ a, ∑ c,
        rootWeight a * edgeWeight₂ c * rootEvent a * edgeEvent₂ c) =
        rootMass * rho := by
    rw [finite_product_expectation_factorizes, hroot, hedge₂]
  have hpair :
      (∑ a, ∑ b, ∑ c,
        rootWeight a * edgeWeight₁ b * edgeWeight₂ c *
          rootEvent a * edgeEvent₁ b * edgeEvent₂ c) =
        rootMass * rho ^ 2 := by
    calc
      _ = (∑ a, rootWeight a * rootEvent a) *
          (∑ b, edgeWeight₁ b * edgeEvent₁ b) *
          (∑ c, edgeWeight₂ c * edgeEvent₂ c) :=
            finite_product_expectation_factorizes_three
              rootWeight edgeWeight₁ edgeWeight₂ rootEvent edgeEvent₁ edgeEvent₂
      _ = rootMass * rho ^ 2 := by rw [hroot, hedge₁, hedge₂]; ring
  exact localized_slemma_from_disjoint_factorizations
    rootMass lo rho hi _ _ _ h₁ h₂ hpair

/-- Specialization to a finite step graphon: a root block is independent of
two independently sampled ordered vertex pairs, and both pair blocks use the
same vertex weights and edge kernel. -/
theorem localized_slemma_from_finite_vertex_sampling
    {A V : Type*} [Fintype A] [Fintype V]
    (rootWeight : A → ℚ) (rootEvent : A → ℚ)
    (vertexWeight : V → ℚ) (edgeKernel : V × V → ℚ)
    (rootMass rho lo hi : ℚ)
    (hroot : (∑ a, rootWeight a * rootEvent a) = rootMass)
    (hdensity : (∑ u, ∑ v,
      vertexWeight u * vertexWeight v * edgeKernel (u, v)) = rho) :
    hi * (∑ a, ∑ u, ∑ v,
      rootWeight a * vertexWeight u * vertexWeight v *
        rootEvent a * edgeKernel (u, v)) -
      (∑ a, ∑ u, ∑ v, ∑ x, ∑ y,
        rootWeight a * vertexWeight u * vertexWeight v *
          vertexWeight x * vertexWeight y * rootEvent a *
          edgeKernel (u, v) * edgeKernel (x, y)) -
      lo * hi * rootMass +
      lo * (∑ a, ∑ x, ∑ y,
        rootWeight a * vertexWeight x * vertexWeight y *
          rootEvent a * edgeKernel (x, y)) =
      rootMass * (rho - lo) * (hi - rho) := by
  let pairWeight : V × V → ℚ := fun z => vertexWeight z.1 * vertexWeight z.2
  have hpairDensity : (∑ z : V × V, pairWeight z * edgeKernel z) = rho := by
    simpa [pairWeight, Fintype.sum_prod_type, mul_assoc] using hdensity
  simpa [pairWeight, Fintype.sum_prod_type, mul_assoc, mul_left_comm,
    mul_comm] using
      (localized_slemma_from_finite_product_sampling
        rootWeight pairWeight pairWeight rootEvent edgeKernel edgeKernel
        rootMass rho lo hi hroot hpairDensity hpairDensity)

/-- The three scalar rows assembled by the localization code are
nonnegative under the band bounds, once the disjoint-event factorisations
have reduced them to their global-density expressions. -/
theorem localized_rows_nonneg
    (p lo rho hi : ℚ)
    (hp : 0 ≤ p)
    (hlo : lo ≤ rho)
    (hhi : rho ≤ hi) :
    0 ≤ p * rho - lo * p ∧
    0 ≤ hi * p - p * rho ∧
    0 ≤ hi * (p * rho) - p * rho ^ 2 - lo * hi * p + lo * (p * rho) := by
  have h := localized_band_scalars p lo rho hi hp hlo hhi
  have hlow : p * rho - lo * p = p * (rho - lo) := by ring
  have hhigh : hi * p - p * rho = p * (hi - rho) := by ring
  rw [hlow, hhigh, localized_slemma_expansion]
  exact h

end Erdos23
