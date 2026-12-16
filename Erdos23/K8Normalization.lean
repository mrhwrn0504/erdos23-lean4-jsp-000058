module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.NormNum

public section

namespace Erdos23

/-- Number of ordered injective assignments of seven labelled root vertices
to the nine vertices of an order-nine state. This is the denominator used by
the package's fixed-labelled K7 root rows. -/
theorem k7_ordered_root_sample_count :
    Fintype.card (Fin 7 ↪ Fin 9) = 181440 := by
  rw [Fintype.card_embedding_eq]
  norm_num [Nat.descFactorial]

/-- Number of ordered distinct deleted-vertex pairs in a ten-vertex state.
This is the denominator used by the package's K8 deletion-pair rows. -/
theorem k8_ordered_deletion_pair_sample_count :
    Fintype.card (Fin 2 ↪ Fin 10) = 90 := by
  rw [Fintype.card_embedding_eq]
  norm_num [Nat.descFactorial]

/-- Aggregate K8 root-type mass for one graph state, using the package's
normalizing denominator 90. -/
def k8AggregateMass {t n k : ℕ}
    (A : Fin t → Fin n → Fin k → ℚ) (i : Fin n) : ℚ :=
  ∑ r, (∑ j, A r i j) / 90

/-- If the unnormalized `Aa` entries over all root types sum to 90 for every
state, the package's aggregate K8 mass is exactly one. -/
theorem k8_aggregate_mass_eq_one
    {t n k : ℕ} (A : Fin t → Fin n → Fin k → ℚ)
    (h : ∀ i, ∑ r, ∑ j, A r i j = 90) :
    ∀ i, k8AggregateMass A i = 1 := by
  intro i
  unfold k8AggregateMass
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  rw [h i]
  norm_num

end Erdos23
