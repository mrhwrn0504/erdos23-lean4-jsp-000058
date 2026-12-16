module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic

public section

/-!
An algebraic lemma used by the residue-class/AM-GM route for equal-length
demands on a path.  The combinatorial argument must still establish the
pointwise pair bounds and equality of the two products.
-/

namespace Erdos23

/-- If every pointwise pair has product at least `q`, and the two factors
have the same total product, then the product of all pair bounds yields the
corresponding global bound. -/
theorem product_pair_bound
    {ι : Type*} [Fintype ι] (q : ℝ) (f g : ι → ℝ)
    (hq : 0 ≤ q)
    (hfg : ∀ i, q ≤ f i * g i)
    (hprod : ∏ i, f i = ∏ i, g i) :
    q ^ (Finset.univ : Finset ι).card ≤ (∏ i, f i) ^ 2 := by
  calc
    q ^ (Finset.univ : Finset ι).card = ∏ _i : ι, q := by simp
    _ ≤ ∏ i : ι, f i * g i :=
      Finset.prod_le_prod₀ (fun _ _ => hq) (fun i _ => hfg i)
    _ = (∏ i : ι, f i) * (∏ i : ι, g i) := by
      rw [Finset.prod_mul_distrib]
    _ = (∏ i : ι, f i) ^ 2 := by rw [hprod, ← pow_two]

end Erdos23
