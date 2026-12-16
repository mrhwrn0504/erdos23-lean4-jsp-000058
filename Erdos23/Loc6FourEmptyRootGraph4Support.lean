import Erdos23.Loc6FourEmptyRoot

namespace Erdos23

set_option maxHeartbeats 2000000

/-- The star center sees either all four root vertices or exactly three of
them in an empty-root ordering of representative 4. -/
def loc6Graph4CenterMaskBool (m : Nat) : Bool :=
  m == 7 || m == 11 || m == 13 || m == 14 || m == 15

def loc6Graph4CenterMask (m : Nat) : Prop :=
  loc6Graph4CenterMaskBool m = true

/-- One extension is the degree-four center, and the other extension has no
neighbors in the root. -/
def loc6Graph4MasksAllowed (p : Equiv.Perm Loc6Vertex) : Bool :=
  let m₄ := loc6FourRootFlagMask ⟨4, by decide⟩ p (p ⟨4, by omega⟩)
  let m₅ := loc6FourRootFlagMask ⟨4, by decide⟩ p (p ⟨5, by omega⟩)
  (loc6Graph4CenterMaskBool m₄ && m₅ == 0) ||
    (m₄ == 0 && loc6Graph4CenterMaskBool m₅)

def loc6Graph4BadMaskCount : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex,
    if loc6FourEmptyOnPermutation ⟨4, by decide⟩ p = true ∧
        loc6Graph4MasksAllowed p = false then 1 else 0

theorem loc6_four_empty_root_graph4_bad_mask_count_zero :
    loc6Graph4BadMaskCount = 0 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph4_masks_classified
    (p : Equiv.Perm Loc6Vertex)
    (hroot : loc6FourEmptyOnPermutation ⟨4, by decide⟩ p = true) :
    loc6Graph4MasksAllowed p = true := by
  cases hal : loc6Graph4MasksAllowed p with
  | true => rfl
  | false =>
    have hcond : loc6FourEmptyOnPermutation ⟨4, by decide⟩ p = true ∧
        loc6Graph4MasksAllowed p = false := ⟨hroot, hal⟩
    have hterm :
        (if loc6FourEmptyOnPermutation ⟨4, by decide⟩ p = true ∧
            loc6Graph4MasksAllowed p = false then 1 else 0) = 1 := if_pos hcond
    have hsingle :
        (if loc6FourEmptyOnPermutation ⟨4, by decide⟩ p = true ∧
            loc6Graph4MasksAllowed p = false then 1 else 0) ≤
          loc6Graph4BadMaskCount := by
      unfold loc6Graph4BadMaskCount
      exact Finset.single_le_sum (f := fun q =>
        if loc6FourEmptyOnPermutation ⟨4, by decide⟩ q = true ∧
            loc6Graph4MasksAllowed q = false then 1 else 0)
        (fun q hq => Nat.zero_le _) (Finset.mem_univ p)
    rw [hterm, loc6_four_empty_root_graph4_bad_mask_count_zero] at hsingle
    omega

end Erdos23
