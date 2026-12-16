import Erdos23.Loc6FourEmptyRoot

namespace Erdos23

set_option maxHeartbeats 2000000

/-- Masks of size two or three, which are exactly the possible neighborhoods
of the star center inside a four-vertex empty root of representative 3. -/
def loc6Graph3CenterMaskBool (m : Nat) : Bool :=
  m == 3 || m == 5 || m == 6 || m == 9 || m == 10 || m == 12 ||
  m == 7 || m == 11 || m == 13 || m == 14

def loc6Graph3CenterMask (m : Nat) : Prop :=
  loc6Graph3CenterMaskBool m = true

/-- In every empty-root ordering, one extension point is the star center and
the other has no neighbors in the root. -/
def loc6Graph3MasksAllowed (p : Equiv.Perm Loc6Vertex) : Bool :=
  let m₄ := loc6FourRootFlagMask ⟨3, by decide⟩ p (p ⟨4, by omega⟩)
  let m₅ := loc6FourRootFlagMask ⟨3, by decide⟩ p (p ⟨5, by omega⟩)
  (loc6Graph3CenterMaskBool m₄ && m₅ == 0) ||
    (m₄ == 0 && loc6Graph3CenterMaskBool m₅)

def loc6Graph3BadMaskCount : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex,
    if loc6FourEmptyOnPermutation ⟨3, by decide⟩ p = true ∧
        loc6Graph3MasksAllowed p = false then 1 else 0

theorem loc6_four_empty_root_graph3_bad_mask_count_zero :
    loc6Graph3BadMaskCount = 0 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph3_masks_classified
    (p : Equiv.Perm Loc6Vertex)
    (hroot : loc6FourEmptyOnPermutation ⟨3, by decide⟩ p = true) :
    loc6Graph3MasksAllowed p = true := by
  cases hal : loc6Graph3MasksAllowed p with
  | true => rfl
  | false =>
    have hcond : loc6FourEmptyOnPermutation ⟨3, by decide⟩ p = true ∧
        loc6Graph3MasksAllowed p = false := ⟨hroot, hal⟩
    have hterm :
        (if loc6FourEmptyOnPermutation ⟨3, by decide⟩ p = true ∧
            loc6Graph3MasksAllowed p = false then 1 else 0) = 1 := if_pos hcond
    have hsingle :
        (if loc6FourEmptyOnPermutation ⟨3, by decide⟩ p = true ∧
            loc6Graph3MasksAllowed p = false then 1 else 0) ≤
          loc6Graph3BadMaskCount := by
      unfold loc6Graph3BadMaskCount
      exact Finset.single_le_sum (f := fun q =>
        if loc6FourEmptyOnPermutation ⟨3, by decide⟩ q = true ∧
            loc6Graph3MasksAllowed q = false then 1 else 0)
        (fun q hq => Nat.zero_le _) (Finset.mem_univ p)
    rw [hterm, loc6_four_empty_root_graph3_bad_mask_count_zero] at hsingle
    omega

end Erdos23
