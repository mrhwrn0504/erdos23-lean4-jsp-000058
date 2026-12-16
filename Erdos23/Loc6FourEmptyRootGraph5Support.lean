import Erdos23.Loc6FourEmptyRoot

namespace Erdos23

set_option maxHeartbeats 2000000

def loc6Graph5CenterMaskBool (m : Nat) : Bool := m == 15

def loc6Graph5CenterMask (m : Nat) : Prop :=
  loc6Graph5CenterMaskBool m = true

/-- In the six-vertex star, the center sees all four vertices of an empty
root, while the other extension vertex is a leaf with zero root mask. -/
def loc6Graph5MasksAllowed (p : Equiv.Perm Loc6Vertex) : Bool :=
  let m₄ := loc6FourRootFlagMask ⟨5, by decide⟩ p (p ⟨4, by omega⟩)
  let m₅ := loc6FourRootFlagMask ⟨5, by decide⟩ p (p ⟨5, by omega⟩)
  (loc6Graph5CenterMaskBool m₄ && m₅ == 0) ||
    (m₄ == 0 && loc6Graph5CenterMaskBool m₅)

def loc6Graph5BadMaskCount : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex,
    if loc6FourEmptyOnPermutation ⟨5, by decide⟩ p = true ∧
        loc6Graph5MasksAllowed p = false then 1 else 0

theorem loc6_four_empty_root_graph5_bad_mask_count_zero :
    loc6Graph5BadMaskCount = 0 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph5_masks_classified
    (p : Equiv.Perm Loc6Vertex)
    (hroot : loc6FourEmptyOnPermutation ⟨5, by decide⟩ p = true) :
    loc6Graph5MasksAllowed p = true := by
  cases hal : loc6Graph5MasksAllowed p with
  | true => rfl
  | false =>
    have hcond : loc6FourEmptyOnPermutation ⟨5, by decide⟩ p = true ∧
        loc6Graph5MasksAllowed p = false := ⟨hroot, hal⟩
    have hterm :
        (if loc6FourEmptyOnPermutation ⟨5, by decide⟩ p = true ∧
            loc6Graph5MasksAllowed p = false then 1 else 0) = 1 := if_pos hcond
    have hsingle :
        (if loc6FourEmptyOnPermutation ⟨5, by decide⟩ p = true ∧
            loc6Graph5MasksAllowed p = false then 1 else 0) ≤
          loc6Graph5BadMaskCount := by
      unfold loc6Graph5BadMaskCount
      exact Finset.single_le_sum (f := fun q =>
        if loc6FourEmptyOnPermutation ⟨5, by decide⟩ q = true ∧
            loc6Graph5MasksAllowed q = false then 1 else 0)
        (fun q hq => Nat.zero_le _) (Finset.mem_univ p)
    rw [hterm, loc6_four_empty_root_graph5_bad_mask_count_zero] at hsingle
    omega

end Erdos23
