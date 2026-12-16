import Erdos23.Loc6FourEmptyRoot

namespace Erdos23

set_option maxHeartbeats 2000000

def loc6Graph6SingletonMaskBool (m : Nat) : Bool :=
  m == 1 || m == 2 || m == 4 || m == 8

def loc6Graph6SingletonMask (m : Nat) : Prop :=
  loc6Graph6SingletonMaskBool m = true

/-- The two remaining vertices belong to two different matching edges, so
their root masks are distinct singletons. -/
def loc6Graph6MasksAllowed (p : Equiv.Perm Loc6Vertex) : Bool :=
  let m₄ := loc6FourRootFlagMask ⟨6, by decide⟩ p (p ⟨4, by omega⟩)
  let m₅ := loc6FourRootFlagMask ⟨6, by decide⟩ p (p ⟨5, by omega⟩)
  loc6Graph6SingletonMaskBool m₄ &&
    (loc6Graph6SingletonMaskBool m₅ && !(m₄ == m₅))

def loc6Graph6BadMaskCount : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex,
    if loc6FourEmptyOnPermutation ⟨6, by decide⟩ p = true ∧
        loc6Graph6MasksAllowed p = false then 1 else 0

theorem loc6_four_empty_root_graph6_bad_mask_count_zero :
    loc6Graph6BadMaskCount = 0 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph6_masks_classified
    (p : Equiv.Perm Loc6Vertex)
    (hroot : loc6FourEmptyOnPermutation ⟨6, by decide⟩ p = true) :
    loc6Graph6MasksAllowed p = true := by
  cases hal : loc6Graph6MasksAllowed p with
  | true => rfl
  | false =>
    have hcond : loc6FourEmptyOnPermutation ⟨6, by decide⟩ p = true ∧
        loc6Graph6MasksAllowed p = false := ⟨hroot, hal⟩
    have hterm :
        (if loc6FourEmptyOnPermutation ⟨6, by decide⟩ p = true ∧
            loc6Graph6MasksAllowed p = false then 1 else 0) = 1 := if_pos hcond
    have hsingle :
        (if loc6FourEmptyOnPermutation ⟨6, by decide⟩ p = true ∧
            loc6Graph6MasksAllowed p = false then 1 else 0) ≤
          loc6Graph6BadMaskCount := by
      unfold loc6Graph6BadMaskCount
      exact Finset.single_le_sum (f := fun q =>
        if loc6FourEmptyOnPermutation ⟨6, by decide⟩ q = true ∧
            loc6Graph6MasksAllowed q = false then 1 else 0)
        (fun q hq => Nat.zero_le _) (Finset.mem_univ p)
    rw [hterm, loc6_four_empty_root_graph6_bad_mask_count_zero] at hsingle
    omega

end Erdos23
