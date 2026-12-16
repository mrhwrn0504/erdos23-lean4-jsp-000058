import Erdos23.Loc6FourEmptyRoot

namespace Erdos23

set_option maxHeartbeats 2000000

/-- The possible one-bit or two-bit masks for the degree-two path center. -/
def loc6Graph2CenterMask (m : Nat) : Prop :=
  (((((((((m = 1 ∨ m = 2) ∨ m = 4) ∨ m = 8) ∨ m = 3) ∨ m = 5) ∨
    m = 6) ∨ m = 9) ∨ m = 10) ∨ m = 12)

def loc6Graph2SingletonMask (m : Nat) : Prop :=
  (((m = 1 ∨ m = 2) ∨ m = 4) ∨ m = 8)

def loc6Graph2CenterMaskBool (m : Nat) : Bool :=
  m == 1 || m == 2 || m == 4 || m == 8 ||
  m == 3 || m == 5 || m == 6 || m == 9 || m == 10 || m == 12

def loc6Graph2SingletonMaskBool (m : Nat) : Bool :=
  m == 1 || m == 2 || m == 4 || m == 8

/-- The structural mask patterns for an ordering whose first four vertices
form an independent set. -/
def loc6Graph2MasksAllowed (p : Equiv.Perm Loc6Vertex) : Bool :=
  let m₄ := loc6FourRootFlagMask ⟨2, by decide⟩ p (p ⟨4, by omega⟩)
  let m₅ := loc6FourRootFlagMask ⟨2, by decide⟩ p (p ⟨5, by omega⟩)
  (loc6Graph2CenterMaskBool m₄ && m₅ == 0) ||
    ((m₄ == 0 && loc6Graph2CenterMaskBool m₅) ||
      (m₄ == m₅ && loc6Graph2SingletonMaskBool m₄))

def loc6Graph2BadMaskCount : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex,
    if loc6FourEmptyOnPermutation ⟨2, by decide⟩ p = true ∧
        loc6Graph2MasksAllowed p = false then 1 else 0

theorem loc6_four_empty_root_graph2_bad_mask_count_zero :
    loc6Graph2BadMaskCount = 0 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph2_masks_classified
    (p : Equiv.Perm Loc6Vertex)
    (hroot : loc6FourEmptyOnPermutation ⟨2, by decide⟩ p = true) :
    loc6Graph2MasksAllowed p = true := by
  cases hal : loc6Graph2MasksAllowed p with
  | true => rfl
  | false =>
    have hcond : loc6FourEmptyOnPermutation ⟨2, by decide⟩ p = true ∧
        loc6Graph2MasksAllowed p = false := ⟨hroot, hal⟩
    have hterm :
        (if loc6FourEmptyOnPermutation ⟨2, by decide⟩ p = true ∧
            loc6Graph2MasksAllowed p = false then 1 else 0) = 1 := if_pos hcond
    have hsingle :
        (if loc6FourEmptyOnPermutation ⟨2, by decide⟩ p = true ∧
            loc6Graph2MasksAllowed p = false then 1 else 0) ≤
          loc6Graph2BadMaskCount := by
      unfold loc6Graph2BadMaskCount
      exact Finset.single_le_sum (f := fun q =>
        if loc6FourEmptyOnPermutation ⟨2, by decide⟩ q = true ∧
            loc6Graph2MasksAllowed q = false then 1 else 0)
        (fun q hq => Nat.zero_le _) (Finset.mem_univ p)
    rw [hterm, loc6_four_empty_root_graph2_bad_mask_count_zero] at hsingle
    omega

end Erdos23
