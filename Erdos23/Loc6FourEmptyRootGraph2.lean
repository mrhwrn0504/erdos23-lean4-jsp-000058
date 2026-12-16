import Erdos23.Loc6FourEmptyRootGraph2Support

namespace Erdos23

set_option maxHeartbeats 2000000

/-- There are exactly six independent four-vertex sets in the third stored
root: five omit its degree-two center, while one uses the center and all three
isolated vertices. -/
theorem loc6_four_empty_root_graph2_independent_fourset_count :
    (Finset.univ.filter fun s : Loc6FourSet =>
      ∀ u ∈ s.val, ∀ v ∈ s.val, u ≠ v →
        loc6RootAdj ⟨2, by decide⟩ u v = false).card = 6 := by
  decide +kernel

/-- The third stored root has six independent four-sets: five omit the
degree-two center and one consists of the center with the three isolated
vertices. Each contributes 4! orders of the root and two orders of the
remaining vertices, so exactly 288 of the 720 permutations have an empty
root. The kernel checks this
finite count directly. -/
theorem loc6_four_empty_root_graph2_permutation_mass :
    loc6FourEmptyRootPermutationMass ⟨2, by decide⟩ = 288 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph2_table_mass :
    (loc6FourEmptyRootCountTable[2]!).flatten.sum = 288 := by
  decide +kernel +revert

/-- The generic cell-partition theorem identifies the exact permutation mass
with the sum of all 256 matrix entries. -/
theorem loc6_four_empty_root_graph2_matrix_mass_exact :
    (∑ i : Fin 16, ∑ j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨2, by decide⟩ i j) = 288 := by
  rw [loc6_four_empty_root_matrix_sum_eq_permutation_mass,
    loc6_four_empty_root_graph2_permutation_mass]

theorem loc6_four_empty_root_graph2_bad_entry_zero
    (i j : Fin 16)
    (hbad : ¬ ((i.val = 0 ∧ loc6Graph2CenterMask j.val) ∨
      (j.val = 0 ∧ loc6Graph2CenterMask i.val) ∨
      (i.val = j.val ∧ loc6Graph2SingletonMask i.val))) :
    loc6FourEmptyRootEntryCount ⟨2, by decide⟩ i j = 0 := by
  classical
  unfold loc6FourEmptyRootEntryCount
  apply Finset.sum_eq_zero
  intro p hp
  unfold loc6FourEmptyRootCellIndicator
  split_ifs with h
  · rcases h with ⟨hroot, hi, hj⟩
    have hallowed := loc6_four_empty_root_graph2_masks_classified p hroot
    have hclass :
        (let m₄ := loc6FourRootFlagMask ⟨2, by decide⟩ p (p ⟨4, by omega⟩)
         let m₅ := loc6FourRootFlagMask ⟨2, by decide⟩ p (p ⟨5, by omega⟩)
         (loc6Graph2CenterMask m₄ ∧ m₅ = 0) ∨
           (m₄ = 0 ∧ loc6Graph2CenterMask m₅) ∨
           (m₄ = m₅ ∧ loc6Graph2SingletonMask m₄)) := by
      simpa [loc6Graph2MasksAllowed, loc6Graph2CenterMaskBool,
        loc6Graph2SingletonMaskBool, loc6Graph2CenterMask,
        loc6Graph2SingletonMask] using hallowed
    rcases hclass with hleft | hright | hdiagonal
    · rcases hleft with ⟨hm, hzero⟩
      have hjzero : j.val = 0 := by omega
      have hmi : loc6Graph2CenterMask i.val := by rw [← hi]; exact hm
      exact hbad (Or.inr (Or.inl ⟨hjzero, hmi⟩))
    · rcases hright with ⟨hzero, hm⟩
      have hizero : i.val = 0 := by omega
      have hmj : loc6Graph2CenterMask j.val := by rw [← hj]; exact hm
      exact hbad (Or.inl ⟨hizero, hmj⟩)
    · rcases hdiagonal with ⟨heq, hm⟩
      have heq' : i.val = j.val := by omega
      have hmi : loc6Graph2SingletonMask i.val := by rw [← hi]; exact hm
      exact hbad (Or.inr (Or.inr ⟨heq', hmi⟩))
  · rfl

theorem loc6_four_empty_root_graph2_bad_table_entry_zero
    (i j : Fin 16)
    (hbad : ¬ ((i.val = 0 ∧ loc6Graph2CenterMask j.val) ∨
      (j.val = 0 ∧ loc6Graph2CenterMask i.val) ∨
      (i.val = j.val ∧ loc6Graph2SingletonMask i.val))) :
    loc6FourEmptyRootCountTable[2]![i.val]![j.val]! = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [loc6Graph2CenterMask, loc6Graph2SingletonMask] <;> decide +kernel

/-- The full stored matrix follows from its structural support and exact
kernel counts in the only 24 cells that can be nonzero. -/
theorem loc6_four_empty_root_graph2_matrix_exact :
    ∀ i j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨2, by decide⟩ i j =
        loc6FourEmptyRootCountTable[2]![i.val]![j.val]! := by
  intro i j
  by_cases hgood :
      (i.val = 0 ∧ loc6Graph2CenterMask j.val) ∨
      (j.val = 0 ∧ loc6Graph2CenterMask i.val) ∨
      (i.val = j.val ∧ loc6Graph2SingletonMask i.val)
  · fin_cases i <;> fin_cases j <;>
      simp_all [loc6Graph2CenterMask, loc6Graph2SingletonMask] <;> decide +kernel
  · rw [loc6_four_empty_root_graph2_bad_entry_zero i j hgood,
      loc6_four_empty_root_graph2_bad_table_entry_zero i j hgood]

end Erdos23
