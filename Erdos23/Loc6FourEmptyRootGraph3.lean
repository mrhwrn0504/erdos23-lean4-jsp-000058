import Erdos23.Loc6FourEmptyRootGraph3Support

namespace Erdos23

set_option maxHeartbeats 2000000

/-- Representative 3 is a three-leaf star together with two isolated
vertices. Its empty four-sets are precisely the five four-subsets avoiding
the star center. -/
theorem loc6_four_empty_root_graph3_independent_fourset_count :
    (Finset.univ.filter fun s : Loc6FourSet =>
      ∀ u ∈ s.val, ∀ v ∈ s.val, u ≠ v →
        loc6RootAdj ⟨3, by decide⟩ u v = false).card = 5 := by
  decide +kernel

/-- Each of the five independent four-sets contributes 4!·2! labeled
permutations, hence the exact empty-root permutation mass is 240. -/
theorem loc6_four_empty_root_graph3_permutation_mass :
    loc6FourEmptyRootPermutationMass ⟨3, by decide⟩ = 240 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph3_table_mass :
    (loc6FourEmptyRootCountTable[3]!).flatten.sum = 240 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph3_matrix_mass_exact :
    (∑ i : Fin 16, ∑ j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨3, by decide⟩ i j) = 240 := by
  rw [loc6_four_empty_root_matrix_sum_eq_permutation_mass,
    loc6_four_empty_root_graph3_permutation_mass]

theorem loc6_four_empty_root_graph3_bad_entry_zero
    (i j : Fin 16)
    (hbad : ¬ ((i.val = 0 ∧ loc6Graph3CenterMask j.val) ∨
      (j.val = 0 ∧ loc6Graph3CenterMask i.val))) :
    loc6FourEmptyRootEntryCount ⟨3, by decide⟩ i j = 0 := by
  classical
  unfold loc6FourEmptyRootEntryCount
  apply Finset.sum_eq_zero
  intro p hp
  unfold loc6FourEmptyRootCellIndicator
  split_ifs with h
  · rcases h with ⟨hroot, hi, hj⟩
    have hallowed := loc6_four_empty_root_graph3_masks_classified p hroot
    have hclass :
        (let m₄ := loc6FourRootFlagMask ⟨3, by decide⟩ p (p ⟨4, by omega⟩)
         let m₅ := loc6FourRootFlagMask ⟨3, by decide⟩ p (p ⟨5, by omega⟩)
         (loc6Graph3CenterMask m₄ ∧ m₅ = 0) ∨
           (m₄ = 0 ∧ loc6Graph3CenterMask m₅)) := by
      simpa [loc6Graph3MasksAllowed, loc6Graph3CenterMaskBool,
        loc6Graph3CenterMask] using hallowed
    rcases hclass with hleft | hright
    · rcases hleft with ⟨hm, hzero⟩
      have hjzero : j.val = 0 := by omega
      have hmi : loc6Graph3CenterMask i.val := by rw [← hi]; exact hm
      exact hbad (Or.inr ⟨hjzero, hmi⟩)
    · rcases hright with ⟨hzero, hm⟩
      have hizero : i.val = 0 := by omega
      have hmj : loc6Graph3CenterMask j.val := by rw [← hj]; exact hm
      exact hbad (Or.inl ⟨hizero, hmj⟩)
  · rfl

theorem loc6_four_empty_root_graph3_bad_table_entry_zero
    (i j : Fin 16)
    (hbad : ¬ ((i.val = 0 ∧ loc6Graph3CenterMask j.val) ∨
      (j.val = 0 ∧ loc6Graph3CenterMask i.val))) :
    loc6FourEmptyRootCountTable[3]![i.val]![j.val]! = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [loc6Graph3CenterMask, loc6Graph3CenterMaskBool] <;>
      decide +kernel

/-- The representative's full 16-by-16 table is verified using the
structural support condition and exact checks on the candidate cells. -/
theorem loc6_four_empty_root_graph3_matrix_exact :
    ∀ i j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨3, by decide⟩ i j =
        loc6FourEmptyRootCountTable[3]![i.val]![j.val]! := by
  intro i j
  by_cases hgood :
      (i.val = 0 ∧ loc6Graph3CenterMask j.val) ∨
      (j.val = 0 ∧ loc6Graph3CenterMask i.val)
  · fin_cases i <;> fin_cases j <;>
      simp_all [loc6Graph3CenterMask] <;> decide +kernel
  · rw [loc6_four_empty_root_graph3_bad_entry_zero i j hgood,
      loc6_four_empty_root_graph3_bad_table_entry_zero i j hgood]

end Erdos23
