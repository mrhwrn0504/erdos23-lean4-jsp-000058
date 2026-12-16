import Erdos23.Loc6FourEmptyRootGraph6Support

namespace Erdos23

set_option maxHeartbeats 2000000

/-- The two disjoint edges each contribute one selected endpoint, together
with both isolated vertices, giving four independent four-sets. -/
theorem loc6_four_empty_root_graph6_independent_fourset_count :
    (Finset.univ.filter fun s : Loc6FourSet =>
      ∀ u ∈ s.val, ∀ v ∈ s.val, u ≠ v →
        loc6RootAdj ⟨6, by decide⟩ u v = false).card = 4 := by
  decide +kernel

theorem loc6_four_empty_root_graph6_permutation_mass :
    loc6FourEmptyRootPermutationMass ⟨6, by decide⟩ = 192 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph6_table_mass :
    (loc6FourEmptyRootCountTable[6]!).flatten.sum = 192 := by
  decide +kernel +revert

theorem loc6_four_empty_root_graph6_matrix_mass_exact :
    (∑ i : Fin 16, ∑ j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨6, by decide⟩ i j) = 192 := by
  rw [loc6_four_empty_root_matrix_sum_eq_permutation_mass,
    loc6_four_empty_root_graph6_permutation_mass]

theorem loc6_four_empty_root_graph6_bad_entry_zero
    (i j : Fin 16)
    (hbad : ¬ (loc6Graph6SingletonMask i.val ∧
      loc6Graph6SingletonMask j.val ∧ i.val ≠ j.val)) :
    loc6FourEmptyRootEntryCount ⟨6, by decide⟩ i j = 0 := by
  classical
  unfold loc6FourEmptyRootEntryCount
  apply Finset.sum_eq_zero
  intro p hp
  unfold loc6FourEmptyRootCellIndicator
  split_ifs with h
  · rcases h with ⟨hroot, hi, hj⟩
    have hallowed := loc6_four_empty_root_graph6_masks_classified p hroot
    have hclass :
        (let m₄ := loc6FourRootFlagMask ⟨6, by decide⟩ p (p ⟨4, by omega⟩)
         let m₅ := loc6FourRootFlagMask ⟨6, by decide⟩ p (p ⟨5, by omega⟩)
         loc6Graph6SingletonMask m₄ ∧ loc6Graph6SingletonMask m₅ ∧ m₄ ≠ m₅) := by
      simpa [loc6Graph6MasksAllowed, loc6Graph6SingletonMaskBool,
        loc6Graph6SingletonMask] using hallowed
    rcases hclass with ⟨hm₄, hm₅, hneq⟩
    apply hbad
    refine ⟨?_, ?_, ?_⟩
    · rw [← hi]
      exact hm₄
    · rw [← hj]
      exact hm₅
    · intro heq
      apply hneq
      rw [hi, hj]
      exact heq
  · rfl

end Erdos23
