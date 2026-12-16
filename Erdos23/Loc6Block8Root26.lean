/- Generated exact two-root count check for loc6 block 8. -/
import Erdos23.Loc6Block8Semantics
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem loc6_block8_root26_row0_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨0, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![0]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row1_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨1, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![1]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row2_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨2, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![2]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row3_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨3, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![3]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row4_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨4, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![4]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row5_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨5, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![5]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row6_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨6, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![6]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row7_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨7, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![7]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row8_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨8, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![8]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_row9_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨26, by decide⟩ ⟨9, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[26]![9]![j.val]! := by
  decide +kernel
theorem loc6_block8_root26_matrix_exact :
    ∀ i j : Fin 10,
      loc6Block8EntryCount ⟨26, by decide⟩ i j =
        loc6SharedBlock8CountsByRootId[26]![i.val]![j.val]! := by
  intro i j
  fin_cases i
  · exact loc6_block8_root26_row0_matrix_exact j
  · exact loc6_block8_root26_row1_matrix_exact j
  · exact loc6_block8_root26_row2_matrix_exact j
  · exact loc6_block8_root26_row3_matrix_exact j
  · exact loc6_block8_root26_row4_matrix_exact j
  · exact loc6_block8_root26_row5_matrix_exact j
  · exact loc6_block8_root26_row6_matrix_exact j
  · exact loc6_block8_root26_row7_matrix_exact j
  · exact loc6_block8_root26_row8_matrix_exact j
  · exact loc6_block8_root26_row9_matrix_exact j
end Erdos23
