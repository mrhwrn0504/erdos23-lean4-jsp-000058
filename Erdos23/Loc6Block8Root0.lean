/- Generated exact two-root count check for loc6 block 8. -/
import Erdos23.Loc6Block8Semantics
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem loc6_block8_root0_row0_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨0, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![0]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row1_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨1, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![1]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row2_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨2, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![2]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row3_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨3, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![3]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row4_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨4, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![4]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row5_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨5, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![5]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row6_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨6, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![6]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row7_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨7, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![7]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row8_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨8, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![8]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_row9_matrix_exact : ∀ j : Fin 10,
    loc6Block8EntryCount ⟨0, by decide⟩ ⟨9, by decide⟩ j =
      loc6SharedBlock8CountsByRootId[0]![9]![j.val]! := by
  decide +kernel
theorem loc6_block8_root0_matrix_exact :
    ∀ i j : Fin 10,
      loc6Block8EntryCount ⟨0, by decide⟩ i j =
        loc6SharedBlock8CountsByRootId[0]![i.val]![j.val]! := by
  intro i j
  fin_cases i
  · exact loc6_block8_root0_row0_matrix_exact j
  · exact loc6_block8_root0_row1_matrix_exact j
  · exact loc6_block8_root0_row2_matrix_exact j
  · exact loc6_block8_root0_row3_matrix_exact j
  · exact loc6_block8_root0_row4_matrix_exact j
  · exact loc6_block8_root0_row5_matrix_exact j
  · exact loc6_block8_root0_row6_matrix_exact j
  · exact loc6_block8_root0_row7_matrix_exact j
  · exact loc6_block8_root0_row8_matrix_exact j
  · exact loc6_block8_root0_row9_matrix_exact j
end Erdos23
