/- Generated exact two-root count check for loc6 block 7. -/
import Erdos23.Loc6Block7Semantics
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem loc6_block7_root21_row0_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨0, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![0]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row1_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨1, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![1]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row2_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨2, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![2]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row3_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨3, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![3]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row4_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨4, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![4]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row5_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨5, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![5]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row6_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨6, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![6]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row7_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨7, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![7]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row8_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨8, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![8]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row9_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨9, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![9]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row10_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨10, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![10]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row11_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨11, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![11]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row12_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨12, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![12]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row13_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨13, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![13]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_row14_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨21, by decide⟩ ⟨14, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[21]![14]![j.val]! := by
  decide +kernel
theorem loc6_block7_root21_matrix_exact :
    ∀ i j : Fin 15,
      loc6Block7EntryCount ⟨21, by decide⟩ i j =
        loc6SharedBlock7CountsByRootId[21]![i.val]![j.val]! := by
  intro i j
  fin_cases i
  · exact loc6_block7_root21_row0_matrix_exact j
  · exact loc6_block7_root21_row1_matrix_exact j
  · exact loc6_block7_root21_row2_matrix_exact j
  · exact loc6_block7_root21_row3_matrix_exact j
  · exact loc6_block7_root21_row4_matrix_exact j
  · exact loc6_block7_root21_row5_matrix_exact j
  · exact loc6_block7_root21_row6_matrix_exact j
  · exact loc6_block7_root21_row7_matrix_exact j
  · exact loc6_block7_root21_row8_matrix_exact j
  · exact loc6_block7_root21_row9_matrix_exact j
  · exact loc6_block7_root21_row10_matrix_exact j
  · exact loc6_block7_root21_row11_matrix_exact j
  · exact loc6_block7_root21_row12_matrix_exact j
  · exact loc6_block7_root21_row13_matrix_exact j
  · exact loc6_block7_root21_row14_matrix_exact j
end Erdos23
