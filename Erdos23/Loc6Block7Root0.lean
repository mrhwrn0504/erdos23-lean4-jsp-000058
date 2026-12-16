/- Generated exact two-root count check for loc6 block 7. -/
import Erdos23.Loc6Block7Semantics
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem loc6_block7_root0_row0_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨0, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![0]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row1_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨1, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![1]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row2_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨2, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![2]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row3_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨3, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![3]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row4_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨4, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![4]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row5_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨5, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![5]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row6_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨6, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![6]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row7_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨7, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![7]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row8_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨8, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![8]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row9_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨9, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![9]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row10_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨10, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![10]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row11_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨11, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![11]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row12_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨12, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![12]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row13_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨13, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![13]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_row14_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨0, by decide⟩ ⟨14, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[0]![14]![j.val]! := by
  decide +kernel
theorem loc6_block7_root0_matrix_exact :
    ∀ i j : Fin 15,
      loc6Block7EntryCount ⟨0, by decide⟩ i j =
        loc6SharedBlock7CountsByRootId[0]![i.val]![j.val]! := by
  intro i j
  fin_cases i
  · exact loc6_block7_root0_row0_matrix_exact j
  · exact loc6_block7_root0_row1_matrix_exact j
  · exact loc6_block7_root0_row2_matrix_exact j
  · exact loc6_block7_root0_row3_matrix_exact j
  · exact loc6_block7_root0_row4_matrix_exact j
  · exact loc6_block7_root0_row5_matrix_exact j
  · exact loc6_block7_root0_row6_matrix_exact j
  · exact loc6_block7_root0_row7_matrix_exact j
  · exact loc6_block7_root0_row8_matrix_exact j
  · exact loc6_block7_root0_row9_matrix_exact j
  · exact loc6_block7_root0_row10_matrix_exact j
  · exact loc6_block7_root0_row11_matrix_exact j
  · exact loc6_block7_root0_row12_matrix_exact j
  · exact loc6_block7_root0_row13_matrix_exact j
  · exact loc6_block7_root0_row14_matrix_exact j
end Erdos23
