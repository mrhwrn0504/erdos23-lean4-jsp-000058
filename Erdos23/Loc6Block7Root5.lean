/- Generated exact two-root count check for loc6 block 7. -/
import Erdos23.Loc6Block7Semantics
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem loc6_block7_root5_row0_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨0, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![0]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row1_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨1, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![1]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row2_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨2, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![2]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row3_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨3, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![3]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row4_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨4, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![4]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row5_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨5, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![5]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row6_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨6, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![6]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row7_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨7, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![7]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row8_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨8, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![8]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row9_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨9, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![9]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row10_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨10, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![10]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row11_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨11, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![11]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row12_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨12, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![12]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row13_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨13, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![13]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_row14_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨5, by decide⟩ ⟨14, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[5]![14]![j.val]! := by
  decide +kernel
theorem loc6_block7_root5_matrix_exact :
    ∀ i j : Fin 15,
      loc6Block7EntryCount ⟨5, by decide⟩ i j =
        loc6SharedBlock7CountsByRootId[5]![i.val]![j.val]! := by
  intro i j
  fin_cases i
  · exact loc6_block7_root5_row0_matrix_exact j
  · exact loc6_block7_root5_row1_matrix_exact j
  · exact loc6_block7_root5_row2_matrix_exact j
  · exact loc6_block7_root5_row3_matrix_exact j
  · exact loc6_block7_root5_row4_matrix_exact j
  · exact loc6_block7_root5_row5_matrix_exact j
  · exact loc6_block7_root5_row6_matrix_exact j
  · exact loc6_block7_root5_row7_matrix_exact j
  · exact loc6_block7_root5_row8_matrix_exact j
  · exact loc6_block7_root5_row9_matrix_exact j
  · exact loc6_block7_root5_row10_matrix_exact j
  · exact loc6_block7_root5_row11_matrix_exact j
  · exact loc6_block7_root5_row12_matrix_exact j
  · exact loc6_block7_root5_row13_matrix_exact j
  · exact loc6_block7_root5_row14_matrix_exact j
end Erdos23
