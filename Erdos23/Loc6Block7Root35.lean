/- Generated exact two-root count check for loc6 block 7. -/
import Erdos23.Loc6Block7Semantics
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem loc6_block7_root35_row0_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨0, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![0]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row1_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨1, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![1]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row2_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨2, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![2]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row3_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨3, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![3]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row4_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨4, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![4]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row5_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨5, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![5]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row6_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨6, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![6]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row7_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨7, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![7]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row8_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨8, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![8]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row9_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨9, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![9]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row10_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨10, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![10]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row11_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨11, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![11]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row12_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨12, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![12]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row13_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨13, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![13]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_row14_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨35, by decide⟩ ⟨14, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[35]![14]![j.val]! := by
  decide +kernel
theorem loc6_block7_root35_matrix_exact :
    ∀ i j : Fin 15,
      loc6Block7EntryCount ⟨35, by decide⟩ i j =
        loc6SharedBlock7CountsByRootId[35]![i.val]![j.val]! := by
  intro i j
  fin_cases i
  · exact loc6_block7_root35_row0_matrix_exact j
  · exact loc6_block7_root35_row1_matrix_exact j
  · exact loc6_block7_root35_row2_matrix_exact j
  · exact loc6_block7_root35_row3_matrix_exact j
  · exact loc6_block7_root35_row4_matrix_exact j
  · exact loc6_block7_root35_row5_matrix_exact j
  · exact loc6_block7_root35_row6_matrix_exact j
  · exact loc6_block7_root35_row7_matrix_exact j
  · exact loc6_block7_root35_row8_matrix_exact j
  · exact loc6_block7_root35_row9_matrix_exact j
  · exact loc6_block7_root35_row10_matrix_exact j
  · exact loc6_block7_root35_row11_matrix_exact j
  · exact loc6_block7_root35_row12_matrix_exact j
  · exact loc6_block7_root35_row13_matrix_exact j
  · exact loc6_block7_root35_row14_matrix_exact j
end Erdos23
