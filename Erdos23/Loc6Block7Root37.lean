/- Generated exact two-root count check for loc6 block 7. -/
import Erdos23.Loc6Block7Semantics
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem loc6_block7_root37_row0_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨0, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![0]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row1_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨1, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![1]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row2_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨2, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![2]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row3_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨3, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![3]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row4_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨4, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![4]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row5_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨5, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![5]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row6_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨6, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![6]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row7_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨7, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![7]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row8_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨8, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![8]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row9_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨9, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![9]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row10_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨10, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![10]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row11_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨11, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![11]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row12_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨12, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![12]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row13_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨13, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![13]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_row14_matrix_exact : ∀ j : Fin 15,
    loc6Block7EntryCount ⟨37, by decide⟩ ⟨14, by decide⟩ j =
      loc6SharedBlock7CountsByRootId[37]![14]![j.val]! := by
  decide +kernel
theorem loc6_block7_root37_matrix_exact :
    ∀ i j : Fin 15,
      loc6Block7EntryCount ⟨37, by decide⟩ i j =
        loc6SharedBlock7CountsByRootId[37]![i.val]![j.val]! := by
  intro i j
  fin_cases i
  · exact loc6_block7_root37_row0_matrix_exact j
  · exact loc6_block7_root37_row1_matrix_exact j
  · exact loc6_block7_root37_row2_matrix_exact j
  · exact loc6_block7_root37_row3_matrix_exact j
  · exact loc6_block7_root37_row4_matrix_exact j
  · exact loc6_block7_root37_row5_matrix_exact j
  · exact loc6_block7_root37_row6_matrix_exact j
  · exact loc6_block7_root37_row7_matrix_exact j
  · exact loc6_block7_root37_row8_matrix_exact j
  · exact loc6_block7_root37_row9_matrix_exact j
  · exact loc6_block7_root37_row10_matrix_exact j
  · exact loc6_block7_root37_row11_matrix_exact j
  · exact loc6_block7_root37_row12_matrix_exact j
  · exact loc6_block7_root37_row13_matrix_exact j
  · exact loc6_block7_root37_row14_matrix_exact j
end Erdos23
