import Erdos23.Loc6FourEmptyRoot

namespace Erdos23

/-- In the one-edge representative, an extension vertex has at most one
neighbor among the four root positions. Hence its four-bit flag mask is zero
or a single power of two. -/
theorem loc6_four_empty_root_graph1_flag_mask_singleton
    (p : Equiv.Perm Loc6Vertex) (v : Loc6Vertex) :
    loc6FourRootFlagMask ⟨1, by decide⟩ p v = 0 ∨
      loc6FourRootFlagMask ⟨1, by decide⟩ p v = 1 ∨
      loc6FourRootFlagMask ⟨1, by decide⟩ p v = 2 ∨
      loc6FourRootFlagMask ⟨1, by decide⟩ p v = 4 ∨
      loc6FourRootFlagMask ⟨1, by decide⟩ p v = 8 := by
  decide +kernel +revert

/-- The two extension vertices cannot both see the empty root in the
one-edge representative. -/
theorem loc6_four_empty_root_graph1_one_extension_mask_zero
    (p : Equiv.Perm Loc6Vertex) :
    loc6FourRootFlagMask ⟨1, by decide⟩ p (p ⟨4, by omega⟩) = 0 ∨
      loc6FourRootFlagMask ⟨1, by decide⟩ p (p ⟨5, by omega⟩) = 0 := by
  decide +kernel +revert

/-- The sole nonzero entry in row eight is counted exactly. -/
theorem loc6_four_empty_root_graph1_80_exact :
    loc6FourEmptyRootEntryCount ⟨1, by decide⟩ 8 0 = 48 := by
  decide +kernel

/-- Once the first extension mask is eight, the second extension mask must
be zero; therefore the other cells in row eight vanish. -/
theorem loc6_four_empty_root_graph1_row8_other_zero :
    ∀ j : Fin 16, j.val ≠ 0 →
      loc6FourEmptyRootEntryCount ⟨1, by decide⟩ 8 j = 0 := by
  intro j hj
  unfold loc6FourEmptyRootEntryCount
  apply Finset.sum_eq_zero
  intro p hp
  simp only [loc6FourEmptyRootCellIndicator]
  split_ifs with h
  · rcases h with ⟨_, h₄, h₅⟩
    have hz := loc6_four_empty_root_graph1_one_extension_mask_zero p
    rcases hz with h₄zero | h₅zero
    · simp_all
    · omega
  · rfl

theorem loc6_four_empty_root_graph1_stored_row8_exact :
    ∀ j : Fin 16,
      loc6FourEmptyRootCountTable[1]![8]![j.val]! =
        if j.val = 0 then 48 else 0 := by
  intro j
  fin_cases j <;> decide +kernel

theorem loc6_four_empty_root_graph1_row8_exact :
    ∀ j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨1, by decide⟩ 8 j =
        loc6FourEmptyRootCountTable[1]![8]![j.val]! := by
  intro j
  by_cases hj : j.val = 0
  · have hjeq : j = 0 := Fin.ext hj
    subst j
    rw [loc6_four_empty_root_graph1_80_exact]
    decide
  · rw [loc6_four_empty_root_graph1_row8_other_zero j hj,
      loc6_four_empty_root_graph1_stored_row8_exact j]
    simp [hj]

/-- Every matrix cell in rows 9 through 15 is zero: a one-edge graph cannot
give an extension vertex two root-neighbors. -/
theorem loc6_four_empty_root_graph1_rows9_15_zero :
    ∀ i j : Fin 16, 9 ≤ i.val →
      loc6FourEmptyRootEntryCount ⟨1, by decide⟩ i j = 0 := by
  intro i j hi
  unfold loc6FourEmptyRootEntryCount
  apply Finset.sum_eq_zero
  intro p hp
  simp only [loc6FourEmptyRootCellIndicator]
  split_ifs with h
  · rcases h with ⟨_, hmask, _⟩
    rcases loc6_four_empty_root_graph1_flag_mask_singleton
        p (p ⟨4, by omega⟩) with h0 | h1 | h2 | h4 | h8 <;>
      simp_all <;> omega
  · rfl

theorem loc6_four_empty_root_graph1_stored_rows9_15_zero :
    ∀ i j : Fin 16, 9 ≤ i.val →
      loc6FourEmptyRootCountTable[1]![i.val]![j.val]! = 0 := by
  intro i j hi
  fin_cases i
  all_goals norm_num at hi
  all_goals fin_cases j
  all_goals decide +kernel

theorem loc6_four_empty_root_graph1_rows9_15_exact :
    ∀ i j : Fin 16, 9 ≤ i.val →
      loc6FourEmptyRootEntryCount ⟨1, by decide⟩ i j =
        loc6FourEmptyRootCountTable[1]![i.val]![j.val]! := by
  intro i j hi
  rw [loc6_four_empty_root_graph1_rows9_15_zero i j hi,
    loc6_four_empty_root_graph1_stored_rows9_15_zero i j hi]

end Erdos23
