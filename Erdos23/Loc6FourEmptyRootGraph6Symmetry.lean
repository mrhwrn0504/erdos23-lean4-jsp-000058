import Erdos23.Loc6FourEmptyRootGraph6
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos23

set_option maxHeartbeats 2000000

/-- Reorder the first four positions and leave the two extension positions
fixed. -/
def loc6Graph6PositionPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm Loc6Vertex where
  toFun v := if hv : v.val < 4 then ⟨(σ ⟨v.val, hv⟩).val, by omega⟩ else v
  invFun v := if hv : v.val < 4 then ⟨(σ.symm ⟨v.val, hv⟩).val, by omega⟩ else v
  left_inv v := by
    by_cases hv : v.val < 4
    · simp [hv]
    · simp [hv]
  right_inv v := by
    by_cases hv : v.val < 4
    · simp [hv]
    · simp [hv]

theorem loc6Graph6PositionPerm_root (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    loc6Graph6PositionPerm σ (loc6FourEmbed i) = loc6FourEmbed (σ i) := by
  apply Fin.ext
  simp [loc6Graph6PositionPerm, loc6FourEmbed]

theorem loc6Graph6PositionPerm_ext4 (σ : Equiv.Perm (Fin 4)) :
    loc6Graph6PositionPerm σ ⟨4, by omega⟩ = ⟨4, by omega⟩ := by
  apply Fin.ext
  simp [loc6Graph6PositionPerm]

theorem loc6Graph6PositionPerm_ext5 (σ : Equiv.Perm (Fin 4)) :
    loc6Graph6PositionPerm σ ⟨5, by omega⟩ = ⟨5, by omega⟩ := by
  apply Fin.ext
  simp [loc6Graph6PositionPerm]

def loc6MaskFromBits (b : Fin 4 → Bool) : Nat :=
  ∑ i : Fin 4, if b i then 2^i.val else 0

theorem loc6MaskFromBits_testBit (b : Fin 4 → Bool) (i : Fin 4) :
    (loc6MaskFromBits b).testBit i.val = b i := by
  decide +kernel +revert

theorem loc6FourRootFlagMask_testBit (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) (v : Loc6Vertex) (i : Fin 4) :
    (loc6FourRootFlagMask r p v).testBit i.val =
      loc6RootAdj r (p (loc6FourEmbed i)) v := by
  change (loc6MaskFromBits fun k : Fin 4 =>
    loc6RootAdj r (p (loc6FourEmbed k)) v).testBit i.val = _
  exact loc6MaskFromBits_testBit _ _

def loc6Graph6MaskPermute (σ : Equiv.Perm (Fin 4)) (m : Nat) : Nat :=
  ∑ i : Fin 4, if m.testBit (σ i).val then 2^i.val else 0

theorem loc6Graph6MaskReindex (r : Loc6RootId) (σ : Equiv.Perm (Fin 4))
    (p : Equiv.Perm Loc6Vertex) (ext : Fin 2) :
    loc6FourRootFlagMask r
        ((loc6Graph6PositionPerm σ).trans p)
        (((loc6Graph6PositionPerm σ).trans p) ⟨4 + ext.val, by omega⟩) =
      loc6Graph6MaskPermute σ
        (loc6FourRootFlagMask r p (p ⟨4 + ext.val, by omega⟩)) := by
  have hfix : loc6Graph6PositionPerm σ ⟨4 + ext.val, by omega⟩ =
      ⟨4 + ext.val, by omega⟩ := by
    fin_cases ext <;> simp [loc6Graph6PositionPerm]
  change (∑ i : Fin 4,
      if loc6RootAdj r
        (((loc6Graph6PositionPerm σ).trans p) (loc6FourEmbed i))
        (((loc6Graph6PositionPerm σ).trans p) ⟨4 + ext.val, by omega⟩)
      then 2^i.val else 0) =
    ∑ i : Fin 4,
      if (loc6FourRootFlagMask r p
          (p ⟨4 + ext.val, by omega⟩)).testBit (σ i).val
      then 2^i.val else 0
  apply Finset.sum_congr rfl
  intro i hi
  rw [loc6FourRootFlagMask_testBit]
  simp [Equiv.trans_apply, loc6Graph6PositionPerm_root, hfix]

theorem loc6Graph6EmptyRootReindex (r : Loc6RootId) (σ : Equiv.Perm (Fin 4))
    (p : Equiv.Perm Loc6Vertex) :
    loc6FourEmptyOnPermutation r
        ((loc6Graph6PositionPerm σ).trans p) =
      loc6FourEmptyOnPermutation r p := by
  apply Bool.eq_iff_iff.mpr
  unfold loc6FourEmptyOnPermutation
  simp only [decide_eq_true_eq]
  constructor
  · intro h i j hij
    have h' := h (σ.symm i) (σ.symm j) (by simpa using hij)
    simpa [Equiv.trans_apply, loc6Graph6PositionPerm_root] using h'
  · intro h i j hij
    have h' := h (σ i) (σ j) (σ.injective.ne hij)
    simpa [Equiv.trans_apply, loc6Graph6PositionPerm_root] using h'

theorem loc6Graph6MaskPermute_lt (σ : Equiv.Perm (Fin 4)) (m : Fin 16) :
    loc6Graph6MaskPermute σ m.val < 16 := by
  decide +kernel +revert

def loc6Graph6MaskPermuteFin (σ : Equiv.Perm (Fin 4)) (m : Fin 16) : Fin 16 :=
  ⟨loc6Graph6MaskPermute σ m.val, loc6Graph6MaskPermute_lt σ m⟩

def loc6Graph6MaskEquiv (σ : Equiv.Perm (Fin 4)) : Fin 16 ≃ Fin 16 where
  toFun := loc6Graph6MaskPermuteFin σ
  invFun := loc6Graph6MaskPermuteFin σ.symm
  left_inv := by decide +kernel +revert
  right_inv := by decide +kernel +revert

@[simp] theorem loc6Graph6MaskEquiv_val (σ : Equiv.Perm (Fin 4))
    (m : Fin 16) :
    (loc6Graph6MaskEquiv σ m).val = loc6Graph6MaskPermute σ m.val := rfl

theorem loc6Graph6MaskPermute_eq_iff (σ : Equiv.Perm (Fin 4))
    (m n : Nat) (hm : m < 16) (hn : n < 16) :
    loc6Graph6MaskPermute σ m = loc6Graph6MaskPermute σ n ↔ m = n := by
  have h := Equiv.apply_eq_iff_eq (loc6Graph6MaskEquiv σ)
    (x := (⟨m, hm⟩ : Fin 16)) (y := (⟨n, hn⟩ : Fin 16))
  simpa [loc6Graph6MaskEquiv, loc6Graph6MaskPermuteFin] using h

theorem loc6Graph6CellIndicatorReindex (r : Loc6RootId)
    (σ : Equiv.Perm (Fin 4))
    (p : Equiv.Perm Loc6Vertex) (i j : Fin 16) :
    loc6FourEmptyRootCellIndicator r p i j =
      loc6FourEmptyRootCellIndicator r
        ((loc6Graph6PositionPerm σ).trans p)
        (loc6Graph6MaskEquiv σ i) (loc6Graph6MaskEquiv σ j) := by
  unfold loc6FourEmptyRootCellIndicator
  rw [loc6Graph6EmptyRootReindex r σ p]
  rw [show loc6FourRootFlagMask r
      ((loc6Graph6PositionPerm σ).trans p)
      (((loc6Graph6PositionPerm σ).trans p) ⟨4, by omega⟩) =
      loc6Graph6MaskPermute σ
        (loc6FourRootFlagMask r p (p ⟨4, by omega⟩)) by
    simpa using loc6Graph6MaskReindex r σ p 0]
  rw [show loc6FourRootFlagMask r
      ((loc6Graph6PositionPerm σ).trans p)
      (((loc6Graph6PositionPerm σ).trans p) ⟨5, by omega⟩) =
      loc6Graph6MaskPermute σ
        (loc6FourRootFlagMask r p (p ⟨5, by omega⟩)) by
    simpa using loc6Graph6MaskReindex r σ p 1]
  have hm4 := loc6_four_root_flag_mask_lt_16 r p
    (p ⟨4, by omega⟩)
  have hm5 := loc6_four_root_flag_mask_lt_16 r p
    (p ⟨5, by omega⟩)
  have h4 := loc6Graph6MaskPermute_eq_iff σ _ _ hm4 i.isLt
  have h5 := loc6Graph6MaskPermute_eq_iff σ _ _ hm5 j.isLt
  simp only [loc6Graph6MaskEquiv_val]
  simp only [h4, h5]

def loc6Graph6PermutationEquiv (σ : Equiv.Perm (Fin 4)) :
    Equiv.Perm (Equiv.Perm Loc6Vertex) where
  toFun p := (loc6Graph6PositionPerm σ).trans p
  invFun p := (loc6Graph6PositionPerm σ).symm.trans p
  left_inv p := by
    ext v
    simp [Equiv.trans_apply]
  right_inv p := by
    ext v
    simp [Equiv.trans_apply]

theorem loc6Graph6EntryCountReindex (r : Loc6RootId)
    (σ : Equiv.Perm (Fin 4)) (i j : Fin 16) :
    loc6FourEmptyRootEntryCount r i j =
      loc6FourEmptyRootEntryCount r
        (loc6Graph6MaskEquiv σ i) (loc6Graph6MaskEquiv σ j) := by
  classical
  unfold loc6FourEmptyRootEntryCount
  calc
    (∑ p : Equiv.Perm Loc6Vertex,
        loc6FourEmptyRootCellIndicator r p i j) =
      ∑ p : Equiv.Perm Loc6Vertex,
        loc6FourEmptyRootCellIndicator r
          ((loc6Graph6PermutationEquiv σ) p)
          (loc6Graph6MaskEquiv σ i) (loc6Graph6MaskEquiv σ j) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact loc6Graph6CellIndicatorReindex r σ p i j
    _ = ∑ p : Equiv.Perm Loc6Vertex,
        loc6FourEmptyRootCellIndicator r p
          (loc6Graph6MaskEquiv σ i) (loc6Graph6MaskEquiv σ j) := by
      exact Equiv.sum_comp (loc6Graph6PermutationEquiv σ)
        (fun q => loc6FourEmptyRootCellIndicator r q
          (loc6Graph6MaskEquiv σ i) (loc6Graph6MaskEquiv σ j))

theorem loc6Graph6Singleton_has_coordinate :
    ∀ m : Fin 16, loc6Graph6SingletonMask m.val →
      ∃ a : Fin 4, m.val = 2^a.val := by
  intro m hm
  fin_cases m <;>
    simp_all [loc6Graph6SingletonMask, loc6Graph6SingletonMaskBool] <;>
      decide +kernel

theorem loc6Graph6MaskPermute_singleton (σ : Equiv.Perm (Fin 4))
    (a : Fin 4) :
    loc6Graph6MaskPermute σ (2^a.val) = 2^(σ.symm a).val := by
  decide +kernel +revert

theorem loc6Graph6Perm_maps_pair (a b : Fin 4) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
  fin_cases a <;> fin_cases b <;>
    simp_all <;> decide +kernel

theorem loc6Graph6EntryCount_eq_base (i j : Fin 16)
    (hgood : loc6Graph6SingletonMask i.val ∧
      loc6Graph6SingletonMask j.val ∧ i.val ≠ j.val) :
    loc6FourEmptyRootEntryCount ⟨6, by decide⟩ i j =
      loc6FourEmptyRootEntryCount ⟨6, by decide⟩ 1 2 := by
  obtain ⟨a, ha⟩ := loc6Graph6Singleton_has_coordinate i hgood.1
  obtain ⟨b, hb⟩ := loc6Graph6Singleton_has_coordinate j hgood.2.1
  have hab : a ≠ b := by
    intro heq
    apply hgood.2.2
    rw [ha, hb, heq]
  obtain ⟨σ, hσa, hσb⟩ := loc6Graph6Perm_maps_pair a b hab
  have hsya : σ.symm a = 0 := by
    apply σ.injective
    simpa using hσa.symm
  have hsyb : σ.symm b = 1 := by
    apply σ.injective
    simpa using hσb.symm
  have hi : loc6Graph6MaskEquiv σ i = 1 := by
    apply Fin.ext
    change loc6Graph6MaskPermute σ i.val = 1
    rw [ha, loc6Graph6MaskPermute_singleton, hsya]
    norm_num
  have hj : loc6Graph6MaskEquiv σ j = 2 := by
    apply Fin.ext
    change loc6Graph6MaskPermute σ j.val = 2
    rw [hb, loc6Graph6MaskPermute_singleton, hsyb]
    norm_num
  rw [loc6Graph6EntryCountReindex ⟨6, by decide⟩ σ i j, hi, hj]

def loc6Graph6GoodCellBool (i j : Fin 16) : Bool :=
  loc6Graph6SingletonMaskBool i.val &&
    (loc6Graph6SingletonMaskBool j.val && !(i.val == j.val))

def loc6Graph6GoodCell (i j : Fin 16) : Prop :=
  loc6Graph6GoodCellBool i j = true

instance loc6Graph6GoodCellDecidable (i j : Fin 16) :
    Decidable (loc6Graph6GoodCell i j) := by
  unfold loc6Graph6GoodCell
  infer_instance

theorem loc6Graph6Entry_eq_if_base (i j : Fin 16) :
    loc6FourEmptyRootEntryCount ⟨6, by decide⟩ i j =
      if loc6Graph6GoodCell i j then
        loc6FourEmptyRootEntryCount ⟨6, by decide⟩ 1 2 else 0 := by
  by_cases h : loc6Graph6GoodCell i j
  · have h' : loc6Graph6SingletonMask i.val ∧
        loc6Graph6SingletonMask j.val ∧ i.val ≠ j.val := by
      simpa [loc6Graph6GoodCell, loc6Graph6GoodCellBool,
        loc6Graph6SingletonMask, loc6Graph6SingletonMaskBool] using h
    rw [loc6Graph6EntryCount_eq_base i j h']
    simp [h]
  · have h' : ¬ (loc6Graph6SingletonMask i.val ∧
        loc6Graph6SingletonMask j.val ∧ i.val ≠ j.val) := by
      intro hc
      apply h
      simpa [loc6Graph6GoodCell, loc6Graph6GoodCellBool,
        loc6Graph6SingletonMask, loc6Graph6SingletonMaskBool] using hc
    rw [loc6_four_empty_root_graph6_bad_entry_zero i j h']
    simp [h]

def loc6Graph6GoodCellCount : Nat :=
  ∑ i : Fin 16, ∑ j : Fin 16, if loc6Graph6GoodCell i j then 1 else 0

theorem loc6Graph6GoodCellCount_eq_12 : loc6Graph6GoodCellCount = 12 := by
  decide +kernel +revert

theorem loc6Graph6GoodCell_count :
    (∑ i : Fin 16, ∑ j : Fin 16,
      if loc6Graph6GoodCell i j then 1 else 0) = 12 := by
  exact loc6Graph6GoodCellCount_eq_12

theorem loc6Graph6Mass_eq_12_mul_base :
    (∑ i : Fin 16, ∑ j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨6, by decide⟩ i j) =
      12 * loc6FourEmptyRootEntryCount ⟨6, by decide⟩ 1 2 := by
  classical
  calc
    (∑ i : Fin 16, ∑ j : Fin 16,
        loc6FourEmptyRootEntryCount ⟨6, by decide⟩ i j) =
      ∑ i : Fin 16, ∑ j : Fin 16,
        if loc6Graph6GoodCell i j then
          loc6FourEmptyRootEntryCount ⟨6, by decide⟩ 1 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact loc6Graph6Entry_eq_if_base i j
    _ = (∑ i : Fin 16, ∑ j : Fin 16,
        if loc6Graph6GoodCell i j then 1 else 0) *
          loc6FourEmptyRootEntryCount ⟨6, by decide⟩ 1 2 := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : loc6Graph6GoodCell i j <;> simp [h]
    _ = 12 * loc6FourEmptyRootEntryCount ⟨6, by decide⟩ 1 2 := by
      rw [← loc6Graph6GoodCell_count]

theorem loc6Graph6BaseEntry_eq_16 :
    loc6FourEmptyRootEntryCount ⟨6, by decide⟩ 1 2 = 16 := by
  have hmass := loc6_four_empty_root_graph6_matrix_mass_exact
  rw [loc6Graph6Mass_eq_12_mul_base] at hmass
  omega

theorem loc6Graph6Entry_eq_if_16 (i j : Fin 16) :
    loc6FourEmptyRootEntryCount ⟨6, by decide⟩ i j =
      if loc6Graph6GoodCell i j then 16 else 0 := by
  rw [loc6Graph6Entry_eq_if_base, loc6Graph6BaseEntry_eq_16]

theorem loc6Graph6Table_eq_if_16 :
    ∀ i j : Fin 16,
      loc6FourEmptyRootCountTable[6]![i.val]![j.val]! =
        if loc6Graph6GoodCell i j then 16 else 0 := by
  decide +kernel +revert

theorem loc6Graph6Matrix_exact :
    ∀ i j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨6, by decide⟩ i j =
        loc6FourEmptyRootCountTable[6]![i.val]![j.val]! := by
  intro i j
  rw [loc6Graph6Entry_eq_if_16, loc6Graph6Table_eq_if_16]

end Erdos23
