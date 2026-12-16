import Erdos23.Loc6Alignment
import Erdos23.Loc6StoredBlock1Counts
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Erdos23

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def loc6Block1EmbedRoot (i : Fin 4) : Loc6Vertex := ⟨i.val, by omega⟩

def loc6Block1SigmaAdj (i j : Fin 4) : Bool :=
  decide ((i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2))

def loc6Block1RootOnPermutation (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) : Bool :=
  decide (∀ i j : Fin 4, i ≠ j →
    loc6RootAdj r (p (loc6Block1EmbedRoot i)) (p (loc6Block1EmbedRoot j)) =
      loc6Block1SigmaAdj i j)

def loc6Block1FlagMask (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) (v : Loc6Vertex) : Nat :=
  ∑ i : Fin 4,
    if loc6RootAdj r (p (loc6Block1EmbedRoot i)) v then 2 ^ i.val else 0

def loc6Block1CellIndicator (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) (i j : Fin 12) : Nat :=
  if loc6Block1RootOnPermutation r p = true ∧
     loc6Block1FlagMask r p (p ⟨4, by omega⟩) = i.val ∧
     loc6Block1FlagMask r p (p ⟨5, by omega⟩) = j.val
  then 1 else 0

def loc6Block1EntryCount (r : Loc6RootId) (i j : Fin 12) : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex, loc6Block1CellIndicator r p i j

theorem loc6_block1_root1_matrix_exact :
    ∀ i j : Fin 12,
      loc6Block1EntryCount ⟨1, by decide⟩ i j =
        loc6SharedBlock1CountsByRootId[1]![i.val]![j.val]! := by
  decide +kernel

end Erdos23
