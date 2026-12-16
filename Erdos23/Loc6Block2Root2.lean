import Erdos23.Loc6Alignment
import Erdos23.Loc6StoredBlock2Counts
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Erdos23

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def loc6Block2Spec : Loc6FlagBlock :=
  List.get loc6StoredFlagBlocks ⟨2, by decide⟩

def loc6Block2EmbedRoot (i : Fin 4) : Loc6Vertex := ⟨i.val, by omega⟩

def loc6Block2RootOnPermutation (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) : Bool :=
  decide (∀ i j : Fin 4, i ≠ j →
    loc6RootAdj r (p (loc6Block2EmbedRoot i)) (p (loc6Block2EmbedRoot j)) =
      loc6RootFlagAdj loc6Block2Spec i.val j.val)

def loc6Block2FlagMask (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) (v : Loc6Vertex) : Nat :=
  ∑ i : Fin 4,
    if loc6RootAdj r (p (loc6Block2EmbedRoot i)) v then 2 ^ i.val else 0

def loc6Block2FlagIndex (mask : Nat) : Nat :=
  loc6Block2Spec.flags.idxOf ([mask], 0)

def loc6Block2CellIndicator (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) (i j : Fin 10) : Nat :=
  if loc6Block2RootOnPermutation r p = true ∧
     loc6Block2FlagIndex (loc6Block2FlagMask r p (p ⟨4, by omega⟩)) = i.val ∧
     loc6Block2FlagIndex (loc6Block2FlagMask r p (p ⟨5, by omega⟩)) = j.val
  then 1 else 0

def loc6Block2EntryCount (r : Loc6RootId) (i j : Fin 10) : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex, loc6Block2CellIndicator r p i j

theorem loc6_block2_root2_matrix_exact :
    ∀ i j : Fin 10,
      loc6Block2EntryCount ⟨2, by decide⟩ i j =
        loc6SharedBlock2CountsByRootId[2]![i.val]![j.val]! := by
  decide +kernel

end Erdos23
