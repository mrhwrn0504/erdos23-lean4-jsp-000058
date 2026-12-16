/- Generated exact permutation-count semantics for loc6 block 4. -/
import Erdos23.Loc6Alignment
import Erdos23.Loc6StoredBlock4Counts
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Erdos23

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def loc6Block4Spec : Loc6FlagBlock :=
  List.get loc6StoredFlagBlocks ⟨4, by decide⟩

def loc6Block4EmbedRoot (i : Fin 4) : Loc6Vertex := ⟨i.val, by omega⟩

def loc6Block4RootOnPermutation (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) : Bool :=
  decide (∀ i j : Fin 4, i ≠ j →
    loc6RootAdj r (p (loc6Block4EmbedRoot i)) (p (loc6Block4EmbedRoot j)) =
      loc6RootFlagAdj loc6Block4Spec i.val j.val)

def loc6Block4FlagMask (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) (v : Loc6Vertex) : Nat :=
  ∑ i : Fin 4,
    if loc6RootAdj r (p (loc6Block4EmbedRoot i)) v then 2 ^ i.val else 0

def loc6Block4FlagIndex (mask : Nat) : Nat :=
  loc6Block4Spec.flags.idxOf ([mask], 0)

def loc6Block4CellIndicator (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) (i j : Fin 8) : Nat :=
  if loc6Block4RootOnPermutation r p = true ∧
     loc6Block4FlagIndex (loc6Block4FlagMask r p (p ⟨4, by omega⟩)) = i.val ∧
     loc6Block4FlagIndex (loc6Block4FlagMask r p (p ⟨5, by omega⟩)) = j.val
  then 1 else 0

def loc6Block4EntryCount (r : Loc6RootId) (i j : Fin 8) : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex, loc6Block4CellIndicator r p i j

theorem loc6_block4_root2_matrix_exact :
    ∀ i j : Fin 8,
      loc6Block4EntryCount ⟨2, by decide⟩ i j =
        loc6SharedBlock4CountsByRootId[2]![i.val]![j.val]! := by
  decide +kernel

end Erdos23
