/- Exact two-vertex-root, two-vertex-flag counting definitions for loc6 block 8. -/
import Erdos23.Loc6Alignment
import Erdos23.Loc6StoredBlock8Counts
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def loc6Block8Spec : Loc6FlagBlock := List.get loc6StoredFlagBlocks ⟨8, by decide⟩
def loc6Block8EmbedRoot (i : Fin 2) : Loc6Vertex := ⟨i.val, by omega⟩
def loc6Block8RootOnPermutation (r : Loc6RootId) (p : Equiv.Perm Loc6Vertex) : Bool :=
  decide (∀ i j : Fin 2, i ≠ j → loc6RootAdj r (p (loc6Block8EmbedRoot i)) (p (loc6Block8EmbedRoot j)) = loc6RootFlagAdj loc6Block8Spec i.val j.val)
def loc6Block8FlagMask (r : Loc6RootId) (p : Equiv.Perm Loc6Vertex) (v : Loc6Vertex) : Nat :=
  ∑ i : Fin 2, if loc6RootAdj r (p (loc6Block8EmbedRoot i)) v then 2 ^ i.val else 0
def loc6Block8FlagCode (r : Loc6RootId) (p : Equiv.Perm Loc6Vertex) (u v : Loc6Vertex) : List Nat × Nat :=
  let a := loc6Block8FlagMask r p u
  let c := loc6Block8FlagMask r p v
  (if a ≤ c then [a,c] else [c,a], if loc6RootAdj r u v then 1 else 0)
def loc6Block8FlagIndex (code : List Nat × Nat) : Nat := loc6Block8Spec.flags.idxOf code
def loc6Block8CellIndicator (r : Loc6RootId) (p : Equiv.Perm Loc6Vertex) (i j : Fin 10) : Nat :=
  if loc6Block8RootOnPermutation r p = true ∧ p ⟨2, by omega⟩ < p ⟨3, by omega⟩ ∧ p ⟨4, by omega⟩ < p ⟨5, by omega⟩ ∧
     loc6Block8FlagIndex (loc6Block8FlagCode r p (p ⟨2, by omega⟩) (p ⟨3, by omega⟩)) = i.val ∧
     loc6Block8FlagIndex (loc6Block8FlagCode r p (p ⟨4, by omega⟩) (p ⟨5, by omega⟩)) = j.val then 1 else 0
def loc6Block8EntryCount (r : Loc6RootId) (i j : Fin 10) : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex, loc6Block8CellIndicator r p i j
end Erdos23
