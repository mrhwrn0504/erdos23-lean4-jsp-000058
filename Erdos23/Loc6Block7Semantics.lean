/- Exact two-vertex-root, two-vertex-flag counting definitions for loc6 block 7. -/
import Erdos23.Loc6Alignment
import Erdos23.Loc6StoredBlock7Counts
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace Erdos23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def loc6Block7Spec : Loc6FlagBlock := List.get loc6StoredFlagBlocks ⟨7, by decide⟩
def loc6Block7EmbedRoot (i : Fin 2) : Loc6Vertex := ⟨i.val, by omega⟩
def loc6Block7RootOnPermutation (r : Loc6RootId) (p : Equiv.Perm Loc6Vertex) : Bool :=
  decide (∀ i j : Fin 2, i ≠ j → loc6RootAdj r (p (loc6Block7EmbedRoot i)) (p (loc6Block7EmbedRoot j)) = loc6RootFlagAdj loc6Block7Spec i.val j.val)
def loc6Block7FlagMask (r : Loc6RootId) (p : Equiv.Perm Loc6Vertex) (v : Loc6Vertex) : Nat :=
  ∑ i : Fin 2, if loc6RootAdj r (p (loc6Block7EmbedRoot i)) v then 2 ^ i.val else 0
def loc6Block7FlagCode (r : Loc6RootId) (p : Equiv.Perm Loc6Vertex) (u v : Loc6Vertex) : List Nat × Nat :=
  let a := loc6Block7FlagMask r p u
  let c := loc6Block7FlagMask r p v
  (if a ≤ c then [a,c] else [c,a], if loc6RootAdj r u v then 1 else 0)
def loc6Block7FlagIndex (code : List Nat × Nat) : Nat := loc6Block7Spec.flags.idxOf code
def loc6Block7CellIndicator (r : Loc6RootId) (p : Equiv.Perm Loc6Vertex) (i j : Fin 15) : Nat :=
  if loc6Block7RootOnPermutation r p = true ∧ p ⟨2, by omega⟩ < p ⟨3, by omega⟩ ∧ p ⟨4, by omega⟩ < p ⟨5, by omega⟩ ∧
     loc6Block7FlagIndex (loc6Block7FlagCode r p (p ⟨2, by omega⟩) (p ⟨3, by omega⟩)) = i.val ∧
     loc6Block7FlagIndex (loc6Block7FlagCode r p (p ⟨4, by omega⟩) (p ⟨5, by omega⟩)) = j.val then 1 else 0
def loc6Block7EntryCount (r : Loc6RootId) (i j : Fin 15) : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex, loc6Block7CellIndicator r p i j
end Erdos23
