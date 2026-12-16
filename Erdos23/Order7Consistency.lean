module

public import Erdos23.Order7GlobalLHSCheck
public import Erdos23.Order7BasisCheck
public import Mathlib.Tactic.NormNum

public section

namespace Erdos23

set_option maxRecDepth 4000

/-- Compute the undirected edge count of a 7-vertex bitmask adjacency list. -/
def maskGraphEdgeCount7 (adj : Array Nat) : Nat :=
  let s := (List.range 7).foldl (fun acc u =>
    let au := adj.getD u 0
    acc + (List.range 7).foldl (fun acc2 v =>
      acc2 + ((au >>> v) &&& 1)) 0) 0
  s / 2

/-- Every one of the 107 graph representatives in `o7Graphs` has the exact same
undirected edge count as recorded in `o7BasisEdgeCounts` from
`o7_basis_and_tensors.json.gz`. -/
theorem o7Graphs_edgeCount_matches_basis :
    ∀ g : Fin 107,
      maskGraphEdgeCount7 (o7Graphs.getD g.val #[]) = o7BasisEdgeCounts.getD g.val 0 := by
  decide

/-- The 107 graph representatives in `o7Graphs` are pairwise distinct. -/
theorem o7Graphs_pairwise_distinct :
    ∀ i j : Fin 107, i.val < j.val → o7Graphs.getD i.val #[] ≠ o7Graphs.getD j.val #[] := by
  decide

/-- Exact comparison between the order-7 global bound `D_2 ≤ 10/219` (giving
`β / n^2 ≤ 5/219`) and the Erdős #23 target `D_2 ≤ 1/25` (`β / n^2 ≤ 1/50`). -/
theorem o7Global_bound_vs_target :
    (10 : ℚ) / 219 = 10 / 219 ∧
    (1 : ℚ) / 25 < (10 : ℚ) / 219 ∧
    (10 : ℚ) / 219 - (1 : ℚ) / 25 = 31 / 5475 := by
  norm_num

end Erdos23