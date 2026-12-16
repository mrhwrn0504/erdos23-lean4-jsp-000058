import Erdos23.Loc6Alignment

namespace Erdos23

abbrev Loc6TripleSet := {S : Finset Loc6Vertex // S.card = 3}

def loc6TripleEdgeCount (r : Loc6RootId) (S : Finset Loc6Vertex) : Nat :=
  letI : DecidableRel (loc6RootGraph r).Adj := fun u v => by
    change Decidable (loc6RootAdj r u v = true)
    infer_instance
  (∑ u ∈ S, ∑ v ∈ S, if (loc6RootGraph r).Adj u v then 1 else 0) / 2

def loc6EmptyRootBlockEntryCount (r : Loc6RootId) (i j : Fin 3) : Nat :=
  ∑ S : Loc6TripleSet,
    if loc6TripleEdgeCount r S.val = i.val ∧
       loc6TripleEdgeCount r (Finset.univ \ S.val) = j.val then 1 else 0

/-- Exact integer counts reconstructed from the empty-root loc6 block for
all 38 order-six graph types. Rows and columns are empty, one-edge, and
two-edge three-vertex flags. -/
def loc6EmptyRootBlockCounts : List (List (List Nat)) :=
[
  [[20, 0, 0], [0, 0, 0], [0, 0, 0]],
  [[12, 4, 0], [4, 0, 0], [0, 0, 0]],
  [[6, 6, 1], [6, 0, 0], [1, 0, 0]],
  [[2, 6, 3], [6, 0, 0], [3, 0, 0]],
  [[0, 4, 6], [4, 0, 0], [6, 0, 0]],
  [[0, 0, 10], [0, 0, 0], [10, 0, 0]],
  [[8, 4, 0], [4, 4, 0], [0, 0, 0]],
  [[4, 4, 2], [4, 4, 0], [2, 0, 0]],
  [[4, 5, 0], [5, 4, 1], [0, 1, 0]],
  [[2, 3, 3], [3, 4, 1], [3, 1, 0]],
  [[0, 7, 0], [7, 0, 3], [0, 3, 0]],
  [[0, 3, 4], [3, 0, 3], [4, 3, 0]],
  [[4, 0, 4], [0, 8, 0], [4, 0, 0]],
  [[2, 1, 3], [1, 4, 3], [3, 3, 0]],
  [[2, 4, 0], [4, 8, 0], [0, 0, 2]],
  [[0, 4, 1], [4, 4, 2], [1, 2, 2]],
  [[2, 4, 1], [4, 4, 2], [1, 2, 0]],
  [[0, 2, 3], [2, 0, 4], [3, 4, 2]],
  [[2, 0, 4], [0, 8, 0], [4, 0, 2]],
  [[2, 0, 3], [0, 0, 6], [3, 6, 0]],
  [[0, 2, 2], [2, 4, 2], [2, 2, 4]],
  [[0, 1, 3], [1, 0, 3], [3, 3, 6]],
  [[0, 0, 4], [0, 0, 0], [4, 0, 12]],
  [[8, 0, 0], [0, 12, 0], [0, 0, 0]],
  [[4, 2, 0], [2, 8, 2], [0, 2, 0]],
  [[2, 2, 1], [2, 4, 4], [1, 4, 0]],
  [[2, 0, 2], [0, 4, 4], [2, 4, 2]],
  [[2, 2, 0], [2, 8, 2], [0, 2, 2]],
  [[0, 5, 0], [5, 0, 5], [0, 5, 0]],
  [[0, 3, 0], [3, 4, 3], [0, 3, 4]],
  [[4, 0, 0], [0, 8, 4], [0, 4, 0]],
  [[2, 1, 0], [1, 4, 5], [0, 5, 2]],
  [[2, 0, 1], [0, 0, 6], [1, 6, 4]],
  [[0, 2, 0], [2, 4, 2], [0, 2, 8]],
  [[2, 0, 0], [0, 12, 0], [0, 0, 6]],
  [[2, 0, 0], [0, 4, 4], [0, 4, 6]],
  [[2, 0, 0], [0, 0, 4], [0, 4, 10]],
  [[2, 0, 0], [0, 0, 0], [0, 0, 18]]
]

theorem loc6_empty_root_count_table_dimensions :
    loc6EmptyRootBlockCounts.length = 38 ∧
    ∀ r : Loc6RootId,
      (loc6EmptyRootBlockCounts[r.val]!).length = 3 ∧
      ∀ i : Fin 3, (loc6EmptyRootBlockCounts[r.val]![i.val]!).length = 3 := by
  decide +kernel +revert

theorem loc6_empty_root_count_table_exact :
    ∀ r : Loc6RootId, ∀ i j : Fin 3,
      loc6EmptyRootBlockEntryCount r i j =
        loc6EmptyRootBlockCounts[r.val]![i.val]![j.val]! := by
  decide +kernel

theorem loc6_empty_root_count_total (r : Loc6RootId) :
    (∑ i : Fin 3, ∑ j : Fin 3, loc6EmptyRootBlockCounts[r.val]![i.val]![j.val]!) = 20 := by
  decide +kernel +revert

end Erdos23
