module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FinCases

public section

namespace Erdos23

abbrev Loc6RootId := Fin 38
abbrev Loc6Vertex := Fin 6

/-- Adjacency rows transcribed from the 38 representatives in `k6mats.pkl`
(SHA-256 recorded in the package audit). -/
def loc6RootAdjacencyRows : List (List Nat) :=
  [ [0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 32, 16]
  , [0, 0, 0, 32, 32, 24]
  , [0, 0, 32, 32, 32, 28]
  , [0, 32, 32, 32, 32, 30]
  , [32, 32, 32, 32, 32, 31]
  , [0, 0, 8, 4, 32, 16]
  , [0, 0, 16, 32, 36, 24]
  , [0, 4, 2, 32, 32, 24]
  , [0, 16, 32, 32, 34, 28]
  , [2, 1, 32, 32, 32, 28]
  , [16, 32, 32, 32, 33, 30]
  , [0, 0, 24, 36, 36, 24]
  , [0, 32, 24, 36, 36, 26]
  , [16, 16, 32, 32, 3, 12]
  , [8, 32, 32, 17, 40, 22]
  , [0, 8, 16, 34, 36, 24]
  , [32, 32, 24, 36, 36, 27]
  , [16, 16, 32, 32, 35, 28]
  , [0, 48, 48, 48, 14, 14]
  , [16, 32, 48, 48, 13, 14]
  , [32, 48, 48, 48, 14, 15]
  , [48, 48, 48, 48, 15, 15]
  , [2, 1, 8, 4, 32, 16]
  , [2, 1, 16, 32, 36, 24]
  , [8, 16, 32, 33, 34, 28]
  , [16, 32, 24, 36, 37, 26]
  , [4, 8, 17, 34, 36, 24]
  , [0, 12, 18, 34, 36, 24]
  , [32, 12, 18, 34, 36, 25]
  , [2, 1, 24, 36, 36, 24]
  , [2, 33, 24, 36, 36, 26]
  , [8, 48, 48, 49, 14, 14]
  , [18, 33, 48, 48, 13, 14]
  , [6, 9, 17, 34, 36, 24]
  , [18, 33, 24, 36, 37, 26]
  , [12, 48, 49, 49, 14, 14]
  , [14, 49, 49, 49, 14, 14]
  ]

theorem loc6_root_adjacency_rows_length :
    loc6RootAdjacencyRows.length = 38 := by
  decide

theorem loc6_root_adjacency_row_length (r : Loc6RootId) :
    (loc6RootAdjacencyRows[r.val]!).length = 6 := by
  fin_cases r <;> decide

theorem loc6_root_adjacency_row_entries_lt_64 (r : Loc6RootId) :
    ∀ (i : Loc6Vertex), loc6RootAdjacencyRows[r.val]![i.val]! < 64 := by
  intro i
  fin_cases r <;> fin_cases i <;> decide

def loc6RootAdj (r : Loc6RootId) (i j : Loc6Vertex) : Bool :=
  (loc6RootAdjacencyRows[r.val]![i.val]!).testBit j.val

theorem loc6_root_adj_symmetric (r : Loc6RootId) :
    ∀ i j, loc6RootAdj r i j = loc6RootAdj r j i := by
  intro i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;> decide

theorem loc6_root_adj_irreflexive (r : Loc6RootId) :
    ∀ i, ¬loc6RootAdj r i i = true := by
  intro i
  fin_cases r <;> fin_cases i <;> decide

def loc6RootGraph (r : Loc6RootId) : SimpleGraph Loc6Vertex :=
  SimpleGraph.mk' ⟨loc6RootAdj r, loc6_root_adj_symmetric r,
    loc6_root_adj_irreflexive r⟩

theorem loc6_root_graph_triangle_free (r : Loc6RootId) :
    (loc6RootGraph r).CliqueFree 3 := by
  letI : DecidableRel (loc6RootGraph r).Adj := fun i j => by
    change Decidable (loc6RootAdj r i j = true)
    infer_instance
  letI : DecidablePred (fun t : Finset Loc6Vertex =>
      (loc6RootGraph r).IsNClique 3 t) := by
    intro t
    infer_instance
  letI : Decidable ((loc6RootGraph r).CliqueFree 3) := by
    unfold SimpleGraph.CliqueFree
    infer_instance
  fin_cases r <;> decide

/-- Finite degree, defined as the number of adjacent vertices in a finite graph. -/
def finiteGraphDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Nat :=
  ∑ w : V, if G.Adj v w then 1 else 0

theorem iso_finiteGraphDegree {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) (v : V) :
    finiteGraphDegree G v = finiteGraphDegree H (f v) := by
  classical
  unfold finiteGraphDegree
  calc
    (∑ w, if G.Adj v w then 1 else 0) =
        ∑ w, if H.Adj (f v) (f w) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      simp [f.map_rel_iff]
    _ = ∑ w, if H.Adj (f v) w then 1 else 0 :=
      Equiv.sum_comp f.toEquiv (fun w => if H.Adj (f v) w then 1 else 0)

def finiteGraphDegreeProfile (G : SimpleGraph Loc6Vertex)
    [DecidableRel G.Adj] : Fin 6 → Nat :=
  fun d => ∑ v : Loc6Vertex, if finiteGraphDegree G v = d.val then 1 else 0

theorem iso_finiteGraphDegreeProfile {G H : SimpleGraph Loc6Vertex}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    finiteGraphDegreeProfile G = finiteGraphDegreeProfile H := by
  classical
  funext d
  unfold finiteGraphDegreeProfile
  calc
    (∑ v, if finiteGraphDegree G v = d.val then 1 else 0) =
        ∑ v, if finiteGraphDegree H (f v) = d.val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [iso_finiteGraphDegree f v]
    _ = ∑ v, if finiteGraphDegree H v = d.val then 1 else 0 :=
      Equiv.sum_comp f.toEquiv
        (fun v => if finiteGraphDegree H v = d.val then 1 else 0)

def finiteGraphEdgeDegreeMass (G : SimpleGraph Loc6Vertex)
    [DecidableRel G.Adj] : Nat :=
  ∑ i : Loc6Vertex, ∑ j : Loc6Vertex,
    if G.Adj i j then finiteGraphDegree G i * finiteGraphDegree G j else 0

theorem iso_finiteGraphEdgeDegreeMass {G H : SimpleGraph Loc6Vertex}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    finiteGraphEdgeDegreeMass G = finiteGraphEdgeDegreeMass H := by
  classical
  unfold finiteGraphEdgeDegreeMass
  have hpoint (i j : Loc6Vertex) :
      (if G.Adj i j then finiteGraphDegree G i * finiteGraphDegree G j else 0) =
      (if H.Adj (f i) (f j) then
        finiteGraphDegree H (f i) * finiteGraphDegree H (f j) else 0) := by
    rw [iso_finiteGraphDegree f i, iso_finiteGraphDegree f j]
    simp [f.map_rel_iff]
  calc
    (∑ i, ∑ j, if G.Adj i j then finiteGraphDegree G i * finiteGraphDegree G j else 0) =
        ∑ i, ∑ j, if H.Adj (f i) (f j) then
          finiteGraphDegree H (f i) * finiteGraphDegree H (f j) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hpoint i j
    _ = ∑ i, ∑ j, if H.Adj i j then finiteGraphDegree H i * finiteGraphDegree H j else 0 := by
      calc
        _ = ∑ i, ∑ j, if H.Adj (f i) j then
            finiteGraphDegree H (f i) * finiteGraphDegree H j else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          exact Equiv.sum_comp f.toEquiv (fun j =>
            if H.Adj (f i) j then finiteGraphDegree H (f i) *
              finiteGraphDegree H j else 0)
        _ = _ := Equiv.sum_comp f.toEquiv (fun i =>
          ∑ j, if H.Adj i j then finiteGraphDegree H i *
            finiteGraphDegree H j else 0)

def loc6RootIsoSignature (r : Loc6RootId) : (Fin 6 → Nat) × Nat := by
  letI : DecidableRel (loc6RootGraph r).Adj := fun i j => by
    change Decidable (loc6RootAdj r i j = true)
    infer_instance
  exact (finiteGraphDegreeProfile (loc6RootGraph r),
    finiteGraphEdgeDegreeMass (loc6RootGraph r))

theorem loc6_root_iso_signatures_pairwise_distinct :
    ∀ r s : Loc6RootId, r ≠ s →
      loc6RootIsoSignature r ≠ loc6RootIsoSignature s := by
  decide

theorem loc6_root_iso_signature_eq_of_iso
    (r s : Loc6RootId) (f : loc6RootGraph r ≃g loc6RootGraph s) :
    loc6RootIsoSignature r = loc6RootIsoSignature s := by
  letI : DecidableRel (loc6RootGraph r).Adj := fun i j => by
    change Decidable (loc6RootAdj r i j = true)
    infer_instance
  letI : DecidableRel (loc6RootGraph s).Adj := fun i j => by
    change Decidable (loc6RootAdj s i j = true)
    infer_instance
  apply Prod.ext
  · exact iso_finiteGraphDegreeProfile f
  · exact iso_finiteGraphEdgeDegreeMass f

theorem loc6_root_graphs_pairwise_nonisomorphic
    (r s : Loc6RootId) (hne : r ≠ s) :
    ¬ Nonempty (loc6RootGraph r ≃g loc6RootGraph s) := by
  rintro ⟨f⟩
  exact loc6_root_iso_signatures_pairwise_distinct r s hne
    (loc6_root_iso_signature_eq_of_iso r s f)

end Erdos23

end
