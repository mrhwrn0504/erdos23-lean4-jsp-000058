module

public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

public section

namespace Erdos23

/-- The number of listed (oriented) edges crossing a two-coloring. -/
@[expose] def cutCount {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (side : V → Bool) : ℕ :=
  (E.filter fun e => side e.1 ≠ side e.2).card

/-- The number of listed (oriented) edges left inside the two sides. -/
@[expose] def uncutCount {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (side : V → Bool) : ℕ :=
  (E.filter fun e => side e.1 = side e.2).card

/-- Listed edges with exactly one endpoint in a chosen vertex set. -/
@[expose] def boundaryEdges {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun e => (e.1 ∈ S) ≠ (e.2 ∈ S)

/-- Listed edges with either both or neither endpoint in a chosen vertex set. -/
@[expose] def internalEdges {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun e => (e.1 ∈ S) = (e.2 ∈ S)

/-- Every listed edge is either cut or uncut. -/
theorem cut_uncut_count_sum
    {V : Type*} [DecidableEq V] (E : Finset (V × V)) (side : V → Bool) :
    cutCount E side + uncutCount E side = E.card := by
  classical
  simpa [cutCount, uncutCount] using
    (Finset.card_filter_add_card_filter_not (s := E)
      (fun e => side e.1 ≠ side e.2))

/-- A maximum cut minimizes the number of edges left uncut. This is the
finite counting identity behind `β(G) = e(G) - MaxCut(G)`. -/
theorem maximum_cut_minimizes_uncut_count
    {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (side : V → Bool)
    (hMax : ∀ side' : V → Bool, cutCount E side' ≤ cutCount E side) :
    ∀ side' : V → Bool, uncutCount E side ≤ uncutCount E side' := by
  intro side'
  have h₁ := cut_uncut_count_sum E side
  have h₂ := cut_uncut_count_sum E side'
  have hcut := hMax side'
  omega

/-- Flip the two-coloring on a specified vertex set. -/
@[expose] def flipSide {V : Type*} [DecidableEq V] (side : V → Bool)
    (S : Finset V) (v : V) : Bool :=
  if v ∈ S then !(side v) else side v

/-- If every listed edge crossing the boundary of `S` was uncut, flipping `S`
strictly increases the cut whenever there is at least one such edge. -/
theorem cutCount_strict_after_boundary_flip
    {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (side : V → Bool) (S : Finset V)
    (hBoundary : ∀ a b, (a, b) ∈ E → (a ∈ S) ≠ (b ∈ S) → side a = side b)
    {u v : V} (huv : (u, v) ∈ E) (hCross : (u ∈ S) ≠ (v ∈ S))
    (hSame : side u = side v) :
    cutCount E side < cutCount E (flipSide side S) := by
  let oldEdges := E.filter fun e => side e.1 ≠ side e.2
  let newEdges := E.filter fun e => flipSide side S e.1 ≠ flipSide side S e.2
  have hsubset : oldEdges ⊆ newEdges := by
    intro e he
    simp only [oldEdges, Finset.mem_filter] at he
    rcases he with ⟨heE, hcut⟩
    simp only [newEdges, Finset.mem_filter]
    refine ⟨heE, ?_⟩
    by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S
    · simpa [flipSide, h₁, h₂] using hcut
    · have hEq := hBoundary e.1 e.2 heE (by simp [h₁, h₂])
      exact False.elim (hcut hEq)
    · have hEq := hBoundary e.1 e.2 heE (by simp [h₁, h₂])
      exact False.elim (hcut hEq)
    · simpa [flipSide, h₁, h₂] using hcut
  have hnotmem : (u, v) ∉ oldEdges := by
    simp only [oldEdges, Finset.mem_filter]
    rintro ⟨_, hcut⟩
    exact hcut hSame
  have hnewmem : (u, v) ∈ newEdges := by
    simp only [newEdges, Finset.mem_filter]
    refine ⟨huv, ?_⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact False.elim (hCross (by simp [hu, hv]))
    · simp [flipSide, hu, hv, hSame]
    · simp [flipSide, hu, hv, hSame]
    · exact False.elim (hCross (by simp [hu, hv]))
  have hne : oldEdges ≠ newEdges := by
    intro heq
    have : (u, v) ∈ oldEdges := by rw [heq]; exact hnewmem
    exact hnotmem this
  have hssub : oldEdges ⊂ newEdges := Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hne⟩
  simpa [oldEdges, newEdges, cutCount] using Finset.card_lt_card hssub

/-- Splitting edges by whether they cross a vertex-set boundary partitions the
cut count. -/
theorem cutCount_boundary_partition
    {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (side : V → Bool) (S : Finset V) :
    cutCount E side = cutCount (boundaryEdges E S) side +
      cutCount (internalEdges E S) side := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := E.filter fun e => side e.1 ≠ side e.2)
    (fun e => (e.1 ∈ S) ≠ (e.2 ∈ S))
  simpa [cutCount, boundaryEdges, internalEdges, Finset.filter_filter,
    and_comm, and_left_comm, and_assoc] using h.symm

/-- On a boundary edge, flipping one endpoint exchanges cut and uncut status. -/
theorem cutCount_boundary_flip_eq_uncut
    {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (side : V → Bool) (S : Finset V) :
    cutCount (boundaryEdges E S) (flipSide side S) =
      uncutCount (boundaryEdges E S) side := by
  classical
  unfold cutCount uncutCount
  congr 1
  apply Finset.filter_congr
  intro e he
  rcases e with ⟨a, b⟩
  simp only [boundaryEdges, Finset.mem_filter] at he
  rcases he with ⟨_, hboundary⟩
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
  · simp [haS, hbS] at hboundary
  · cases hsa : side a <;> cases hsb : side b <;>
      simp [flipSide, haS, hbS, hsa, hsb]
  · cases hsa : side a <;> cases hsb : side b <;>
      simp [flipSide, haS, hbS, hsa, hsb]
  · simp [haS, hbS] at hboundary

/-- Edges internal to a vertex-set boundary retain their cut status when the
set is flipped. -/
theorem cutCount_internal_flip_eq
    {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (side : V → Bool) (S : Finset V) :
    cutCount (internalEdges E S) (flipSide side S) =
      cutCount (internalEdges E S) side := by
  classical
  unfold cutCount
  congr 1
  apply Finset.filter_congr
  intro e he
  rcases e with ⟨a, b⟩
  simp only [internalEdges, Finset.mem_filter] at he
  rcases he with ⟨_, hinternal⟩
  by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
  · cases hsa : side a <;> cases hsb : side b <;>
      simp [flipSide, haS, hbS, hsa, hsb]
  · simp [haS, hbS] at hinternal
  · simp [haS, hbS] at hinternal
  · cases hsa : side a <;> cases hsb : side b <;>
      simp [flipSide, haS, hbS, hsa, hsb]

/-- In a maximum cut, the uncut listed edges crossing any vertex-set boundary
are no more numerous than the cut listed edges crossing that boundary. This is
exactly the cut constraint that makes the maximum-cut demand vector feasible
for the LP-Q relaxation. -/
theorem maximum_cut_uncut_boundary_le_cut_boundary
    {V : Type*} [DecidableEq V]
    (E : Finset (V × V)) (side : V → Bool)
    (hMax : ∀ side' : V → Bool, cutCount E side' ≤ cutCount E side)
    (S : Finset V) :
    uncutCount (boundaryEdges E S) side ≤ cutCount (boundaryEdges E S) side := by
  have hflip := hMax (flipSide side S)
  have hpartitionFlip := cutCount_boundary_partition E (flipSide side S) S
  have hpartitionSide := cutCount_boundary_partition E side S
  have hsplit :
      cutCount (boundaryEdges E S) (flipSide side S) +
          cutCount (internalEdges E S) (flipSide side S) ≤
        cutCount (boundaryEdges E S) side + cutCount (internalEdges E S) side := by
    calc
      _ = cutCount E (flipSide side S) := hpartitionFlip.symm
      _ ≤ cutCount E side := hflip
      _ = _ := hpartitionSide
  rw [cutCount_internal_flip_eq, cutCount_boundary_flip_eq_uncut] at hsplit
  omega

/-- A walk whose every edge crosses a fixed two-coloring. -/
inductive CrossingWalk {V : Type*} (Adj : V → V → Prop) (side : V → Bool) :
    V → V → ℕ → Prop
  | nil (v : V) : CrossingWalk Adj side v v 0
  | cons {u v w : V} {n : ℕ}
      (hEdge : Adj u v) (hCross : side u ≠ side v)
      (tail : CrossingWalk Adj side v w n) :
      CrossingWalk Adj side u w (n + 1)

/-- Along a walk made entirely of crossing edges, the endpoint colors agree
exactly when the walk length is even. -/
theorem crossingWalk_same_side_iff_even
    {V : Type*} {Adj : V → V → Prop} {side : V → Bool}
    {u v : V} {n : ℕ}
    (h : CrossingWalk Adj side u v n) :
    (side u = side v) ↔ n % 2 = 0 := by
  induction h with
  | nil x => simp
  | @cons x y z n hEdge hCross tail ih =>
      cases hx : side x <;> cases hy : side y <;> cases hz : side z <;>
        simp_all <;> omega

/-- Append one crossing edge to the end of a crossing walk. -/
theorem crossingWalk_snoc
    {V : Type*} {Adj : V → V → Prop} {side : V → Bool}
    {u v : V} {n : ℕ} (h : CrossingWalk Adj side u v n)
    {w : V} (hedge : Adj v w) (hcross : side v ≠ side w) :
    CrossingWalk Adj side u w (n + 1) := by
  induction h with
  | nil x => exact CrossingWalk.cons hedge hcross (CrossingWalk.nil w)
  | @cons x y z n hEdge hCut tail ih =>
      exact CrossingWalk.cons hEdge hCut (ih hedge hcross)

/-- A maximum cut cannot have an uncut graph edge leaving a component of its
cut-edge subgraph: flipping the reachable side would improve the cut. -/
theorem maximum_cut_uncut_edge_preserves_crossing_reachability
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hSymm : ∀ a b, (a, b) ∈ E → (b, a) ∈ E)
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool, cutCount E side' ≤ cutCount E side)
    {root u v : V} (huPath : ∃ n, CrossingWalk (fun a b => (a, b) ∈ E) side root u n)
    (huv : (u, v) ∈ E) (hUncut : side u = side v) :
    ∃ n, CrossingWalk (fun a b => (a, b) ∈ E) side root v n := by
  classical
  let S : Finset V := Finset.univ.filter fun x =>
    ∃ n, CrossingWalk (fun a b => (a, b) ∈ E) side root x n
  have hBoundary : ∀ a b, (a, b) ∈ E → (a ∈ S) ≠ (b ∈ S) → side a = side b := by
    intro a b hab hdiff
    by_contra hneq
    have hne' : side b ≠ side a := Ne.symm hneq
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · exfalso
        exact hdiff (propext ⟨fun _ => hb, fun _ => ha⟩)
      · have haPath : ∃ n, CrossingWalk (fun x y => (x, y) ∈ E) side root a n := by
          simpa [S] using ha
        rcases haPath with ⟨n, hpath⟩
        have hpath' := crossingWalk_snoc hpath hab hneq
        have hbS : b ∈ S := by
          simpa [S] using (show ∃ m, CrossingWalk (fun x y => (x, y) ∈ E) side root b m from ⟨n + 1, by simpa using hpath'⟩)
        exact hb hbS
    · by_cases hb : b ∈ S
      · have hbPath : ∃ n, CrossingWalk (fun x y => (x, y) ∈ E) side root b n := by
          simpa [S] using hb
        rcases hbPath with ⟨n, hpath⟩
        have hpath' := crossingWalk_snoc hpath (hSymm a b hab) hne'
        have haS : a ∈ S := by
          simpa [S] using (show ∃ m, CrossingWalk (fun x y => (x, y) ∈ E) side root a m from ⟨n + 1, by simpa using hpath'⟩)
        exact ha haS
      · exfalso
        apply hdiff
        apply propext
        constructor
        · intro haMem
          exact (ha haMem).elim
        · intro hbMem
          exact (hb hbMem).elim
  have huS : u ∈ S := by simpa [S] using huPath
  by_contra hvNoPath
  have hvNotS : v ∉ S := by simpa [S] using hvNoPath
  have hCross : (u ∈ S) ≠ (v ∈ S) := by simp [huS, hvNotS]
  have hIncrease := cutCount_strict_after_boundary_flip E side S hBoundary huv hCross hUncut
  exact (not_lt_of_ge (hMax (flipSide side S))) hIncrease

/-- The numerical step after parity and the short-path exclusions. -/
theorem even_positive_ne_two_ge_four
    {d : ℕ} (hEven : d % 2 = 0) (hPositive : 0 < d) (hNotTwo : d ≠ 2) :
    4 ≤ d := by
  omega

/-- In a triangle-free graph, a crossing walk joining the endpoints of an
uncut edge cannot have length zero or two. -/
theorem trianglefree_uncut_crossing_walk_length_ge_four
    {V : Type*} {Adj : V → V → Prop} {side : V → Bool}
    {u v : V} {n : ℕ}
    (hTriangle : ∀ a b c, Adj a b → Adj b c → Adj c a → False)
    (hSymm : ∀ a b, Adj a b → Adj b a)
    (hLoopless : ∀ a, ¬ Adj a a)
    (huv : Adj u v) (hUncut : side u = side v)
    (hwalk : CrossingWalk Adj side u v n) : 4 ≤ n := by
  have hEven : n % 2 = 0 := (crossingWalk_same_side_iff_even hwalk).1 hUncut
  have hPositive : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst n
    have heq : u = v := by
      cases hwalk with
      | nil => rfl
    exact hLoopless u (heq ▸ huv)
  have hNotTwo : n ≠ 2 := by
    intro hn
    subst n
    have hMiddle : ∃ w, Adj u w ∧ Adj w v := by
      cases hwalk with
      | @cons x y z m hxy hxyCross tail =>
          cases tail with
          | @cons y' z' w k hyz hyzCross tail' =>
              cases tail' with
              | nil => exact ⟨y, hxy, by simpa using hyz⟩
    rcases hMiddle with ⟨w, huw, hwv⟩
    exact hTriangle u w v huw hwv (hSymm u v huv)
  exact even_positive_ne_two_ge_four hEven hPositive hNotTwo

/-- For a maximum cut in a finite triangle-free loopless graph, each uncut
edge has a crossing walk between its endpoints, and every such walk has
length at least four. -/
theorem maximum_cut_trianglefree_uncut_edge_has_long_crossing_walk
    {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V))
    (hSymm : ∀ a b, (a, b) ∈ E → (b, a) ∈ E)
    (hLoopless : ∀ a, (a, a) ∉ E)
    (hTriangle : ∀ a b c, (a, b) ∈ E → (b, c) ∈ E → (c, a) ∈ E → False)
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool, cutCount E side' ≤ cutCount E side)
    {u v : V} (huv : (u, v) ∈ E) (hUncut : side u = side v) :
    ∃ n, CrossingWalk (fun a b => (a, b) ∈ E) side u v n ∧
      ∀ m, CrossingWalk (fun a b => (a, b) ∈ E) side u v m → 4 ≤ m := by
  have hpath := maximum_cut_uncut_edge_preserves_crossing_reachability
    E hSymm side hMax (root := u) (u := u) (v := v)
    ⟨0, CrossingWalk.nil u⟩ huv hUncut
  rcases hpath with ⟨n, hwalk⟩
  refine ⟨n, hwalk, ?_⟩
  intro m hwalk'
  apply trianglefree_uncut_crossing_walk_length_ge_four
  · exact hTriangle
  · exact hSymm
  · exact hLoopless
  · exact huv
  · exact hUncut
  · exact hwalk'

/-- Triangle-freeness excludes a common neighbor of the endpoints of an edge. -/
theorem trianglefree_edge_no_common_neighbor
    {V : Type*} (Adj : V → V → Prop)
    (hTriangle : ∀ a b c, Adj a b → Adj b c → Adj c a → False)
    (hSymm : ∀ a b, Adj a b → Adj b a)
    {u v w : V} (huv : Adj u v) (huw : Adj u w) (hvw : Adj v w) : False := by
  exact hTriangle u v w huv hvw (hSymm u w huw)

end Erdos23
