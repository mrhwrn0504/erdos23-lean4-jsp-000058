module
public import Erdos23.LPQBridge
public import Erdos23.LPQSparseDistanceCertificate

public section

namespace Erdos23

structure LPQSparseCertificate where
  vertexCount : ℕ
  sourceIndex : ℕ
  edges : List (ℕ × ℕ)
  sideColors : List Bool
  distances : List ℕ
  parents : List ℕ
  demands : List (ℕ × ℕ)
  weights : List ℕ
  dualCuts : List (ℕ × ℚ)
  dualUpper : List (ℕ × ℚ)
  recordedValue : ℚ
  deriving DecidableEq, Repr

@[expose] def lpqSparseMatrixIndex (n u v : ℕ) : ℕ := u * n + v

@[expose] def lpqSparseSideAt (d : LPQSparseCertificate) (v : ℕ) : Bool :=
  d.sideColors.getD v false

@[expose] def lpqSparseDistanceAt (d : LPQSparseCertificate)
    (source target : ℕ) : ℕ :=
  d.distances.getD (lpqSparseMatrixIndex d.vertexCount source target) d.vertexCount

@[expose] def lpqSparseParentAt (d : LPQSparseCertificate)
    (source target : ℕ) : ℕ :=
  d.parents.getD (lpqSparseMatrixIndex d.vertexCount source target) d.vertexCount

@[expose] def lpqSparseAdjacentBool (d : LPQSparseCertificate)
    (u v : ℕ) : Bool :=
  (d.edges.contains (u, v)) || (d.edges.contains (v, u))

@[expose] def lpqSparseAdjacent (d : LPQSparseCertificate)
    (u v : ℕ) : Prop :=
  lpqSparseAdjacentBool d u v = true

instance (d : LPQSparseCertificate) (u v : ℕ) : Decidable (lpqSparseAdjacent d u v) := by
  unfold lpqSparseAdjacent
  infer_instance

theorem lpqSparseAdjacent_iff_mem (d : LPQSparseCertificate) (u v : ℕ) :
    lpqSparseAdjacent d u v ↔ (u, v) ∈ d.edges ∨ (v, u) ∈ d.edges := by
  simp [lpqSparseAdjacent, lpqSparseAdjacentBool]

@[expose] def lpqSparseExpectedDemands (d : LPQSparseCertificate) :
    List (ℕ × ℕ) :=
  (List.range d.vertexCount).flatMap fun u =>
    ((List.range d.vertexCount).filter fun v =>
      decide (u < v) &&
        decide (lpqSparseSideAt d u = lpqSparseSideAt d v) &&
        decide (4 ≤ lpqSparseDistanceAt d u v)).map fun v => (u, v)

@[expose] def lpqSparseExpectedWeights (d : LPQSparseCertificate) : List ℕ :=
  d.demands.map fun p => (lpqSparseDistanceAt d p.1 p.2 + 1) ^ 2

theorem lpqSparseExpectedDemands_mem (d : LPQSparseCertificate) (u v : ℕ) :
    (u, v) ∈ lpqSparseExpectedDemands d ↔
      u < d.vertexCount ∧ v < d.vertexCount ∧ u < v ∧
      lpqSparseSideAt d u = lpqSparseSideAt d v ∧
      4 ≤ lpqSparseDistanceAt d u v := by
  simp [lpqSparseExpectedDemands, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, Bool.and_eq_true, and_assoc]

/-- Local data that certifies the graph semantics behind a sparse LP-Q
instance: a bipartition, exact distance labels with decreasing parents, and
the full eligible demand/weight lists. -/
@[expose] def lpqSparseGraphSemanticallyValid (d : LPQSparseCertificate) : Prop :=
  d.sideColors.length = d.vertexCount ∧
  d.distances.length = d.vertexCount * d.vertexCount ∧
  d.parents.length = d.vertexCount * d.vertexCount ∧
  (d.edges.all (fun e =>
    decide (lpqSparseSideAt d e.1 ≠ lpqSparseSideAt d e.2)) = true) ∧
  (∀ s : Fin d.vertexCount, lpqSparseDistanceAt d s.val s.val = 0) ∧
  (∀ s u v : Fin d.vertexCount, lpqSparseAdjacent d u.val v.val →
    lpqSparseDistanceAt d s.val v.val ≤ lpqSparseDistanceAt d s.val u.val + 1) ∧
  (∀ s v : Fin d.vertexCount,
    lpqSparseParentAt d s.val v.val < d.vertexCount) ∧
  (∀ s v : Fin d.vertexCount, s ≠ v →
    lpqSparseAdjacent d (lpqSparseParentAt d s.val v.val) v.val ∧
    lpqSparseDistanceAt d s.val (lpqSparseParentAt d s.val v.val) + 1 =
      lpqSparseDistanceAt d s.val v.val) ∧
  (∀ s v : Fin d.vertexCount,
    lpqSparseDistanceAt d s.val v.val < d.vertexCount) ∧
  d.demands = lpqSparseExpectedDemands d ∧
  d.weights = lpqSparseExpectedWeights d

instance (d : LPQSparseCertificate) : Decidable (lpqSparseGraphSemanticallyValid d) := by
  unfold lpqSparseGraphSemanticallyValid
  infer_instance

@[expose] def lpqSparseGraphSemanticCheck
    (d : LPQSparseCertificate) : Bool := by
  exact decide (lpqSparseGraphSemanticallyValid d)

theorem lpqSparseGraphSemanticCheck_sound (d : LPQSparseCertificate)
    (h : lpqSparseGraphSemanticCheck d = true) :
    lpqSparseGraphSemanticallyValid d := of_decide_eq_true h

/-- The distance table accepted by the semantic checker agrees with shortest
walk length on the finite vertex type of the encoded graph. -/
theorem lpqSparseSemanticDistances_are_shortest (d : LPQSparseCertificate)
    (h : lpqSparseGraphSemanticallyValid d) (source : Fin d.vertexCount) :
    let Adj : Fin d.vertexCount → Fin d.vertexCount → Prop :=
      fun u v => lpqSparseAdjacent d u.val v.val
    let distance : Fin d.vertexCount → ℕ :=
      fun v => lpqSparseDistanceAt d source.val v.val
    ∀ target,
      (∀ k, LPQSparseWalk Adj source k target → distance target ≤ k) ∧
      LPQSparseWalk Adj source (distance target) target := by
  rcases h with ⟨hsideLen, hdistLen, hparentLen, hside, hzero,
    hstep, hparentBound, hparentStep, hdistBound, hdemands, hweights⟩
  dsimp
  let Adj : Fin d.vertexCount → Fin d.vertexCount → Prop :=
    fun u v => lpqSparseAdjacent d u.val v.val
  let distance : Fin d.vertexCount → ℕ :=
    fun v => lpqSparseDistanceAt d source.val v.val
  let parent : Fin d.vertexCount → Fin d.vertexCount := fun v =>
    ⟨lpqSparseParentAt d source.val v.val, hparentBound source v⟩
  have hsource : distance source = 0 := by
    exact hzero source
  have hlocal : ∀ {u v}, Adj u v → distance v ≤ distance u + 1 := by
    intro u v huv
    exact hstep source u v huv
  have hparents : ∀ v, v ≠ source →
      Adj (parent v) v ∧ distance (parent v) + 1 = distance v := by
    intro v hne
    have hv := hparentStep source v (Ne.symm hne)
    exact ⟨hv.1, hv.2⟩
  have hshortest := lpqSparseWalk_parent_labels_are_shortest Adj source
    distance parent hsource hlocal hparents
  intro target
  exact ⟨fun k hwalk => hshortest.1 hwalk, hshortest.2 target⟩

@[expose] def lpqSparseCutCount (d : LPQSparseCertificate) : ℕ :=
  2 ^ (d.vertexCount - 1)

@[expose] def lpqSparseSide (mask vertex : ℕ) : Bool :=
  if vertex = 0 then false else Nat.testBit mask (vertex - 1)

@[expose] def lpqSparseSeparates (mask : ℕ) (pair : ℕ × ℕ) : Bool :=
  lpqSparseSide mask pair.1 != lpqSparseSide mask pair.2

@[expose] def lpqSparseCapacity (d : LPQSparseCertificate) (mask : ℕ) : ℚ :=
  ((d.edges.filter (fun e => lpqSparseSeparates mask e)).length : ℚ)

@[expose] def lpqSparseLookup (multipliers : List (ℕ × ℚ)) (index : ℕ) : ℚ :=
  match multipliers with
  | [] => 0
  | (j, value) :: tail => if j = index then value else lpqSparseLookup tail index

@[expose] def lpqSparseCutEntry (d : LPQSparseCertificate)
    (c : Fin d.dualCuts.length) : ℕ × ℚ :=
  d.dualCuts.getD c.val (0, 0)

@[expose] def lpqSparseUpperMultiplier (d : LPQSparseCertificate)
    (j : Fin d.demands.length) : ℚ :=
  lpqSparseLookup d.dualUpper j.val

@[expose] def lpqSparseCover (d : LPQSparseCertificate) (j : ℕ) : ℚ :=
  (∑ c : Fin d.dualCuts.length,
    (lpqSparseCutEntry d c).2 *
      (if lpqSparseSeparates (lpqSparseCutEntry d c).1
        (d.demands.getD j (0, 0)) then 1 else 0)) +
    lpqSparseLookup d.dualUpper j

@[expose] def lpqSparseObjective (d : LPQSparseCertificate) : ℚ :=
  (∑ c : Fin d.dualCuts.length,
    lpqSparseCapacity d (lpqSparseCutEntry d c).1 * (lpqSparseCutEntry d c).2) +
  ∑ j : Fin d.demands.length, lpqSparseUpperMultiplier d j

@[expose] def lpqSparseCertificateCheck (d : LPQSparseCertificate) : Bool :=
  decide (1 ≤ d.vertexCount) &&
  decide (d.weights.length = d.demands.length) &&
  decide d.edges.Nodup && decide d.demands.Nodup &&
  d.edges.all (fun e => decide (e.1 < e.2 ∧ e.2 < d.vertexCount)) &&
  d.demands.all (fun p => decide (p.1 < p.2 ∧ p.2 < d.vertexCount)) &&
  decide ((d.dualCuts.map Prod.fst).Nodup) &&
  decide ((d.dualUpper.map Prod.fst).Nodup) &&
  d.dualCuts.all (fun e => decide (e.1 < lpqSparseCutCount d ∧ 0 ≤ e.2)) &&
  d.dualUpper.all (fun e => decide (e.1 < d.demands.length ∧ 0 ≤ e.2)) &&
  (List.range d.demands.length).all (fun j =>
    decide ((d.weights.getD j 0 : ℚ) ≤ lpqSparseCover d j)) &&
  decide (lpqSparseObjective d = d.recordedValue) &&
  decide (d.recordedValue ≤ (d.vertexCount ^ 2 : ℚ))

end Erdos23
