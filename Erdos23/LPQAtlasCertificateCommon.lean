module
public import Erdos23.LPQBridge
public section
namespace Erdos23
structure LPQAtlasCertificate where
  vertexCount : ℕ
  edges : List (ℕ × ℕ)
  demands : List (ℕ × ℕ)
  weights : List ℕ
  dualCuts : List ℚ
  dualUpper : List ℚ
  recordedValue : ℚ
  deriving DecidableEq, Repr

@[expose] def lpqAtlasCutCount (d : LPQAtlasCertificate) : ℕ := 2 ^ (d.vertexCount - 1)
@[expose] def lpqAtlasSide (mask vertex : ℕ) : Bool :=
  if vertex = 0 then false else Nat.testBit mask (vertex - 1)
@[expose] def lpqAtlasSeparates (mask : ℕ) (pair : ℕ × ℕ) : Bool :=
  lpqAtlasSide mask pair.1 != lpqAtlasSide mask pair.2
@[expose] def lpqAtlasCapacity (d : LPQAtlasCertificate) (mask : ℕ) : ℚ :=
  ((d.edges.filter (fun e => lpqAtlasSeparates mask e)).length : ℚ)
@[expose] def lpqAtlasCover (d : LPQAtlasCertificate) (j : ℕ) : ℚ :=
  ((List.range (lpqAtlasCutCount d)).foldl
    (fun acc c => if lpqAtlasSeparates c (d.demands.getD j (0, 0))
      then acc + d.dualCuts.getD c 0 else acc) 0) + d.dualUpper.getD j 0
@[expose] def lpqAtlasObjective (d : LPQAtlasCertificate) : ℚ :=
  ((List.range (lpqAtlasCutCount d)).foldl
    (fun acc c => acc + lpqAtlasCapacity d c * d.dualCuts.getD c 0) 0) +
  d.dualUpper.foldl (· + ·) 0
/-- Executable check of the exact exported finite dual table. The checker
reconstructs every cut capacity and pair-cover sum from the edge, pair, and
multiplier lists using rational arithmetic. -/
@[expose] def lpqAtlasCertificateCheck (d : LPQAtlasCertificate) : Bool :=
  decide (1 ≤ d.vertexCount) &&
  decide (d.dualCuts.length = lpqAtlasCutCount d) &&
  decide (d.dualUpper.length = d.demands.length) &&
  decide (d.weights.length = d.demands.length) &&
  decide d.edges.Nodup && decide d.demands.Nodup &&
  d.edges.all (fun e => decide (e.1 < e.2 ∧ e.2 < d.vertexCount)) &&
  d.demands.all (fun p => decide (p.1 < p.2 ∧ p.2 < d.vertexCount)) &&
  d.dualCuts.all (fun y => decide (0 ≤ y)) &&
  d.dualUpper.all (fun z => decide (0 ≤ z)) &&
  (List.range d.demands.length).all (fun j =>
    decide ((d.weights.getD j 0 : ℚ) ≤ lpqAtlasCover d j)) &&
  decide (lpqAtlasObjective d = d.recordedValue) &&
  decide (d.recordedValue ≤ (d.vertexCount ^ 2 : ℚ))
end Erdos23
