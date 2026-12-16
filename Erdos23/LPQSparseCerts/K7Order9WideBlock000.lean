module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0000 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 8,
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8)],
  sideColors := [0, 1, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 2, 2, 2, 2, 0, 2, 2, 2, 1, 2, 2, 2, 2, 2, 0, 2, 2, 1, 2, 2, 2, 2, 2, 2, 0, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0],
  parents := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0000_valid : lpqSparseCertificateCheck lpqK7Order9Cert0000 = true := by
  decide +kernel

theorem lpqK7Order9Cert0000_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0000 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0000_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0000.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0000 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0000 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0000 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0000 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0000 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0000 lpqK7Order9Cert0000_semantic_valid) s

theorem lpqK7Order9Cert0000_real_primal_bound (x : Fin lpqK7Order9Cert0000.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0000 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0000 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0000 lpqK7Order9Cert0000_valid x h

def lpqK7Order9Cert0001 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 20,
  edges := [(0, 2), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 3, 3, 3, 3, 3, 3, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0],
  parents := [0, 2, 0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 3, 1, 3, 1, 1, 1, 1, 1, 2, 4, 1, 1, 4, 1, 1, 1, 1, 2, 5, 1, 1, 1, 5, 1, 1, 1, 2, 6, 1, 1, 1, 1, 6, 1, 1, 2, 7, 1, 1, 1, 1, 1, 7, 1, 2, 8, 1, 1, 1, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0001_valid : lpqSparseCertificateCheck lpqK7Order9Cert0001 = true := by
  decide +kernel

theorem lpqK7Order9Cert0001_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0001 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0001_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0001.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0001 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0001 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0001 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0001 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0001 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0001 lpqK7Order9Cert0001_semantic_valid) s

theorem lpqK7Order9Cert0001_real_primal_bound (x : Fin lpqK7Order9Cert0001.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0001 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0001 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0001 lpqK7Order9Cert0001_valid x h

def lpqK7Order9Cert0002 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 33,
  edges := [(0, 3), (1, 2), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3)],
  sideColors := [0, 1, 0, 1, 0, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 4, 4, 4, 4, 4, 3, 0, 1, 2, 1, 1, 1, 1, 1, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 3, 3, 3, 3, 3, 4, 1, 2, 3, 0, 2, 2, 2, 2, 4, 1, 2, 3, 2, 0, 2, 2, 2, 4, 1, 2, 3, 2, 2, 0, 2, 2, 4, 1, 2, 3, 2, 2, 2, 0, 2, 4, 1, 2, 3, 2, 2, 2, 2, 0],
  parents := [0, 2, 3, 0, 1, 1, 1, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 3, 3, 1, 1, 1, 1, 1, 3, 4, 1, 2, 4, 1, 1, 1, 1, 3, 5, 1, 2, 1, 5, 1, 1, 1, 3, 6, 1, 2, 1, 1, 6, 1, 1, 3, 7, 1, 2, 1, 1, 1, 7, 1, 3, 8, 1, 2, 1, 1, 1, 1, 8],
  demands := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(249, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0002_valid : lpqSparseCertificateCheck lpqK7Order9Cert0002 = true := by
  decide +kernel

theorem lpqK7Order9Cert0002_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0002 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0002_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0002.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0002 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0002 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0002 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0002 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0002 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0002 lpqK7Order9Cert0002_semantic_valid) s

theorem lpqK7Order9Cert0002_real_primal_bound (x : Fin lpqK7Order9Cert0002.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0002 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0002 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0002 lpqK7Order9Cert0002_valid x h

def lpqK7Order9Cert0003 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 34,
  edges := [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 1, 3, 3, 3, 3, 3, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0],
  parents := [0, 2, 0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 1, 1, 1, 1, 1, 3, 3, 0, 3, 1, 1, 1, 1, 1, 2, 4, 1, 1, 4, 1, 1, 1, 1, 2, 5, 1, 1, 1, 5, 1, 1, 1, 2, 6, 1, 1, 1, 1, 6, 1, 1, 2, 7, 1, 1, 1, 1, 1, 7, 1, 2, 8, 1, 1, 1, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0003_valid : lpqSparseCertificateCheck lpqK7Order9Cert0003 = true := by
  decide +kernel

theorem lpqK7Order9Cert0003_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0003 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0003_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0003.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0003 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0003 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0003 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0003 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0003 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0003 lpqK7Order9Cert0003_semantic_valid) s

theorem lpqK7Order9Cert0003_real_primal_bound (x : Fin lpqK7Order9Cert0003.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0003 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0003 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0003 lpqK7Order9Cert0003_valid x h

def lpqK7Order9Cert0004 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 38,
  edges := [(0, 1), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 3, 3, 3, 3, 3, 2, 1, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 0, 2, 2, 2, 2, 1, 2, 3, 3, 2, 0, 2, 2, 2, 1, 2, 3, 3, 2, 2, 0, 2, 2, 1, 2, 3, 3, 2, 2, 2, 0, 2, 1, 2, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0, 1, 3, 1, 3, 0, 0, 0, 0, 0, 4, 0, 1, 1, 4, 0, 0, 0, 0, 5, 0, 1, 1, 0, 5, 0, 0, 0, 6, 0, 1, 1, 0, 0, 6, 0, 0, 7, 0, 1, 1, 0, 0, 0, 7, 0, 8, 0, 1, 1, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0004_valid : lpqSparseCertificateCheck lpqK7Order9Cert0004 = true := by
  decide +kernel

theorem lpqK7Order9Cert0004_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0004 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0004_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0004.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0004 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0004 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0004 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0004 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0004 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0004 lpqK7Order9Cert0004_semantic_valid) s

theorem lpqK7Order9Cert0004_real_primal_bound (x : Fin lpqK7Order9Cert0004.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0004 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0004 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0004 lpqK7Order9Cert0004_valid x h

def lpqK7Order9Cert0005 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 50,
  edges := [(0, 2), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 0, 1, 1, 1, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 2, 2, 3, 1, 2, 0, 2, 4, 4, 4, 4, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 2, 4, 4, 0, 2, 2, 2, 1, 3, 2, 4, 4, 2, 0, 2, 2, 1, 3, 2, 4, 4, 2, 2, 0, 2, 1, 3, 2, 4, 4, 2, 2, 2, 0],
  parents := [0, 2, 0, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0, 2, 2, 2, 1, 1, 0, 0, 0, 0, 2, 3, 1, 3, 1, 0, 0, 0, 0, 2, 4, 1, 1, 4, 0, 0, 0, 0, 5, 2, 0, 1, 1, 5, 0, 0, 0, 6, 2, 0, 1, 1, 0, 6, 0, 0, 7, 2, 0, 1, 1, 0, 0, 7, 0, 8, 2, 0, 1, 1, 0, 0, 0, 8],
  demands := [(3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(13, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0005_valid : lpqSparseCertificateCheck lpqK7Order9Cert0005 = true := by
  decide +kernel

theorem lpqK7Order9Cert0005_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0005 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0005_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0005.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0005 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0005 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0005 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0005 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0005 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0005 lpqK7Order9Cert0005_semantic_valid) s

theorem lpqK7Order9Cert0005_real_primal_bound (x : Fin lpqK7Order9Cert0005.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0005 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0005 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0005 lpqK7Order9Cert0005_valid x h

def lpqK7Order9Cert0006 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 51,
  edges := [(0, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  sideColors := [0, 1, 1, 0, 0, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 2, 2, 4, 4, 4, 4, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 3, 3, 3, 3, 2, 1, 1, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 3, 2, 2, 0, 2, 2, 2, 4, 1, 3, 2, 2, 2, 0, 2, 2, 4, 1, 3, 2, 2, 2, 2, 0, 2, 4, 1, 3, 2, 2, 2, 2, 2, 0],
  parents := [0, 3, 0, 2, 2, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 1, 2, 3, 2, 2, 2, 1, 1, 1, 1, 2, 3, 3, 3, 1, 1, 1, 1, 1, 2, 4, 4, 1, 4, 1, 1, 1, 1, 2, 5, 3, 1, 1, 5, 1, 1, 1, 2, 6, 3, 1, 1, 1, 6, 1, 1, 2, 7, 3, 1, 1, 1, 1, 7, 1, 2, 8, 3, 1, 1, 1, 1, 1, 8],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0006_valid : lpqSparseCertificateCheck lpqK7Order9Cert0006 = true := by
  decide +kernel

theorem lpqK7Order9Cert0006_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0006 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0006_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0006.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0006 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0006 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0006 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0006 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0006 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0006 lpqK7Order9Cert0006_semantic_valid) s

theorem lpqK7Order9Cert0006_real_primal_bound (x : Fin lpqK7Order9Cert0006.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0006 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0006 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0006 lpqK7Order9Cert0006_valid x h

def lpqK7Order9Cert0007 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 52,
  edges := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0],
  parents := [0, 2, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 0, 1, 1, 1, 1, 3, 3, 0, 3, 0, 1, 1, 1, 1, 4, 4, 0, 0, 4, 1, 1, 1, 1, 2, 5, 1, 1, 1, 5, 1, 1, 1, 2, 6, 1, 1, 1, 1, 6, 1, 1, 2, 7, 1, 1, 1, 1, 1, 7, 1, 2, 8, 1, 1, 1, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0007_valid : lpqSparseCertificateCheck lpqK7Order9Cert0007 = true := by
  decide +kernel

theorem lpqK7Order9Cert0007_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0007 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0007_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0007.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0007 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0007 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0007 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0007 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0007 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0007 lpqK7Order9Cert0007_semantic_valid) s

theorem lpqK7Order9Cert0007_real_primal_bound (x : Fin lpqK7Order9Cert0007.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0007 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0007 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0007 lpqK7Order9Cert0007_valid x h

def lpqK7Order9Cert0008 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 54,
  edges := [(0, 1), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 0, 2, 2, 3, 3, 3, 3, 2, 1, 2, 0, 2, 3, 3, 3, 3, 2, 1, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 1, 2, 3, 3, 3, 2, 0, 2, 2, 1, 2, 3, 3, 3, 2, 2, 0, 2, 1, 2, 3, 3, 3, 2, 2, 2, 0],
  parents := [0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 2, 2, 1, 1, 0, 0, 0, 0, 1, 3, 1, 3, 1, 0, 0, 0, 0, 1, 4, 1, 1, 4, 0, 0, 0, 0, 5, 0, 1, 1, 1, 5, 0, 0, 0, 6, 0, 1, 1, 1, 0, 6, 0, 0, 7, 0, 1, 1, 1, 0, 0, 7, 0, 8, 0, 1, 1, 1, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0008_valid : lpqSparseCertificateCheck lpqK7Order9Cert0008 = true := by
  decide +kernel

theorem lpqK7Order9Cert0008_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0008 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0008_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0008.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0008 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0008 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0008 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0008 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0008 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0008 lpqK7Order9Cert0008_semantic_valid) s

theorem lpqK7Order9Cert0008_real_primal_bound (x : Fin lpqK7Order9Cert0008.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0008 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0008 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0008 lpqK7Order9Cert0008_valid x h

def lpqK7Order9Cert0009 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 61,
  edges := [(0, 2), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 0, 1, 1, 1, 1, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 2, 2, 3, 1, 2, 0, 2, 2, 4, 4, 4, 3, 1, 2, 2, 0, 2, 4, 4, 4, 3, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 2, 4, 4, 4, 0, 2, 2, 1, 3, 2, 4, 4, 4, 2, 0, 2, 1, 3, 2, 4, 4, 4, 2, 2, 0],
  parents := [0, 2, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 1, 1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 0, 0, 0, 2, 3, 1, 3, 1, 1, 0, 0, 0, 2, 4, 1, 1, 4, 1, 0, 0, 0, 2, 5, 1, 1, 1, 5, 0, 0, 0, 6, 2, 0, 1, 1, 1, 6, 0, 0, 7, 2, 0, 1, 1, 1, 0, 7, 0, 8, 2, 0, 1, 1, 1, 0, 0, 8],
  demands := [(3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(29, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0009_valid : lpqSparseCertificateCheck lpqK7Order9Cert0009 = true := by
  decide +kernel

theorem lpqK7Order9Cert0009_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0009 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0009_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0009.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0009 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0009 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0009 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0009 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0009 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0009 lpqK7Order9Cert0009_semantic_valid) s

theorem lpqK7Order9Cert0009_real_primal_bound (x : Fin lpqK7Order9Cert0009.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0009 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0009 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0009 lpqK7Order9Cert0009_valid x h

def lpqK7Order9Cert0010 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 62,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 3, 3, 3, 3, 1, 0, 2, 2, 2, 4, 4, 4, 3, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 4, 4, 2, 2, 0, 2, 2, 1, 3, 4, 4, 2, 2, 2, 0, 2, 1, 3, 4, 4, 2, 2, 2, 2, 0],
  parents := [0, 4, 1, 1, 0, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 0, 0, 0, 4, 2, 2, 1, 1, 1, 0, 0, 0, 4, 3, 1, 3, 1, 1, 0, 0, 0, 4, 4, 1, 1, 4, 0, 0, 0, 0, 5, 5, 1, 1, 0, 5, 0, 0, 0, 6, 4, 1, 1, 0, 0, 6, 0, 0, 7, 4, 1, 1, 0, 0, 0, 7, 0, 8, 4, 1, 1, 0, 0, 0, 0, 8],
  demands := [(2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0010_valid : lpqSparseCertificateCheck lpqK7Order9Cert0010 = true := by
  decide +kernel

theorem lpqK7Order9Cert0010_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0010 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0010_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0010.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0010 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0010 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0010 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0010 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0010 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0010 lpqK7Order9Cert0010_semantic_valid) s

theorem lpqK7Order9Cert0010_real_primal_bound (x : Fin lpqK7Order9Cert0010.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0010 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0010 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0010 lpqK7Order9Cert0010_valid x h

def lpqK7Order9Cert0011 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 63,
  edges := [(0, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 4, 4, 4, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 3, 3, 3, 1, 1, 1, 4, 1, 3, 0, 2, 2, 2, 2, 2, 4, 1, 3, 2, 0, 2, 2, 2, 2, 4, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 6, 0, 1, 1, 1, 2, 2, 2, 2, 1, 6, 1, 1, 1, 1, 1, 1, 2, 6, 2, 1, 1, 1, 2, 2, 2, 2, 3, 6, 3, 1, 1, 1, 1, 1, 2, 4, 6, 1, 4, 1, 1, 1, 1, 2, 5, 6, 1, 1, 5, 1, 1, 1, 2, 6, 6, 1, 1, 1, 6, 1, 1, 2, 7, 7, 1, 1, 1, 1, 7, 1, 2, 8, 8, 1, 1, 1, 1, 1, 8],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0011_valid : lpqSparseCertificateCheck lpqK7Order9Cert0011 = true := by
  decide +kernel

theorem lpqK7Order9Cert0011_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0011 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0011_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0011.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0011 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0011 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0011 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0011 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0011 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0011 lpqK7Order9Cert0011_semantic_valid) s

theorem lpqK7Order9Cert0011_real_primal_bound (x : Fin lpqK7Order9Cert0011.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0011 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0011 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0011 lpqK7Order9Cert0011_valid x h

def lpqK7Order9Cert0012 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 64,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 3, 1, 0, 2, 2, 2, 2, 2, 2, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0],
  parents := [0, 5, 1, 1, 1, 0, 0, 0, 0, 5, 1, 1, 1, 1, 1, 1, 1, 1, 5, 2, 2, 1, 1, 1, 1, 1, 1, 5, 3, 1, 3, 1, 1, 1, 1, 1, 5, 4, 1, 1, 4, 1, 1, 1, 1, 5, 5, 1, 1, 1, 5, 0, 0, 0, 6, 6, 1, 1, 1, 0, 6, 0, 0, 7, 7, 1, 1, 1, 0, 0, 7, 0, 8, 8, 1, 1, 1, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0012_valid : lpqSparseCertificateCheck lpqK7Order9Cert0012 = true := by
  decide +kernel

theorem lpqK7Order9Cert0012_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0012 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0012_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0012.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0012 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0012 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0012 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0012 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0012 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0012 lpqK7Order9Cert0012_semantic_valid) s

theorem lpqK7Order9Cert0012_real_primal_bound (x : Fin lpqK7Order9Cert0012.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0012 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0012 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0012 lpqK7Order9Cert0012_valid x h

def lpqK7Order9Cert0013 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 68,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 6), (1, 7), (1, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 1, 1, 1, 1, 1, 2, 0, 1, 1, 3, 3, 1, 1, 1, 3, 1, 0, 2, 4, 4, 2, 2, 2, 3, 1, 2, 0, 4, 4, 2, 2, 2, 1, 3, 4, 4, 0, 2, 2, 2, 2, 1, 3, 4, 4, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0],
  parents := [0, 6, 1, 1, 0, 0, 0, 0, 0, 6, 1, 1, 1, 0, 0, 1, 1, 1, 6, 2, 2, 1, 0, 0, 1, 1, 1, 6, 3, 1, 3, 0, 0, 1, 1, 1, 4, 6, 1, 1, 4, 0, 0, 0, 0, 5, 6, 1, 1, 0, 5, 0, 0, 0, 6, 6, 1, 1, 0, 0, 6, 0, 0, 7, 7, 1, 1, 0, 0, 0, 7, 0, 8, 8, 1, 1, 0, 0, 0, 0, 8],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0013_valid : lpqSparseCertificateCheck lpqK7Order9Cert0013 = true := by
  decide +kernel

theorem lpqK7Order9Cert0013_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0013 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0013_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0013.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0013 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0013 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0013 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0013 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0013 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0013 lpqK7Order9Cert0013_semantic_valid) s

theorem lpqK7Order9Cert0013_real_primal_bound (x : Fin lpqK7Order9Cert0013.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0013 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0013 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0013 lpqK7Order9Cert0013_valid x h

def lpqK7Order9Cert0014 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 69,
  edges := [(0, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 4, 4, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 3, 3, 1, 1, 1, 1, 4, 1, 3, 0, 2, 2, 2, 2, 2, 4, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 5, 0, 1, 1, 2, 2, 2, 2, 2, 1, 5, 1, 1, 1, 1, 1, 1, 2, 5, 2, 1, 1, 2, 2, 2, 2, 2, 3, 5, 3, 1, 1, 1, 1, 1, 2, 4, 5, 1, 4, 1, 1, 1, 1, 2, 5, 5, 1, 1, 5, 1, 1, 1, 2, 6, 6, 1, 1, 1, 6, 1, 1, 2, 7, 7, 1, 1, 1, 1, 7, 1, 2, 8, 8, 1, 1, 1, 1, 1, 8],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0014_valid : lpqSparseCertificateCheck lpqK7Order9Cert0014 = true := by
  decide +kernel

theorem lpqK7Order9Cert0014_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0014 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0014_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0014.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0014 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0014 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0014 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0014 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0014 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0014 lpqK7Order9Cert0014_semantic_valid) s

theorem lpqK7Order9Cert0014_real_primal_bound (x : Fin lpqK7Order9Cert0014.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0014 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0014 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0014 lpqK7Order9Cert0014_valid x h

def lpqK7Order9Cert0015 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 70,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 3, 1, 0, 2, 2, 2, 2, 2, 2, 3, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0],
  parents := [0, 4, 1, 1, 0, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 1, 1, 1, 4, 2, 2, 1, 1, 1, 1, 1, 1, 4, 3, 1, 3, 1, 1, 1, 1, 1, 4, 4, 1, 1, 4, 0, 0, 0, 0, 5, 5, 1, 1, 0, 5, 0, 0, 0, 6, 6, 1, 1, 0, 0, 6, 0, 0, 7, 7, 1, 1, 0, 0, 0, 7, 0, 8, 8, 1, 1, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0015_valid : lpqSparseCertificateCheck lpqK7Order9Cert0015 = true := by
  decide +kernel

theorem lpqK7Order9Cert0015_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0015 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0015_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0015.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0015 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0015 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0015 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0015 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0015 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0015 lpqK7Order9Cert0015_semantic_valid) s

theorem lpqK7Order9Cert0015_real_primal_bound (x : Fin lpqK7Order9Cert0015.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0015 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0015 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0015 lpqK7Order9Cert0015_valid x h

def lpqK7Order9Cert0016 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 72,
  edges := [(0, 3), (1, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 2, 2, 2, 2, 2, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 2, 4, 0, 3, 3, 3, 3, 3, 3, 1, 1, 4, 2, 2, 2, 2, 2, 3, 2, 2, 4, 2, 2, 2, 2, 2, 3, 2, 4, 3, 3, 3, 3, 3, 3, 3, 2, 4, 4, 4, 2, 2, 2, 2, 3, 2, 5, 5, 2, 5, 2, 2, 2, 3, 2, 6, 6, 2, 2, 6, 2, 2, 3, 2, 7, 7, 2, 2, 2, 7, 2, 3, 2, 8, 8, 2, 2, 2, 2, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0016_valid : lpqSparseCertificateCheck lpqK7Order9Cert0016 = true := by
  decide +kernel

theorem lpqK7Order9Cert0016_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0016 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0016_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0016.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0016 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0016 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0016 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0016 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0016 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0016 lpqK7Order9Cert0016_semantic_valid) s

theorem lpqK7Order9Cert0016_real_primal_bound (x : Fin lpqK7Order9Cert0016.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0016 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0016 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0016 lpqK7Order9Cert0016_valid x h

def lpqK7Order9Cert0017 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 73,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 1, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 1, 1, 1, 1, 1, 3, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 2, 2, 2, 2, 2, 1, 2, 1, 2, 0, 2, 2, 2, 2, 1, 2, 1, 2, 2, 0, 2, 2, 2, 1, 2, 1, 2, 2, 2, 0, 2, 2, 1, 2, 1, 2, 2, 2, 2, 0, 2, 1, 2, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 2, 3, 0, 0, 0, 0, 0, 0, 3, 1, 1, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 0, 0, 0, 0, 0, 4, 2, 4, 0, 4, 0, 0, 0, 0, 5, 2, 5, 0, 0, 5, 0, 0, 0, 6, 2, 6, 0, 0, 0, 6, 0, 0, 7, 2, 7, 0, 0, 0, 0, 7, 0, 8, 2, 8, 0, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0017_valid : lpqSparseCertificateCheck lpqK7Order9Cert0017 = true := by
  decide +kernel

theorem lpqK7Order9Cert0017_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0017 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0017_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0017.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0017 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0017 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0017 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0017 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0017 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0017 lpqK7Order9Cert0017_semantic_valid) s

theorem lpqK7Order9Cert0017_real_primal_bound (x : Fin lpqK7Order9Cert0017.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0017 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0017 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0017 lpqK7Order9Cert0017_valid x h

def lpqK7Order9Cert0018 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 74,
  edges := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0],
  parents := [0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, 0, 0, 0, 4, 4, 0, 0, 4, 0, 0, 0, 0, 5, 5, 0, 0, 0, 5, 0, 0, 0, 6, 6, 0, 0, 0, 0, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 8, 8, 0, 0, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0018_valid : lpqSparseCertificateCheck lpqK7Order9Cert0018 = true := by
  decide +kernel

theorem lpqK7Order9Cert0018_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0018 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0018_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0018.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0018 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0018 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0018 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0018 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0018 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0018 lpqK7Order9Cert0018_semantic_valid) s

theorem lpqK7Order9Cert0018_real_primal_bound (x : Fin lpqK7Order9Cert0018.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0018 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0018 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0018 lpqK7Order9Cert0018_valid x h

def lpqK7Order9Cert0019 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 87,
  edges := [(0, 3), (1, 2), (2, 4), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 2, 3, 3, 3, 3, 4, 0, 1, 3, 2, 3, 3, 3, 3, 3, 1, 0, 2, 1, 2, 2, 2, 2, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 3, 3, 2, 2, 1, 0, 2, 2, 2, 3, 3, 2, 2, 1, 2, 0, 2, 2, 3, 3, 2, 2, 1, 2, 2, 0, 2, 3, 3, 2, 2, 1, 2, 2, 2, 0],
  parents := [0, 2, 4, 0, 3, 4, 4, 4, 4, 3, 1, 1, 4, 2, 4, 4, 4, 4, 3, 2, 2, 4, 2, 4, 4, 4, 4, 3, 2, 4, 3, 3, 4, 4, 4, 4, 3, 2, 4, 4, 4, 4, 4, 4, 4, 3, 2, 4, 4, 5, 5, 4, 4, 4, 3, 2, 4, 4, 6, 4, 6, 4, 4, 3, 2, 4, 4, 7, 4, 4, 7, 4, 3, 2, 4, 4, 8, 4, 4, 4, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0019_valid : lpqSparseCertificateCheck lpqK7Order9Cert0019 = true := by
  decide +kernel

theorem lpqK7Order9Cert0019_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0019 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0019_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0019.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0019 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0019 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0019 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0019 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0019 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0019 lpqK7Order9Cert0019_semantic_valid) s

theorem lpqK7Order9Cert0019_real_primal_bound (x : Fin lpqK7Order9Cert0019.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0019 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0019 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0019 lpqK7Order9Cert0019_valid x h

def lpqK7Order9Cert0020 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 96,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 3, 3, 3, 3, 3, 0, 3, 1, 2, 4, 4, 4, 4, 2, 3, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 3, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 2, 3, 4, 1, 3, 2, 0, 2, 2, 2, 3, 4, 1, 3, 2, 2, 0, 2, 2, 3, 4, 1, 3, 2, 2, 2, 0, 2, 3, 4, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 3, 4, 4, 0, 2, 2, 2, 2, 4, 1, 4, 1, 3, 2, 2, 2, 2, 4, 3, 2, 4, 2, 2, 2, 2, 2, 4, 3, 4, 3, 3, 2, 2, 2, 2, 4, 3, 4, 4, 4, 2, 2, 2, 2, 4, 3, 5, 4, 2, 5, 2, 2, 2, 4, 3, 6, 4, 2, 2, 6, 2, 2, 4, 3, 7, 4, 2, 2, 2, 7, 2, 4, 3, 8, 4, 2, 2, 2, 2, 8],
  demands := [(1, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0020_valid : lpqSparseCertificateCheck lpqK7Order9Cert0020 = true := by
  decide +kernel

theorem lpqK7Order9Cert0020_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0020 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0020_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0020.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0020 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0020 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0020 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0020 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0020 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0020 lpqK7Order9Cert0020_semantic_valid) s

theorem lpqK7Order9Cert0020_real_primal_bound (x : Fin lpqK7Order9Cert0020.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0020 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0020 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0020 lpqK7Order9Cert0020_valid x h

def lpqK7Order9Cert0021 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 97,
  edges := [(0, 4), (1, 3), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 5, 5, 5, 5, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 1, 1, 3, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 4, 4, 4, 4, 5, 1, 3, 2, 4, 0, 2, 2, 2, 5, 1, 3, 2, 4, 2, 0, 2, 2, 5, 1, 3, 2, 4, 2, 2, 0, 2, 5, 1, 3, 2, 4, 2, 2, 2, 0],
  parents := [0, 3, 4, 2, 0, 1, 1, 1, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 4, 3, 2, 2, 2, 1, 1, 1, 1, 4, 3, 3, 3, 2, 1, 1, 1, 1, 4, 3, 4, 2, 4, 1, 1, 1, 1, 4, 5, 3, 1, 2, 5, 1, 1, 1, 4, 6, 3, 1, 2, 1, 6, 1, 1, 4, 7, 3, 1, 2, 1, 1, 7, 1, 4, 8, 3, 1, 2, 1, 1, 1, 8],
  demands := [(0, 1), (4, 5), (4, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(241, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0021_valid : lpqSparseCertificateCheck lpqK7Order9Cert0021 = true := by
  decide +kernel

theorem lpqK7Order9Cert0021_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0021 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0021_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0021.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0021 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0021 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0021 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0021 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0021 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0021 lpqK7Order9Cert0021_semantic_valid) s

theorem lpqK7Order9Cert0021_real_primal_bound (x : Fin lpqK7Order9Cert0021.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0021 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0021 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0021 lpqK7Order9Cert0021_valid x h

def lpqK7Order9Cert0022 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 98,
  edges := [(0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 3, 3, 3, 3, 2, 0, 1, 2, 1, 3, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 2, 2, 2, 2, 3, 3, 2, 1, 2, 0, 2, 2, 2, 3, 3, 2, 1, 2, 2, 0, 2, 2, 3, 3, 2, 1, 2, 2, 2, 0, 2, 3, 3, 2, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 1, 4, 0, 3, 3, 3, 3, 4, 1, 1, 2, 1, 3, 3, 3, 3, 4, 2, 2, 2, 1, 3, 3, 3, 3, 4, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 1, 4, 4, 3, 3, 3, 3, 4, 2, 3, 5, 3, 5, 3, 3, 3, 4, 2, 3, 6, 3, 3, 6, 3, 3, 4, 2, 3, 7, 3, 3, 3, 7, 3, 4, 2, 3, 8, 3, 3, 3, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0022_valid : lpqSparseCertificateCheck lpqK7Order9Cert0022 = true := by
  decide +kernel

theorem lpqK7Order9Cert0022_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0022 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0022_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0022.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0022 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0022 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0022 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0022 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0022 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0022 lpqK7Order9Cert0022_semantic_valid) s

theorem lpqK7Order9Cert0022_real_primal_bound (x : Fin lpqK7Order9Cert0022.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0022 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0022 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0022 lpqK7Order9Cert0022_valid x h

def lpqK7Order9Cert0023 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 120,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (3, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 5, 2, 4, 1, 3, 4, 4, 4, 5, 0, 3, 1, 4, 2, 3, 3, 3, 2, 3, 0, 2, 1, 1, 2, 2, 2, 4, 1, 2, 0, 3, 1, 2, 2, 2, 1, 4, 1, 3, 0, 2, 3, 3, 3, 3, 2, 1, 1, 2, 0, 1, 1, 1, 4, 3, 2, 2, 3, 1, 0, 2, 2, 4, 3, 2, 2, 3, 1, 2, 0, 2, 4, 3, 2, 2, 3, 1, 2, 2, 0],
  parents := [0, 3, 4, 5, 0, 2, 5, 5, 5, 4, 1, 5, 1, 2, 3, 5, 5, 5, 4, 3, 2, 5, 2, 2, 5, 5, 5, 4, 3, 5, 3, 2, 3, 5, 5, 5, 4, 3, 4, 5, 4, 2, 5, 5, 5, 4, 3, 5, 5, 2, 5, 5, 5, 5, 4, 3, 5, 5, 2, 6, 6, 5, 5, 4, 3, 5, 5, 2, 7, 5, 7, 5, 4, 3, 5, 5, 2, 8, 5, 5, 8],
  demands := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(245, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0023_valid : lpqSparseCertificateCheck lpqK7Order9Cert0023 = true := by
  decide +kernel

theorem lpqK7Order9Cert0023_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0023 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0023_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0023.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0023 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0023 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0023 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0023 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0023 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0023 lpqK7Order9Cert0023_semantic_valid) s

theorem lpqK7Order9Cert0023_real_primal_bound (x : Fin lpqK7Order9Cert0023.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0023 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0023 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0023 lpqK7Order9Cert0023_valid x h

def lpqK7Order9Cert0024 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 122,
  edges := [(0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 1, 1, 3, 3, 3, 4, 0, 1, 2, 3, 3, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 3, 2, 1, 0, 2, 2, 2, 2, 1, 3, 2, 1, 2, 0, 2, 2, 2, 3, 3, 2, 1, 2, 2, 0, 2, 2, 3, 3, 2, 1, 2, 2, 2, 0, 2, 3, 3, 2, 1, 2, 2, 2, 2, 0],
  parents := [0, 2, 3, 4, 0, 0, 3, 3, 3, 4, 1, 1, 2, 3, 3, 3, 3, 3, 4, 2, 2, 2, 3, 3, 3, 3, 3, 4, 2, 3, 3, 3, 3, 3, 3, 3, 4, 2, 3, 4, 4, 0, 3, 3, 3, 5, 2, 3, 5, 0, 5, 3, 3, 3, 4, 2, 3, 6, 3, 3, 6, 3, 3, 4, 2, 3, 7, 3, 3, 3, 7, 3, 4, 2, 3, 8, 3, 3, 3, 3, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0024_valid : lpqSparseCertificateCheck lpqK7Order9Cert0024 = true := by
  decide +kernel

theorem lpqK7Order9Cert0024_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0024 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0024_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0024.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0024 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0024 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0024 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0024 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0024 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0024 lpqK7Order9Cert0024_semantic_valid) s

theorem lpqK7Order9Cert0024_real_primal_bound (x : Fin lpqK7Order9Cert0024.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0024 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0024 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0024 lpqK7Order9Cert0024_valid x h

def lpqK7Order9Cert0025 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 127,
  edges := [(0, 2), (1, 3), (1, 4), (1, 5), (2, 3), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 1, 2, 4, 4, 3, 3, 3, 3, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 0, 1, 3, 3, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 4, 1, 3, 2, 0, 2, 3, 3, 3, 4, 1, 3, 2, 2, 0, 3, 3, 3, 3, 2, 2, 1, 3, 3, 0, 2, 2, 3, 2, 2, 1, 3, 3, 2, 0, 2, 3, 2, 2, 1, 3, 3, 2, 2, 0],
  parents := [0, 3, 0, 2, 1, 1, 3, 3, 3, 2, 1, 3, 1, 1, 1, 3, 3, 3, 2, 3, 2, 2, 1, 1, 3, 3, 3, 2, 3, 3, 3, 1, 1, 3, 3, 3, 2, 4, 3, 1, 4, 1, 3, 3, 3, 2, 5, 3, 1, 1, 5, 3, 3, 3, 2, 3, 3, 6, 1, 1, 6, 3, 3, 2, 3, 3, 7, 1, 1, 3, 7, 3, 2, 3, 3, 8, 1, 1, 3, 3, 8],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0025_valid : lpqSparseCertificateCheck lpqK7Order9Cert0025 = true := by
  decide +kernel

theorem lpqK7Order9Cert0025_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0025 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0025_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0025.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0025 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0025 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0025 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0025 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0025 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0025 lpqK7Order9Cert0025_semantic_valid) s

theorem lpqK7Order9Cert0025_real_primal_bound (x : Fin lpqK7Order9Cert0025.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0025 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0025 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0025 lpqK7Order9Cert0025_valid x h

def lpqK7Order9Cert0026 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 132,
  edges := [(0, 3), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 1, 3, 3, 3, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 2, 2, 3, 3, 1, 2, 0, 2, 4, 4, 4, 3, 3, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 4, 4, 0, 2, 2, 3, 1, 3, 2, 4, 4, 2, 0, 2, 3, 1, 3, 2, 4, 4, 2, 2, 0],
  parents := [0, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 1, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 1, 3, 3, 4, 2, 4, 2, 1, 1, 1, 3, 3, 5, 2, 2, 5, 1, 1, 1, 3, 6, 3, 1, 2, 2, 6, 1, 1, 3, 7, 3, 1, 2, 2, 1, 7, 1, 3, 8, 3, 1, 2, 2, 1, 1, 8],
  demands := [(4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0026_valid : lpqSparseCertificateCheck lpqK7Order9Cert0026 = true := by
  decide +kernel

theorem lpqK7Order9Cert0026_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0026 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0026_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0026.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0026 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0026 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0026 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0026 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0026 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0026 lpqK7Order9Cert0026_semantic_valid) s

theorem lpqK7Order9Cert0026_real_primal_bound (x : Fin lpqK7Order9Cert0026.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0026 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0026 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0026 lpqK7Order9Cert0026_valid x h

def lpqK7Order9Cert0027 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 133,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 4, 4, 4, 3, 0, 4, 3, 1, 2, 5, 5, 5, 3, 4, 0, 1, 3, 2, 1, 1, 1, 2, 3, 1, 0, 2, 1, 2, 2, 2, 2, 1, 3, 2, 0, 1, 4, 4, 4, 1, 2, 2, 1, 1, 0, 3, 3, 3, 4, 5, 1, 2, 4, 3, 0, 2, 2, 4, 5, 1, 2, 4, 3, 2, 0, 2, 4, 5, 1, 2, 4, 3, 2, 2, 0],
  parents := [0, 4, 3, 5, 5, 0, 2, 2, 2, 5, 1, 3, 5, 1, 4, 2, 2, 2, 5, 4, 2, 2, 5, 3, 2, 2, 2, 5, 4, 3, 3, 5, 3, 2, 2, 2, 5, 4, 3, 5, 4, 4, 2, 2, 2, 5, 4, 3, 5, 5, 5, 2, 2, 2, 5, 4, 6, 2, 5, 3, 6, 2, 2, 5, 4, 7, 2, 5, 3, 2, 7, 2, 5, 4, 8, 2, 5, 3, 2, 2, 8],
  demands := [(0, 6), (0, 7), (0, 8), (1, 2), (4, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(226, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0027_valid : lpqSparseCertificateCheck lpqK7Order9Cert0027 = true := by
  decide +kernel

theorem lpqK7Order9Cert0027_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0027 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0027_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0027.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0027 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0027 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0027 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0027 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0027 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0027 lpqK7Order9Cert0027_semantic_valid) s

theorem lpqK7Order9Cert0027_real_primal_bound (x : Fin lpqK7Order9Cert0027.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0027 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0027 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0027 lpqK7Order9Cert0027_valid x h

def lpqK7Order9Cert0028 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 134,
  edges := [(0, 5), (1, 4), (2, 3), (2, 5), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 4, 4, 4, 3, 0, 3, 2, 1, 2, 3, 3, 3, 2, 3, 0, 1, 2, 1, 2, 2, 2, 3, 2, 1, 0, 1, 2, 1, 1, 1, 2, 1, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 3, 3, 3, 4, 3, 2, 1, 2, 3, 0, 2, 2, 4, 3, 2, 1, 2, 3, 2, 0, 2, 4, 3, 2, 1, 2, 3, 2, 2, 0],
  parents := [0, 4, 5, 2, 5, 0, 3, 3, 3, 5, 1, 3, 4, 1, 4, 3, 3, 3, 5, 4, 2, 2, 3, 2, 3, 3, 3, 5, 4, 3, 3, 3, 2, 3, 3, 3, 5, 4, 3, 4, 4, 4, 3, 3, 3, 5, 4, 5, 2, 5, 5, 3, 3, 3, 5, 4, 3, 6, 3, 2, 6, 3, 3, 5, 4, 3, 7, 3, 2, 3, 7, 3, 5, 4, 3, 8, 3, 2, 3, 3, 8],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0028_valid : lpqSparseCertificateCheck lpqK7Order9Cert0028 = true := by
  decide +kernel

theorem lpqK7Order9Cert0028_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0028 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0028_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0028.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0028 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0028 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0028 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0028 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0028 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0028 lpqK7Order9Cert0028_semantic_valid) s

theorem lpqK7Order9Cert0028_real_primal_bound (x : Fin lpqK7Order9Cert0028.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0028 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0028 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0028 lpqK7Order9Cert0028_valid x h

def lpqK7Order9Cert0029 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 135,
  edges := [(0, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 1, 3, 3, 5, 5, 5, 4, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 3, 1, 0, 2, 2, 4, 4, 4, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 5, 1, 3, 4, 2, 2, 0, 2, 2, 5, 1, 3, 4, 2, 2, 2, 0, 2, 5, 1, 3, 4, 2, 2, 2, 2, 0],
  parents := [0, 4, 3, 0, 2, 2, 1, 1, 1, 3, 1, 4, 2, 1, 1, 1, 1, 1, 3, 4, 2, 2, 2, 2, 1, 1, 1, 3, 4, 3, 3, 2, 2, 1, 1, 1, 3, 4, 4, 2, 4, 1, 1, 1, 1, 3, 5, 5, 2, 1, 5, 1, 1, 1, 3, 6, 4, 2, 1, 1, 6, 1, 1, 3, 7, 4, 2, 1, 1, 1, 7, 1, 3, 8, 4, 2, 1, 1, 1, 1, 8],
  demands := [(0, 1), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0029_valid : lpqSparseCertificateCheck lpqK7Order9Cert0029 = true := by
  decide +kernel

theorem lpqK7Order9Cert0029_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0029 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0029_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0029.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0029 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0029 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0029 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0029 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0029 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0029 lpqK7Order9Cert0029_semantic_valid) s

theorem lpqK7Order9Cert0029_real_primal_bound (x : Fin lpqK7Order9Cert0029.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0029 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0029 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0029 lpqK7Order9Cert0029_valid x h

def lpqK7Order9Cert0030 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 136,
  edges := [(0, 3), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 1, 3, 3, 3, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 3, 3, 0, 1, 1, 2, 2, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 3, 4, 4, 1, 4, 1, 2, 2, 2, 3, 5, 5, 1, 1, 5, 2, 2, 2, 3, 3, 6, 2, 2, 2, 6, 2, 2, 3, 3, 7, 2, 2, 2, 2, 7, 2, 3, 3, 8, 2, 2, 2, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0030_valid : lpqSparseCertificateCheck lpqK7Order9Cert0030 = true := by
  decide +kernel

theorem lpqK7Order9Cert0030_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0030 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0030_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0030.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0030 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0030 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0030 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0030 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0030 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0030 lpqK7Order9Cert0030_semantic_valid) s

theorem lpqK7Order9Cert0030_real_primal_bound (x : Fin lpqK7Order9Cert0030.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0030 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0030 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0030 lpqK7Order9Cert0030_valid x h

def lpqK7Order9Cert0031 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 143,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 4, 4, 1, 1, 1, 3, 0, 1, 2, 1, 1, 4, 4, 4, 2, 1, 0, 1, 2, 2, 3, 3, 3, 1, 2, 1, 0, 3, 3, 2, 2, 2, 4, 1, 2, 3, 0, 2, 5, 5, 5, 4, 1, 2, 3, 2, 0, 5, 5, 5, 1, 4, 3, 2, 5, 5, 0, 2, 2, 1, 4, 3, 2, 5, 5, 2, 0, 2, 1, 4, 3, 2, 5, 5, 2, 2, 0],
  parents := [0, 2, 3, 0, 1, 1, 0, 0, 0, 3, 1, 1, 2, 1, 1, 0, 0, 0, 3, 2, 2, 2, 1, 1, 0, 0, 0, 3, 2, 3, 3, 1, 1, 0, 0, 0, 3, 4, 1, 2, 4, 1, 0, 0, 0, 3, 5, 1, 2, 1, 5, 0, 0, 0, 6, 2, 3, 0, 1, 1, 6, 0, 0, 7, 2, 3, 0, 1, 1, 0, 7, 0, 8, 2, 3, 0, 1, 1, 0, 0, 8],
  demands := [(0, 4), (0, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(25, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0031_valid : lpqSparseCertificateCheck lpqK7Order9Cert0031 = true := by
  decide +kernel

theorem lpqK7Order9Cert0031_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0031 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0031_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0031.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0031 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0031 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0031 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0031 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0031 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0031 lpqK7Order9Cert0031_semantic_valid) s

theorem lpqK7Order9Cert0031_real_primal_bound (x : Fin lpqK7Order9Cert0031.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0031 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0031 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0031 lpqK7Order9Cert0031_valid x h

def lpqK7Order9Cert0032 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 147,
  edges := [(0, 1), (0, 3), (1, 2), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 1, 2, 2, 3, 3, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 3, 3, 3, 2, 3, 2, 1, 2, 0, 3, 3, 3, 3, 2, 1, 2, 3, 3, 0, 2, 2, 3, 2, 1, 2, 3, 3, 2, 0, 2, 3, 2, 1, 2, 3, 3, 2, 2, 0],
  parents := [0, 0, 1, 0, 3, 3, 2, 2, 2, 1, 1, 1, 0, 3, 3, 2, 2, 2, 1, 2, 2, 2, 3, 3, 2, 2, 2, 3, 0, 3, 3, 3, 3, 2, 2, 2, 3, 0, 3, 4, 4, 3, 2, 2, 2, 3, 0, 3, 5, 3, 5, 2, 2, 2, 1, 2, 6, 2, 3, 3, 6, 2, 2, 1, 2, 7, 2, 3, 3, 2, 7, 2, 1, 2, 8, 2, 3, 3, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0032_valid : lpqSparseCertificateCheck lpqK7Order9Cert0032 = true := by
  decide +kernel

theorem lpqK7Order9Cert0032_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0032 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0032_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0032.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0032 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0032 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0032 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0032 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0032 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0032 lpqK7Order9Cert0032_semantic_valid) s

theorem lpqK7Order9Cert0032_real_primal_bound (x : Fin lpqK7Order9Cert0032.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0032 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0032 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0032 lpqK7Order9Cert0032_valid x h

def lpqK7Order9Cert0033 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 158,
  edges := [(0, 3), (1, 2), (1, 7), (1, 8), (2, 4), (3, 4), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 2, 3, 3, 5, 5, 4, 0, 1, 3, 2, 3, 3, 1, 1, 3, 1, 0, 2, 1, 2, 2, 2, 2, 1, 3, 2, 0, 1, 2, 2, 4, 4, 2, 2, 1, 1, 0, 1, 1, 3, 3, 3, 3, 2, 2, 1, 0, 2, 4, 4, 3, 3, 2, 2, 1, 2, 0, 4, 4, 5, 1, 2, 4, 3, 4, 4, 0, 2, 5, 1, 2, 4, 3, 4, 4, 2, 0],
  parents := [0, 2, 4, 0, 3, 4, 4, 1, 1, 3, 1, 1, 4, 2, 4, 4, 1, 1, 3, 2, 2, 4, 2, 4, 4, 1, 1, 3, 2, 4, 3, 3, 4, 4, 1, 1, 3, 2, 4, 4, 4, 4, 4, 1, 1, 3, 2, 4, 4, 5, 5, 4, 1, 1, 3, 2, 4, 4, 6, 4, 6, 1, 1, 3, 7, 1, 4, 2, 4, 4, 7, 1, 3, 8, 1, 4, 2, 4, 4, 1, 8],
  demands := [(0, 1), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(193, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0033_valid : lpqSparseCertificateCheck lpqK7Order9Cert0033 = true := by
  decide +kernel

theorem lpqK7Order9Cert0033_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0033 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0033_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0033.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0033 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0033 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0033 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0033 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0033 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0033 lpqK7Order9Cert0033_semantic_valid) s

theorem lpqK7Order9Cert0033_real_primal_bound (x : Fin lpqK7Order9Cert0033.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0033 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0033 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0033 lpqK7Order9Cert0033_valid x h

def lpqK7Order9Cert0034 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 160,
  edges := [(0, 3), (1, 2), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 4, 1, 2, 3, 3, 3, 3, 5, 0, 1, 4, 3, 4, 4, 2, 2, 4, 1, 0, 3, 2, 3, 3, 1, 1, 1, 4, 3, 0, 1, 2, 2, 2, 2, 2, 3, 2, 1, 0, 1, 1, 1, 1, 3, 4, 3, 2, 1, 0, 2, 2, 2, 3, 4, 3, 2, 1, 2, 0, 2, 2, 3, 2, 1, 2, 1, 2, 2, 0, 2, 3, 2, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 2, 7, 0, 3, 4, 4, 4, 4, 3, 1, 1, 4, 7, 4, 4, 2, 2, 3, 2, 2, 4, 7, 4, 4, 2, 2, 3, 2, 7, 3, 3, 4, 4, 4, 4, 3, 2, 7, 4, 4, 4, 4, 4, 4, 3, 2, 7, 4, 5, 5, 4, 4, 4, 3, 2, 7, 4, 6, 4, 6, 4, 4, 3, 2, 7, 4, 7, 4, 4, 7, 2, 3, 2, 8, 4, 8, 4, 4, 2, 8],
  demands := [(0, 2), (1, 3), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0034_valid : lpqSparseCertificateCheck lpqK7Order9Cert0034 = true := by
  decide +kernel

theorem lpqK7Order9Cert0034_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0034 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0034_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0034.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0034 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0034 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0034 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0034 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0034 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0034 lpqK7Order9Cert0034_semantic_valid) s

theorem lpqK7Order9Cert0034_real_primal_bound (x : Fin lpqK7Order9Cert0034.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0034 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0034 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0034 lpqK7Order9Cert0034_valid x h

def lpqK7Order9Cert0035 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 162,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 3, 1, 1, 1, 4, 0, 1, 2, 3, 3, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 3, 3, 2, 1, 0, 2, 2, 2, 2, 3, 3, 2, 1, 2, 0, 2, 2, 2, 1, 3, 2, 1, 2, 2, 0, 2, 2, 1, 3, 2, 1, 2, 2, 2, 0, 2, 1, 3, 2, 1, 2, 2, 2, 2, 0],
  parents := [0, 2, 3, 6, 3, 3, 0, 0, 0, 6, 1, 1, 2, 3, 3, 3, 3, 3, 6, 2, 2, 2, 3, 3, 3, 3, 3, 6, 2, 3, 3, 3, 3, 3, 3, 3, 6, 2, 3, 4, 4, 3, 3, 3, 3, 6, 2, 3, 5, 3, 5, 3, 3, 3, 6, 2, 3, 6, 3, 3, 6, 0, 0, 7, 2, 3, 7, 3, 3, 0, 7, 0, 8, 2, 3, 8, 3, 3, 0, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0035_valid : lpqSparseCertificateCheck lpqK7Order9Cert0035 = true := by
  decide +kernel

theorem lpqK7Order9Cert0035_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0035 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0035_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0035.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0035 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0035 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0035 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0035 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0035 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0035 lpqK7Order9Cert0035_semantic_valid) s

theorem lpqK7Order9Cert0035_real_primal_bound (x : Fin lpqK7Order9Cert0035.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0035 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0035 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0035 lpqK7Order9Cert0035_valid x h

def lpqK7Order9Cert0036 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 163,
  edges := [(0, 2), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (3, 4), (3, 5)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 2, 3, 3, 4, 4, 4, 3, 0, 2, 1, 2, 2, 1, 1, 1, 1, 2, 0, 1, 2, 2, 3, 3, 3, 2, 1, 1, 0, 1, 1, 2, 2, 2, 3, 2, 2, 1, 0, 2, 3, 3, 3, 3, 2, 2, 1, 2, 0, 3, 3, 3, 4, 1, 3, 2, 3, 3, 0, 2, 2, 4, 1, 3, 2, 3, 3, 2, 0, 2, 4, 1, 3, 2, 3, 3, 2, 2, 0],
  parents := [0, 3, 0, 2, 3, 3, 1, 1, 1, 2, 1, 3, 1, 3, 3, 1, 1, 1, 2, 3, 2, 2, 3, 3, 1, 1, 1, 2, 3, 3, 3, 3, 3, 1, 1, 1, 2, 3, 3, 4, 4, 3, 1, 1, 1, 2, 3, 3, 5, 3, 5, 1, 1, 1, 2, 6, 3, 1, 3, 3, 6, 1, 1, 2, 7, 3, 1, 3, 3, 1, 7, 1, 2, 8, 3, 1, 3, 3, 1, 1, 8],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0036_valid : lpqSparseCertificateCheck lpqK7Order9Cert0036 = true := by
  decide +kernel

theorem lpqK7Order9Cert0036_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0036 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0036_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0036.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0036 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0036 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0036 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0036 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0036 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0036 lpqK7Order9Cert0036_semantic_valid) s

theorem lpqK7Order9Cert0036_real_primal_bound (x : Fin lpqK7Order9Cert0036.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0036 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0036 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0036 lpqK7Order9Cert0036_valid x h

def lpqK7Order9Cert0037 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 167,
  edges := [(0, 4), (1, 2), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 3, 3, 3, 3, 3, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 3, 3, 1, 1, 2, 1, 2, 0, 1, 1, 1, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 2, 3, 2, 3, 1, 2, 0, 2, 4, 4, 3, 2, 3, 1, 2, 2, 0, 4, 4, 3, 2, 1, 3, 2, 4, 4, 0, 2, 3, 2, 1, 3, 2, 4, 4, 2, 0],
  parents := [0, 2, 4, 4, 0, 3, 3, 2, 2, 4, 1, 1, 1, 2, 3, 3, 2, 2, 4, 2, 2, 1, 2, 3, 3, 2, 2, 4, 3, 1, 3, 3, 3, 3, 2, 2, 4, 2, 4, 4, 4, 3, 3, 2, 2, 4, 3, 1, 5, 3, 5, 3, 2, 2, 4, 3, 1, 6, 3, 3, 6, 2, 2, 4, 2, 7, 1, 2, 3, 3, 7, 2, 4, 2, 8, 1, 2, 3, 3, 2, 8],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0037_valid : lpqSparseCertificateCheck lpqK7Order9Cert0037 = true := by
  decide +kernel

theorem lpqK7Order9Cert0037_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0037 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0037_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0037.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0037 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0037 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0037 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0037 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0037 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0037 lpqK7Order9Cert0037_semantic_valid) s

theorem lpqK7Order9Cert0037_real_primal_bound (x : Fin lpqK7Order9Cert0037.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0037 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0037 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0037 lpqK7Order9Cert0037_valid x h

def lpqK7Order9Cert0038 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 168,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 3, 3, 3, 3, 3, 0, 3, 1, 2, 4, 4, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 3, 3, 1, 1, 1, 2, 1, 1, 0, 2, 2, 2, 2, 3, 4, 1, 3, 2, 0, 2, 2, 2, 3, 4, 1, 3, 2, 2, 0, 2, 2, 3, 2, 1, 1, 2, 2, 2, 0, 2, 3, 2, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 3, 4, 4, 0, 2, 2, 2, 2, 4, 1, 4, 1, 3, 2, 2, 3, 3, 4, 3, 2, 4, 2, 2, 2, 2, 2, 4, 3, 4, 3, 3, 2, 2, 3, 3, 4, 3, 4, 4, 4, 2, 2, 2, 2, 4, 3, 5, 4, 2, 5, 2, 2, 2, 4, 3, 6, 4, 2, 2, 6, 2, 2, 4, 3, 7, 7, 2, 2, 2, 7, 2, 4, 3, 8, 8, 2, 2, 2, 2, 8],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0038_valid : lpqSparseCertificateCheck lpqK7Order9Cert0038 = true := by
  decide +kernel

theorem lpqK7Order9Cert0038_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0038 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0038_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0038.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0038 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0038 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0038 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0038 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0038 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0038 lpqK7Order9Cert0038_semantic_valid) s

theorem lpqK7Order9Cert0038_real_primal_bound (x : Fin lpqK7Order9Cert0038.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0038 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0038 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0038 lpqK7Order9Cert0038_valid x h

def lpqK7Order9Cert0039 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 169,
  edges := [(0, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 1, 5, 5, 3, 3, 3, 4, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 1, 3, 3, 1, 1, 1, 1, 3, 1, 0, 4, 4, 2, 2, 2, 5, 1, 3, 4, 0, 2, 2, 2, 2, 5, 1, 3, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 6, 3, 0, 1, 1, 2, 2, 2, 3, 1, 6, 2, 1, 1, 1, 1, 1, 3, 6, 2, 2, 1, 1, 2, 2, 2, 3, 6, 3, 3, 1, 1, 2, 2, 2, 3, 4, 6, 2, 4, 1, 1, 1, 1, 3, 5, 6, 2, 1, 5, 1, 1, 1, 3, 6, 6, 2, 1, 1, 6, 1, 1, 3, 7, 7, 2, 1, 1, 1, 7, 1, 3, 8, 8, 2, 1, 1, 1, 1, 8],
  demands := [(0, 1), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0039_valid : lpqSparseCertificateCheck lpqK7Order9Cert0039 = true := by
  decide +kernel

theorem lpqK7Order9Cert0039_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0039 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0039_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0039.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0039 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0039 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0039 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0039 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0039 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0039 lpqK7Order9Cert0039_semantic_valid) s

theorem lpqK7Order9Cert0039_real_primal_bound (x : Fin lpqK7Order9Cert0039.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0039 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0039 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0039 lpqK7Order9Cert0039_valid x h

def lpqK7Order9Cert0040 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 170,
  edges := [(0, 3), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 1, 3, 3, 3, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 1, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 1, 1, 1, 3, 3, 4, 2, 4, 2, 2, 2, 2, 3, 3, 5, 2, 2, 5, 2, 2, 2, 3, 6, 6, 1, 2, 2, 6, 1, 1, 3, 7, 7, 1, 2, 2, 1, 7, 1, 3, 8, 8, 1, 2, 2, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0040_valid : lpqSparseCertificateCheck lpqK7Order9Cert0040 = true := by
  decide +kernel

theorem lpqK7Order9Cert0040_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0040 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0040_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0040.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0040 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0040 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0040 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0040 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0040 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0040 lpqK7Order9Cert0040_semantic_valid) s

theorem lpqK7Order9Cert0040_real_primal_bound (x : Fin lpqK7Order9Cert0040.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0040 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0040 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0040 lpqK7Order9Cert0040_valid x h

def lpqK7Order9Cert0041 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 180,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 1, 4, 4, 2, 2, 3, 0, 4, 1, 2, 5, 5, 3, 3, 3, 4, 0, 3, 2, 1, 1, 1, 1, 2, 1, 3, 0, 1, 4, 4, 2, 2, 1, 2, 2, 1, 0, 3, 3, 1, 1, 4, 5, 1, 4, 3, 0, 2, 2, 2, 4, 5, 1, 4, 3, 2, 0, 2, 2, 2, 3, 1, 2, 1, 2, 2, 0, 2, 2, 3, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 3, 7, 4, 0, 2, 2, 4, 4, 4, 1, 7, 1, 3, 2, 2, 4, 4, 4, 3, 2, 4, 7, 2, 2, 2, 2, 4, 3, 7, 3, 3, 2, 2, 4, 4, 4, 3, 7, 4, 4, 2, 2, 4, 4, 4, 3, 5, 4, 7, 5, 2, 2, 2, 4, 3, 6, 4, 7, 2, 6, 2, 2, 4, 3, 7, 4, 7, 2, 2, 7, 2, 4, 3, 8, 4, 8, 2, 2, 2, 8],
  demands := [(0, 5), (0, 6), (1, 2), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0041_valid : lpqSparseCertificateCheck lpqK7Order9Cert0041 = true := by
  decide +kernel

theorem lpqK7Order9Cert0041_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0041 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0041_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0041.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0041 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0041 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0041 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0041 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0041 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0041 lpqK7Order9Cert0041_semantic_valid) s

theorem lpqK7Order9Cert0041_real_primal_bound (x : Fin lpqK7Order9Cert0041.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0041 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0041 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0041 lpqK7Order9Cert0041_valid x h

def lpqK7Order9Cert0042 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 182,
  edges := [(0, 5), (1, 4), (2, 3), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 1, 2, 2, 2, 3, 0, 5, 4, 1, 2, 3, 3, 3, 4, 5, 0, 1, 4, 3, 2, 2, 2, 3, 4, 1, 0, 3, 2, 1, 1, 1, 2, 1, 4, 3, 0, 1, 2, 2, 2, 1, 2, 3, 2, 1, 0, 1, 1, 1, 2, 3, 2, 1, 2, 1, 0, 2, 2, 2, 3, 2, 1, 2, 1, 2, 0, 2, 2, 3, 2, 1, 2, 1, 2, 2, 0],
  parents := [0, 4, 3, 6, 5, 0, 5, 5, 5, 5, 1, 3, 6, 1, 4, 5, 5, 5, 5, 4, 2, 2, 5, 6, 3, 3, 3, 5, 4, 3, 3, 5, 6, 3, 3, 3, 5, 4, 3, 6, 4, 4, 5, 5, 5, 5, 4, 3, 6, 5, 5, 5, 5, 5, 5, 4, 3, 6, 5, 6, 6, 3, 3, 5, 4, 3, 7, 5, 7, 3, 7, 3, 5, 4, 3, 8, 5, 8, 3, 3, 8],
  demands := [(0, 2), (1, 3), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0042_valid : lpqSparseCertificateCheck lpqK7Order9Cert0042 = true := by
  decide +kernel

theorem lpqK7Order9Cert0042_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0042 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0042_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0042.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0042 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0042 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0042 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0042 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0042 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0042 lpqK7Order9Cert0042_semantic_valid) s

theorem lpqK7Order9Cert0042_real_primal_bound (x : Fin lpqK7Order9Cert0042.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0042 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0042 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0042 lpqK7Order9Cert0042_valid x h

def lpqK7Order9Cert0043 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 184,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 1, 1, 1, 1, 3, 0, 3, 2, 1, 2, 2, 2, 2, 4, 3, 0, 1, 2, 3, 3, 3, 3, 3, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 1, 1, 2, 3, 2, 1, 0, 2, 2, 2, 1, 2, 3, 2, 1, 2, 0, 2, 2, 1, 2, 3, 2, 1, 2, 2, 0, 2, 1, 2, 3, 2, 1, 2, 2, 2, 0],
  parents := [0, 4, 3, 4, 5, 0, 0, 0, 0, 5, 1, 3, 4, 1, 4, 4, 4, 4, 5, 4, 2, 2, 3, 4, 4, 4, 4, 5, 4, 3, 3, 3, 4, 4, 4, 4, 5, 4, 3, 4, 4, 4, 4, 4, 4, 5, 4, 3, 4, 5, 5, 0, 0, 0, 6, 4, 3, 4, 6, 0, 6, 0, 0, 7, 4, 3, 4, 7, 0, 0, 7, 0, 8, 4, 3, 4, 8, 0, 0, 0, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0043_valid : lpqSparseCertificateCheck lpqK7Order9Cert0043 = true := by
  decide +kernel

theorem lpqK7Order9Cert0043_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0043 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0043_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0043.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0043 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0043 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0043 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0043 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0043 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0043 lpqK7Order9Cert0043_semantic_valid) s

theorem lpqK7Order9Cert0043_real_primal_bound (x : Fin lpqK7Order9Cert0043.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0043 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0043 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0043 lpqK7Order9Cert0043_valid x h

def lpqK7Order9Cert0044 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 186,
  edges := [(0, 5), (1, 4), (2, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 3, 3, 3, 3, 0, 4, 3, 1, 2, 2, 2, 2, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 1, 1, 2, 1, 3, 2, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2, 2, 3, 2, 2, 1, 1, 2, 0, 2, 2, 3, 2, 2, 1, 1, 2, 2, 0, 2, 3, 2, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 4, 3, 5, 5, 0, 3, 3, 3, 5, 1, 3, 5, 1, 4, 4, 4, 4, 5, 4, 2, 2, 5, 3, 3, 3, 3, 5, 4, 3, 3, 5, 3, 3, 3, 3, 5, 4, 3, 5, 4, 4, 4, 4, 4, 5, 4, 3, 5, 5, 5, 3, 3, 3, 5, 4, 3, 6, 6, 3, 6, 3, 3, 5, 4, 3, 7, 7, 3, 3, 7, 3, 5, 4, 3, 8, 8, 3, 3, 3, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0044_valid : lpqSparseCertificateCheck lpqK7Order9Cert0044 = true := by
  decide +kernel

theorem lpqK7Order9Cert0044_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0044 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0044_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0044.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0044 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0044 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0044 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0044 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0044 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0044 lpqK7Order9Cert0044_semantic_valid) s

theorem lpqK7Order9Cert0044_real_primal_bound (x : Fin lpqK7Order9Cert0044.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0044 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0044 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0044 lpqK7Order9Cert0044_valid x h

def lpqK7Order9Cert0045 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 187,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 3, 3, 3, 3, 3, 0, 3, 1, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 2, 2, 2, 2, 3, 2, 1, 1, 2, 0, 2, 2, 2, 3, 2, 1, 1, 2, 2, 0, 2, 2, 3, 2, 1, 1, 2, 2, 2, 0, 2, 3, 2, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 3, 4, 4, 0, 2, 2, 2, 2, 4, 1, 4, 1, 3, 3, 3, 3, 3, 4, 3, 2, 4, 2, 2, 2, 2, 2, 4, 3, 4, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 2, 2, 2, 2, 4, 3, 5, 5, 2, 5, 2, 2, 2, 4, 3, 6, 6, 2, 2, 6, 2, 2, 4, 3, 7, 7, 2, 2, 2, 7, 2, 4, 3, 8, 8, 2, 2, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0045_valid : lpqSparseCertificateCheck lpqK7Order9Cert0045 = true := by
  decide +kernel

theorem lpqK7Order9Cert0045_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0045 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0045_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0045.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0045 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0045 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0045 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0045 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0045 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0045 lpqK7Order9Cert0045_semantic_valid) s

theorem lpqK7Order9Cert0045_real_primal_bound (x : Fin lpqK7Order9Cert0045.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0045 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0045 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0045 lpqK7Order9Cert0045_valid x h

def lpqK7Order9Cert0046 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 191,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 4, 1, 3, 3, 3, 3, 5, 0, 3, 1, 4, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 1, 4, 1, 2, 0, 3, 1, 1, 1, 1, 1, 4, 1, 3, 0, 2, 2, 2, 2, 3, 2, 1, 1, 2, 0, 2, 2, 2, 3, 2, 1, 1, 2, 2, 0, 2, 2, 3, 2, 1, 1, 2, 2, 2, 0, 2, 3, 2, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 3, 4, 5, 0, 2, 2, 2, 2, 4, 1, 5, 1, 2, 3, 3, 3, 3, 4, 3, 2, 5, 2, 2, 2, 2, 2, 4, 3, 5, 3, 2, 3, 3, 3, 3, 4, 3, 4, 5, 4, 2, 2, 2, 2, 4, 3, 5, 5, 2, 5, 2, 2, 2, 4, 3, 6, 6, 2, 2, 6, 2, 2, 4, 3, 7, 7, 2, 2, 2, 7, 2, 4, 3, 8, 8, 2, 2, 2, 2, 8],
  demands := [(0, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0046_valid : lpqSparseCertificateCheck lpqK7Order9Cert0046 = true := by
  decide +kernel

theorem lpqK7Order9Cert0046_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0046 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0046_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0046.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0046 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0046 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0046 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0046 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0046 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0046 lpqK7Order9Cert0046_semantic_valid) s

theorem lpqK7Order9Cert0046_real_primal_bound (x : Fin lpqK7Order9Cert0046.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0046 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0046 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0046 lpqK7Order9Cert0046_valid x h

def lpqK7Order9Cert0047 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 193,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 1, 1, 1, 1, 4, 0, 2, 1, 3, 3, 3, 3, 3, 2, 2, 0, 1, 1, 1, 1, 1, 1, 3, 1, 1, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 3, 4, 2, 0, 0, 0, 0, 0, 4, 1, 3, 1, 2, 2, 2, 2, 2, 4, 3, 2, 2, 2, 2, 2, 2, 2, 4, 3, 3, 3, 2, 2, 2, 2, 2, 4, 3, 4, 2, 4, 0, 0, 0, 0, 5, 3, 5, 2, 0, 5, 0, 0, 0, 6, 3, 6, 2, 0, 0, 6, 0, 0, 7, 3, 7, 2, 0, 0, 0, 7, 0, 8, 3, 8, 2, 0, 0, 0, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0047_valid : lpqSparseCertificateCheck lpqK7Order9Cert0047 = true := by
  decide +kernel

theorem lpqK7Order9Cert0047_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0047 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0047_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0047.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0047 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0047 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0047 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0047 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0047 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0047 lpqK7Order9Cert0047_semantic_valid) s

theorem lpqK7Order9Cert0047_real_primal_bound (x : Fin lpqK7Order9Cert0047.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0047 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0047 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0047 lpqK7Order9Cert0047_valid x h

end Erdos23
