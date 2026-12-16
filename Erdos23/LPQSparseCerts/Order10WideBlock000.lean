module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9,
  edges := [(0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 0, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 0, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 0, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 0, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 0, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 0, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
  parents := [0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 1, 9, 9, 9, 9, 9, 9, 9, 1, 9, 9, 2, 9, 9, 9, 9, 9, 9, 2, 9, 9, 9, 3, 9, 9, 9, 9, 9, 3, 9, 9, 9, 9, 4, 9, 9, 9, 9, 4, 9, 9, 9, 9, 9, 5, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 6, 9, 9, 6, 9, 9, 9, 9, 9, 9, 9, 7, 9, 7, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0000_valid : lpqSparseCertificateCheck lpqOrder10Cert0000 = true := by
  decide +kernel

theorem lpqOrder10Cert0000_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0000 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0000_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0000.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0000 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0000 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0000 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0000 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0000 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0000 lpqOrder10Cert0000_semantic_valid) s

theorem lpqOrder10Cert0000_real_primal_bound (x : Fin lpqOrder10Cert0000.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0000 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0000 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0000 lpqOrder10Cert0000_valid x h

def lpqOrder10Cert0001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 23,
  edges := [(0, 8), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 3, 1, 2, 2, 0, 2, 2, 2, 2, 2, 3, 1, 2, 2, 2, 0, 2, 2, 2, 2, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 3, 1, 2, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 3, 3, 3, 3, 3, 3, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9, 1, 9, 9, 9, 9, 9, 9, 0, 1, 9, 9, 2, 9, 9, 9, 9, 9, 0, 2, 9, 9, 9, 3, 9, 9, 9, 9, 0, 3, 9, 9, 9, 9, 4, 9, 9, 9, 0, 4, 9, 9, 9, 9, 9, 5, 9, 9, 0, 5, 9, 9, 9, 9, 9, 9, 6, 9, 0, 6, 9, 9, 9, 9, 9, 9, 9, 7, 0, 7, 8, 9, 9, 9, 9, 9, 9, 9, 8, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0001_valid : lpqSparseCertificateCheck lpqOrder10Cert0001 = true := by
  decide +kernel

theorem lpqOrder10Cert0001_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0001 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0001_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0001.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0001 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0001 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0001 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0001 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0001 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0001 lpqOrder10Cert0001_semantic_valid) s

theorem lpqOrder10Cert0001_real_primal_bound (x : Fin lpqOrder10Cert0001.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0001 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0001 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0001 lpqOrder10Cert0001_valid x h

def lpqOrder10Cert0002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 39,
  edges := [(0, 8), (0, 9), (1, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 4, 4, 4, 4, 4, 4, 1, 3, 2, 4, 0, 2, 2, 2, 2, 2, 3, 1, 2, 4, 2, 0, 2, 2, 2, 2, 3, 1, 2, 4, 2, 2, 0, 2, 2, 2, 3, 1, 2, 4, 2, 2, 2, 0, 2, 2, 3, 1, 2, 4, 2, 2, 2, 2, 0, 2, 3, 1, 2, 4, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 1, 3, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 9, 9, 9, 9, 9, 9, 0, 0, 8, 1, 9, 9, 9, 9, 9, 9, 1, 0, 9, 8, 2, 9, 9, 9, 9, 9, 0, 2, 9, 8, 9, 3, 9, 9, 9, 9, 0, 3, 9, 8, 9, 9, 4, 9, 9, 9, 0, 4, 9, 8, 9, 9, 9, 5, 9, 9, 0, 5, 9, 8, 9, 9, 9, 9, 6, 9, 0, 6, 9, 8, 9, 9, 9, 9, 9, 7, 0, 7, 8, 8, 9, 9, 9, 9, 9, 9, 8, 0, 9, 8, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0002_valid : lpqSparseCertificateCheck lpqOrder10Cert0002 = true := by
  decide +kernel

theorem lpqOrder10Cert0002_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0002 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0002_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0002.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0002 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0002 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0002 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0002 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0002 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0002 lpqOrder10Cert0002_semantic_valid) s

theorem lpqOrder10Cert0002_real_primal_bound (x : Fin lpqOrder10Cert0002.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0002 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0002 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0002 lpqOrder10Cert0002_valid x h

def lpqOrder10Cert0003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 40,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 3, 1, 2, 2, 2, 0, 2, 2, 2, 2, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 3, 1, 2, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 9, 9, 9, 9, 9, 9, 0, 0, 8, 1, 9, 9, 9, 9, 9, 9, 1, 1, 9, 9, 2, 9, 9, 9, 9, 9, 0, 2, 9, 9, 9, 3, 9, 9, 9, 9, 0, 3, 9, 9, 9, 9, 4, 9, 9, 9, 0, 4, 9, 9, 9, 9, 9, 5, 9, 9, 0, 5, 9, 9, 9, 9, 9, 9, 6, 9, 0, 6, 9, 9, 9, 9, 9, 9, 9, 7, 0, 7, 8, 8, 9, 9, 9, 9, 9, 9, 8, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0003_valid : lpqSparseCertificateCheck lpqOrder10Cert0003 = true := by
  decide +kernel

theorem lpqOrder10Cert0003_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0003 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0003_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0003.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0003 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0003 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0003 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0003 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0003 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0003 lpqOrder10Cert0003_semantic_valid) s

theorem lpqOrder10Cert0003_real_primal_bound (x : Fin lpqOrder10Cert0003.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0003 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0003 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0003 lpqOrder10Cert0003_valid x h

def lpqOrder10Cert0004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 45,
  edges := [(0, 8), (1, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 3, 1, 2, 2, 0, 3, 3, 3, 3, 3, 3, 1, 2, 3, 3, 0, 2, 2, 2, 2, 2, 2, 1, 3, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 3, 2, 2, 2, 2, 0, 2, 2, 1, 3, 3, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 9, 9, 9, 9, 9, 9, 0, 8, 8, 1, 9, 9, 9, 9, 9, 9, 1, 8, 8, 8, 2, 9, 9, 9, 9, 9, 9, 2, 8, 8, 9, 3, 9, 9, 9, 9, 9, 3, 8, 8, 9, 9, 4, 9, 9, 9, 9, 4, 8, 8, 9, 9, 9, 5, 9, 9, 9, 5, 8, 8, 9, 9, 9, 9, 6, 9, 9, 6, 8, 8, 9, 9, 9, 9, 9, 7, 9, 7, 8, 8, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0004_valid : lpqSparseCertificateCheck lpqOrder10Cert0004 = true := by
  decide +kernel

theorem lpqOrder10Cert0004_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0004 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0004_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0004.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0004 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0004 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0004 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0004 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0004 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0004 lpqOrder10Cert0004_semantic_valid) s

theorem lpqOrder10Cert0004_real_primal_bound (x : Fin lpqOrder10Cert0004.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0004 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0004 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0004 lpqOrder10Cert0004_valid x h

def lpqOrder10Cert0005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 61,
  edges := [(0, 8), (0, 9), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 4, 4, 4, 4, 4, 1, 3, 2, 2, 0, 4, 4, 4, 4, 4, 1, 3, 2, 4, 4, 0, 2, 2, 2, 2, 3, 1, 2, 4, 4, 2, 0, 2, 2, 2, 3, 1, 2, 4, 4, 2, 2, 0, 2, 2, 3, 1, 2, 4, 4, 2, 2, 2, 0, 2, 3, 1, 2, 4, 4, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 1, 3, 3, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 9, 0, 0, 8, 1, 8, 9, 9, 9, 9, 9, 1, 0, 8, 8, 2, 9, 9, 9, 9, 9, 2, 0, 9, 8, 8, 3, 9, 9, 9, 9, 0, 3, 9, 8, 8, 9, 4, 9, 9, 9, 0, 4, 9, 8, 8, 9, 9, 5, 9, 9, 0, 5, 9, 8, 8, 9, 9, 9, 6, 9, 0, 6, 9, 8, 8, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 9, 8, 0, 9, 8, 8, 9, 9, 9, 9, 9, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(131, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0005_valid : lpqSparseCertificateCheck lpqOrder10Cert0005 = true := by
  decide +kernel

theorem lpqOrder10Cert0005_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0005 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0005_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0005.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0005 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0005 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0005 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0005 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0005 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0005 lpqOrder10Cert0005_semantic_valid) s

theorem lpqOrder10Cert0005_real_primal_bound (x : Fin lpqOrder10Cert0005.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0005 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0005 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0005 lpqOrder10Cert0005_valid x h

def lpqOrder10Cert0006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 62,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 4, 4, 4, 4, 4, 1, 3, 2, 2, 4, 0, 2, 2, 2, 2, 3, 1, 2, 2, 4, 2, 0, 2, 2, 2, 3, 1, 2, 2, 4, 2, 2, 0, 2, 2, 3, 1, 2, 2, 4, 2, 2, 2, 0, 2, 3, 1, 2, 2, 4, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 1, 1, 3, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 9, 0, 0, 8, 1, 8, 9, 9, 9, 9, 9, 1, 1, 8, 8, 2, 9, 9, 9, 9, 9, 2, 0, 9, 9, 8, 3, 9, 9, 9, 9, 0, 3, 9, 9, 8, 9, 4, 9, 9, 9, 0, 4, 9, 9, 8, 9, 9, 5, 9, 9, 0, 5, 9, 9, 8, 9, 9, 9, 6, 9, 0, 6, 9, 9, 8, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 9, 8, 0, 9, 9, 8, 9, 9, 9, 9, 9, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0006_valid : lpqSparseCertificateCheck lpqOrder10Cert0006 = true := by
  decide +kernel

theorem lpqOrder10Cert0006_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0006 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0006_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0006.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0006 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0006 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0006 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0006 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0006 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0006 lpqOrder10Cert0006_semantic_valid) s

theorem lpqOrder10Cert0006_real_primal_bound (x : Fin lpqOrder10Cert0006.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0006 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0006 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0006 lpqOrder10Cert0006_valid x h

def lpqOrder10Cert0007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 63,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 3, 1, 2, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 9, 0, 0, 8, 1, 8, 9, 9, 9, 9, 9, 1, 1, 8, 8, 2, 9, 9, 9, 9, 9, 2, 2, 9, 9, 9, 3, 9, 9, 9, 9, 0, 3, 9, 9, 9, 9, 4, 9, 9, 9, 0, 4, 9, 9, 9, 9, 9, 5, 9, 9, 0, 5, 9, 9, 9, 9, 9, 9, 6, 9, 0, 6, 9, 9, 9, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 9, 8, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0007_valid : lpqSparseCertificateCheck lpqOrder10Cert0007 = true := by
  decide +kernel

theorem lpqOrder10Cert0007_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0007 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0007_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0007.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0007 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0007 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0007 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0007 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0007 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0007 lpqOrder10Cert0007_semantic_valid) s

theorem lpqOrder10Cert0007_real_primal_bound (x : Fin lpqOrder10Cert0007.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0007 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0007 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0007 lpqOrder10Cert0007_valid x h

def lpqOrder10Cert0008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 66,
  edges := [(0, 8), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 2, 2, 1, 3, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 3, 2, 2, 2, 0, 2, 2, 1, 3, 3, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 9, 0, 8, 8, 1, 8, 9, 9, 9, 9, 9, 1, 8, 8, 8, 2, 9, 9, 9, 9, 9, 2, 8, 8, 8, 8, 3, 9, 9, 9, 9, 9, 3, 8, 8, 8, 9, 4, 9, 9, 9, 9, 4, 8, 8, 8, 9, 9, 5, 9, 9, 9, 5, 8, 8, 8, 9, 9, 9, 6, 9, 9, 6, 8, 8, 8, 9, 9, 9, 9, 7, 9, 7, 8, 8, 8, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0008_valid : lpqSparseCertificateCheck lpqOrder10Cert0008 = true := by
  decide +kernel

theorem lpqOrder10Cert0008_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0008 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0008_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0008.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0008 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0008 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0008 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0008 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0008 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0008 lpqOrder10Cert0008_semantic_valid) s

theorem lpqOrder10Cert0008_real_primal_bound (x : Fin lpqOrder10Cert0008.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0008 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0008 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0008 lpqOrder10Cert0008_valid x h

def lpqOrder10Cert0009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 78,
  edges := [(0, 8), (0, 9), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 4, 4, 4, 4, 1, 3, 2, 2, 0, 2, 4, 4, 4, 4, 1, 3, 2, 2, 2, 0, 4, 4, 4, 4, 1, 3, 2, 4, 4, 4, 0, 2, 2, 2, 3, 1, 2, 4, 4, 4, 2, 0, 2, 2, 3, 1, 2, 4, 4, 4, 2, 2, 0, 2, 3, 1, 2, 4, 4, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 1, 3, 3, 3, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 9, 0, 0, 8, 1, 8, 8, 9, 9, 9, 9, 1, 0, 8, 8, 2, 8, 9, 9, 9, 9, 2, 0, 8, 8, 8, 3, 9, 9, 9, 9, 3, 0, 9, 8, 8, 8, 4, 9, 9, 9, 0, 4, 9, 8, 8, 8, 9, 5, 9, 9, 0, 5, 9, 8, 8, 8, 9, 9, 6, 9, 0, 6, 9, 8, 8, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 9, 8, 0, 9, 8, 8, 8, 9, 9, 9, 9, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(135, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0009_valid : lpqSparseCertificateCheck lpqOrder10Cert0009 = true := by
  decide +kernel

theorem lpqOrder10Cert0009_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0009 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0009_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0009.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0009 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0009 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0009 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0009 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0009 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0009 lpqOrder10Cert0009_semantic_valid) s

theorem lpqOrder10Cert0009_real_primal_bound (x : Fin lpqOrder10Cert0009.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0009 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0009 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0009 lpqOrder10Cert0009_valid x h

def lpqOrder10Cert0010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 79,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 4, 4, 4, 4, 1, 3, 2, 2, 2, 0, 4, 4, 4, 4, 1, 3, 2, 2, 4, 4, 0, 2, 2, 2, 3, 1, 2, 2, 4, 4, 2, 0, 2, 2, 3, 1, 2, 2, 4, 4, 2, 2, 0, 2, 3, 1, 2, 2, 4, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 1, 1, 3, 3, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 9, 0, 0, 8, 1, 8, 8, 9, 9, 9, 9, 1, 1, 8, 8, 2, 8, 9, 9, 9, 9, 2, 0, 8, 8, 8, 3, 9, 9, 9, 9, 3, 0, 9, 9, 8, 8, 4, 9, 9, 9, 0, 4, 9, 9, 8, 8, 9, 5, 9, 9, 0, 5, 9, 9, 8, 8, 9, 9, 6, 9, 0, 6, 9, 9, 8, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 9, 8, 0, 9, 9, 8, 8, 9, 9, 9, 9, 0, 9],
  demands := [(2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0010_valid : lpqSparseCertificateCheck lpqOrder10Cert0010 = true := by
  decide +kernel

theorem lpqOrder10Cert0010_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0010 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0010_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0010.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0010 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0010 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0010 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0010 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0010 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0010 lpqOrder10Cert0010_semantic_valid) s

theorem lpqOrder10Cert0010_real_primal_bound (x : Fin lpqOrder10Cert0010.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0010 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0010 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0010 lpqOrder10Cert0010_valid x h

def lpqOrder10Cert0011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 80,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 4, 4, 4, 4, 1, 3, 2, 2, 2, 4, 0, 2, 2, 2, 3, 1, 2, 2, 2, 4, 2, 0, 2, 2, 3, 1, 2, 2, 2, 4, 2, 2, 0, 2, 3, 1, 2, 2, 2, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 1, 1, 1, 3, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 9, 0, 0, 8, 1, 8, 8, 9, 9, 9, 9, 1, 1, 8, 8, 2, 8, 9, 9, 9, 9, 2, 2, 8, 8, 8, 3, 9, 9, 9, 9, 3, 0, 9, 9, 9, 8, 4, 9, 9, 9, 0, 4, 9, 9, 9, 8, 9, 5, 9, 9, 0, 5, 9, 9, 9, 8, 9, 9, 6, 9, 0, 6, 9, 9, 9, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 9, 8, 0, 9, 9, 9, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6), (3, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0011_valid : lpqSparseCertificateCheck lpqOrder10Cert0011 = true := by
  decide +kernel

theorem lpqOrder10Cert0011_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0011 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0011_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0011.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0011 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0011 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0011 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0011 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0011 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0011 lpqOrder10Cert0011_semantic_valid) s

theorem lpqOrder10Cert0011_real_primal_bound (x : Fin lpqOrder10Cert0011.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0011 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0011 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0011 lpqOrder10Cert0011_valid x h

def lpqOrder10Cert0012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 81,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 3, 1, 2, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 9, 0, 0, 8, 1, 8, 8, 9, 9, 9, 9, 1, 1, 8, 8, 2, 8, 9, 9, 9, 9, 2, 2, 8, 8, 8, 3, 9, 9, 9, 9, 3, 3, 9, 9, 9, 9, 4, 9, 9, 9, 0, 4, 9, 9, 9, 9, 9, 5, 9, 9, 0, 5, 9, 9, 9, 9, 9, 9, 6, 9, 0, 6, 9, 9, 9, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 9, 8, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0012_valid : lpqSparseCertificateCheck lpqOrder10Cert0012 = true := by
  decide +kernel

theorem lpqOrder10Cert0012_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0012 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0012_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0012.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0012 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0012 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0012 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0012 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0012 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0012 lpqOrder10Cert0012_semantic_valid) s

theorem lpqOrder10Cert0012_real_primal_bound (x : Fin lpqOrder10Cert0012.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0012 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0012 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0012 lpqOrder10Cert0012_valid x h

def lpqOrder10Cert0013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 82,
  edges := [(0, 8), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 8, 1, 8, 8, 9, 9, 9, 9, 1, 8, 8, 8, 2, 8, 9, 9, 9, 9, 2, 8, 8, 8, 8, 3, 9, 9, 9, 9, 3, 8, 8, 8, 8, 8, 4, 9, 9, 9, 9, 4, 8, 8, 8, 8, 9, 5, 9, 9, 9, 5, 8, 8, 8, 8, 9, 9, 6, 9, 9, 6, 8, 8, 8, 8, 9, 9, 9, 7, 9, 7, 8, 8, 8, 8, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0013_valid : lpqSparseCertificateCheck lpqOrder10Cert0013 = true := by
  decide +kernel

theorem lpqOrder10Cert0013_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0013 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0013_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0013.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0013 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0013 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0013 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0013 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0013 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0013 lpqOrder10Cert0013_semantic_valid) s

theorem lpqOrder10Cert0013_real_primal_bound (x : Fin lpqOrder10Cert0013.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0013 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0013 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0013 lpqOrder10Cert0013_valid x h

def lpqOrder10Cert0014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 89,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 4, 4, 4, 1, 3, 2, 2, 2, 0, 2, 4, 4, 4, 1, 3, 2, 2, 2, 2, 0, 4, 4, 4, 1, 3, 2, 2, 4, 4, 4, 0, 2, 2, 3, 1, 2, 2, 4, 4, 4, 2, 0, 2, 3, 1, 2, 2, 4, 4, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 1, 1, 3, 3, 3, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 9, 0, 0, 8, 1, 8, 8, 8, 9, 9, 9, 1, 1, 8, 8, 2, 8, 8, 9, 9, 9, 2, 0, 8, 8, 8, 3, 8, 9, 9, 9, 3, 0, 8, 8, 8, 8, 4, 9, 9, 9, 4, 0, 9, 9, 8, 8, 8, 5, 9, 9, 0, 5, 9, 9, 8, 8, 8, 9, 6, 9, 0, 6, 9, 9, 8, 8, 8, 9, 9, 7, 0, 7, 8, 8, 8, 8, 8, 9, 9, 9, 8, 0, 9, 9, 8, 8, 8, 9, 9, 9, 0, 9],
  demands := [(2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0014_valid : lpqSparseCertificateCheck lpqOrder10Cert0014 = true := by
  decide +kernel

theorem lpqOrder10Cert0014_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0014 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0014_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0014.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0014 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0014 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0014 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0014 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0014 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0014 lpqOrder10Cert0014_semantic_valid) s

theorem lpqOrder10Cert0014_real_primal_bound (x : Fin lpqOrder10Cert0014.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0014 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0014 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0014 lpqOrder10Cert0014_valid x h

def lpqOrder10Cert0015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 90,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 4, 4, 4, 1, 3, 2, 2, 2, 2, 0, 4, 4, 4, 1, 3, 2, 2, 2, 4, 4, 0, 2, 2, 3, 1, 2, 2, 2, 4, 4, 2, 0, 2, 3, 1, 2, 2, 2, 4, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 1, 1, 1, 3, 3, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 9, 0, 0, 8, 1, 8, 8, 8, 9, 9, 9, 1, 1, 8, 8, 2, 8, 8, 9, 9, 9, 2, 2, 8, 8, 8, 3, 8, 9, 9, 9, 3, 0, 8, 8, 8, 8, 4, 9, 9, 9, 4, 0, 9, 9, 9, 8, 8, 5, 9, 9, 0, 5, 9, 9, 9, 8, 8, 9, 6, 9, 0, 6, 9, 9, 9, 8, 8, 9, 9, 7, 0, 7, 8, 8, 8, 8, 8, 9, 9, 9, 8, 0, 9, 9, 9, 8, 8, 9, 9, 9, 0, 9],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0015_valid : lpqSparseCertificateCheck lpqOrder10Cert0015 = true := by
  decide +kernel

theorem lpqOrder10Cert0015_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0015 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0015_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0015.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0015 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0015 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0015 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0015 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0015 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0015 lpqOrder10Cert0015_semantic_valid) s

theorem lpqOrder10Cert0015_real_primal_bound (x : Fin lpqOrder10Cert0015.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0015 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0015 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0015 lpqOrder10Cert0015_valid x h

def lpqOrder10Cert0016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 91,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 4, 4, 4, 1, 3, 2, 2, 2, 2, 4, 0, 2, 2, 3, 1, 2, 2, 2, 2, 4, 2, 0, 2, 3, 1, 2, 2, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 1, 1, 1, 1, 3, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 9, 0, 0, 8, 1, 8, 8, 8, 9, 9, 9, 1, 1, 8, 8, 2, 8, 8, 9, 9, 9, 2, 2, 8, 8, 8, 3, 8, 9, 9, 9, 3, 3, 8, 8, 8, 8, 4, 9, 9, 9, 4, 0, 9, 9, 9, 9, 8, 5, 9, 9, 0, 5, 9, 9, 9, 9, 8, 9, 6, 9, 0, 6, 9, 9, 9, 9, 8, 9, 9, 7, 0, 7, 8, 8, 8, 8, 8, 9, 9, 9, 8, 0, 9, 9, 9, 9, 8, 9, 9, 9, 0, 9],
  demands := [(4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0016_valid : lpqSparseCertificateCheck lpqOrder10Cert0016 = true := by
  decide +kernel

theorem lpqOrder10Cert0016_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0016 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0016_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0016.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0016 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0016 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0016 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0016 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0016 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0016 lpqOrder10Cert0016_semantic_valid) s

theorem lpqOrder10Cert0016_real_primal_bound (x : Fin lpqOrder10Cert0016.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0016 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0016 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0016 lpqOrder10Cert0016_valid x h

def lpqOrder10Cert0017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 92,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 9, 0, 0, 8, 1, 8, 8, 8, 9, 9, 9, 1, 1, 8, 8, 2, 8, 8, 9, 9, 9, 2, 2, 8, 8, 8, 3, 8, 9, 9, 9, 3, 3, 8, 8, 8, 8, 4, 9, 9, 9, 4, 4, 9, 9, 9, 9, 9, 5, 9, 9, 0, 5, 9, 9, 9, 9, 9, 9, 6, 9, 0, 6, 9, 9, 9, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 8, 9, 9, 9, 8, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0017_valid : lpqSparseCertificateCheck lpqOrder10Cert0017 = true := by
  decide +kernel

theorem lpqOrder10Cert0017_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0017 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0017_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0017.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0017 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0017 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0017 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0017 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0017 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0017 lpqOrder10Cert0017_semantic_valid) s

theorem lpqOrder10Cert0017_real_primal_bound (x : Fin lpqOrder10Cert0017.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0017 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0017 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0017 lpqOrder10Cert0017_valid x h

def lpqOrder10Cert0018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 96,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 4, 4, 1, 3, 2, 2, 2, 2, 2, 0, 4, 4, 1, 3, 2, 2, 2, 2, 4, 4, 0, 2, 3, 1, 2, 2, 2, 2, 4, 4, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 1, 1, 1, 1, 3, 3, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 8, 8, 8, 8, 9, 9, 1, 1, 8, 8, 2, 8, 8, 8, 9, 9, 2, 2, 8, 8, 8, 3, 8, 8, 9, 9, 3, 3, 8, 8, 8, 8, 4, 8, 9, 9, 4, 0, 8, 8, 8, 8, 8, 5, 9, 9, 5, 0, 9, 9, 9, 9, 8, 8, 6, 9, 0, 6, 9, 9, 9, 9, 8, 8, 9, 7, 0, 7, 8, 8, 8, 8, 8, 8, 9, 9, 8, 0, 9, 9, 9, 9, 8, 8, 9, 9, 0, 9],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0018_valid : lpqSparseCertificateCheck lpqOrder10Cert0018 = true := by
  decide +kernel

theorem lpqOrder10Cert0018_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0018 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0018_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0018.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0018 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0018 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0018 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0018 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0018 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0018 lpqOrder10Cert0018_semantic_valid) s

theorem lpqOrder10Cert0018_real_primal_bound (x : Fin lpqOrder10Cert0018.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0018 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0018 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0018 lpqOrder10Cert0018_valid x h

def lpqOrder10Cert0019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 97,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 4, 4, 1, 3, 2, 2, 2, 2, 2, 4, 0, 2, 3, 1, 2, 2, 2, 2, 2, 4, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 1, 1, 1, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 8, 8, 8, 8, 9, 9, 1, 1, 8, 8, 2, 8, 8, 8, 9, 9, 2, 2, 8, 8, 8, 3, 8, 8, 9, 9, 3, 3, 8, 8, 8, 8, 4, 8, 9, 9, 4, 4, 8, 8, 8, 8, 8, 5, 9, 9, 5, 0, 9, 9, 9, 9, 9, 8, 6, 9, 0, 6, 9, 9, 9, 9, 9, 8, 9, 7, 0, 7, 8, 8, 8, 8, 8, 8, 9, 9, 8, 0, 9, 9, 9, 9, 9, 8, 9, 9, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0019_valid : lpqSparseCertificateCheck lpqOrder10Cert0019 = true := by
  decide +kernel

theorem lpqOrder10Cert0019_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0019 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0019_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0019.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0019 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0019 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0019 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0019 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0019 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0019 lpqOrder10Cert0019_semantic_valid) s

theorem lpqOrder10Cert0019_real_primal_bound (x : Fin lpqOrder10Cert0019.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0019 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0019 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0019 lpqOrder10Cert0019_valid x h

def lpqOrder10Cert0020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 98,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 8, 8, 8, 8, 9, 9, 1, 1, 8, 8, 2, 8, 8, 8, 9, 9, 2, 2, 8, 8, 8, 3, 8, 8, 9, 9, 3, 3, 8, 8, 8, 8, 4, 8, 9, 9, 4, 4, 8, 8, 8, 8, 8, 5, 9, 9, 5, 5, 9, 9, 9, 9, 9, 9, 6, 9, 0, 6, 9, 9, 9, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 8, 8, 9, 9, 8, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0020_valid : lpqSparseCertificateCheck lpqOrder10Cert0020 = true := by
  decide +kernel

theorem lpqOrder10Cert0020_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0020 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0020_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0020.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0020 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0020 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0020 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0020 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0020 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0020 lpqOrder10Cert0020_semantic_valid) s

theorem lpqOrder10Cert0020_real_primal_bound (x : Fin lpqOrder10Cert0020.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0020 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0020 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0020 lpqOrder10Cert0020_valid x h

def lpqOrder10Cert0021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 100,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0, 4, 1, 3, 2, 2, 2, 2, 2, 2, 4, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 1, 1, 1, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 8, 8, 8, 8, 8, 9, 1, 1, 8, 8, 2, 8, 8, 8, 8, 9, 2, 2, 8, 8, 8, 3, 8, 8, 8, 9, 3, 3, 8, 8, 8, 8, 4, 8, 8, 9, 4, 4, 8, 8, 8, 8, 8, 5, 8, 9, 5, 5, 8, 8, 8, 8, 8, 8, 6, 9, 6, 0, 9, 9, 9, 9, 9, 9, 8, 7, 0, 7, 8, 8, 8, 8, 8, 8, 8, 9, 8, 0, 9, 9, 9, 9, 9, 9, 8, 9, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0021_valid : lpqSparseCertificateCheck lpqOrder10Cert0021 = true := by
  decide +kernel

theorem lpqOrder10Cert0021_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0021 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0021_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0021.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0021 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0021 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0021 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0021 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0021 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0021 lpqOrder10Cert0021_semantic_valid) s

theorem lpqOrder10Cert0021_real_primal_bound (x : Fin lpqOrder10Cert0021.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0021 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0021 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0021 lpqOrder10Cert0021_valid x h

def lpqOrder10Cert0022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 101,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 8, 8, 8, 8, 8, 9, 1, 1, 8, 8, 2, 8, 8, 8, 8, 9, 2, 2, 8, 8, 8, 3, 8, 8, 8, 9, 3, 3, 8, 8, 8, 8, 4, 8, 8, 9, 4, 4, 8, 8, 8, 8, 8, 5, 8, 9, 5, 5, 8, 8, 8, 8, 8, 8, 6, 9, 6, 6, 9, 9, 9, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 8, 8, 8, 9, 8, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0022_valid : lpqSparseCertificateCheck lpqOrder10Cert0022 = true := by
  decide +kernel

theorem lpqOrder10Cert0022_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0022 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0022_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0022.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0022 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0022 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0022 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0022 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0022 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0022 lpqOrder10Cert0022_semantic_valid) s

theorem lpqOrder10Cert0022_real_primal_bound (x : Fin lpqOrder10Cert0022.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0022 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0022 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0022 lpqOrder10Cert0022_valid x h

def lpqOrder10Cert0023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 102,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 2, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 0, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 8, 8, 0, 0, 8, 1, 8, 8, 8, 8, 8, 8, 1, 1, 8, 8, 2, 8, 8, 8, 8, 8, 2, 2, 8, 8, 8, 3, 8, 8, 8, 8, 3, 3, 8, 8, 8, 8, 4, 8, 8, 8, 4, 4, 8, 8, 8, 8, 8, 5, 8, 8, 5, 5, 8, 8, 8, 8, 8, 8, 6, 8, 6, 6, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0023_valid : lpqSparseCertificateCheck lpqOrder10Cert0023 = true := by
  decide +kernel

theorem lpqOrder10Cert0023_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0023 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0023_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0023.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0023 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0023 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0023 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0023 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0023 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0023 lpqOrder10Cert0023_semantic_valid) s

theorem lpqOrder10Cert0023_real_primal_bound (x : Fin lpqOrder10Cert0023.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0023 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0023 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0023 lpqOrder10Cert0023_valid x h

def lpqOrder10Cert0024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 118,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 4, 2, 3, 1, 3, 3, 3, 3, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9, 1, 9, 9, 9, 9, 9, 0, 1, 1, 9, 9, 2, 9, 9, 9, 9, 0, 1, 2, 9, 9, 9, 3, 9, 9, 9, 0, 1, 3, 9, 9, 9, 9, 4, 9, 9, 0, 1, 4, 9, 9, 9, 9, 9, 5, 9, 0, 1, 5, 9, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 9, 9, 9, 9, 9, 9, 7, 1, 0, 9, 8, 9, 9, 9, 9, 9, 0, 8, 1, 9, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0024_valid : lpqSparseCertificateCheck lpqOrder10Cert0024 = true := by
  decide +kernel

theorem lpqOrder10Cert0024_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0024 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0024_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0024.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0024 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0024 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0024 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0024 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0024 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0024 lpqOrder10Cert0024_semantic_valid) s

theorem lpqOrder10Cert0024_real_primal_bound (x : Fin lpqOrder10Cert0024.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0024 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0024 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0024 lpqOrder10Cert0024_valid x h

def lpqOrder10Cert0025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 131,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 3, 1, 3, 2, 4, 0, 2, 2, 2, 2, 3, 3, 1, 2, 4, 2, 0, 2, 2, 2, 3, 3, 1, 2, 4, 2, 2, 0, 2, 2, 3, 3, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 3, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 9, 9, 9, 9, 9, 0, 0, 0, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 9, 8, 2, 9, 9, 9, 9, 0, 0, 2, 9, 8, 9, 3, 9, 9, 9, 0, 0, 3, 9, 8, 9, 9, 4, 9, 9, 0, 0, 4, 9, 8, 9, 9, 9, 5, 9, 0, 0, 5, 9, 8, 9, 9, 9, 9, 6, 0, 0, 6, 7, 8, 9, 9, 9, 9, 9, 7, 0, 0, 8, 8, 9, 9, 9, 9, 9, 0, 8, 0, 9, 8, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0025_valid : lpqSparseCertificateCheck lpqOrder10Cert0025 = true := by
  decide +kernel

theorem lpqOrder10Cert0025_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0025 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0025_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0025.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0025 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0025 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0025 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0025 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0025 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0025 lpqOrder10Cert0025_semantic_valid) s

theorem lpqOrder10Cert0025_real_primal_bound (x : Fin lpqOrder10Cert0025.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0025 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0025 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0025 lpqOrder10Cert0025_valid x h

def lpqOrder10Cert0026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 132,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 4, 2, 0, 2, 2, 2, 2, 5, 3, 1, 4, 2, 2, 0, 2, 2, 2, 5, 3, 1, 4, 2, 2, 2, 0, 2, 2, 5, 3, 1, 4, 2, 2, 2, 2, 0, 2, 5, 3, 1, 4, 2, 2, 2, 2, 2, 0, 5, 3, 1, 1, 3, 5, 5, 5, 5, 5, 0, 2, 4, 1, 1, 3, 3, 3, 3, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 8, 9, 9, 9, 9, 9, 0, 0, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 8, 9, 2, 9, 9, 9, 9, 0, 1, 2, 8, 9, 9, 3, 9, 9, 9, 0, 1, 3, 8, 9, 9, 9, 4, 9, 9, 0, 1, 4, 8, 9, 9, 9, 9, 5, 9, 0, 1, 5, 8, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 8, 9, 9, 9, 9, 9, 7, 0, 1, 8, 8, 9, 9, 9, 9, 9, 0, 8, 1, 8, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(318, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0026_valid : lpqSparseCertificateCheck lpqOrder10Cert0026 = true := by
  decide +kernel

theorem lpqOrder10Cert0026_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0026 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0026_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0026.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0026 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0026 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0026 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0026 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0026 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0026 lpqOrder10Cert0026_semantic_valid) s

theorem lpqOrder10Cert0026_real_primal_bound (x : Fin lpqOrder10Cert0026.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0026 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0026 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0026 lpqOrder10Cert0026_valid x h

def lpqOrder10Cert0027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 133,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 9, 9, 9, 9, 9, 0, 0, 0, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 9, 9, 2, 9, 9, 9, 9, 0, 0, 2, 9, 9, 9, 3, 9, 9, 9, 0, 0, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 8, 9, 9, 9, 9, 9, 7, 0, 0, 8, 8, 9, 9, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0027_valid : lpqSparseCertificateCheck lpqOrder10Cert0027 = true := by
  decide +kernel

theorem lpqOrder10Cert0027_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0027 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0027_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0027.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0027 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0027 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0027 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0027 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0027 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0027 lpqOrder10Cert0027_semantic_valid) s

theorem lpqOrder10Cert0027_real_primal_bound (x : Fin lpqOrder10Cert0027.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0027 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0027 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0027 lpqOrder10Cert0027_valid x h

def lpqOrder10Cert0028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 162,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 4, 2, 0, 4, 4, 4, 4, 5, 1, 3, 2, 2, 4, 0, 2, 2, 2, 3, 3, 1, 2, 2, 4, 2, 0, 2, 2, 3, 3, 1, 2, 2, 4, 2, 2, 0, 2, 3, 3, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 3, 5, 3, 3, 3, 3, 0, 4, 2, 3, 1, 1, 3, 3, 3, 3, 4, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 8, 9, 9, 9, 9, 0, 1, 0, 9, 1, 8, 9, 9, 9, 9, 0, 1, 1, 9, 8, 2, 9, 9, 9, 9, 0, 2, 1, 9, 9, 8, 3, 9, 9, 9, 0, 1, 3, 9, 9, 8, 9, 4, 9, 9, 0, 1, 4, 9, 9, 8, 9, 9, 5, 9, 0, 1, 5, 9, 9, 8, 9, 9, 9, 6, 0, 1, 6, 7, 9, 8, 9, 9, 9, 9, 7, 1, 0, 9, 8, 8, 9, 9, 9, 9, 0, 8, 1, 9, 9, 8, 9, 9, 9, 9, 0, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (2, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(130, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0028_valid : lpqSparseCertificateCheck lpqOrder10Cert0028 = true := by
  decide +kernel

theorem lpqOrder10Cert0028_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0028 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0028_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0028.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0028 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0028 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0028 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0028 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0028 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0028 lpqOrder10Cert0028_semantic_valid) s

theorem lpqOrder10Cert0028_real_primal_bound (x : Fin lpqOrder10Cert0028.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0028 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0028 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0028 lpqOrder10Cert0028_valid x h

def lpqOrder10Cert0029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 164,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 4, 2, 3, 1, 1, 3, 3, 3, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9, 1, 8, 9, 9, 9, 9, 0, 1, 1, 9, 8, 2, 9, 9, 9, 9, 0, 2, 2, 9, 9, 9, 3, 9, 9, 9, 0, 1, 3, 9, 9, 9, 9, 4, 9, 9, 0, 1, 4, 9, 9, 9, 9, 9, 5, 9, 0, 1, 5, 9, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 9, 9, 9, 9, 9, 9, 7, 1, 0, 9, 8, 8, 9, 9, 9, 9, 0, 8, 1, 9, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0029_valid : lpqSparseCertificateCheck lpqOrder10Cert0029 = true := by
  decide +kernel

theorem lpqOrder10Cert0029_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0029 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0029_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0029.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0029 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0029 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0029 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0029 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0029 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0029 lpqOrder10Cert0029_semantic_valid) s

theorem lpqOrder10Cert0029_real_primal_bound (x : Fin lpqOrder10Cert0029.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0029 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0029 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0029 lpqOrder10Cert0029_valid x h

def lpqOrder10Cert0030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 171,
  edges := [(0, 7), (0, 9), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 2, 1, 2, 1, 3, 0, 2, 3, 3, 3, 3, 4, 1, 2, 3, 2, 0, 3, 3, 3, 3, 4, 1, 2, 2, 3, 3, 0, 2, 2, 2, 3, 2, 1, 2, 3, 3, 2, 0, 2, 2, 3, 2, 1, 2, 3, 3, 2, 2, 0, 2, 3, 2, 1, 2, 3, 3, 2, 2, 2, 0, 3, 2, 1, 1, 4, 4, 3, 3, 3, 3, 0, 3, 2, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 9, 0, 9, 1, 8, 9, 9, 9, 9, 0, 1, 8, 9, 8, 2, 9, 9, 9, 9, 0, 2, 8, 9, 8, 8, 3, 9, 9, 9, 0, 9, 3, 9, 8, 8, 9, 4, 9, 9, 0, 9, 4, 9, 8, 8, 9, 9, 5, 9, 0, 9, 5, 9, 8, 8, 9, 9, 9, 6, 0, 9, 6, 7, 8, 8, 9, 9, 9, 9, 7, 9, 0, 9, 8, 8, 9, 9, 9, 9, 0, 8, 8, 9, 8, 8, 9, 9, 9, 9, 0, 9, 9],
  demands := [(1, 7), (2, 7)],
  weights := [25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0030_valid : lpqSparseCertificateCheck lpqOrder10Cert0030 = true := by
  decide +kernel

theorem lpqOrder10Cert0030_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0030 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0030_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0030.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0030 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0030 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0030 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0030 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0030 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0030 lpqOrder10Cert0030_semantic_valid) s

theorem lpqOrder10Cert0030_real_primal_bound (x : Fin lpqOrder10Cert0030.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0030 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0030 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0030 lpqOrder10Cert0030_valid x h

def lpqOrder10Cert0031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 182,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 4, 4, 3, 1, 3, 2, 2, 0, 4, 4, 4, 4, 3, 1, 3, 2, 4, 4, 0, 2, 2, 2, 3, 3, 1, 2, 4, 4, 2, 0, 2, 2, 3, 3, 1, 2, 4, 4, 2, 2, 0, 2, 3, 3, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 0, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 0, 8, 8, 2, 9, 9, 9, 9, 0, 2, 0, 9, 8, 8, 3, 9, 9, 9, 0, 0, 3, 9, 8, 8, 9, 4, 9, 9, 0, 0, 4, 9, 8, 8, 9, 9, 5, 9, 0, 0, 5, 9, 8, 8, 9, 9, 9, 6, 0, 0, 6, 7, 8, 8, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 8, 8, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(131, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0031_valid : lpqSparseCertificateCheck lpqOrder10Cert0031 = true := by
  decide +kernel

theorem lpqOrder10Cert0031_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0031 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0031_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0031.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0031 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0031 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0031 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0031 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0031 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0031 lpqOrder10Cert0031_semantic_valid) s

theorem lpqOrder10Cert0031_real_primal_bound (x : Fin lpqOrder10Cert0031.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0031 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0031 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0031 lpqOrder10Cert0031_valid x h

def lpqOrder10Cert0032 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 183,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 4, 4, 4, 4, 3, 1, 3, 4, 2, 4, 0, 2, 2, 2, 5, 3, 1, 4, 2, 4, 2, 0, 2, 2, 5, 3, 1, 4, 2, 4, 2, 2, 0, 2, 5, 3, 1, 4, 2, 4, 2, 2, 2, 0, 5, 3, 1, 1, 3, 3, 5, 5, 5, 5, 0, 2, 4, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 3, 1, 3, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 0, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 8, 8, 2, 9, 9, 9, 9, 0, 2, 1, 8, 9, 8, 3, 9, 9, 9, 0, 1, 3, 8, 9, 8, 9, 4, 9, 9, 0, 1, 4, 8, 9, 8, 9, 9, 5, 9, 0, 1, 5, 8, 9, 8, 9, 9, 9, 6, 0, 1, 6, 7, 8, 8, 9, 9, 9, 9, 7, 0, 1, 8, 8, 8, 9, 9, 9, 9, 0, 8, 1, 8, 9, 8, 9, 9, 9, 9, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (0, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0032_valid : lpqSparseCertificateCheck lpqOrder10Cert0032 = true := by
  decide +kernel

theorem lpqOrder10Cert0032_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0032 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0032_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0032.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0032 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0032 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0032 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0032 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0032 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0032 lpqOrder10Cert0032_semantic_valid) s

theorem lpqOrder10Cert0032_real_primal_bound (x : Fin lpqOrder10Cert0032.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0032 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0032 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0032 lpqOrder10Cert0032_valid x h

def lpqOrder10Cert0033 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 184,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 4, 4, 4, 4, 3, 1, 3, 2, 2, 4, 0, 2, 2, 2, 3, 3, 1, 2, 2, 4, 2, 0, 2, 2, 3, 3, 1, 2, 2, 4, 2, 2, 0, 2, 3, 3, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 0, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 8, 8, 2, 9, 9, 9, 9, 0, 2, 0, 9, 9, 8, 3, 9, 9, 9, 0, 0, 3, 9, 9, 8, 9, 4, 9, 9, 0, 0, 4, 9, 9, 8, 9, 9, 5, 9, 0, 0, 5, 9, 9, 8, 9, 9, 9, 6, 0, 0, 6, 7, 8, 8, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 9, 8, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0033_valid : lpqSparseCertificateCheck lpqOrder10Cert0033 = true := by
  decide +kernel

theorem lpqOrder10Cert0033_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0033 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0033_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0033.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0033 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0033 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0033 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0033 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0033 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0033 lpqOrder10Cert0033_semantic_valid) s

theorem lpqOrder10Cert0033_real_primal_bound (x : Fin lpqOrder10Cert0033.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0033 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0033 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0033 lpqOrder10Cert0033_valid x h

def lpqOrder10Cert0034 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 185,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 4, 2, 2, 0, 2, 2, 2, 5, 3, 1, 4, 2, 2, 2, 0, 2, 2, 5, 3, 1, 4, 2, 2, 2, 2, 0, 2, 5, 3, 1, 4, 2, 2, 2, 2, 2, 0, 5, 3, 1, 1, 3, 3, 5, 5, 5, 5, 0, 2, 4, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 0, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 8, 8, 2, 9, 9, 9, 9, 0, 2, 2, 8, 9, 9, 3, 9, 9, 9, 0, 1, 3, 8, 9, 9, 9, 4, 9, 9, 0, 1, 4, 8, 9, 9, 9, 9, 5, 9, 0, 1, 5, 8, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 8, 8, 9, 9, 9, 9, 7, 0, 1, 8, 8, 8, 9, 9, 9, 9, 0, 8, 1, 8, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (0, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0034_valid : lpqSparseCertificateCheck lpqOrder10Cert0034 = true := by
  decide +kernel

theorem lpqOrder10Cert0034_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0034 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0034_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0034.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0034 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0034 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0034 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0034 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0034 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0034 lpqOrder10Cert0034_semantic_valid) s

theorem lpqOrder10Cert0034_real_primal_bound (x : Fin lpqOrder10Cert0034.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0034 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0034 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0034 lpqOrder10Cert0034_valid x h

def lpqOrder10Cert0035 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 186,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 0, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 8, 8, 2, 9, 9, 9, 9, 0, 2, 2, 9, 9, 9, 3, 9, 9, 9, 0, 0, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 8, 8, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0035_valid : lpqSparseCertificateCheck lpqOrder10Cert0035 = true := by
  decide +kernel

theorem lpqOrder10Cert0035_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0035 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0035_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0035.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0035 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0035 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0035 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0035 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0035 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0035 lpqOrder10Cert0035_semantic_valid) s

theorem lpqOrder10Cert0035_real_primal_bound (x : Fin lpqOrder10Cert0035.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0035 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0035 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0035 lpqOrder10Cert0035_valid x h

def lpqOrder10Cert0036 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 196,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 2, 5, 5, 5, 5, 3, 1, 4, 2, 2, 0, 5, 5, 5, 5, 3, 1, 4, 3, 5, 5, 0, 2, 2, 2, 2, 4, 1, 3, 5, 5, 2, 0, 2, 2, 2, 4, 1, 3, 5, 5, 2, 2, 0, 2, 2, 4, 1, 3, 5, 5, 2, 2, 2, 0, 2, 4, 1, 1, 3, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 4, 4, 4, 4, 2, 0, 3, 2, 4, 4, 1, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 0, 7, 8, 1, 8, 9, 9, 9, 9, 0, 1, 7, 8, 8, 2, 9, 9, 9, 9, 0, 2, 7, 7, 8, 8, 3, 9, 9, 9, 9, 0, 3, 7, 8, 8, 9, 4, 9, 9, 9, 0, 4, 7, 8, 8, 9, 9, 5, 9, 9, 0, 5, 7, 8, 8, 9, 9, 9, 6, 9, 0, 6, 7, 8, 8, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 0, 8, 7, 7, 8, 8, 9, 9, 9, 9, 9, 0, 9],
  demands := [(1, 9), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(131, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0036_valid : lpqSparseCertificateCheck lpqOrder10Cert0036 = true := by
  decide +kernel

theorem lpqOrder10Cert0036_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0036 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0036_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0036.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0036 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0036 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0036 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0036 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0036 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0036 lpqOrder10Cert0036_semantic_valid) s

theorem lpqOrder10Cert0036_real_primal_bound (x : Fin lpqOrder10Cert0036.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0036 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0036 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0036 lpqOrder10Cert0036_valid x h

def lpqOrder10Cert0037 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 199,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 4, 2, 1, 3, 3, 3, 2, 0, 2, 2, 4, 2, 1, 3, 3, 3, 2, 2, 0, 2, 4, 2, 1, 3, 3, 3, 2, 2, 2, 0, 4, 2, 1, 1, 3, 3, 4, 4, 4, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 3, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 0, 8, 8, 1, 8, 9, 9, 9, 9, 0, 1, 8, 8, 8, 2, 9, 9, 9, 9, 0, 2, 8, 8, 8, 8, 3, 9, 9, 9, 0, 9, 3, 8, 8, 8, 9, 4, 9, 9, 0, 9, 4, 8, 8, 8, 9, 9, 5, 9, 0, 9, 5, 8, 8, 8, 9, 9, 9, 6, 0, 9, 6, 7, 8, 8, 9, 9, 9, 9, 7, 0, 8, 8, 8, 8, 9, 9, 9, 9, 0, 8, 8, 8, 8, 8, 9, 9, 9, 9, 0, 9, 9],
  demands := [(3, 7), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0037_valid : lpqSparseCertificateCheck lpqOrder10Cert0037 = true := by
  decide +kernel

theorem lpqOrder10Cert0037_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0037 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0037_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0037.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0037 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0037 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0037 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0037 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0037 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0037 lpqOrder10Cert0037_semantic_valid) s

theorem lpqOrder10Cert0037_real_primal_bound (x : Fin lpqOrder10Cert0037.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0037 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0037 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0037 lpqOrder10Cert0037_valid x h

def lpqOrder10Cert0038 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 202,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 2, 2, 1, 3, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 9, 0, 0, 7, 8, 1, 8, 9, 9, 9, 9, 0, 1, 8, 8, 8, 2, 9, 9, 9, 9, 0, 2, 8, 7, 8, 8, 3, 9, 9, 9, 9, 9, 3, 7, 8, 8, 9, 4, 9, 9, 9, 9, 4, 7, 8, 8, 9, 9, 5, 9, 9, 9, 5, 7, 8, 8, 9, 9, 9, 6, 9, 9, 6, 7, 8, 8, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 0, 8, 8, 7, 8, 8, 9, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0038_valid : lpqSparseCertificateCheck lpqOrder10Cert0038 = true := by
  decide +kernel

theorem lpqOrder10Cert0038_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0038 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0038_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0038.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0038 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0038 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0038 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0038 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0038 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0038 lpqOrder10Cert0038_semantic_valid) s

theorem lpqOrder10Cert0038_real_primal_bound (x : Fin lpqOrder10Cert0038.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0038 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0038 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0038 lpqOrder10Cert0038_valid x h

def lpqOrder10Cert0039 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 221,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 4, 2, 0, 2, 4, 4, 4, 5, 1, 3, 4, 2, 2, 0, 4, 4, 4, 5, 1, 3, 2, 2, 4, 4, 0, 2, 2, 3, 3, 1, 2, 2, 4, 4, 2, 0, 2, 3, 3, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 3, 5, 5, 3, 3, 3, 0, 4, 2, 3, 1, 1, 1, 3, 3, 3, 4, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 9, 9, 0, 1, 0, 9, 1, 8, 8, 9, 9, 9, 0, 1, 1, 9, 8, 2, 8, 9, 9, 9, 0, 2, 1, 9, 8, 8, 3, 9, 9, 9, 0, 3, 1, 9, 9, 8, 8, 4, 9, 9, 0, 1, 4, 9, 9, 8, 8, 9, 5, 9, 0, 1, 5, 9, 9, 8, 8, 9, 9, 6, 0, 1, 6, 7, 9, 8, 8, 9, 9, 9, 7, 1, 0, 9, 8, 8, 8, 9, 9, 9, 0, 8, 1, 9, 9, 8, 8, 9, 9, 9, 0, 1, 9],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0039_valid : lpqSparseCertificateCheck lpqOrder10Cert0039 = true := by
  decide +kernel

theorem lpqOrder10Cert0039_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0039 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0039_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0039.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0039 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0039 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0039 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0039 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0039 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0039 lpqOrder10Cert0039_semantic_valid) s

theorem lpqOrder10Cert0039_real_primal_bound (x : Fin lpqOrder10Cert0039.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0039 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0039 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0039 lpqOrder10Cert0039_valid x h

def lpqOrder10Cert0040 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 223,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 4, 2, 2, 0, 4, 4, 4, 5, 1, 3, 2, 2, 2, 4, 0, 2, 2, 3, 3, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 3, 3, 5, 3, 3, 3, 0, 4, 2, 3, 1, 1, 1, 3, 3, 3, 4, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 8, 9, 9, 9, 0, 1, 0, 9, 1, 8, 8, 9, 9, 9, 0, 1, 1, 9, 8, 2, 8, 9, 9, 9, 0, 2, 2, 9, 8, 8, 3, 9, 9, 9, 0, 3, 1, 9, 9, 9, 8, 4, 9, 9, 0, 1, 4, 9, 9, 9, 8, 9, 5, 9, 0, 1, 5, 9, 9, 9, 8, 9, 9, 6, 0, 1, 6, 7, 9, 9, 8, 9, 9, 9, 7, 1, 0, 9, 8, 8, 8, 9, 9, 9, 0, 8, 1, 9, 9, 9, 8, 9, 9, 9, 0, 1, 9],
  demands := [(0, 3), (3, 4), (3, 5), (3, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0040_valid : lpqSparseCertificateCheck lpqOrder10Cert0040 = true := by
  decide +kernel

theorem lpqOrder10Cert0040_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0040 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0040_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0040.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0040 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0040 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0040 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0040 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0040 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0040 lpqOrder10Cert0040_semantic_valid) s

theorem lpqOrder10Cert0040_real_primal_bound (x : Fin lpqOrder10Cert0040.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0040 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0040 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0040 lpqOrder10Cert0040_valid x h

def lpqOrder10Cert0041 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 225,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 4, 2, 3, 1, 1, 1, 3, 3, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9, 1, 8, 8, 9, 9, 9, 0, 1, 1, 9, 8, 2, 8, 9, 9, 9, 0, 2, 2, 9, 8, 8, 3, 9, 9, 9, 0, 3, 3, 9, 9, 9, 9, 4, 9, 9, 0, 1, 4, 9, 9, 9, 9, 9, 5, 9, 0, 1, 5, 9, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 9, 9, 9, 9, 9, 9, 7, 1, 0, 9, 8, 8, 8, 9, 9, 9, 0, 8, 1, 9, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0041_valid : lpqSparseCertificateCheck lpqOrder10Cert0041 = true := by
  decide +kernel

theorem lpqOrder10Cert0041_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0041 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0041_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0041.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0041 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0041 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0041 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0041 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0041 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0041 lpqOrder10Cert0041_semantic_valid) s

theorem lpqOrder10Cert0041_real_primal_bound (x : Fin lpqOrder10Cert0041.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0041 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0041 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0041 lpqOrder10Cert0041_valid x h

def lpqOrder10Cert0042 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 228,
  edges := [(0, 7), (0, 9), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 2, 1, 2, 1, 3, 0, 2, 2, 3, 3, 3, 4, 1, 2, 3, 2, 0, 2, 3, 3, 3, 4, 1, 2, 3, 2, 2, 0, 3, 3, 3, 4, 1, 2, 2, 3, 3, 3, 0, 2, 2, 3, 2, 1, 2, 3, 3, 3, 2, 0, 2, 3, 2, 1, 2, 3, 3, 3, 2, 2, 0, 3, 2, 1, 1, 4, 4, 4, 3, 3, 3, 0, 3, 2, 2, 1, 1, 1, 2, 2, 2, 3, 0, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 9, 0, 9, 1, 8, 8, 9, 9, 9, 0, 1, 8, 9, 8, 2, 8, 9, 9, 9, 0, 2, 8, 9, 8, 8, 3, 9, 9, 9, 0, 3, 8, 9, 8, 8, 8, 4, 9, 9, 0, 9, 4, 9, 8, 8, 8, 9, 5, 9, 0, 9, 5, 9, 8, 8, 8, 9, 9, 6, 0, 9, 6, 7, 8, 8, 8, 9, 9, 9, 7, 9, 0, 9, 8, 8, 8, 9, 9, 9, 0, 8, 8, 9, 8, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(1, 7), (2, 7), (3, 7)],
  weights := [25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0042_valid : lpqSparseCertificateCheck lpqOrder10Cert0042 = true := by
  decide +kernel

theorem lpqOrder10Cert0042_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0042 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0042_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0042.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0042 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0042 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0042 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0042 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0042 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0042 lpqOrder10Cert0042_semantic_valid) s

theorem lpqOrder10Cert0042_real_primal_bound (x : Fin lpqOrder10Cert0042.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0042 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0042 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0042 lpqOrder10Cert0042_valid x h

def lpqOrder10Cert0043 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 236,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 3, 1, 3, 2, 2, 0, 2, 4, 4, 4, 3, 1, 3, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 4, 4, 4, 0, 2, 2, 3, 3, 1, 2, 4, 4, 4, 2, 0, 2, 3, 3, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 0, 8, 1, 8, 8, 9, 9, 9, 0, 1, 0, 8, 8, 2, 8, 9, 9, 9, 0, 2, 0, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 8, 8, 8, 4, 9, 9, 0, 0, 4, 9, 8, 8, 8, 9, 5, 9, 0, 0, 5, 9, 8, 8, 8, 9, 9, 6, 0, 0, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 8, 8, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(135, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0043_valid : lpqSparseCertificateCheck lpqOrder10Cert0043 = true := by
  decide +kernel

theorem lpqOrder10Cert0043_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0043 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0043_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0043.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0043 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0043 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0043 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0043 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0043 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0043 lpqOrder10Cert0043_semantic_valid) s

theorem lpqOrder10Cert0043_real_primal_bound (x : Fin lpqOrder10Cert0043.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0043 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0043 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0043 lpqOrder10Cert0043_valid x h

def lpqOrder10Cert0044 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 237,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 4, 4, 4, 3, 1, 3, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 2, 4, 4, 0, 2, 2, 3, 3, 1, 2, 2, 4, 4, 2, 0, 2, 3, 3, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 0, 8, 1, 8, 8, 9, 9, 9, 0, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 0, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 9, 8, 8, 4, 9, 9, 0, 0, 4, 9, 9, 8, 8, 9, 5, 9, 0, 0, 5, 9, 9, 8, 8, 9, 9, 6, 0, 0, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 8, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0044_valid : lpqSparseCertificateCheck lpqOrder10Cert0044 = true := by
  decide +kernel

theorem lpqOrder10Cert0044_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0044 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0044_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0044.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0044 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0044 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0044 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0044 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0044 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0044 lpqOrder10Cert0044_semantic_valid) s

theorem lpqOrder10Cert0044_real_primal_bound (x : Fin lpqOrder10Cert0044.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0044 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0044 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0044 lpqOrder10Cert0044_valid x h

def lpqOrder10Cert0045 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 238,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 4, 2, 2, 4, 0, 2, 2, 5, 3, 1, 4, 2, 2, 4, 2, 0, 2, 5, 3, 1, 4, 2, 2, 4, 2, 2, 0, 5, 3, 1, 1, 3, 3, 3, 5, 5, 5, 0, 2, 4, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 3, 1, 1, 3, 1, 1, 1, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 1, 8, 1, 8, 8, 9, 9, 9, 0, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 1, 8, 9, 9, 8, 4, 9, 9, 0, 1, 4, 8, 9, 9, 8, 9, 5, 9, 0, 1, 5, 8, 9, 9, 8, 9, 9, 6, 0, 1, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 1, 8, 8, 8, 8, 9, 9, 9, 0, 8, 1, 8, 9, 9, 8, 9, 9, 9, 0, 1, 9],
  demands := [(0, 4), (0, 5), (0, 6), (3, 4), (3, 5), (3, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0045_valid : lpqSparseCertificateCheck lpqOrder10Cert0045 = true := by
  decide +kernel

theorem lpqOrder10Cert0045_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0045 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0045_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0045.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0045 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0045 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0045 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0045 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0045 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0045 lpqOrder10Cert0045_semantic_valid) s

theorem lpqOrder10Cert0045_real_primal_bound (x : Fin lpqOrder10Cert0045.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0045 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0045 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0045 lpqOrder10Cert0045_valid x h

def lpqOrder10Cert0046 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 239,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 2, 2, 4, 0, 2, 2, 3, 3, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 0, 8, 1, 8, 8, 9, 9, 9, 0, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 9, 9, 8, 4, 9, 9, 0, 0, 4, 9, 9, 9, 8, 9, 5, 9, 0, 0, 5, 9, 9, 9, 8, 9, 9, 6, 0, 0, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 8, 9, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0046_valid : lpqSparseCertificateCheck lpqOrder10Cert0046 = true := by
  decide +kernel

theorem lpqOrder10Cert0046_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0046 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0046_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0046.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0046 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0046 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0046 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0046 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0046 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0046 lpqOrder10Cert0046_semantic_valid) s

theorem lpqOrder10Cert0046_real_primal_bound (x : Fin lpqOrder10Cert0046.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0046 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0046 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0046 lpqOrder10Cert0046_valid x h

def lpqOrder10Cert0047 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 240,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 4, 2, 2, 2, 0, 2, 2, 5, 3, 1, 4, 2, 2, 2, 2, 0, 2, 5, 3, 1, 4, 2, 2, 2, 2, 2, 0, 5, 3, 1, 1, 3, 3, 3, 5, 5, 5, 0, 2, 4, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 1, 8, 1, 8, 8, 9, 9, 9, 0, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 8, 9, 9, 9, 4, 9, 9, 0, 1, 4, 8, 9, 9, 9, 9, 5, 9, 0, 1, 5, 8, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 1, 8, 8, 8, 8, 9, 9, 9, 0, 8, 1, 8, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(0, 4), (0, 5), (0, 6), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0047_valid : lpqSparseCertificateCheck lpqOrder10Cert0047 = true := by
  decide +kernel

theorem lpqOrder10Cert0047_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0047 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0047_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0047.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0047 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0047 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0047 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0047 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0047 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0047 lpqOrder10Cert0047_semantic_valid) s

theorem lpqOrder10Cert0047_real_primal_bound (x : Fin lpqOrder10Cert0047.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0047 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0047 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0047 lpqOrder10Cert0047_valid x h

end Erdos23
