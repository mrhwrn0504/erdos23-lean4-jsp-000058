module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1536 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4011,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 9, 0, 2, 0, 0, 6, 1, 8, 8, 7, 9, 1, 2, 1, 0, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 2, 9, 6, 9, 9, 7, 5, 0, 2, 0, 5, 6, 6, 8, 8, 7, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 7, 9, 0, 2, 8, 0, 9, 6, 9, 9, 7, 9, 0, 2, 0, 9],
  demands := [(0, 4), (1, 4), (1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1536_valid : lpqSparseCertificateCheck lpqOrder10Cert1536 = true := by
  decide +kernel

theorem lpqOrder10Cert1536_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1536 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1536_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1536.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1536 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1536 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1536 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1536 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1536 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1536 lpqOrder10Cert1536_semantic_valid) s

theorem lpqOrder10Cert1536_real_primal_bound (x : Fin lpqOrder10Cert1536.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1536 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1536 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1536 lpqOrder10Cert1536_valid x h

def lpqOrder10Cert1537 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4012,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 0, 6, 1, 8, 8, 9, 9, 1, 2, 1, 0, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 2, 9, 8, 7, 7, 4, 9, 0, 4, 2, 4, 9, 6, 9, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 9, 9, 0, 2, 8, 0, 9, 6, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 4), (1, 5), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1537_valid : lpqSparseCertificateCheck lpqOrder10Cert1537 = true := by
  decide +kernel

theorem lpqOrder10Cert1537_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1537 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1537_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1537.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1537 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1537 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1537 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1537 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1537 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1537 lpqOrder10Cert1537_semantic_valid) s

theorem lpqOrder10Cert1537_real_primal_bound (x : Fin lpqOrder10Cert1537.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1537 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1537 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1537 lpqOrder10Cert1537_valid x h

def lpqOrder10Cert1538 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4013,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 0, 0, 8, 6, 2, 7, 7, 9, 0, 2, 2, 2, 8, 6, 7, 3, 7, 9, 0, 3, 3, 3, 8, 6, 7, 7, 4, 9, 0, 4, 4, 2, 9, 6, 9, 9, 8, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 6, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 0, 9, 6, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1538_valid : lpqSparseCertificateCheck lpqOrder10Cert1538 = true := by
  decide +kernel

theorem lpqOrder10Cert1538_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1538 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1538_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1538.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1538 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1538 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1538 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1538 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1538 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1538 lpqOrder10Cert1538_semantic_valid) s

theorem lpqOrder10Cert1538_real_primal_bound (x : Fin lpqOrder10Cert1538.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1538 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1538 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1538 lpqOrder10Cert1538_valid x h

def lpqOrder10Cert1539 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4014,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 1, 6, 1, 9, 9, 8, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 9, 0, 2, 2, 2, 8, 9, 7, 3, 7, 9, 0, 3, 3, 3, 8, 9, 7, 7, 4, 9, 0, 4, 4, 2, 6, 9, 9, 9, 7, 5, 1, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 1, 8, 9, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 2, 6, 9, 9, 9, 7, 9, 1, 2, 2, 9],
  demands := [(0, 5), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1539_valid : lpqSparseCertificateCheck lpqOrder10Cert1539 = true := by
  decide +kernel

theorem lpqOrder10Cert1539_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1539 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1539_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1539.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1539 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1539 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1539 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1539 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1539 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1539 lpqOrder10Cert1539_semantic_valid) s

theorem lpqOrder10Cert1539_real_primal_bound (x : Fin lpqOrder10Cert1539.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1539 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1539 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1539 lpqOrder10Cert1539_valid x h

def lpqOrder10Cert1540 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4015,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 4, 2, 9, 6, 9, 9, 8, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 6, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1540_valid : lpqSparseCertificateCheck lpqOrder10Cert1540 = true := by
  decide +kernel

theorem lpqOrder10Cert1540_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1540 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1540_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1540.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1540 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1540 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1540 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1540 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1540 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1540 lpqOrder10Cert1540_semantic_valid) s

theorem lpqOrder10Cert1540_real_primal_bound (x : Fin lpqOrder10Cert1540.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1540 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1540 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1540 lpqOrder10Cert1540_valid x h

def lpqOrder10Cert1541 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4016,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 4, 4, 6, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 4, 6, 2, 2, 0, 4, 5, 1, 3, 3, 2, 4, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 8, 0, 2, 0, 0, 6, 1, 8, 8, 7, 8, 1, 2, 0, 0, 8, 6, 2, 7, 7, 8, 0, 2, 2, 2, 8, 6, 7, 3, 7, 8, 0, 3, 3, 3, 8, 6, 7, 7, 4, 8, 0, 4, 2, 2, 8, 6, 8, 8, 7, 5, 0, 2, 5, 5, 6, 6, 8, 8, 7, 8, 6, 2, 0, 0, 8, 6, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 7, 8, 0, 2, 8, 0, 9, 6, 9, 9, 7, 9, 0, 2, 0, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(8, ((49 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (41, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1541_valid : lpqSparseCertificateCheck lpqOrder10Cert1541 = true := by
  decide +kernel

theorem lpqOrder10Cert1541_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1541 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1541_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1541.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1541 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1541 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1541 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1541 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1541 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1541 lpqOrder10Cert1541_semantic_valid) s

theorem lpqOrder10Cert1541_real_primal_bound (x : Fin lpqOrder10Cert1541.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1541 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1541 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1541 lpqOrder10Cert1541_valid x h

def lpqOrder10Cert1542 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4017,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 8, 0, 2, 0, 1, 6, 1, 9, 9, 7, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 8, 0, 2, 2, 2, 8, 9, 7, 3, 7, 8, 0, 3, 3, 3, 8, 9, 7, 7, 4, 8, 0, 4, 2, 2, 8, 9, 8, 8, 7, 5, 0, 2, 5, 5, 6, 6, 8, 8, 7, 8, 6, 2, 0, 1, 8, 9, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 7, 8, 0, 2, 8, 2, 6, 9, 9, 9, 7, 9, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1542_valid : lpqSparseCertificateCheck lpqOrder10Cert1542 = true := by
  decide +kernel

theorem lpqOrder10Cert1542_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1542 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1542_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1542.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1542 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1542 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1542 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1542 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1542 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1542 lpqOrder10Cert1542_semantic_valid) s

theorem lpqOrder10Cert1542_real_primal_bound (x : Fin lpqOrder10Cert1542.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1542 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1542 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1542 lpqOrder10Cert1542_valid x h

def lpqOrder10Cert1543 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4018,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 8, 0, 2, 0, 0, 6, 1, 9, 9, 7, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 8, 0, 2, 2, 2, 8, 9, 7, 3, 7, 8, 0, 3, 3, 3, 8, 9, 7, 7, 4, 8, 0, 4, 2, 2, 8, 9, 8, 8, 7, 5, 0, 2, 5, 5, 6, 6, 8, 8, 7, 8, 6, 2, 0, 0, 8, 9, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 7, 8, 0, 2, 8, 0, 9, 9, 9, 9, 7, 9, 0, 2, 0, 9],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1543_valid : lpqSparseCertificateCheck lpqOrder10Cert1543 = true := by
  decide +kernel

theorem lpqOrder10Cert1543_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1543 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1543_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1543.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1543 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1543 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1543 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1543 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1543 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1543 lpqOrder10Cert1543_semantic_valid) s

theorem lpqOrder10Cert1543_real_primal_bound (x : Fin lpqOrder10Cert1543.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1543 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1543 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1543 lpqOrder10Cert1543_valid x h

def lpqOrder10Cert1544 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4019,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 0, 6, 1, 8, 8, 9, 8, 1, 2, 0, 0, 8, 6, 2, 7, 7, 8, 0, 2, 2, 2, 8, 6, 7, 3, 7, 8, 0, 3, 3, 2, 9, 6, 7, 7, 4, 9, 0, 4, 2, 4, 8, 6, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 0, 8, 6, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 9, 8, 0, 2, 8, 0, 9, 6, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1544_valid : lpqSparseCertificateCheck lpqOrder10Cert1544 = true := by
  decide +kernel

theorem lpqOrder10Cert1544_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1544 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1544_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1544.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1544 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1544 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1544 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1544 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1544 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1544 lpqOrder10Cert1544_semantic_valid) s

theorem lpqOrder10Cert1544_real_primal_bound (x : Fin lpqOrder10Cert1544.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1544 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1544 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1544 lpqOrder10Cert1544_valid x h

def lpqOrder10Cert1545 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4020,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 4, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 1, 6, 1, 9, 8, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 8, 0, 2, 2, 2, 8, 9, 7, 3, 7, 8, 0, 3, 3, 2, 8, 9, 7, 7, 4, 9, 1, 4, 2, 4, 8, 9, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 1, 8, 9, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 7, 8, 0, 2, 8, 2, 6, 9, 9, 7, 9, 9, 1, 2, 2, 9],
  demands := [(0, 4), (1, 3), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1545_valid : lpqSparseCertificateCheck lpqOrder10Cert1545 = true := by
  decide +kernel

theorem lpqOrder10Cert1545_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1545 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1545_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1545.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1545 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1545 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1545 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1545 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1545 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1545 lpqOrder10Cert1545_semantic_valid) s

theorem lpqOrder10Cert1545_real_primal_bound (x : Fin lpqOrder10Cert1545.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1545 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1545 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1545 lpqOrder10Cert1545_valid x h

def lpqOrder10Cert1546 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4021,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 0, 6, 1, 9, 8, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 8, 0, 2, 2, 2, 8, 9, 7, 3, 7, 8, 0, 3, 3, 2, 9, 9, 7, 7, 4, 9, 0, 4, 2, 4, 8, 9, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 0, 8, 9, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 9, 8, 0, 2, 8, 0, 9, 9, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1546_valid : lpqSparseCertificateCheck lpqOrder10Cert1546 = true := by
  decide +kernel

theorem lpqOrder10Cert1546_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1546 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1546_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1546.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1546 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1546 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1546 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1546 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1546 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1546 lpqOrder10Cert1546_semantic_valid) s

theorem lpqOrder10Cert1546_real_primal_bound (x : Fin lpqOrder10Cert1546.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1546 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1546 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1546 lpqOrder10Cert1546_valid x h

def lpqOrder10Cert1547 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4022,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 3, 2, 0, 4, 4, 6, 4, 1, 5, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 4, 6, 2, 2, 0, 2, 5, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 4, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 8, 0, 2, 0, 2, 6, 1, 8, 8, 7, 8, 1, 2, 0, 2, 8, 6, 2, 7, 7, 8, 0, 2, 2, 2, 8, 6, 7, 3, 7, 8, 0, 3, 3, 3, 8, 6, 7, 7, 4, 9, 0, 4, 2, 4, 8, 6, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 7, 8, 6, 2, 0, 2, 8, 6, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 7, 8, 0, 2, 8, 2, 8, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1547_valid : lpqSparseCertificateCheck lpqOrder10Cert1547 = true := by
  decide +kernel

theorem lpqOrder10Cert1547_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1547 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1547_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1547.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1547 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1547 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1547 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1547 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1547 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1547 lpqOrder10Cert1547_semantic_valid) s

theorem lpqOrder10Cert1547_real_primal_bound (x : Fin lpqOrder10Cert1547.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1547 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1547 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1547 lpqOrder10Cert1547_valid x h

def lpqOrder10Cert1548 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4023,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 0, 6, 1, 8, 8, 9, 8, 1, 2, 0, 0, 8, 6, 2, 7, 7, 8, 0, 2, 2, 2, 8, 6, 7, 3, 7, 8, 0, 3, 3, 3, 9, 6, 7, 7, 4, 9, 0, 4, 2, 4, 8, 6, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 0, 8, 6, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 9, 8, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1548_valid : lpqSparseCertificateCheck lpqOrder10Cert1548 = true := by
  decide +kernel

theorem lpqOrder10Cert1548_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1548 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1548_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1548.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1548 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1548 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1548 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1548 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1548 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1548 lpqOrder10Cert1548_semantic_valid) s

theorem lpqOrder10Cert1548_real_primal_bound (x : Fin lpqOrder10Cert1548.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1548 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1548 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1548 lpqOrder10Cert1548_valid x h

def lpqOrder10Cert1549 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4024,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 1, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 8, 0, 2, 2, 2, 8, 9, 7, 3, 7, 8, 0, 3, 3, 3, 8, 9, 7, 7, 4, 9, 1, 4, 2, 4, 8, 9, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 1, 8, 9, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 7, 8, 0, 2, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [(0, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1549_valid : lpqSparseCertificateCheck lpqOrder10Cert1549 = true := by
  decide +kernel

theorem lpqOrder10Cert1549_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1549 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1549_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1549.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1549 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1549 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1549 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1549 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1549 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1549 lpqOrder10Cert1549_semantic_valid) s

theorem lpqOrder10Cert1549_real_primal_bound (x : Fin lpqOrder10Cert1549.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1549 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1549 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1549 lpqOrder10Cert1549_valid x h

def lpqOrder10Cert1550 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4025,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 0, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 8, 0, 2, 2, 2, 8, 9, 7, 3, 7, 8, 0, 3, 3, 3, 9, 9, 7, 7, 4, 9, 0, 4, 2, 4, 8, 9, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 0, 8, 9, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 9, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1550_valid : lpqSparseCertificateCheck lpqOrder10Cert1550 = true := by
  decide +kernel

theorem lpqOrder10Cert1550_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1550 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1550_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1550.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1550 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1550 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1550 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1550 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1550 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1550 lpqOrder10Cert1550_semantic_valid) s

theorem lpqOrder10Cert1550_real_primal_bound (x : Fin lpqOrder10Cert1550.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1550 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1550 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1550 lpqOrder10Cert1550_valid x h

def lpqOrder10Cert1551 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4028,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 4, 2, 9, 9, 9, 9, 8, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1551_valid : lpqSparseCertificateCheck lpqOrder10Cert1551 = true := by
  decide +kernel

theorem lpqOrder10Cert1551_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1551 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1551_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1551.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1551 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1551 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1551 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1551 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1551 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1551 lpqOrder10Cert1551_semantic_valid) s

theorem lpqOrder10Cert1551_real_primal_bound (x : Fin lpqOrder10Cert1551.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1551 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1551 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1551 lpqOrder10Cert1551_valid x h

def lpqOrder10Cert1552 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4029,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 8, 0, 2, 0, 0, 6, 1, 8, 8, 7, 8, 1, 2, 1, 1, 8, 8, 2, 7, 7, 8, 0, 2, 2, 2, 8, 8, 7, 3, 7, 8, 0, 3, 3, 3, 8, 8, 7, 7, 4, 8, 0, 4, 2, 2, 8, 8, 8, 8, 7, 5, 0, 2, 5, 5, 6, 6, 8, 8, 7, 8, 6, 2, 0, 0, 8, 8, 7, 7, 7, 8, 0, 7, 2, 2, 8, 8, 8, 8, 7, 8, 0, 2, 8, 0, 9, 9, 9, 9, 7, 9, 0, 2, 0, 9],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1552_valid : lpqSparseCertificateCheck lpqOrder10Cert1552 = true := by
  decide +kernel

theorem lpqOrder10Cert1552_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1552 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1552_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1552.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1552 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1552 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1552 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1552 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1552 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1552 lpqOrder10Cert1552_semantic_valid) s

theorem lpqOrder10Cert1552_real_primal_bound (x : Fin lpqOrder10Cert1552.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1552 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1552 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1552 lpqOrder10Cert1552_valid x h

def lpqOrder10Cert1553 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4030,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 0, 6, 1, 8, 8, 9, 8, 1, 2, 1, 1, 8, 8, 2, 7, 7, 8, 0, 2, 2, 2, 8, 8, 7, 3, 7, 8, 0, 3, 3, 2, 9, 9, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 0, 8, 8, 7, 7, 7, 8, 0, 7, 2, 2, 8, 8, 8, 8, 9, 8, 0, 2, 8, 0, 9, 9, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1553_valid : lpqSparseCertificateCheck lpqOrder10Cert1553 = true := by
  decide +kernel

theorem lpqOrder10Cert1553_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1553 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1553_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1553.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1553 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1553 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1553 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1553 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1553 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1553 lpqOrder10Cert1553_semantic_valid) s

theorem lpqOrder10Cert1553_real_primal_bound (x : Fin lpqOrder10Cert1553.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1553 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1553 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1553 lpqOrder10Cert1553_valid x h

def lpqOrder10Cert1554 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4031,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 0, 6, 1, 8, 8, 9, 8, 1, 2, 1, 0, 8, 8, 2, 7, 7, 8, 0, 2, 2, 2, 8, 8, 7, 3, 7, 8, 0, 3, 3, 3, 9, 8, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 0, 8, 8, 7, 7, 7, 8, 0, 7, 2, 2, 8, 8, 8, 8, 9, 8, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1554_valid : lpqSparseCertificateCheck lpqOrder10Cert1554 = true := by
  decide +kernel

theorem lpqOrder10Cert1554_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1554 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1554_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1554.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1554 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1554 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1554 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1554 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1554 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1554 lpqOrder10Cert1554_semantic_valid) s

theorem lpqOrder10Cert1554_real_primal_bound (x : Fin lpqOrder10Cert1554.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1554 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1554 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1554 lpqOrder10Cert1554_valid x h

def lpqOrder10Cert1555 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4032,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 0, 0, 6, 1, 8, 8, 9, 8, 1, 2, 1, 1, 8, 8, 2, 7, 7, 8, 0, 2, 2, 2, 8, 8, 7, 3, 7, 8, 0, 3, 3, 3, 9, 9, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 0, 0, 8, 8, 7, 7, 7, 8, 0, 7, 2, 2, 8, 8, 8, 8, 9, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1555_valid : lpqSparseCertificateCheck lpqOrder10Cert1555 = true := by
  decide +kernel

theorem lpqOrder10Cert1555_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1555 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1555_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1555.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1555 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1555 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1555 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1555 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1555 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1555 lpqOrder10Cert1555_semantic_valid) s

theorem lpqOrder10Cert1555_real_primal_bound (x : Fin lpqOrder10Cert1555.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1555 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1555 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1555 lpqOrder10Cert1555_valid x h

def lpqOrder10Cert1556 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4033,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 5, 1, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 9, 0, 2, 0, 2, 6, 1, 8, 8, 7, 9, 1, 2, 1, 2, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 8, 8, 7, 9, 6, 2, 0, 2, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 7, 9, 0, 2, 8, 2, 8, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1556_valid : lpqSparseCertificateCheck lpqOrder10Cert1556 = true := by
  decide +kernel

theorem lpqOrder10Cert1556_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1556 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1556_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1556.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1556 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1556 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1556 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1556 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1556 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1556 lpqOrder10Cert1556_semantic_valid) s

theorem lpqOrder10Cert1556_real_primal_bound (x : Fin lpqOrder10Cert1556.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1556 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1556 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1556 lpqOrder10Cert1556_valid x h

def lpqOrder10Cert1557 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4034,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 4, 4, 4, 6, 1, 5, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 4, 6, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 4, 2, 4, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 2, 6, 1, 8, 8, 8, 9, 1, 2, 0, 2, 8, 6, 2, 7, 7, 9, 0, 2, 2, 2, 8, 6, 7, 3, 7, 9, 0, 3, 3, 3, 8, 6, 7, 7, 4, 9, 0, 4, 4, 4, 8, 6, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 2, 8, 6, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 2, 8, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1557_valid : lpqSparseCertificateCheck lpqOrder10Cert1557 = true := by
  decide +kernel

theorem lpqOrder10Cert1557_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1557 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1557_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1557.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1557 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1557 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1557 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1557 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1557 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1557 lpqOrder10Cert1557_semantic_valid) s

theorem lpqOrder10Cert1557_real_primal_bound (x : Fin lpqOrder10Cert1557.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1557 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1557 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1557 lpqOrder10Cert1557_valid x h

def lpqOrder10Cert1558 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4035,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 2, 6, 1, 8, 8, 8, 9, 1, 2, 1, 2, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 4, 4, 8, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 2, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 2, 8, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1558_valid : lpqSparseCertificateCheck lpqOrder10Cert1558 = true := by
  decide +kernel

theorem lpqOrder10Cert1558_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1558 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1558_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1558.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1558 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1558 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1558 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1558 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1558 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1558 lpqOrder10Cert1558_semantic_valid) s

theorem lpqOrder10Cert1558_real_primal_bound (x : Fin lpqOrder10Cert1558.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1558 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1558 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1558 lpqOrder10Cert1558_valid x h

def lpqOrder10Cert1559 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4036,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 5, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 8, 0, 2, 0, 2, 6, 1, 8, 8, 7, 8, 1, 2, 1, 2, 8, 8, 2, 7, 7, 8, 0, 2, 2, 2, 8, 8, 7, 3, 7, 8, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 8, 8, 7, 8, 6, 2, 0, 2, 8, 8, 7, 7, 7, 8, 0, 7, 2, 2, 8, 8, 8, 8, 7, 8, 0, 2, 8, 2, 8, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1559_valid : lpqSparseCertificateCheck lpqOrder10Cert1559 = true := by
  decide +kernel

theorem lpqOrder10Cert1559_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1559 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1559_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1559.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1559 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1559 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1559 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1559 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1559 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1559 lpqOrder10Cert1559_semantic_valid) s

theorem lpqOrder10Cert1559_real_primal_bound (x : Fin lpqOrder10Cert1559.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1559 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1559 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1559 lpqOrder10Cert1559_valid x h

def lpqOrder10Cert1560 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4038,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 4, 4, 4, 4, 1, 5, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 0, 6, 1, 9, 9, 9, 9, 1, 2, 2, 0, 9, 6, 2, 7, 7, 8, 0, 2, 2, 2, 9, 6, 7, 3, 7, 8, 0, 3, 3, 3, 9, 6, 7, 7, 4, 8, 0, 4, 4, 4, 9, 6, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 0, 9, 6, 7, 7, 7, 8, 0, 7, 2, 2, 9, 6, 8, 8, 8, 8, 0, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1560_valid : lpqSparseCertificateCheck lpqOrder10Cert1560 = true := by
  decide +kernel

theorem lpqOrder10Cert1560_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1560 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1560_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1560.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1560 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1560 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1560 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1560 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1560 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1560 lpqOrder10Cert1560_semantic_valid) s

theorem lpqOrder10Cert1560_real_primal_bound (x : Fin lpqOrder10Cert1560.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1560 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1560 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1560 lpqOrder10Cert1560_valid x h

def lpqOrder10Cert1561 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4039,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 0, 6, 1, 9, 9, 9, 9, 1, 2, 2, 1, 9, 9, 2, 7, 7, 8, 0, 2, 2, 2, 9, 9, 7, 3, 7, 8, 0, 3, 3, 3, 9, 9, 7, 7, 4, 8, 0, 4, 4, 4, 9, 9, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 0, 9, 9, 7, 7, 7, 8, 0, 7, 2, 2, 9, 9, 8, 8, 8, 8, 0, 2, 8, 2, 9, 9, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1561_valid : lpqSparseCertificateCheck lpqOrder10Cert1561 = true := by
  decide +kernel

theorem lpqOrder10Cert1561_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1561 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1561_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1561.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1561 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1561 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1561 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1561 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1561 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1561 lpqOrder10Cert1561_semantic_valid) s

theorem lpqOrder10Cert1561_real_primal_bound (x : Fin lpqOrder10Cert1561.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1561 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1561 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1561 lpqOrder10Cert1561_valid x h

def lpqOrder10Cert1562 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4040,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 4, 2, 2, 0, 3, 3, 3, 3, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 6, 6, 1, 9, 9, 9, 9, 1, 2, 2, 6, 6, 6, 2, 7, 7, 8, 9, 2, 2, 2, 6, 6, 7, 3, 7, 8, 9, 3, 3, 3, 6, 6, 7, 7, 4, 8, 9, 4, 4, 4, 6, 6, 8, 8, 8, 5, 9, 2, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 6, 6, 6, 7, 7, 7, 8, 9, 7, 2, 2, 6, 6, 8, 8, 8, 8, 9, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1562_valid : lpqSparseCertificateCheck lpqOrder10Cert1562 = true := by
  decide +kernel

theorem lpqOrder10Cert1562_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1562 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1562_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1562.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1562 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1562 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1562 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1562 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1562 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1562 lpqOrder10Cert1562_semantic_valid) s

theorem lpqOrder10Cert1562_real_primal_bound (x : Fin lpqOrder10Cert1562.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1562 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1562 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1562 lpqOrder10Cert1562_valid x h

def lpqOrder10Cert1563 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4042,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1563_valid : lpqSparseCertificateCheck lpqOrder10Cert1563 = true := by
  decide +kernel

theorem lpqOrder10Cert1563_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1563 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1563_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1563.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1563 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1563 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1563 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1563 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1563 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1563 lpqOrder10Cert1563_semantic_valid) s

theorem lpqOrder10Cert1563_real_primal_bound (x : Fin lpqOrder10Cert1563.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1563 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1563 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1563 lpqOrder10Cert1563_valid x h

def lpqOrder10Cert1564 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4043,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 0, 6, 1, 8, 8, 8, 8, 1, 2, 0, 0, 8, 6, 2, 7, 7, 8, 0, 2, 2, 2, 8, 6, 7, 3, 7, 8, 0, 3, 3, 3, 8, 6, 7, 7, 4, 8, 0, 4, 4, 4, 8, 6, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 0, 8, 6, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 8, 8, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1564_valid : lpqSparseCertificateCheck lpqOrder10Cert1564 = true := by
  decide +kernel

theorem lpqOrder10Cert1564_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1564 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1564_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1564.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1564 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1564 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1564 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1564 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1564 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1564 lpqOrder10Cert1564_semantic_valid) s

theorem lpqOrder10Cert1564_real_primal_bound (x : Fin lpqOrder10Cert1564.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1564 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1564 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1564 lpqOrder10Cert1564_valid x h

def lpqOrder10Cert1565 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4044,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 1, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 8, 0, 2, 2, 2, 8, 9, 7, 3, 7, 8, 0, 3, 3, 3, 8, 9, 7, 7, 4, 8, 0, 4, 4, 4, 8, 9, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 1, 8, 9, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 8, 8, 0, 2, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1565_valid : lpqSparseCertificateCheck lpqOrder10Cert1565 = true := by
  decide +kernel

theorem lpqOrder10Cert1565_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1565 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1565_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1565.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1565 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1565 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1565 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1565 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1565 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1565 lpqOrder10Cert1565_semantic_valid) s

theorem lpqOrder10Cert1565_real_primal_bound (x : Fin lpqOrder10Cert1565.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1565 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1565 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1565 lpqOrder10Cert1565_valid x h

def lpqOrder10Cert1566 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4045,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 0, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 8, 0, 2, 2, 2, 8, 9, 7, 3, 7, 8, 0, 3, 3, 3, 8, 9, 7, 7, 4, 8, 0, 4, 4, 4, 8, 9, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 0, 8, 9, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 8, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1566_valid : lpqSparseCertificateCheck lpqOrder10Cert1566 = true := by
  decide +kernel

theorem lpqOrder10Cert1566_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1566 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1566_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1566.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1566 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1566 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1566 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1566 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1566 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1566 lpqOrder10Cert1566_semantic_valid) s

theorem lpqOrder10Cert1566_real_primal_bound (x : Fin lpqOrder10Cert1566.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1566 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1566 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1566 lpqOrder10Cert1566_valid x h

def lpqOrder10Cert1567 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4046,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 0, 6, 1, 8, 8, 8, 8, 1, 2, 1, 1, 8, 8, 2, 7, 7, 8, 0, 2, 2, 2, 8, 8, 7, 3, 7, 8, 0, 3, 3, 3, 8, 8, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 0, 8, 8, 7, 7, 7, 8, 0, 7, 2, 2, 8, 8, 8, 8, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1567_valid : lpqSparseCertificateCheck lpqOrder10Cert1567 = true := by
  decide +kernel

theorem lpqOrder10Cert1567_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1567 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1567_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1567.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1567 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1567 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1567 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1567 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1567 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1567 lpqOrder10Cert1567_semantic_valid) s

theorem lpqOrder10Cert1567_real_primal_bound (x : Fin lpqOrder10Cert1567.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1567 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1567 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1567 lpqOrder10Cert1567_valid x h

def lpqOrder10Cert1568 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4053,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 5, 1, 4, 4, 2, 2, 0, 3, 3, 3, 5, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 5, 5, 2, 2, 2, 0, 4, 3, 1, 3, 1, 1, 2, 2, 2, 4, 0, 3, 3, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 8, 0, 2, 2, 6, 6, 1, 9, 9, 9, 8, 1, 2, 2, 6, 6, 6, 2, 7, 7, 8, 9, 2, 2, 2, 6, 6, 7, 3, 7, 8, 9, 3, 3, 3, 6, 6, 7, 7, 4, 8, 9, 4, 4, 4, 6, 6, 8, 8, 8, 5, 9, 2, 5, 2, 6, 6, 9, 9, 9, 8, 6, 2, 2, 6, 6, 6, 7, 7, 7, 8, 9, 7, 2, 2, 6, 6, 8, 8, 8, 8, 9, 2, 8, 2, 6, 6, 9, 9, 9, 8, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1568_valid : lpqSparseCertificateCheck lpqOrder10Cert1568 = true := by
  decide +kernel

theorem lpqOrder10Cert1568_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1568 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1568_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1568.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1568 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1568 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1568 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1568 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1568 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1568 lpqOrder10Cert1568_semantic_valid) s

theorem lpqOrder10Cert1568_real_primal_bound (x : Fin lpqOrder10Cert1568.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1568 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1568 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1568 lpqOrder10Cert1568_valid x h

def lpqOrder10Cert1569 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4056,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 6, 6, 6, 1, 8, 8, 8, 9, 1, 2, 6, 6, 6, 6, 2, 7, 7, 9, 8, 2, 2, 2, 6, 6, 7, 3, 7, 9, 8, 3, 3, 3, 6, 6, 7, 7, 4, 9, 8, 4, 4, 4, 6, 6, 9, 9, 9, 5, 9, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 6, 6, 6, 6, 7, 7, 7, 9, 8, 7, 2, 2, 6, 6, 8, 8, 8, 9, 8, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1569_valid : lpqSparseCertificateCheck lpqOrder10Cert1569 = true := by
  decide +kernel

theorem lpqOrder10Cert1569_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1569 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1569_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1569.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1569 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1569 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1569 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1569 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1569 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1569 lpqOrder10Cert1569_semantic_valid) s

theorem lpqOrder10Cert1569_real_primal_bound (x : Fin lpqOrder10Cert1569.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1569 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1569 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1569 lpqOrder10Cert1569_valid x h

def lpqOrder10Cert1570 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4057,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 7, 6, 1, 7, 8, 8, 8, 1, 1, 6, 7, 7, 7, 2, 9, 9, 9, 0, 2, 6, 7, 6, 6, 7, 3, 8, 8, 8, 9, 3, 3, 6, 6, 7, 8, 4, 8, 8, 9, 4, 4, 6, 6, 7, 8, 8, 5, 8, 9, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 7, 7, 7, 7, 9, 9, 9, 0, 7, 6, 7, 6, 6, 7, 8, 8, 8, 8, 9, 8, 3, 7, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1570_valid : lpqSparseCertificateCheck lpqOrder10Cert1570 = true := by
  decide +kernel

theorem lpqOrder10Cert1570_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1570 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1570_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1570.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1570 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1570 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1570 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1570 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1570 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1570 lpqOrder10Cert1570_semantic_valid) s

theorem lpqOrder10Cert1570_real_primal_bound (x : Fin lpqOrder10Cert1570.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1570 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1570 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1570 lpqOrder10Cert1570_valid x h

def lpqOrder10Cert1571 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4068,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 5, 3, 1, 4, 4, 2, 2, 0, 3, 3, 5, 3, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 5, 5, 2, 2, 0, 2, 4, 1, 1, 3, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 7, 9, 0, 2, 2, 6, 6, 1, 9, 9, 7, 9, 1, 2, 2, 6, 6, 6, 2, 7, 7, 8, 9, 2, 2, 2, 6, 6, 7, 3, 7, 8, 9, 3, 3, 3, 6, 6, 7, 7, 4, 8, 9, 4, 4, 2, 6, 6, 8, 8, 8, 5, 9, 2, 5, 5, 6, 6, 9, 9, 7, 9, 6, 2, 2, 6, 6, 6, 7, 7, 7, 8, 9, 7, 2, 2, 6, 6, 8, 8, 8, 8, 9, 2, 8, 2, 6, 6, 9, 9, 7, 9, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1571_valid : lpqSparseCertificateCheck lpqOrder10Cert1571 = true := by
  decide +kernel

theorem lpqOrder10Cert1571_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1571 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1571_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1571.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1571 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1571 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1571 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1571 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1571 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1571 lpqOrder10Cert1571_semantic_valid) s

theorem lpqOrder10Cert1571_real_primal_bound (x : Fin lpqOrder10Cert1571.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1571 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1571 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1571 lpqOrder10Cert1571_valid x h

def lpqOrder10Cert1572 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4071,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 6, 6, 6, 1, 8, 8, 9, 8, 1, 2, 6, 6, 6, 6, 2, 7, 7, 8, 8, 2, 2, 2, 6, 6, 7, 3, 7, 8, 8, 3, 3, 3, 6, 6, 7, 7, 4, 9, 9, 4, 2, 4, 6, 6, 8, 8, 9, 5, 8, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 6, 6, 6, 6, 7, 7, 7, 8, 8, 7, 2, 2, 6, 6, 8, 8, 7, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1572_valid : lpqSparseCertificateCheck lpqOrder10Cert1572 = true := by
  decide +kernel

theorem lpqOrder10Cert1572_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1572 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1572_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1572.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1572 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1572 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1572 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1572 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1572 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1572 lpqOrder10Cert1572_semantic_valid) s

theorem lpqOrder10Cert1572_real_primal_bound (x : Fin lpqOrder10Cert1572.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1572 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1572 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1572 lpqOrder10Cert1572_valid x h

def lpqOrder10Cert1573 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4077,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 6, 6, 6, 1, 8, 8, 8, 8, 1, 2, 6, 6, 6, 6, 2, 7, 7, 8, 8, 2, 2, 2, 6, 6, 7, 3, 7, 8, 8, 3, 3, 3, 6, 6, 7, 7, 4, 8, 8, 4, 4, 4, 6, 6, 8, 8, 8, 5, 8, 2, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 6, 6, 6, 6, 7, 7, 7, 8, 8, 7, 2, 2, 6, 6, 8, 8, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1573_valid : lpqSparseCertificateCheck lpqOrder10Cert1573 = true := by
  decide +kernel

theorem lpqOrder10Cert1573_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1573 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1573_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1573.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1573 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1573 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1573 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1573 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1573 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1573 lpqOrder10Cert1573_semantic_valid) s

theorem lpqOrder10Cert1573_real_primal_bound (x : Fin lpqOrder10Cert1573.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1573 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1573 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1573 lpqOrder10Cert1573_valid x h

def lpqOrder10Cert1574 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4083,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 7, 6, 1, 7, 8, 8, 8, 1, 1, 6, 7, 7, 7, 2, 8, 8, 8, 0, 2, 7, 7, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 7, 7, 7, 7, 8, 8, 8, 0, 7, 7, 7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 7, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1574_valid : lpqSparseCertificateCheck lpqOrder10Cert1574 = true := by
  decide +kernel

theorem lpqOrder10Cert1574_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1574 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1574_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1574.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1574 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1574 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1574 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1574 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1574 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1574 lpqOrder10Cert1574_semantic_valid) s

theorem lpqOrder10Cert1574_real_primal_bound (x : Fin lpqOrder10Cert1574.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1574 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1574 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1574 lpqOrder10Cert1574_valid x h

def lpqOrder10Cert1575 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4085,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 0, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1575_valid : lpqSparseCertificateCheck lpqOrder10Cert1575 = true := by
  decide +kernel

theorem lpqOrder10Cert1575_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1575 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1575_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1575.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1575 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1575 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1575 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1575 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1575 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1575 lpqOrder10Cert1575_semantic_valid) s

theorem lpqOrder10Cert1575_real_primal_bound (x : Fin lpqOrder10Cert1575.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1575 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1575 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1575 lpqOrder10Cert1575_valid x h

def lpqOrder10Cert1576 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4086,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 8, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1576_valid : lpqSparseCertificateCheck lpqOrder10Cert1576 = true := by
  decide +kernel

theorem lpqOrder10Cert1576_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1576 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1576_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1576.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1576 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1576 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1576 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1576 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1576 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1576 lpqOrder10Cert1576_semantic_valid) s

theorem lpqOrder10Cert1576_real_primal_bound (x : Fin lpqOrder10Cert1576.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1576 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1576 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1576 lpqOrder10Cert1576_valid x h

def lpqOrder10Cert1577 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4087,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 0, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1577_valid : lpqSparseCertificateCheck lpqOrder10Cert1577 = true := by
  decide +kernel

theorem lpqOrder10Cert1577_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1577 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1577_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1577.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1577 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1577 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1577 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1577 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1577 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1577 lpqOrder10Cert1577_semantic_valid) s

theorem lpqOrder10Cert1577_real_primal_bound (x : Fin lpqOrder10Cert1577.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1577 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1577 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1577 lpqOrder10Cert1577_valid x h

def lpqOrder10Cert1578 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4088,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 7, 7, 9, 8, 1, 1, 0, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 8, 1, 1, 2, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1578_valid : lpqSparseCertificateCheck lpqOrder10Cert1578 = true := by
  decide +kernel

theorem lpqOrder10Cert1578_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1578 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1578_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1578.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1578 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1578 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1578 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1578 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1578 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1578 lpqOrder10Cert1578_semantic_valid) s

theorem lpqOrder10Cert1578_real_primal_bound (x : Fin lpqOrder10Cert1578.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1578 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1578 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1578 lpqOrder10Cert1578_valid x h

def lpqOrder10Cert1579 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4089,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1579_valid : lpqSparseCertificateCheck lpqOrder10Cert1579 = true := by
  decide +kernel

theorem lpqOrder10Cert1579_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1579 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1579_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1579.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1579 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1579 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1579 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1579 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1579 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1579 lpqOrder10Cert1579_semantic_valid) s

theorem lpqOrder10Cert1579_real_primal_bound (x : Fin lpqOrder10Cert1579.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1579 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1579 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1579 lpqOrder10Cert1579_valid x h

def lpqOrder10Cert1580 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4093,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 1, 6, 1, 9, 9, 7, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 9, 0, 2, 2, 2, 7, 9, 7, 3, 7, 9, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 4, 2, 6, 9, 9, 9, 7, 5, 1, 2, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 1, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 7, 9, 1, 2, 2, 9],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1580_valid : lpqSparseCertificateCheck lpqOrder10Cert1580 = true := by
  decide +kernel

theorem lpqOrder10Cert1580_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1580 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1580_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1580.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1580 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1580 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1580 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1580 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1580 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1580 lpqOrder10Cert1580_semantic_valid) s

theorem lpqOrder10Cert1580_real_primal_bound (x : Fin lpqOrder10Cert1580.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1580 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1580 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1580 lpqOrder10Cert1580_valid x h

def lpqOrder10Cert1581 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4094,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 9, 9, 7, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 9, 0, 2, 2, 2, 7, 9, 7, 3, 7, 9, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1581_valid : lpqSparseCertificateCheck lpqOrder10Cert1581 = true := by
  decide +kernel

theorem lpqOrder10Cert1581_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1581 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1581_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1581.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1581 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1581 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1581 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1581 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1581 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1581 lpqOrder10Cert1581_semantic_valid) s

theorem lpqOrder10Cert1581_real_primal_bound (x : Fin lpqOrder10Cert1581.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1581 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1581 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1581 lpqOrder10Cert1581_valid x h

def lpqOrder10Cert1582 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4095,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 7, 7, 7, 9, 1, 0, 0, 0, 7, 6, 2, 7, 7, 9, 0, 2, 2, 2, 7, 6, 7, 3, 7, 9, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1582_valid : lpqSparseCertificateCheck lpqOrder10Cert1582 = true := by
  decide +kernel

theorem lpqOrder10Cert1582_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1582 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1582_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1582.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1582 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1582 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1582 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1582 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1582 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1582 lpqOrder10Cert1582_semantic_valid) s

theorem lpqOrder10Cert1582_real_primal_bound (x : Fin lpqOrder10Cert1582.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1582 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1582 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1582 lpqOrder10Cert1582_valid x h

def lpqOrder10Cert1583 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4096,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 9, 0, 2, 2, 2, 7, 9, 7, 3, 7, 9, 0, 3, 3, 3, 7, 9, 7, 7, 4, 9, 0, 4, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 1, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1583_valid : lpqSparseCertificateCheck lpqOrder10Cert1583 = true := by
  decide +kernel

theorem lpqOrder10Cert1583_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1583 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1583_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1583.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1583 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1583 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1583 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1583 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1583 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1583 lpqOrder10Cert1583_semantic_valid) s

theorem lpqOrder10Cert1583_real_primal_bound (x : Fin lpqOrder10Cert1583.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1583 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1583 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1583 lpqOrder10Cert1583_valid x h

end Erdos23
