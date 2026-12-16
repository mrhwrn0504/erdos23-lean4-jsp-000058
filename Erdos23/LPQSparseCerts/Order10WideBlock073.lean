module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3504 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10203,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 0, 1, 5, 1, 8, 8, 8, 1, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 2, 5, 5, 7, 7, 7, 5, 0, 0, 0, 1, 6, 6, 7, 7, 7, 0, 6, 0, 0, 1, 7, 5, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 9, 8, 1, 1, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3504_valid : lpqSparseCertificateCheck lpqOrder10Cert3504 = true := by
  decide +kernel

theorem lpqOrder10Cert3504_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3504 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3504_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3504.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3504 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3504 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3504 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3504 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3504 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3504 lpqOrder10Cert3504_semantic_valid) s

theorem lpqOrder10Cert3504_real_primal_bound (x : Fin lpqOrder10Cert3504.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3504 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3504 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3504 lpqOrder10Cert3504_valid x h

def lpqOrder10Cert3505 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10290,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 0, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 7, 8, 3, 9, 9, 0, 3, 3, 0, 9, 6, 9, 7, 4, 9, 0, 0, 0, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 6, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3505_valid : lpqSparseCertificateCheck lpqOrder10Cert3505 = true := by
  decide +kernel

theorem lpqOrder10Cert3505_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3505 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3505_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3505.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3505 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3505 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3505 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3505 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3505 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3505 lpqOrder10Cert3505_semantic_valid) s

theorem lpqOrder10Cert3505_real_primal_bound (x : Fin lpqOrder10Cert3505.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3505 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3505 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3505 lpqOrder10Cert3505_valid x h

def lpqOrder10Cert3506 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10292,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 9, 9, 0, 2, 1, 2, 2, 9, 7, 9, 3, 7, 1, 0, 3, 1, 3, 9, 7, 9, 7, 4, 1, 0, 4, 1, 4, 5, 5, 6, 9, 9, 5, 0, 1, 0, 0, 6, 5, 6, 9, 9, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 8, 8, 8, 9, 9, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3506_valid : lpqSparseCertificateCheck lpqOrder10Cert3506 = true := by
  decide +kernel

theorem lpqOrder10Cert3506_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3506 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3506_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3506.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3506 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3506 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3506 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3506 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3506 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3506 lpqOrder10Cert3506_semantic_valid) s

theorem lpqOrder10Cert3506_real_primal_bound (x : Fin lpqOrder10Cert3506.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3506 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3506 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3506 lpqOrder10Cert3506_valid x h

def lpqOrder10Cert3507 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10293,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 9, 8, 0, 0, 2, 0, 0, 5, 1, 8, 9, 8, 1, 1, 2, 1, 0, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 9, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 5, 8, 9, 8, 5, 0, 2, 0, 0, 6, 6, 8, 9, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 9, 8, 0, 0, 2, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3507_valid : lpqSparseCertificateCheck lpqOrder10Cert3507 = true := by
  decide +kernel

theorem lpqOrder10Cert3507_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3507 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3507_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3507.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3507 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3507 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3507 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3507 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3507 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3507 lpqOrder10Cert3507_semantic_valid) s

theorem lpqOrder10Cert3507_real_primal_bound (x : Fin lpqOrder10Cert3507.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3507 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3507 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3507 lpqOrder10Cert3507_valid x h

def lpqOrder10Cert3508 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10294,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 1, 0, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 6, 8, 7, 8, 5, 0, 1, 0, 1, 6, 6, 8, 7, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 0, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3508_valid : lpqSparseCertificateCheck lpqOrder10Cert3508 = true := by
  decide +kernel

theorem lpqOrder10Cert3508_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3508 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3508_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3508.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3508 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3508 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3508 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3508 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3508 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3508 lpqOrder10Cert3508_semantic_valid) s

theorem lpqOrder10Cert3508_real_primal_bound (x : Fin lpqOrder10Cert3508.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3508 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3508 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3508 lpqOrder10Cert3508_valid x h

def lpqOrder10Cert3509 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10295,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 0, 0, 1, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 8, 8, 0, 2, 2, 2, 1, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 8, 8, 5, 0, 0, 0, 1, 6, 5, 6, 8, 8, 0, 6, 0, 0, 1, 7, 7, 7, 8, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 7, 9, 9, 1, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3509_valid : lpqSparseCertificateCheck lpqOrder10Cert3509 = true := by
  decide +kernel

theorem lpqOrder10Cert3509_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3509 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3509_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3509.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3509 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3509 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3509 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3509 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3509 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3509 lpqOrder10Cert3509_semantic_valid) s

theorem lpqOrder10Cert3509_real_primal_bound (x : Fin lpqOrder10Cert3509.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3509 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3509 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3509 lpqOrder10Cert3509_valid x h

def lpqOrder10Cert3510 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10302,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 1, 1, 1, 0, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3510_valid : lpqSparseCertificateCheck lpqOrder10Cert3510 = true := by
  decide +kernel

theorem lpqOrder10Cert3510_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3510 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3510_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3510.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3510 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3510 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3510 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3510 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3510 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3510 lpqOrder10Cert3510_semantic_valid) s

theorem lpqOrder10Cert3510_real_primal_bound (x : Fin lpqOrder10Cert3510.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3510 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3510 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3510 lpqOrder10Cert3510_valid x h

def lpqOrder10Cert3511 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10308,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 0, 6, 6, 2, 9, 8, 9, 2, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 6, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3511_valid : lpqSparseCertificateCheck lpqOrder10Cert3511 = true := by
  decide +kernel

theorem lpqOrder10Cert3511_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3511 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3511_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3511.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3511 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3511 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3511 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3511 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3511 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3511 lpqOrder10Cert3511_semantic_valid) s

theorem lpqOrder10Cert3511_real_primal_bound (x : Fin lpqOrder10Cert3511.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3511 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3511 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3511 lpqOrder10Cert3511_valid x h

def lpqOrder10Cert3512 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10309,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 9, 9, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 7, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3512_valid : lpqSparseCertificateCheck lpqOrder10Cert3512 = true := by
  decide +kernel

theorem lpqOrder10Cert3512_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3512 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3512_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3512.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3512 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3512 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3512 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3512 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3512 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3512 lpqOrder10Cert3512_semantic_valid) s

theorem lpqOrder10Cert3512_real_primal_bound (x : Fin lpqOrder10Cert3512.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3512 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3512 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3512 lpqOrder10Cert3512_valid x h

def lpqOrder10Cert3513 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10310,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 0, 6, 7, 2, 9, 9, 0, 2, 2, 0, 2, 8, 8, 9, 3, 8, 0, 0, 1, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 8, 8, 1, 2, 7, 1, 2, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3513_valid : lpqSparseCertificateCheck lpqOrder10Cert3513 = true := by
  decide +kernel

theorem lpqOrder10Cert3513_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3513 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3513_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3513.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3513 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3513 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3513 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3513 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3513 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3513 lpqOrder10Cert3513_semantic_valid) s

theorem lpqOrder10Cert3513_real_primal_bound (x : Fin lpqOrder10Cert3513.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3513 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3513 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3513 lpqOrder10Cert3513_valid x h

def lpqOrder10Cert3514 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10311,
  edges := [(0, 5), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (3, 6), (3, 7), (4, 8), (4, 9), (5, 7), (6, 8), (6, 9), (7, 8)],
  sideColors := [0, 0, 1, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 1, 2, 2, 1, 1, 2, 0, 3, 3, 2, 1, 2, 2, 1, 3, 3, 3, 0, 2, 3, 2, 1, 1, 2, 2, 3, 3, 2, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 3, 0, 3, 2, 2, 1, 1, 1, 1, 2, 2, 3, 0, 3, 1, 2, 2, 2, 2, 1, 1, 2, 3, 0, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 0, 1, 3, 1, 1, 2, 2, 1, 2, 1, 1, 0, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 8, 5, 0, 0, 5, 1, 7, 7, 8, 1, 8, 5, 1, 0, 8, 8, 2, 6, 8, 7, 2, 2, 6, 6, 8, 8, 6, 3, 8, 7, 3, 3, 6, 6, 8, 8, 6, 6, 4, 0, 8, 8, 4, 4, 5, 5, 7, 7, 8, 5, 8, 5, 0, 0, 8, 8, 6, 6, 8, 7, 6, 2, 6, 6, 5, 5, 7, 7, 8, 7, 2, 7, 7, 6, 8, 8, 6, 6, 8, 0, 8, 8, 8, 0, 9, 5, 6, 6, 9, 0, 9, 5, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3514_valid : lpqSparseCertificateCheck lpqOrder10Cert3514 = true := by
  decide +kernel

theorem lpqOrder10Cert3514_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3514 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3514_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3514.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3514 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3514 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3514 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3514 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3514 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3514 lpqOrder10Cert3514_semantic_valid) s

theorem lpqOrder10Cert3514_real_primal_bound (x : Fin lpqOrder10Cert3514.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3514 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3514 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3514 lpqOrder10Cert3514_valid x h

def lpqOrder10Cert3515 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10333,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 0, 0, 5, 1, 7, 7, 7, 1, 1, 1, 1, 0, 7, 7, 2, 7, 7, 0, 0, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 0, 5, 5, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3515_valid : lpqSparseCertificateCheck lpqOrder10Cert3515 = true := by
  decide +kernel

theorem lpqOrder10Cert3515_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3515 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3515_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3515.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3515 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3515 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3515 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3515 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3515 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3515 lpqOrder10Cert3515_semantic_valid) s

theorem lpqOrder10Cert3515_real_primal_bound (x : Fin lpqOrder10Cert3515.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3515 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3515 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3515 lpqOrder10Cert3515_valid x h

def lpqOrder10Cert3516 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10338,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 7, 7, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 7, 0, 1, 3, 3, 3, 7, 7, 9, 7, 4, 0, 1, 4, 0, 4, 5, 7, 8, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 7, 7, 0, 6, 1, 1, 2, 7, 7, 8, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3516_valid : lpqSparseCertificateCheck lpqOrder10Cert3516 = true := by
  decide +kernel

theorem lpqOrder10Cert3516_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3516 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3516_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3516.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3516 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3516 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3516 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3516 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3516 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3516 lpqOrder10Cert3516_semantic_valid) s

theorem lpqOrder10Cert3516_real_primal_bound (x : Fin lpqOrder10Cert3516.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3516 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3516 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3516 lpqOrder10Cert3516_valid x h

def lpqOrder10Cert3517 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10339,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 6, 8, 0, 1, 1, 1, 2, 7, 6, 2, 6, 9, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 6, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3517_valid : lpqSparseCertificateCheck lpqOrder10Cert3517 = true := by
  decide +kernel

theorem lpqOrder10Cert3517_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3517 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3517_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3517.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3517 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3517 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3517 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3517 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3517 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3517 lpqOrder10Cert3517_semantic_valid) s

theorem lpqOrder10Cert3517_real_primal_bound (x : Fin lpqOrder10Cert3517.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3517 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3517 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3517 lpqOrder10Cert3517_valid x h

def lpqOrder10Cert3518 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10340,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 9, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 2, 8, 6, 2, 6, 8, 0, 2, 1, 2, 2, 9, 6, 6, 3, 9, 0, 3, 1, 1, 3, 7, 7, 8, 9, 4, 0, 1, 4, 4, 4, 5, 7, 8, 9, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 2, 7, 7, 8, 9, 7, 0, 1, 7, 0, 0, 8, 8, 8, 9, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3518_valid : lpqSparseCertificateCheck lpqOrder10Cert3518 = true := by
  decide +kernel

theorem lpqOrder10Cert3518_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3518 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3518_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3518.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3518 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3518 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3518 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3518 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3518 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3518 lpqOrder10Cert3518_semantic_valid) s

theorem lpqOrder10Cert3518_real_primal_bound (x : Fin lpqOrder10Cert3518.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3518 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3518 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3518 lpqOrder10Cert3518_valid x h

def lpqOrder10Cert3519 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10341,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 1, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 1, 5, 5, 6, 6, 8, 5, 0, 0, 0, 1, 6, 5, 6, 6, 8, 0, 6, 0, 0, 2, 7, 7, 7, 6, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 9, 8, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3519_valid : lpqSparseCertificateCheck lpqOrder10Cert3519 = true := by
  decide +kernel

theorem lpqOrder10Cert3519_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3519 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3519_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3519.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3519 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3519 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3519 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3519 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3519 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3519 lpqOrder10Cert3519_semantic_valid) s

theorem lpqOrder10Cert3519_real_primal_bound (x : Fin lpqOrder10Cert3519.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3519 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3519 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3519 lpqOrder10Cert3519_valid x h

def lpqOrder10Cert3520 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10342,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3520_valid : lpqSparseCertificateCheck lpqOrder10Cert3520 = true := by
  decide +kernel

theorem lpqOrder10Cert3520_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3520 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3520_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3520.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3520 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3520 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3520 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3520 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3520 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3520 lpqOrder10Cert3520_semantic_valid) s

theorem lpqOrder10Cert3520_real_primal_bound (x : Fin lpqOrder10Cert3520.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3520 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3520 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3520 lpqOrder10Cert3520_valid x h

def lpqOrder10Cert3521 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10343,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 7, 0, 1, 0, 0, 1, 7, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 7, 0, 1, 3, 3, 3, 7, 7, 9, 7, 4, 0, 1, 4, 0, 4, 5, 7, 8, 7, 7, 5, 1, 0, 0, 1, 7, 6, 6, 7, 7, 0, 6, 1, 1, 1, 7, 7, 8, 7, 7, 0, 1, 7, 0, 1, 8, 8, 8, 8, 7, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3521_valid : lpqSparseCertificateCheck lpqOrder10Cert3521 = true := by
  decide +kernel

theorem lpqOrder10Cert3521_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3521 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3521_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3521.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3521 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3521 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3521 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3521 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3521 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3521 lpqOrder10Cert3521_semantic_valid) s

theorem lpqOrder10Cert3521_real_primal_bound (x : Fin lpqOrder10Cert3521.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3521 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3521 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3521 lpqOrder10Cert3521_valid x h

def lpqOrder10Cert3522 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10344,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 9, 0, 2, 2, 0, 2, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 2, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3522_valid : lpqSparseCertificateCheck lpqOrder10Cert3522 = true := by
  decide +kernel

theorem lpqOrder10Cert3522_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3522 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3522_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3522.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3522 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3522 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3522 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3522 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3522 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3522 lpqOrder10Cert3522_semantic_valid) s

theorem lpqOrder10Cert3522_real_primal_bound (x : Fin lpqOrder10Cert3522.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3522 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3522 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3522 lpqOrder10Cert3522_valid x h

def lpqOrder10Cert3523 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10345,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 9, 7, 9, 7, 4, 1, 0, 4, 1, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 0, 6, 5, 6, 8, 9, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3523_valid : lpqSparseCertificateCheck lpqOrder10Cert3523 = true := by
  decide +kernel

theorem lpqOrder10Cert3523_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3523 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3523_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3523.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3523 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3523 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3523 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3523 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3523 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3523 lpqOrder10Cert3523_semantic_valid) s

theorem lpqOrder10Cert3523_real_primal_bound (x : Fin lpqOrder10Cert3523.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3523 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3523 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3523 lpqOrder10Cert3523_valid x h

def lpqOrder10Cert3524 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10346,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 1, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 2, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 1, 6, 5, 6, 6, 8, 0, 6, 0, 0, 2, 7, 7, 7, 6, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 8, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3524_valid : lpqSparseCertificateCheck lpqOrder10Cert3524 = true := by
  decide +kernel

theorem lpqOrder10Cert3524_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3524 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3524_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3524.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3524 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3524 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3524 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3524 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3524 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3524 lpqOrder10Cert3524_semantic_valid) s

theorem lpqOrder10Cert3524_real_primal_bound (x : Fin lpqOrder10Cert3524.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3524 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3524 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3524 lpqOrder10Cert3524_valid x h

def lpqOrder10Cert3525 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10348,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 4, 3, 1, 3, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 8, 7, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 0, 9, 6, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3525_valid : lpqSparseCertificateCheck lpqOrder10Cert3525 = true := by
  decide +kernel

theorem lpqOrder10Cert3525_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3525 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3525_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3525.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3525 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3525 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3525 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3525 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3525 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3525 lpqOrder10Cert3525_semantic_valid) s

theorem lpqOrder10Cert3525_real_primal_bound (x : Fin lpqOrder10Cert3525.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3525 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3525 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3525 lpqOrder10Cert3525_valid x h

def lpqOrder10Cert3526 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10349,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 1, 5, 6, 6, 7, 7, 5, 0, 0, 1, 1, 6, 6, 6, 7, 7, 0, 6, 0, 1, 1, 7, 7, 6, 7, 7, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 7, 0, 1, 1, 1, 9],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3526_valid : lpqSparseCertificateCheck lpqOrder10Cert3526 = true := by
  decide +kernel

theorem lpqOrder10Cert3526_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3526 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3526_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3526.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3526 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3526 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3526 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3526 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3526 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3526 lpqOrder10Cert3526_semantic_valid) s

theorem lpqOrder10Cert3526_real_primal_bound (x : Fin lpqOrder10Cert3526.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3526 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3526 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3526 lpqOrder10Cert3526_valid x h

def lpqOrder10Cert3527 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10350,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 9, 0, 2, 2, 0, 2, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 6, 8, 8, 0, 0, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3527_valid : lpqSparseCertificateCheck lpqOrder10Cert3527 = true := by
  decide +kernel

theorem lpqOrder10Cert3527_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3527 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3527_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3527.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3527 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3527 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3527 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3527 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3527 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3527 lpqOrder10Cert3527_semantic_valid) s

theorem lpqOrder10Cert3527_real_primal_bound (x : Fin lpqOrder10Cert3527.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3527 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3527 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3527 lpqOrder10Cert3527_valid x h

def lpqOrder10Cert3528 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10351,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 1, 0, 7, 7, 2, 6, 9, 0, 2, 2, 3, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 8, 9, 8, 4, 0, 3, 0, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 9, 0, 6, 2, 3, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 8, 7, 8, 8, 0, 3, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3528_valid : lpqSparseCertificateCheck lpqOrder10Cert3528 = true := by
  decide +kernel

theorem lpqOrder10Cert3528_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3528 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3528_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3528.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3528 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3528 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3528 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3528 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3528 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3528 lpqOrder10Cert3528_semantic_valid) s

theorem lpqOrder10Cert3528_real_primal_bound (x : Fin lpqOrder10Cert3528.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3528 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3528 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3528 lpqOrder10Cert3528_valid x h

def lpqOrder10Cert3529 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10352,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 1, 5, 1, 8, 8, 7, 1, 0, 1, 1, 1, 6, 8, 2, 6, 8, 0, 2, 0, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 2, 7, 7, 8, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 1, 6, 5, 6, 6, 7, 0, 6, 0, 2, 2, 7, 7, 6, 6, 7, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 8, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3529_valid : lpqSparseCertificateCheck lpqOrder10Cert3529 = true := by
  decide +kernel

theorem lpqOrder10Cert3529_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3529 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3529_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3529.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3529 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3529 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3529 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3529 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3529 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3529 lpqOrder10Cert3529_semantic_valid) s

theorem lpqOrder10Cert3529_real_primal_bound (x : Fin lpqOrder10Cert3529.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3529 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3529 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3529 lpqOrder10Cert3529_valid x h

def lpqOrder10Cert3530 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10353,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 1, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 3, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 1, 6, 5, 6, 6, 8, 0, 6, 0, 0, 3, 7, 7, 7, 6, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 7, 9, 9, 1, 3, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3530_valid : lpqSparseCertificateCheck lpqOrder10Cert3530 = true := by
  decide +kernel

theorem lpqOrder10Cert3530_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3530 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3530_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3530.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3530 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3530 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3530 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3530 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3530 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3530 lpqOrder10Cert3530_semantic_valid) s

theorem lpqOrder10Cert3530_real_primal_bound (x : Fin lpqOrder10Cert3530.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3530 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3530 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3530 lpqOrder10Cert3530_valid x h

def lpqOrder10Cert3531 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10356,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 0, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3531_valid : lpqSparseCertificateCheck lpqOrder10Cert3531 = true := by
  decide +kernel

theorem lpqOrder10Cert3531_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3531 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3531_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3531.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3531 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3531 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3531 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3531 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3531 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3531 lpqOrder10Cert3531_semantic_valid) s

theorem lpqOrder10Cert3531_real_primal_bound (x : Fin lpqOrder10Cert3531.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3531 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3531 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3531 lpqOrder10Cert3531_valid x h

def lpqOrder10Cert3532 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10357,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 1, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 1, 1, 6, 6, 6, 7, 8, 0, 6, 0, 1, 1, 7, 7, 7, 7, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3532_valid : lpqSparseCertificateCheck lpqOrder10Cert3532 = true := by
  decide +kernel

theorem lpqOrder10Cert3532_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3532 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3532_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3532.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3532 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3532 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3532 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3532 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3532 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3532 lpqOrder10Cert3532_semantic_valid) s

theorem lpqOrder10Cert3532_real_primal_bound (x : Fin lpqOrder10Cert3532.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3532 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3532 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3532 lpqOrder10Cert3532_valid x h

def lpqOrder10Cert3533 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10358,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 1, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 1, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 1, 1, 6, 5, 6, 7, 8, 0, 6, 0, 2, 1, 7, 7, 7, 7, 8, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 7, 9, 9, 1, 0, 1, 1, 9],
  demands := [(0, 4), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3533_valid : lpqSparseCertificateCheck lpqOrder10Cert3533 = true := by
  decide +kernel

theorem lpqOrder10Cert3533_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3533 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3533_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3533.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3533 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3533 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3533 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3533 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3533 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3533 lpqOrder10Cert3533_semantic_valid) s

theorem lpqOrder10Cert3533_real_primal_bound (x : Fin lpqOrder10Cert3533.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3533 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3533 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3533 lpqOrder10Cert3533_valid x h

def lpqOrder10Cert3534 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10359,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 1, 1, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 3, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 1, 1, 6, 5, 6, 6, 8, 0, 6, 0, 2, 3, 7, 7, 7, 6, 8, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 7, 9, 9, 1, 3, 1, 1, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3534_valid : lpqSparseCertificateCheck lpqOrder10Cert3534 = true := by
  decide +kernel

theorem lpqOrder10Cert3534_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3534 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3534_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3534.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3534 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3534 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3534 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3534 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3534 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3534 lpqOrder10Cert3534_semantic_valid) s

theorem lpqOrder10Cert3534_real_primal_bound (x : Fin lpqOrder10Cert3534.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3534 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3534 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3534 lpqOrder10Cert3534_valid x h

def lpqOrder10Cert3535 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10360,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 9, 7, 0, 2, 0, 0, 0, 5, 1, 8, 9, 7, 1, 2, 1, 1, 0, 8, 8, 2, 6, 8, 0, 2, 0, 2, 2, 9, 8, 6, 3, 9, 0, 3, 0, 2, 3, 7, 7, 8, 9, 4, 0, 2, 4, 4, 4, 5, 5, 8, 9, 7, 5, 2, 0, 0, 0, 8, 8, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 8, 9, 7, 0, 2, 7, 0, 0, 8, 8, 8, 9, 8, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 3), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3535_valid : lpqSparseCertificateCheck lpqOrder10Cert3535 = true := by
  decide +kernel

theorem lpqOrder10Cert3535_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3535 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3535_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3535.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3535 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3535 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3535 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3535 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3535 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3535 lpqOrder10Cert3535_semantic_valid) s

theorem lpqOrder10Cert3535_real_primal_bound (x : Fin lpqOrder10Cert3535.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3535 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3535 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3535 lpqOrder10Cert3535_valid x h

def lpqOrder10Cert3536 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10361,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 2, 5, 1, 7, 8, 8, 1, 0, 1, 1, 2, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 2, 6, 5, 6, 6, 8, 0, 6, 0, 0, 2, 7, 7, 7, 6, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3536_valid : lpqSparseCertificateCheck lpqOrder10Cert3536 = true := by
  decide +kernel

theorem lpqOrder10Cert3536_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3536 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3536_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3536.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3536 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3536 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3536 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3536 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3536 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3536 lpqOrder10Cert3536_semantic_valid) s

theorem lpqOrder10Cert3536_real_primal_bound (x : Fin lpqOrder10Cert3536.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3536 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3536 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3536 lpqOrder10Cert3536_valid x h

def lpqOrder10Cert3537 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10364,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3537_valid : lpqSparseCertificateCheck lpqOrder10Cert3537 = true := by
  decide +kernel

theorem lpqOrder10Cert3537_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3537 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3537_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3537.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3537 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3537 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3537 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3537 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3537 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3537 lpqOrder10Cert3537_semantic_valid) s

theorem lpqOrder10Cert3537_real_primal_bound (x : Fin lpqOrder10Cert3537.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3537 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3537 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3537 lpqOrder10Cert3537_valid x h

def lpqOrder10Cert3538 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10365,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 9, 5, 0, 0, 1, 0, 6, 6, 6, 7, 9, 0, 6, 0, 1, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3538_valid : lpqSparseCertificateCheck lpqOrder10Cert3538 = true := by
  decide +kernel

theorem lpqOrder10Cert3538_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3538 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3538_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3538.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3538 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3538 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3538 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3538 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3538 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3538 lpqOrder10Cert3538_semantic_valid) s

theorem lpqOrder10Cert3538_real_primal_bound (x : Fin lpqOrder10Cert3538.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3538 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3538 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3538 lpqOrder10Cert3538_valid x h

def lpqOrder10Cert3539 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10366,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 9, 5, 0, 0, 1, 0, 6, 5, 6, 7, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3539_valid : lpqSparseCertificateCheck lpqOrder10Cert3539 = true := by
  decide +kernel

theorem lpqOrder10Cert3539_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3539 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3539_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3539.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3539 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3539 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3539 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3539 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3539 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3539 lpqOrder10Cert3539_semantic_valid) s

theorem lpqOrder10Cert3539_real_primal_bound (x : Fin lpqOrder10Cert3539.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3539 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3539 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3539 lpqOrder10Cert3539_valid x h

def lpqOrder10Cert3540 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10367,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 7, 7, 6, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3540_valid : lpqSparseCertificateCheck lpqOrder10Cert3540 = true := by
  decide +kernel

theorem lpqOrder10Cert3540_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3540 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3540_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3540.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3540 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3540 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3540 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3540 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3540 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3540 lpqOrder10Cert3540_semantic_valid) s

theorem lpqOrder10Cert3540_real_primal_bound (x : Fin lpqOrder10Cert3540.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3540 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3540 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3540 lpqOrder10Cert3540_valid x h

def lpqOrder10Cert3541 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10368,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 0, 6, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 9, 7, 4, 0, 0, 4, 0, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 7, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3541_valid : lpqSparseCertificateCheck lpqOrder10Cert3541 = true := by
  decide +kernel

theorem lpqOrder10Cert3541_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3541 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3541_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3541.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3541 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3541 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3541 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3541 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3541 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3541 lpqOrder10Cert3541_semantic_valid) s

theorem lpqOrder10Cert3541_real_primal_bound (x : Fin lpqOrder10Cert3541.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3541 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3541 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3541 lpqOrder10Cert3541_valid x h

def lpqOrder10Cert3542 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10382,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 2, 8, 6, 2, 6, 9, 0, 2, 1, 2, 2, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 7, 7, 9, 9, 4, 0, 1, 4, 0, 4, 5, 7, 8, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 2, 7, 7, 8, 8, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3542_valid : lpqSparseCertificateCheck lpqOrder10Cert3542 = true := by
  decide +kernel

theorem lpqOrder10Cert3542_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3542 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3542_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3542.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3542 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3542 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3542 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3542 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3542 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3542 lpqOrder10Cert3542_semantic_valid) s

theorem lpqOrder10Cert3542_real_primal_bound (x : Fin lpqOrder10Cert3542.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3542 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3542 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3542 lpqOrder10Cert3542_valid x h

def lpqOrder10Cert3543 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10383,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 7, 7, 0, 1, 1, 1, 2, 9, 6, 2, 9, 9, 0, 2, 1, 1, 2, 7, 7, 9, 3, 7, 0, 1, 3, 3, 3, 7, 7, 9, 7, 4, 0, 1, 4, 4, 4, 5, 7, 9, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 7, 7, 0, 6, 1, 1, 2, 7, 7, 9, 7, 7, 0, 1, 7, 0, 0, 8, 8, 9, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3543_valid : lpqSparseCertificateCheck lpqOrder10Cert3543 = true := by
  decide +kernel

theorem lpqOrder10Cert3543_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3543 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3543_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3543.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3543 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3543 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3543 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3543 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3543 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3543 lpqOrder10Cert3543_semantic_valid) s

theorem lpqOrder10Cert3543_real_primal_bound (x : Fin lpqOrder10Cert3543.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3543 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3543 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3543 lpqOrder10Cert3543_valid x h

def lpqOrder10Cert3544 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10384,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 2, 2, 8, 6, 2, 6, 8, 0, 2, 1, 2, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 7, 8, 8, 4, 0, 1, 4, 4, 4, 5, 7, 8, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 2, 2, 7, 7, 8, 8, 7, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 2, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3544_valid : lpqSparseCertificateCheck lpqOrder10Cert3544 = true := by
  decide +kernel

theorem lpqOrder10Cert3544_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3544 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3544_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3544.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3544 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3544 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3544 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3544 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3544 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3544 lpqOrder10Cert3544_semantic_valid) s

theorem lpqOrder10Cert3544_real_primal_bound (x : Fin lpqOrder10Cert3544.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3544 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3544 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3544 lpqOrder10Cert3544_valid x h

def lpqOrder10Cert3545 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10385,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 1, 5, 5, 6, 6, 8, 5, 0, 0, 0, 1, 6, 5, 6, 6, 8, 0, 6, 0, 0, 2, 7, 5, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 9, 8, 1, 2, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3545_valid : lpqSparseCertificateCheck lpqOrder10Cert3545 = true := by
  decide +kernel

theorem lpqOrder10Cert3545_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3545 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3545_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3545.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3545 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3545 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3545 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3545 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3545 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3545 lpqOrder10Cert3545_semantic_valid) s

theorem lpqOrder10Cert3545_real_primal_bound (x : Fin lpqOrder10Cert3545.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3545 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3545 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3545 lpqOrder10Cert3545_valid x h

def lpqOrder10Cert3546 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10387,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3546_valid : lpqSparseCertificateCheck lpqOrder10Cert3546 = true := by
  decide +kernel

theorem lpqOrder10Cert3546_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3546 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3546_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3546.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3546 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3546 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3546 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3546 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3546 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3546 lpqOrder10Cert3546_semantic_valid) s

theorem lpqOrder10Cert3546_real_primal_bound (x : Fin lpqOrder10Cert3546.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3546 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3546 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3546 lpqOrder10Cert3546_valid x h

def lpqOrder10Cert3547 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10388,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 1, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 1, 1, 6, 6, 6, 7, 7, 0, 6, 0, 1, 1, 7, 7, 6, 7, 7, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3547_valid : lpqSparseCertificateCheck lpqOrder10Cert3547 = true := by
  decide +kernel

theorem lpqOrder10Cert3547_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3547 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3547_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3547.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3547 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3547 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3547 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3547 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3547 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3547 lpqOrder10Cert3547_semantic_valid) s

theorem lpqOrder10Cert3547_real_primal_bound (x : Fin lpqOrder10Cert3547.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3547 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3547 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3547 lpqOrder10Cert3547_valid x h

def lpqOrder10Cert3548 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10389,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 7, 1, 2, 1, 1, 0, 8, 8, 2, 6, 9, 0, 2, 0, 2, 2, 8, 8, 6, 3, 9, 0, 3, 0, 3, 3, 7, 7, 9, 9, 4, 0, 2, 4, 0, 4, 5, 5, 8, 8, 7, 5, 2, 0, 0, 0, 8, 8, 6, 6, 9, 0, 6, 0, 2, 2, 7, 7, 8, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 7, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3548_valid : lpqSparseCertificateCheck lpqOrder10Cert3548 = true := by
  decide +kernel

theorem lpqOrder10Cert3548_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3548 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3548_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3548.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3548 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3548 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3548 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3548 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3548 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3548 lpqOrder10Cert3548_semantic_valid) s

theorem lpqOrder10Cert3548_real_primal_bound (x : Fin lpqOrder10Cert3548.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3548 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3548 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3548 lpqOrder10Cert3548_valid x h

def lpqOrder10Cert3549 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10390,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 9, 1, 0, 1, 0, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 7, 6, 3, 8, 0, 3, 3, 3, 0, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 9, 1, 2, 7, 2, 1, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 6, 6, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3549_valid : lpqSparseCertificateCheck lpqOrder10Cert3549 = true := by
  decide +kernel

theorem lpqOrder10Cert3549_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3549 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3549_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3549.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3549 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3549 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3549 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3549 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3549 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3549 lpqOrder10Cert3549_semantic_valid) s

theorem lpqOrder10Cert3549_real_primal_bound (x : Fin lpqOrder10Cert3549.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3549 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3549 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3549 lpqOrder10Cert3549_valid x h

def lpqOrder10Cert3550 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10391,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 9, 7, 7, 1, 0, 1, 1, 1, 6, 9, 2, 9, 9, 0, 2, 1, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 8, 7, 9, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 2, 5, 7, 9, 7, 7, 1, 0, 7, 1, 1, 8, 8, 6, 8, 8, 0, 0, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3550_valid : lpqSparseCertificateCheck lpqOrder10Cert3550 = true := by
  decide +kernel

theorem lpqOrder10Cert3550_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3550 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3550_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3550.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3550 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3550 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3550 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3550 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3550 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3550 lpqOrder10Cert3550_semantic_valid) s

theorem lpqOrder10Cert3550_real_primal_bound (x : Fin lpqOrder10Cert3550.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3550 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3550 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3550 lpqOrder10Cert3550_valid x h

def lpqOrder10Cert3551 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10392,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 1, 6, 5, 6, 6, 8, 0, 6, 0, 0, 2, 7, 5, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 8, 9, 1, 2, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3551_valid : lpqSparseCertificateCheck lpqOrder10Cert3551 = true := by
  decide +kernel

theorem lpqOrder10Cert3551_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3551 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3551_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3551.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3551 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3551 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3551 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3551 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3551 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3551 lpqOrder10Cert3551_semantic_valid) s

theorem lpqOrder10Cert3551_real_primal_bound (x : Fin lpqOrder10Cert3551.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3551 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3551 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3551 lpqOrder10Cert3551_valid x h

end Erdos23
