module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0144 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 544,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 4, 2, 2, 4, 0, 2, 3, 3, 1, 2, 4, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 3, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 8, 8, 8, 9, 9, 1, 1, 0, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 7, 9, 9, 8, 5, 9, 0, 0, 5, 9, 7, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 7, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0144_valid : lpqSparseCertificateCheck lpqOrder10Cert0144 = true := by
  decide +kernel

theorem lpqOrder10Cert0144_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0144 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0144_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0144.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0144 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0144 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0144 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0144 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0144 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0144 lpqOrder10Cert0144_semantic_valid) s

theorem lpqOrder10Cert0144_real_primal_bound (x : Fin lpqOrder10Cert0144.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0144 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0144 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0144 lpqOrder10Cert0144_valid x h

def lpqOrder10Cert0145 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 545,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 4, 3, 1, 3, 2, 4, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 0, 2, 1, 3, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 8, 8, 8, 8, 9, 1, 0, 0, 8, 7, 2, 8, 8, 8, 9, 0, 2, 2, 8, 7, 8, 3, 8, 8, 9, 0, 3, 3, 8, 7, 8, 8, 4, 8, 9, 0, 4, 4, 8, 7, 8, 8, 8, 5, 9, 0, 5, 0, 9, 7, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 7, 8, 8, 8, 8, 9, 0, 8, 0, 9, 7, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0145_valid : lpqSparseCertificateCheck lpqOrder10Cert0145 = true := by
  decide +kernel

theorem lpqOrder10Cert0145_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0145 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0145_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0145.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0145 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0145 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0145 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0145 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0145 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0145 lpqOrder10Cert0145_semantic_valid) s

theorem lpqOrder10Cert0145_real_primal_bound (x : Fin lpqOrder10Cert0145.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0145 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0145 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0145 lpqOrder10Cert0145_valid x h

def lpqOrder10Cert0146 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 546,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 4, 3, 1, 3, 4, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 0, 2, 3, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 1, 7, 1, 9, 9, 9, 8, 9, 1, 0, 1, 8, 9, 2, 8, 8, 8, 9, 0, 2, 2, 8, 9, 8, 3, 8, 8, 9, 0, 3, 3, 8, 9, 8, 8, 4, 8, 9, 0, 4, 4, 8, 7, 8, 8, 8, 5, 9, 0, 5, 2, 7, 9, 9, 9, 9, 8, 6, 1, 2, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 1, 8, 7, 8, 8, 8, 8, 9, 0, 8, 2, 7, 9, 9, 9, 9, 8, 9, 1, 2, 9],
  demands := [(0, 6), (1, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0146_valid : lpqSparseCertificateCheck lpqOrder10Cert0146 = true := by
  decide +kernel

theorem lpqOrder10Cert0146_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0146 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0146_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0146.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0146 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0146 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0146 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0146 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0146 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0146 lpqOrder10Cert0146_semantic_valid) s

theorem lpqOrder10Cert0146_real_primal_bound (x : Fin lpqOrder10Cert0146.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0146 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0146 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0146 lpqOrder10Cert0146_valid x h

def lpqOrder10Cert0147 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 547,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 9, 9, 9, 8, 9, 1, 0, 1, 8, 9, 2, 8, 8, 8, 9, 0, 2, 2, 8, 9, 8, 3, 8, 8, 9, 0, 3, 3, 8, 9, 8, 8, 4, 8, 9, 0, 4, 4, 8, 7, 8, 8, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 7, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(1, 5), (5, 6)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0147_valid : lpqSparseCertificateCheck lpqOrder10Cert0147 = true := by
  decide +kernel

theorem lpqOrder10Cert0147_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0147 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0147_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0147.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0147 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0147 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0147 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0147 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0147 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0147 lpqOrder10Cert0147_semantic_valid) s

theorem lpqOrder10Cert0147_real_primal_bound (x : Fin lpqOrder10Cert0147.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0147 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0147 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0147 lpqOrder10Cert0147_valid x h

def lpqOrder10Cert0148 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 548,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 8, 8, 8, 8, 9, 1, 0, 0, 8, 7, 2, 8, 8, 8, 9, 0, 2, 2, 8, 7, 8, 3, 8, 8, 9, 0, 3, 3, 8, 7, 8, 8, 4, 8, 9, 0, 4, 4, 8, 7, 8, 8, 8, 5, 9, 0, 5, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 7, 8, 8, 8, 8, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0148_valid : lpqSparseCertificateCheck lpqOrder10Cert0148 = true := by
  decide +kernel

theorem lpqOrder10Cert0148_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0148 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0148_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0148.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0148 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0148 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0148 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0148 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0148 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0148 lpqOrder10Cert0148_semantic_valid) s

theorem lpqOrder10Cert0148_real_primal_bound (x : Fin lpqOrder10Cert0148.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0148 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0148 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0148 lpqOrder10Cert0148_valid x h

def lpqOrder10Cert0149 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 549,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 4, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 1, 7, 1, 9, 9, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 8, 9, 0, 2, 2, 8, 9, 8, 3, 8, 8, 9, 0, 3, 3, 8, 9, 8, 8, 4, 8, 9, 0, 4, 4, 8, 9, 8, 8, 8, 5, 9, 0, 5, 5, 7, 9, 9, 9, 9, 9, 6, 1, 2, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 1, 8, 7, 8, 8, 8, 8, 9, 0, 8, 2, 7, 9, 9, 9, 9, 9, 9, 1, 2, 9],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0149_valid : lpqSparseCertificateCheck lpqOrder10Cert0149 = true := by
  decide +kernel

theorem lpqOrder10Cert0149_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0149 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0149_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0149.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0149 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0149 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0149 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0149 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0149 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0149 lpqOrder10Cert0149_semantic_valid) s

theorem lpqOrder10Cert0149_real_primal_bound (x : Fin lpqOrder10Cert0149.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0149 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0149 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0149 lpqOrder10Cert0149_valid x h

def lpqOrder10Cert0150 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 550,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 9, 9, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 8, 9, 0, 2, 2, 8, 9, 8, 3, 8, 8, 9, 0, 3, 3, 8, 9, 8, 8, 4, 8, 9, 0, 4, 4, 8, 9, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 7, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0150_valid : lpqSparseCertificateCheck lpqOrder10Cert0150 = true := by
  decide +kernel

theorem lpqOrder10Cert0150_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0150 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0150_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0150.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0150 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0150 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0150 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0150 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0150 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0150 lpqOrder10Cert0150_semantic_valid) s

theorem lpqOrder10Cert0150_real_primal_bound (x : Fin lpqOrder10Cert0150.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0150 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0150 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0150 lpqOrder10Cert0150_valid x h

def lpqOrder10Cert0151 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 553,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 8, 8, 8, 8, 9, 1, 1, 1, 8, 8, 2, 8, 8, 8, 9, 0, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0151_valid : lpqSparseCertificateCheck lpqOrder10Cert0151 = true := by
  decide +kernel

theorem lpqOrder10Cert0151_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0151 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0151_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0151.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0151 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0151 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0151 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0151 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0151 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0151 lpqOrder10Cert0151_semantic_valid) s

theorem lpqOrder10Cert0151_real_primal_bound (x : Fin lpqOrder10Cert0151.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0151 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0151 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0151 lpqOrder10Cert0151_valid x h

def lpqOrder10Cert0152 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 554,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 8, 8, 8, 8, 9, 1, 1, 1, 8, 8, 2, 8, 8, 8, 9, 0, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0152_valid : lpqSparseCertificateCheck lpqOrder10Cert0152 = true := by
  decide +kernel

theorem lpqOrder10Cert0152_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0152 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0152_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0152.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0152 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0152 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0152 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0152 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0152 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0152 lpqOrder10Cert0152_semantic_valid) s

theorem lpqOrder10Cert0152_real_primal_bound (x : Fin lpqOrder10Cert0152.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0152 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0152 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0152 lpqOrder10Cert0152_valid x h

def lpqOrder10Cert0153 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 555,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 4, 2, 2, 2, 0, 2, 5, 3, 1, 4, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 3, 5, 5, 0, 2, 4, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 2, 7, 1, 8, 8, 8, 9, 9, 1, 1, 2, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 8, 8, 9, 9, 9, 5, 9, 0, 2, 5, 8, 8, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 2, 8, 8, 8, 8, 8, 9, 9, 0, 8, 2, 8, 8, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0153_valid : lpqSparseCertificateCheck lpqOrder10Cert0153 = true := by
  decide +kernel

theorem lpqOrder10Cert0153_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0153 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0153_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0153.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0153 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0153 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0153 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0153 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0153 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0153 lpqOrder10Cert0153_semantic_valid) s

theorem lpqOrder10Cert0153_real_primal_bound (x : Fin lpqOrder10Cert0153.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0153 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0153 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0153 lpqOrder10Cert0153_valid x h

def lpqOrder10Cert0154 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 556,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 4, 4, 4, 4, 6, 1, 3, 5, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 1, 1, 4, 6, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 3, 3, 5, 0, 2, 4, 1, 3, 1, 1, 1, 1, 3, 2, 0, 2, 3, 5, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 2, 7, 1, 8, 8, 8, 8, 9, 1, 0, 2, 8, 7, 2, 8, 8, 8, 9, 0, 2, 2, 8, 7, 8, 3, 8, 8, 9, 0, 3, 3, 8, 7, 8, 8, 4, 8, 9, 0, 4, 4, 8, 7, 8, 8, 8, 5, 9, 0, 5, 5, 8, 7, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 2, 8, 7, 8, 8, 8, 8, 9, 0, 8, 2, 8, 7, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0154_valid : lpqSparseCertificateCheck lpqOrder10Cert0154 = true := by
  decide +kernel

theorem lpqOrder10Cert0154_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0154 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0154_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0154.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0154 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0154 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0154 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0154 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0154 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0154 lpqOrder10Cert0154_semantic_valid) s

theorem lpqOrder10Cert0154_real_primal_bound (x : Fin lpqOrder10Cert0154.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0154 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0154 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0154 lpqOrder10Cert0154_valid x h

def lpqOrder10Cert0155 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 557,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 4, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 3, 3, 5, 0, 2, 4, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 2, 7, 1, 8, 8, 8, 8, 9, 1, 1, 2, 8, 8, 2, 8, 8, 8, 9, 0, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 8, 8, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 2, 8, 8, 8, 8, 8, 8, 9, 0, 8, 2, 8, 8, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(0, 6), (1, 6), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0155_valid : lpqSparseCertificateCheck lpqOrder10Cert0155 = true := by
  decide +kernel

theorem lpqOrder10Cert0155_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0155 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0155_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0155.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0155 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0155 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0155 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0155 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0155 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0155 lpqOrder10Cert0155_semantic_valid) s

theorem lpqOrder10Cert0155_real_primal_bound (x : Fin lpqOrder10Cert0155.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0155 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0155 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0155 lpqOrder10Cert0155_valid x h

def lpqOrder10Cert0156 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 559,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 4, 4, 4, 4, 4, 1, 5, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 3, 5, 1, 1, 1, 1, 1, 4, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 0, 7, 1, 9, 9, 9, 9, 9, 1, 2, 0, 9, 7, 2, 8, 8, 8, 8, 0, 2, 2, 9, 7, 8, 3, 8, 8, 8, 0, 3, 3, 9, 7, 8, 8, 4, 8, 8, 0, 4, 4, 9, 7, 8, 8, 8, 5, 8, 0, 5, 5, 9, 7, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 0, 9, 7, 8, 8, 8, 8, 8, 0, 8, 2, 9, 7, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0156_valid : lpqSparseCertificateCheck lpqOrder10Cert0156 = true := by
  decide +kernel

theorem lpqOrder10Cert0156_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0156 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0156_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0156.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0156 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0156 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0156 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0156 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0156 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0156 lpqOrder10Cert0156_semantic_valid) s

theorem lpqOrder10Cert0156_real_primal_bound (x : Fin lpqOrder10Cert0156.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0156 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0156 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0156 lpqOrder10Cert0156_valid x h

def lpqOrder10Cert0157 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 560,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 3, 3, 1, 1, 1, 1, 1, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 0, 7, 1, 9, 9, 9, 9, 9, 1, 2, 1, 9, 9, 2, 8, 8, 8, 8, 0, 2, 2, 9, 9, 8, 3, 8, 8, 8, 0, 3, 3, 9, 9, 8, 8, 4, 8, 8, 0, 4, 4, 9, 9, 8, 8, 8, 5, 8, 0, 5, 5, 9, 9, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 0, 9, 9, 8, 8, 8, 8, 8, 0, 8, 2, 9, 9, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0157_valid : lpqSparseCertificateCheck lpqOrder10Cert0157 = true := by
  decide +kernel

theorem lpqOrder10Cert0157_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0157 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0157_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0157.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0157 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0157 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0157 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0157 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0157 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0157 lpqOrder10Cert0157_semantic_valid) s

theorem lpqOrder10Cert0157_real_primal_bound (x : Fin lpqOrder10Cert0157.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0157 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0157 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0157 lpqOrder10Cert0157_valid x h

def lpqOrder10Cert0158 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 561,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 4, 2, 2, 0, 3, 3, 3, 3, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 4, 4, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 7, 7, 1, 9, 9, 9, 9, 9, 1, 2, 7, 7, 7, 2, 8, 8, 8, 8, 9, 2, 2, 7, 7, 8, 3, 8, 8, 8, 9, 3, 3, 7, 7, 8, 8, 4, 8, 8, 9, 4, 4, 7, 7, 8, 8, 8, 5, 8, 9, 5, 5, 7, 7, 8, 8, 8, 8, 6, 9, 6, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 7, 7, 7, 8, 8, 8, 8, 8, 9, 8, 2, 7, 7, 9, 9, 9, 9, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0158_valid : lpqSparseCertificateCheck lpqOrder10Cert0158 = true := by
  decide +kernel

theorem lpqOrder10Cert0158_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0158 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0158_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0158.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0158 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0158 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0158 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0158 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0158 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0158 lpqOrder10Cert0158_semantic_valid) s

theorem lpqOrder10Cert0158_real_primal_bound (x : Fin lpqOrder10Cert0158.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0158 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0158 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0158 lpqOrder10Cert0158_valid x h

def lpqOrder10Cert0159 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 562,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 8, 8, 8, 8, 9, 1, 1, 0, 8, 8, 2, 8, 8, 8, 9, 0, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0159_valid : lpqSparseCertificateCheck lpqOrder10Cert0159 = true := by
  decide +kernel

theorem lpqOrder10Cert0159_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0159 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0159_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0159.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0159 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0159 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0159 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0159 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0159 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0159 lpqOrder10Cert0159_semantic_valid) s

theorem lpqOrder10Cert0159_real_primal_bound (x : Fin lpqOrder10Cert0159.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0159 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0159 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0159 lpqOrder10Cert0159_valid x h

def lpqOrder10Cert0160 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 563,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 1, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 8, 0, 0, 0, 7, 1, 8, 8, 8, 8, 8, 1, 0, 0, 8, 7, 2, 8, 8, 8, 8, 0, 2, 2, 8, 7, 8, 3, 8, 8, 8, 0, 3, 3, 8, 7, 8, 8, 4, 8, 8, 0, 4, 4, 8, 7, 8, 8, 8, 5, 8, 0, 5, 5, 8, 7, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 8, 8, 8, 8, 8, 7, 0, 0, 8, 7, 8, 8, 8, 8, 8, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0160_valid : lpqSparseCertificateCheck lpqOrder10Cert0160 = true := by
  decide +kernel

theorem lpqOrder10Cert0160_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0160 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0160_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0160.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0160 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0160 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0160 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0160 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0160 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0160 lpqOrder10Cert0160_semantic_valid) s

theorem lpqOrder10Cert0160_real_primal_bound (x : Fin lpqOrder10Cert0160.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0160 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0160 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0160 lpqOrder10Cert0160_valid x h

def lpqOrder10Cert0161 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 564,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 1, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 8, 0, 0, 1, 7, 1, 9, 9, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 8, 8, 0, 2, 2, 8, 9, 8, 3, 8, 8, 8, 0, 3, 3, 8, 9, 8, 8, 4, 8, 8, 0, 4, 4, 8, 9, 8, 8, 8, 5, 8, 0, 5, 5, 8, 9, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 8, 8, 8, 8, 8, 7, 0, 1, 8, 7, 8, 8, 8, 8, 8, 0, 8, 2, 7, 9, 9, 9, 9, 9, 9, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0161_valid : lpqSparseCertificateCheck lpqOrder10Cert0161 = true := by
  decide +kernel

theorem lpqOrder10Cert0161_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0161 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0161_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0161.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0161 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0161 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0161 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0161 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0161 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0161 lpqOrder10Cert0161_semantic_valid) s

theorem lpqOrder10Cert0161_real_primal_bound (x : Fin lpqOrder10Cert0161.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0161 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0161 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0161 lpqOrder10Cert0161_valid x h

def lpqOrder10Cert0162 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 565,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 8, 0, 0, 0, 7, 1, 9, 9, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 8, 8, 0, 2, 2, 8, 9, 8, 3, 8, 8, 8, 0, 3, 3, 8, 9, 8, 8, 4, 8, 8, 0, 4, 4, 8, 9, 8, 8, 8, 5, 8, 0, 5, 5, 8, 9, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 8, 8, 8, 8, 8, 7, 0, 0, 8, 7, 8, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0162_valid : lpqSparseCertificateCheck lpqOrder10Cert0162 = true := by
  decide +kernel

theorem lpqOrder10Cert0162_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0162 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0162_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0162.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0162 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0162 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0162 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0162 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0162 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0162 lpqOrder10Cert0162_semantic_valid) s

theorem lpqOrder10Cert0162_real_primal_bound (x : Fin lpqOrder10Cert0162.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0162 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0162 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0162 lpqOrder10Cert0162_valid x h

def lpqOrder10Cert0163 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 566,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 8, 0, 0, 0, 7, 1, 8, 8, 8, 8, 8, 1, 1, 1, 8, 8, 2, 8, 8, 8, 8, 0, 2, 2, 8, 8, 8, 3, 8, 8, 8, 0, 3, 3, 8, 8, 8, 8, 4, 8, 8, 0, 4, 4, 8, 8, 8, 8, 8, 5, 8, 0, 5, 5, 8, 8, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 8, 8, 8, 8, 8, 7, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0163_valid : lpqSparseCertificateCheck lpqOrder10Cert0163 = true := by
  decide +kernel

theorem lpqOrder10Cert0163_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0163 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0163_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0163.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0163 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0163 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0163 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0163 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0163 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0163 lpqOrder10Cert0163_semantic_valid) s

theorem lpqOrder10Cert0163_real_primal_bound (x : Fin lpqOrder10Cert0163.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0163 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0163 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0163 lpqOrder10Cert0163_valid x h

def lpqOrder10Cert0164 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 574,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 4, 4, 4, 3, 3, 1, 3, 2, 2, 4, 0, 2, 2, 5, 5, 3, 1, 4, 2, 4, 2, 0, 2, 5, 5, 3, 1, 4, 2, 4, 2, 2, 0, 5, 5, 3, 1, 4, 3, 3, 5, 5, 5, 0, 2, 2, 4, 1, 3, 3, 5, 5, 5, 2, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 4, 4, 2, 0, 3, 2, 2, 4, 4, 4, 1, 1, 1, 3, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 7, 7, 1, 8, 8, 8, 9, 9, 1, 0, 7, 8, 7, 2, 8, 8, 9, 9, 0, 2, 7, 8, 7, 8, 3, 8, 9, 9, 0, 3, 7, 8, 7, 8, 8, 4, 9, 9, 0, 4, 7, 7, 7, 8, 8, 8, 5, 9, 9, 0, 5, 7, 7, 8, 8, 8, 9, 6, 9, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 7, 8, 7, 8, 8, 8, 9, 9, 0, 8, 7, 7, 7, 8, 8, 8, 9, 9, 9, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (2, 9), (3, 9), (4, 9), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0164_valid : lpqSparseCertificateCheck lpqOrder10Cert0164 = true := by
  decide +kernel

theorem lpqOrder10Cert0164_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0164 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0164_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0164.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0164 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0164 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0164 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0164 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0164 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0164 lpqOrder10Cert0164_semantic_valid) s

theorem lpqOrder10Cert0164_real_primal_bound (x : Fin lpqOrder10Cert0164.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0164 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0164 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0164 lpqOrder10Cert0164_valid x h

def lpqOrder10Cert0165 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 575,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 5, 5, 3, 1, 4, 2, 2, 2, 0, 2, 5, 5, 3, 1, 4, 2, 2, 2, 2, 0, 5, 5, 3, 1, 4, 3, 3, 5, 5, 5, 0, 2, 2, 4, 1, 3, 3, 5, 5, 5, 2, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 4, 4, 2, 0, 3, 2, 2, 4, 4, 4, 1, 1, 1, 3, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 7, 7, 1, 8, 8, 8, 9, 9, 1, 1, 7, 8, 8, 2, 8, 8, 9, 9, 0, 2, 7, 8, 8, 8, 3, 8, 9, 9, 0, 3, 7, 8, 8, 8, 8, 4, 9, 9, 0, 4, 7, 7, 7, 8, 8, 8, 5, 9, 9, 0, 5, 7, 7, 8, 8, 8, 9, 6, 9, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 7, 8, 8, 8, 8, 8, 9, 9, 0, 8, 7, 7, 7, 8, 8, 8, 9, 9, 9, 0, 9],
  demands := [(2, 9), (3, 9), (4, 9), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(304, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0165_valid : lpqSparseCertificateCheck lpqOrder10Cert0165 = true := by
  decide +kernel

theorem lpqOrder10Cert0165_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0165 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0165_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0165.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0165 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0165 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0165 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0165 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0165 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0165 lpqOrder10Cert0165_semantic_valid) s

theorem lpqOrder10Cert0165_real_primal_bound (x : Fin lpqOrder10Cert0165.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0165 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0165 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0165 lpqOrder10Cert0165_valid x h

def lpqOrder10Cert0166 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 582,
  edges := [(0, 7), (1, 7), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 3, 3, 1, 3, 2, 2, 0, 4, 4, 4, 3, 3, 1, 3, 2, 4, 4, 0, 2, 2, 3, 3, 3, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 2, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 9, 7, 7, 1, 8, 8, 8, 9, 9, 1, 9, 7, 7, 7, 2, 8, 8, 9, 9, 9, 2, 8, 7, 7, 8, 3, 8, 9, 9, 9, 3, 8, 7, 7, 8, 8, 4, 9, 9, 9, 4, 8, 7, 7, 8, 8, 8, 5, 9, 9, 9, 5, 7, 7, 8, 8, 8, 9, 6, 9, 9, 6, 7, 7, 8, 8, 8, 9, 9, 7, 9, 7, 7, 7, 8, 8, 8, 9, 9, 9, 8, 8, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0166_valid : lpqSparseCertificateCheck lpqOrder10Cert0166 = true := by
  decide +kernel

theorem lpqOrder10Cert0166_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0166 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0166_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0166.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0166 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0166 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0166 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0166 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0166 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0166 lpqOrder10Cert0166_semantic_valid) s

theorem lpqOrder10Cert0166_real_primal_bound (x : Fin lpqOrder10Cert0166.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0166 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0166 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0166 lpqOrder10Cert0166_valid x h

def lpqOrder10Cert0167 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 583,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 4, 4, 4, 3, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 2, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 7, 7, 1, 8, 8, 8, 9, 9, 1, 0, 7, 8, 7, 2, 8, 8, 9, 9, 0, 2, 8, 8, 7, 8, 3, 8, 9, 9, 0, 3, 8, 8, 7, 8, 8, 4, 9, 9, 0, 4, 8, 7, 7, 8, 8, 8, 5, 9, 9, 9, 5, 7, 7, 8, 8, 8, 9, 6, 9, 9, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 7, 8, 7, 8, 8, 8, 9, 9, 0, 8, 8, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9],
  demands := [(1, 2), (1, 3), (1, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0167_valid : lpqSparseCertificateCheck lpqOrder10Cert0167 = true := by
  decide +kernel

theorem lpqOrder10Cert0167_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0167 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0167_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0167.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0167 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0167 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0167 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0167 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0167 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0167 lpqOrder10Cert0167_semantic_valid) s

theorem lpqOrder10Cert0167_real_primal_bound (x : Fin lpqOrder10Cert0167.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0167 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0167 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0167 lpqOrder10Cert0167_valid x h

def lpqOrder10Cert0168 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 584,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 2, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 7, 7, 1, 8, 8, 8, 9, 9, 1, 1, 7, 8, 8, 2, 8, 8, 9, 9, 0, 2, 8, 8, 8, 8, 3, 8, 9, 9, 0, 3, 8, 8, 8, 8, 8, 4, 9, 9, 0, 4, 8, 7, 7, 8, 8, 8, 5, 9, 9, 9, 5, 7, 7, 8, 8, 8, 9, 6, 9, 9, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 7, 8, 8, 8, 8, 8, 9, 9, 0, 8, 8, 7, 7, 8, 8, 8, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0168_valid : lpqSparseCertificateCheck lpqOrder10Cert0168 = true := by
  decide +kernel

theorem lpqOrder10Cert0168_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0168 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0168_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0168.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0168 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0168 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0168 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0168 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0168 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0168 lpqOrder10Cert0168_semantic_valid) s

theorem lpqOrder10Cert0168_real_primal_bound (x : Fin lpqOrder10Cert0168.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0168 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0168 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0168 lpqOrder10Cert0168_valid x h

def lpqOrder10Cert0169 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 594,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 5, 5, 5, 3, 1, 4, 2, 2, 2, 0, 5, 5, 5, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 2, 4, 1, 3, 3, 5, 5, 2, 0, 2, 2, 4, 1, 3, 3, 5, 5, 2, 2, 0, 2, 4, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 4, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 7, 7, 1, 8, 8, 9, 9, 9, 1, 1, 7, 8, 8, 2, 8, 9, 9, 9, 0, 2, 7, 8, 8, 8, 3, 9, 9, 9, 0, 3, 7, 7, 7, 8, 8, 4, 9, 9, 9, 0, 4, 7, 7, 8, 8, 9, 5, 9, 9, 0, 5, 7, 7, 8, 8, 9, 9, 6, 9, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 0, 8, 7, 7, 7, 8, 8, 9, 9, 9, 9, 0, 9],
  demands := [(2, 9), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0169_valid : lpqSparseCertificateCheck lpqOrder10Cert0169 = true := by
  decide +kernel

theorem lpqOrder10Cert0169_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0169 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0169_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0169.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0169 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0169 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0169 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0169 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0169 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0169 lpqOrder10Cert0169_semantic_valid) s

theorem lpqOrder10Cert0169_real_primal_bound (x : Fin lpqOrder10Cert0169.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0169 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0169 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0169 lpqOrder10Cert0169_valid x h

def lpqOrder10Cert0170 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 597,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 5, 5, 3, 1, 4, 2, 2, 0, 3, 3, 5, 5, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 5, 5, 2, 2, 0, 2, 4, 4, 1, 3, 5, 5, 2, 2, 2, 0, 4, 4, 1, 3, 3, 3, 2, 2, 4, 4, 0, 2, 3, 1, 1, 1, 2, 2, 4, 4, 2, 0, 3, 1, 4, 4, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0],
  parents := [0, 7, 9, 9, 8, 8, 9, 0, 2, 7, 7, 1, 9, 9, 8, 8, 9, 1, 2, 7, 7, 7, 2, 8, 8, 8, 9, 9, 2, 2, 7, 7, 8, 3, 8, 8, 9, 9, 3, 3, 7, 7, 8, 8, 4, 8, 9, 9, 4, 2, 7, 7, 8, 8, 8, 5, 9, 9, 5, 2, 7, 7, 9, 9, 8, 8, 6, 9, 2, 6, 7, 7, 9, 9, 8, 8, 9, 7, 2, 7, 7, 7, 8, 8, 8, 8, 9, 9, 8, 2, 7, 7, 9, 9, 8, 8, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8), (4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(152, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0170_valid : lpqSparseCertificateCheck lpqOrder10Cert0170 = true := by
  decide +kernel

theorem lpqOrder10Cert0170_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0170 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0170_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0170.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0170 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0170 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0170 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0170 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0170 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0170 lpqOrder10Cert0170_semantic_valid) s

theorem lpqOrder10Cert0170_real_primal_bound (x : Fin lpqOrder10Cert0170.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0170 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0170 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0170 lpqOrder10Cert0170_valid x h

def lpqOrder10Cert0171 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 600,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 5, 5, 1, 4, 2, 2, 0, 3, 3, 3, 5, 5, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 5, 5, 2, 2, 2, 0, 2, 4, 1, 3, 5, 5, 2, 2, 2, 2, 0, 4, 1, 3, 1, 1, 2, 2, 2, 4, 4, 0, 3, 1, 4, 4, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 9, 9, 9, 8, 8, 0, 2, 7, 7, 1, 9, 9, 9, 8, 8, 1, 2, 7, 7, 7, 2, 8, 8, 8, 8, 9, 2, 2, 7, 7, 8, 3, 8, 8, 8, 9, 3, 3, 7, 7, 8, 8, 4, 8, 8, 9, 4, 4, 7, 7, 8, 8, 8, 5, 8, 9, 5, 2, 7, 7, 8, 8, 8, 8, 6, 9, 6, 2, 7, 7, 9, 9, 9, 8, 8, 7, 2, 7, 7, 7, 8, 8, 8, 8, 8, 9, 8, 2, 7, 7, 9, 9, 9, 8, 8, 9, 2, 9],
  demands := [(0, 8), (1, 8), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0171_valid : lpqSparseCertificateCheck lpqOrder10Cert0171 = true := by
  decide +kernel

theorem lpqOrder10Cert0171_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0171 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0171_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0171.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0171 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0171 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0171 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0171 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0171 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0171 lpqOrder10Cert0171_semantic_valid) s

theorem lpqOrder10Cert0171_real_primal_bound (x : Fin lpqOrder10Cert0171.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0171 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0171 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0171 lpqOrder10Cert0171_valid x h

def lpqOrder10Cert0172 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 604,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 4, 4, 2, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 3, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 3, 3, 1, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 7, 7, 7, 1, 8, 8, 8, 9, 9, 1, 7, 7, 7, 7, 2, 8, 8, 9, 9, 8, 2, 2, 7, 7, 8, 3, 8, 9, 9, 8, 3, 3, 7, 7, 8, 8, 4, 9, 9, 8, 4, 2, 7, 7, 9, 9, 8, 5, 9, 9, 2, 5, 7, 7, 9, 9, 8, 9, 6, 9, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 7, 7, 7, 7, 8, 8, 8, 9, 9, 8, 8, 2, 7, 7, 9, 9, 8, 9, 9, 9, 2, 9],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0172_valid : lpqSparseCertificateCheck lpqOrder10Cert0172 = true := by
  decide +kernel

theorem lpqOrder10Cert0172_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0172 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0172_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0172.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0172 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0172 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0172 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0172 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0172 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0172 lpqOrder10Cert0172_semantic_valid) s

theorem lpqOrder10Cert0172_real_primal_bound (x : Fin lpqOrder10Cert0172.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0172 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0172 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0172 lpqOrder10Cert0172_valid x h

def lpqOrder10Cert0173 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 605,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 3, 3, 1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 7, 7, 7, 1, 8, 8, 8, 9, 9, 1, 7, 7, 7, 7, 2, 8, 8, 9, 9, 8, 2, 2, 7, 7, 8, 3, 8, 9, 9, 8, 3, 3, 7, 7, 8, 8, 4, 9, 9, 8, 4, 4, 7, 7, 9, 9, 9, 5, 9, 9, 2, 5, 7, 7, 9, 9, 9, 9, 6, 9, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 7, 7, 7, 7, 8, 8, 8, 9, 9, 8, 8, 2, 7, 7, 9, 9, 9, 9, 9, 9, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0173_valid : lpqSparseCertificateCheck lpqOrder10Cert0173 = true := by
  decide +kernel

theorem lpqOrder10Cert0173_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0173 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0173_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0173.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0173 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0173 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0173 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0173 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0173 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0173 lpqOrder10Cert0173_semantic_valid) s

theorem lpqOrder10Cert0173_real_primal_bound (x : Fin lpqOrder10Cert0173.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0173 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0173 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0173 lpqOrder10Cert0173_valid x h

def lpqOrder10Cert0174 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 606,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 7, 7, 1, 8, 8, 9, 9, 9, 1, 1, 7, 8, 8, 2, 8, 9, 9, 9, 0, 2, 8, 8, 8, 8, 3, 9, 9, 9, 0, 3, 8, 7, 7, 8, 8, 4, 9, 9, 9, 9, 4, 7, 7, 8, 8, 9, 5, 9, 9, 9, 5, 7, 7, 8, 8, 9, 9, 6, 9, 9, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 0, 8, 8, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0174_valid : lpqSparseCertificateCheck lpqOrder10Cert0174 = true := by
  decide +kernel

theorem lpqOrder10Cert0174_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0174 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0174_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0174.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0174 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0174 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0174 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0174 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0174 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0174 lpqOrder10Cert0174_semantic_valid) s

theorem lpqOrder10Cert0174_real_primal_bound (x : Fin lpqOrder10Cert0174.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0174 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0174 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0174 lpqOrder10Cert0174_valid x h

def lpqOrder10Cert0175 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 613,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 5, 1, 4, 2, 2, 0, 3, 3, 3, 3, 5, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 1, 5, 5, 2, 2, 2, 2, 0, 4, 1, 3, 1, 1, 2, 2, 2, 2, 4, 0, 3, 1, 4, 4, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 8, 0, 2, 7, 7, 1, 9, 9, 9, 9, 8, 1, 2, 7, 7, 7, 2, 8, 8, 8, 8, 9, 2, 2, 7, 7, 8, 3, 8, 8, 8, 9, 3, 3, 7, 7, 8, 8, 4, 8, 8, 9, 4, 4, 7, 7, 8, 8, 8, 5, 8, 9, 5, 5, 7, 7, 8, 8, 8, 8, 6, 9, 6, 2, 7, 7, 9, 9, 9, 9, 8, 7, 2, 7, 7, 7, 8, 8, 8, 8, 8, 9, 8, 2, 7, 7, 9, 9, 9, 9, 8, 9, 2, 9],
  demands := [(0, 8), (1, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0175_valid : lpqSparseCertificateCheck lpqOrder10Cert0175 = true := by
  decide +kernel

theorem lpqOrder10Cert0175_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0175 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0175_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0175.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0175 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0175 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0175 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0175 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0175 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0175 lpqOrder10Cert0175_semantic_valid) s

theorem lpqOrder10Cert0175_real_primal_bound (x : Fin lpqOrder10Cert0175.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0175 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0175 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0175 lpqOrder10Cert0175_valid x h

def lpqOrder10Cert0176 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 617,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 4, 2, 1, 3, 3, 3, 2, 2, 2, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 3, 1, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 7, 7, 7, 1, 8, 8, 8, 8, 9, 1, 7, 7, 7, 7, 2, 8, 8, 8, 9, 8, 2, 2, 7, 7, 8, 3, 8, 8, 9, 8, 3, 3, 7, 7, 8, 8, 4, 8, 9, 8, 4, 4, 7, 7, 8, 8, 8, 5, 9, 8, 5, 2, 7, 7, 9, 9, 9, 8, 6, 9, 2, 6, 7, 7, 8, 8, 8, 8, 9, 7, 7, 7, 7, 7, 8, 8, 8, 8, 9, 8, 8, 2, 7, 7, 9, 9, 9, 8, 9, 9, 2, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0176_valid : lpqSparseCertificateCheck lpqOrder10Cert0176 = true := by
  decide +kernel

theorem lpqOrder10Cert0176_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0176 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0176_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0176.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0176 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0176 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0176 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0176 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0176 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0176 lpqOrder10Cert0176_semantic_valid) s

theorem lpqOrder10Cert0176_real_primal_bound (x : Fin lpqOrder10Cert0176.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0176 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0176 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0176 lpqOrder10Cert0176_valid x h

def lpqOrder10Cert0177 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 618,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 3, 1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 7, 7, 7, 1, 8, 8, 8, 8, 9, 1, 7, 7, 7, 7, 2, 8, 8, 8, 9, 8, 2, 2, 7, 7, 8, 3, 8, 8, 9, 8, 3, 3, 7, 7, 8, 8, 4, 8, 9, 8, 4, 4, 7, 7, 8, 8, 8, 5, 9, 8, 5, 5, 7, 7, 9, 9, 9, 9, 6, 9, 2, 6, 7, 7, 8, 8, 8, 8, 9, 7, 7, 7, 7, 7, 8, 8, 8, 8, 9, 8, 8, 2, 7, 7, 9, 9, 9, 9, 9, 9, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0177_valid : lpqSparseCertificateCheck lpqOrder10Cert0177 = true := by
  decide +kernel

theorem lpqOrder10Cert0177_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0177 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0177_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0177.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0177 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0177 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0177 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0177 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0177 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0177 lpqOrder10Cert0177_semantic_valid) s

theorem lpqOrder10Cert0177_real_primal_bound (x : Fin lpqOrder10Cert0177.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0177 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0177 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0177 lpqOrder10Cert0177_valid x h

def lpqOrder10Cert0178 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 622,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 8, 0, 7, 7, 7, 1, 8, 8, 8, 8, 8, 1, 7, 7, 7, 7, 2, 8, 8, 8, 8, 8, 2, 2, 7, 7, 8, 3, 8, 8, 8, 8, 3, 3, 7, 7, 8, 8, 4, 8, 8, 8, 4, 4, 7, 7, 8, 8, 8, 5, 8, 8, 5, 5, 7, 7, 8, 8, 8, 8, 6, 8, 6, 6, 7, 7, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 2, 7, 7, 9, 9, 9, 9, 9, 9, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0178_valid : lpqSparseCertificateCheck lpqOrder10Cert0178 = true := by
  decide +kernel

theorem lpqOrder10Cert0178_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0178 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0178_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0178.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0178 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0178 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0178 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0178 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0178 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0178 lpqOrder10Cert0178_semantic_valid) s

theorem lpqOrder10Cert0178_real_primal_bound (x : Fin lpqOrder10Cert0178.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0178 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0178 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0178 lpqOrder10Cert0178_valid x h

def lpqOrder10Cert0179 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 632,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 4, 4, 1, 1, 3, 2, 2, 0, 4, 4, 4, 4, 1, 1, 3, 2, 4, 4, 0, 2, 2, 2, 3, 3, 1, 2, 4, 4, 2, 0, 2, 2, 3, 3, 1, 2, 4, 4, 2, 2, 0, 2, 3, 3, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 0, 0, 7, 1, 7, 9, 9, 9, 9, 1, 1, 0, 7, 7, 2, 9, 9, 9, 9, 2, 2, 0, 9, 7, 7, 3, 9, 9, 9, 0, 0, 3, 9, 7, 7, 9, 4, 9, 9, 0, 0, 4, 9, 7, 7, 9, 9, 5, 9, 0, 0, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0179_valid : lpqSparseCertificateCheck lpqOrder10Cert0179 = true := by
  decide +kernel

theorem lpqOrder10Cert0179_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0179 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0179_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0179.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0179 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0179 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0179 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0179 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0179 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0179 lpqOrder10Cert0179_semantic_valid) s

theorem lpqOrder10Cert0179_real_primal_bound (x : Fin lpqOrder10Cert0179.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0179 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0179 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0179 lpqOrder10Cert0179_valid x h

def lpqOrder10Cert0180 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 633,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 1, 1, 3, 2, 2, 4, 0, 2, 2, 2, 3, 3, 1, 2, 2, 4, 2, 0, 2, 2, 3, 3, 1, 2, 2, 4, 2, 2, 0, 2, 3, 3, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 0, 0, 7, 1, 7, 9, 9, 9, 9, 1, 1, 1, 7, 7, 2, 9, 9, 9, 9, 2, 2, 0, 9, 9, 7, 3, 9, 9, 9, 0, 0, 3, 9, 9, 7, 9, 4, 9, 9, 0, 0, 4, 9, 9, 7, 9, 9, 5, 9, 0, 0, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0180_valid : lpqSparseCertificateCheck lpqOrder10Cert0180 = true := by
  decide +kernel

theorem lpqOrder10Cert0180_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0180 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0180_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0180.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0180 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0180 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0180 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0180 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0180 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0180 lpqOrder10Cert0180_semantic_valid) s

theorem lpqOrder10Cert0180_real_primal_bound (x : Fin lpqOrder10Cert0180.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0180 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0180 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0180 lpqOrder10Cert0180_valid x h

def lpqOrder10Cert0181 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 634,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 0, 0, 7, 1, 7, 9, 9, 9, 9, 1, 1, 1, 7, 7, 2, 9, 9, 9, 9, 2, 2, 2, 9, 9, 9, 3, 9, 9, 9, 0, 0, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0181_valid : lpqSparseCertificateCheck lpqOrder10Cert0181 = true := by
  decide +kernel

theorem lpqOrder10Cert0181_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0181 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0181_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0181.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0181 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0181 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0181 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0181 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0181 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0181 lpqOrder10Cert0181_semantic_valid) s

theorem lpqOrder10Cert0181_real_primal_bound (x : Fin lpqOrder10Cert0181.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0181 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0181 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0181 lpqOrder10Cert0181_valid x h

def lpqOrder10Cert0182 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 635,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 2, 2, 2, 4, 1, 3, 3, 3, 2, 0, 2, 2, 2, 4, 1, 3, 3, 3, 2, 2, 0, 2, 2, 4, 1, 3, 3, 3, 2, 2, 2, 0, 2, 4, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 4, 4, 4, 4, 2, 0, 3, 2, 2, 2, 1, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 0, 7, 7, 1, 7, 9, 9, 9, 9, 1, 1, 7, 7, 7, 2, 9, 9, 9, 9, 2, 2, 7, 7, 7, 7, 3, 9, 9, 9, 9, 0, 3, 7, 7, 7, 9, 4, 9, 9, 9, 0, 4, 7, 7, 7, 9, 9, 5, 9, 9, 0, 5, 7, 7, 7, 9, 9, 9, 6, 9, 0, 6, 7, 7, 7, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 0, 8, 7, 7, 7, 7, 9, 9, 9, 9, 9, 0, 9],
  demands := [(3, 8), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0182_valid : lpqSparseCertificateCheck lpqOrder10Cert0182 = true := by
  decide +kernel

theorem lpqOrder10Cert0182_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0182 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0182_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0182.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0182 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0182 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0182 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0182 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0182 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0182 lpqOrder10Cert0182_semantic_valid) s

theorem lpqOrder10Cert0182_real_primal_bound (x : Fin lpqOrder10Cert0182.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0182 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0182 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0182 lpqOrder10Cert0182_valid x h

def lpqOrder10Cert0183 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 638,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 2, 2, 2, 2, 1, 3, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 3, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 0, 7, 7, 1, 7, 9, 9, 9, 9, 1, 1, 7, 7, 7, 2, 9, 9, 9, 9, 2, 2, 7, 7, 7, 7, 3, 9, 9, 9, 9, 9, 3, 7, 7, 7, 9, 4, 9, 9, 9, 9, 4, 7, 7, 7, 9, 9, 5, 9, 9, 9, 5, 7, 7, 7, 9, 9, 9, 6, 9, 9, 6, 7, 7, 7, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 0, 8, 8, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0183_valid : lpqSparseCertificateCheck lpqOrder10Cert0183 = true := by
  decide +kernel

theorem lpqOrder10Cert0183_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0183 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0183_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0183.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0183 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0183 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0183 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0183 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0183 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0183 lpqOrder10Cert0183_semantic_valid) s

theorem lpqOrder10Cert0183_real_primal_bound (x : Fin lpqOrder10Cert0183.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0183 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0183 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0183 lpqOrder10Cert0183_valid x h

def lpqOrder10Cert0184 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 650,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 4, 4, 4, 3, 1, 3, 2, 4, 4, 4, 0, 2, 2, 3, 3, 1, 2, 4, 4, 4, 2, 0, 2, 3, 3, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 3, 3, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 0, 7, 7, 2, 8, 9, 9, 9, 2, 0, 0, 8, 8, 7, 3, 9, 9, 9, 0, 3, 0, 9, 7, 7, 8, 4, 9, 9, 0, 0, 4, 9, 7, 7, 8, 9, 5, 9, 0, 0, 5, 9, 7, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 7, 8, 9, 9, 9, 0, 8, 0, 9, 7, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0184_valid : lpqSparseCertificateCheck lpqOrder10Cert0184 = true := by
  decide +kernel

theorem lpqOrder10Cert0184_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0184 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0184_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0184.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0184 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0184 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0184 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0184 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0184 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0184 lpqOrder10Cert0184_semantic_valid) s

theorem lpqOrder10Cert0184_real_primal_bound (x : Fin lpqOrder10Cert0184.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0184 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0184 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0184 lpqOrder10Cert0184_valid x h

def lpqOrder10Cert0185 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 651,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 4, 4, 4, 3, 1, 3, 2, 2, 4, 4, 0, 2, 2, 3, 3, 1, 2, 2, 4, 4, 2, 0, 2, 3, 3, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 3, 3, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 1, 7, 7, 2, 8, 9, 9, 9, 2, 0, 0, 8, 8, 7, 3, 9, 9, 9, 0, 3, 0, 9, 9, 7, 8, 4, 9, 9, 0, 0, 4, 9, 9, 7, 8, 9, 5, 9, 0, 0, 5, 9, 9, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 7, 8, 9, 9, 9, 0, 8, 0, 9, 9, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ))), (6, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0185_valid : lpqSparseCertificateCheck lpqOrder10Cert0185 = true := by
  decide +kernel

theorem lpqOrder10Cert0185_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0185 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0185_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0185.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0185 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0185 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0185 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0185 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0185 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0185 lpqOrder10Cert0185_semantic_valid) s

theorem lpqOrder10Cert0185_real_primal_bound (x : Fin lpqOrder10Cert0185.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0185 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0185 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0185 lpqOrder10Cert0185_valid x h

def lpqOrder10Cert0186 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 652,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 4, 2, 2, 2, 1, 3, 1, 2, 2, 4, 0, 6, 6, 6, 3, 1, 5, 4, 4, 2, 6, 0, 2, 2, 3, 5, 1, 4, 4, 2, 6, 2, 0, 2, 3, 5, 1, 4, 4, 2, 6, 2, 2, 0, 3, 5, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 5, 5, 5, 2, 0, 4, 3, 3, 1, 5, 1, 1, 1, 2, 4, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 2, 7, 1, 7, 8, 9, 9, 9, 1, 1, 2, 7, 7, 2, 8, 9, 9, 9, 2, 0, 2, 8, 8, 7, 3, 9, 9, 9, 0, 3, 2, 7, 7, 9, 8, 4, 9, 9, 2, 0, 4, 7, 7, 9, 8, 9, 5, 9, 2, 0, 5, 7, 7, 9, 8, 9, 9, 6, 2, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 2, 8, 8, 7, 8, 9, 9, 9, 0, 8, 2, 7, 7, 9, 8, 9, 9, 9, 2, 0, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 3), (3, 4), (3, 5), (3, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 49, 49, 49, 25],
  dualCuts := [(314, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0186_valid : lpqSparseCertificateCheck lpqOrder10Cert0186 = true := by
  decide +kernel

theorem lpqOrder10Cert0186_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0186 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0186_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0186.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0186 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0186 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0186 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0186 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0186 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0186 lpqOrder10Cert0186_semantic_valid) s

theorem lpqOrder10Cert0186_real_primal_bound (x : Fin lpqOrder10Cert0186.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0186 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0186 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0186 lpqOrder10Cert0186_valid x h

def lpqOrder10Cert0187 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 653,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 4, 2, 2, 2, 1, 3, 1, 2, 2, 4, 0, 4, 4, 4, 3, 1, 3, 2, 4, 2, 4, 0, 2, 2, 3, 3, 1, 2, 4, 2, 4, 2, 0, 2, 3, 3, 1, 2, 4, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 3, 3, 3, 2, 0, 2, 1, 3, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 0, 7, 7, 2, 8, 9, 9, 9, 2, 0, 2, 8, 8, 7, 3, 9, 9, 9, 0, 3, 0, 9, 7, 9, 8, 4, 9, 9, 0, 0, 4, 9, 7, 9, 8, 9, 5, 9, 0, 0, 5, 9, 7, 9, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 7, 8, 9, 9, 9, 0, 8, 0, 9, 7, 9, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (2, 3), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(133, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0187_valid : lpqSparseCertificateCheck lpqOrder10Cert0187 = true := by
  decide +kernel

theorem lpqOrder10Cert0187_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0187 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0187_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0187.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0187 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0187 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0187 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0187 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0187 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0187 lpqOrder10Cert0187_semantic_valid) s

theorem lpqOrder10Cert0187_real_primal_bound (x : Fin lpqOrder10Cert0187.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0187 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0187 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0187 lpqOrder10Cert0187_valid x h

def lpqOrder10Cert0188 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 654,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 2, 2, 2, 1, 3, 1, 2, 2, 4, 0, 4, 4, 4, 3, 1, 3, 2, 2, 2, 4, 0, 2, 2, 3, 3, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 1, 7, 7, 2, 8, 9, 9, 9, 2, 0, 2, 8, 8, 7, 3, 9, 9, 9, 0, 3, 0, 9, 9, 9, 8, 4, 9, 9, 0, 0, 4, 9, 9, 9, 8, 9, 5, 9, 0, 0, 5, 9, 9, 9, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 7, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0188_valid : lpqSparseCertificateCheck lpqOrder10Cert0188 = true := by
  decide +kernel

theorem lpqOrder10Cert0188_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0188 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0188_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0188.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0188 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0188 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0188 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0188 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0188 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0188 lpqOrder10Cert0188_semantic_valid) s

theorem lpqOrder10Cert0188_real_primal_bound (x : Fin lpqOrder10Cert0188.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0188 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0188 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0188 lpqOrder10Cert0188_valid x h

def lpqOrder10Cert0189 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 655,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 4, 4, 2, 2, 0, 2, 2, 3, 3, 1, 4, 4, 2, 2, 2, 0, 2, 3, 3, 1, 4, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 3, 3, 3, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 2, 7, 1, 7, 8, 9, 9, 9, 1, 1, 2, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 9, 9, 9, 0, 3, 3, 7, 7, 9, 9, 4, 9, 9, 2, 3, 4, 7, 7, 9, 9, 9, 5, 9, 2, 3, 5, 7, 7, 9, 9, 9, 9, 6, 2, 3, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 2, 8, 8, 7, 8, 9, 9, 9, 0, 8, 3, 7, 7, 9, 9, 9, 9, 9, 2, 3, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0189_valid : lpqSparseCertificateCheck lpqOrder10Cert0189 = true := by
  decide +kernel

theorem lpqOrder10Cert0189_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0189 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0189_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0189.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0189 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0189 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0189 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0189 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0189 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0189 lpqOrder10Cert0189_semantic_valid) s

theorem lpqOrder10Cert0189_real_primal_bound (x : Fin lpqOrder10Cert0189.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0189 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0189 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0189 lpqOrder10Cert0189_valid x h

def lpqOrder10Cert0190 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 656,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 3, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 3, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 0, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 9, 9, 9, 0, 3, 3, 9, 7, 9, 9, 4, 9, 9, 0, 0, 4, 9, 7, 9, 9, 9, 5, 9, 0, 0, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 7, 8, 9, 9, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0190_valid : lpqSparseCertificateCheck lpqOrder10Cert0190 = true := by
  decide +kernel

theorem lpqOrder10Cert0190_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0190 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0190_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0190.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0190 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0190 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0190 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0190 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0190 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0190 lpqOrder10Cert0190_semantic_valid) s

theorem lpqOrder10Cert0190_real_primal_bound (x : Fin lpqOrder10Cert0190.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0190 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0190 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0190 lpqOrder10Cert0190_valid x h

def lpqOrder10Cert0191 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 657,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 9, 9, 9, 0, 3, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 7, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0191_valid : lpqSparseCertificateCheck lpqOrder10Cert0191 = true := by
  decide +kernel

theorem lpqOrder10Cert0191_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0191 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0191_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0191.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0191 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0191 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0191 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0191 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0191 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0191 lpqOrder10Cert0191_semantic_valid) s

theorem lpqOrder10Cert0191_real_primal_bound (x : Fin lpqOrder10Cert0191.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0191 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0191 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0191 lpqOrder10Cert0191_valid x h

end Erdos23
