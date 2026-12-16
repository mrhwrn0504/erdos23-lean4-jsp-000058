module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0144 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 409,
  edges := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 2, 3, 1, 2, 2, 4, 0, 2, 3, 4, 1, 3, 2, 2, 2, 2, 0, 3, 2, 1, 1, 2, 2, 3, 3, 3, 0, 1, 2, 2, 1, 1, 2, 4, 2, 1, 0, 3, 1, 2, 2, 3, 1, 1, 2, 3, 0, 2, 1, 1, 1, 3, 1, 2, 1, 2, 0, 1, 1, 2, 2, 2, 1, 2, 1, 1, 0, 2, 2, 2, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 5, 6, 4, 6, 2, 0, 6, 6, 6, 1, 5, 7, 6, 1, 2, 5, 5, 6, 5, 2, 7, 6, 2, 2, 5, 5, 6, 5, 6, 3, 3, 7, 4, 3, 3, 6, 5, 6, 4, 4, 7, 4, 3, 3, 6, 5, 5, 7, 6, 5, 2, 5, 5, 6, 5, 6, 4, 6, 2, 6, 6, 6, 6, 5, 5, 7, 3, 7, 7, 7, 3, 6, 5, 5, 8, 3, 8, 8, 3, 8],
  demands := [(0, 1), (1, 4)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0144_valid : lpqSparseCertificateCheck lpqK7Order9Cert0144 = true := by
  decide +kernel

theorem lpqK7Order9Cert0144_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0144 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0144_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0144.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0144 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0144 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0144 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0144 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0144 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0144 lpqK7Order9Cert0144_semantic_valid) s

theorem lpqK7Order9Cert0144_real_primal_bound (x : Fin lpqK7Order9Cert0144.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0144 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0144 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0144 lpqK7Order9Cert0144_valid x h

def lpqK7Order9Cert0145 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 410,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 1, 2, 2, 2, 2, 4, 0, 3, 1, 3, 4, 4, 2, 2, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 0, 1, 1, 1, 1, 2, 4, 1, 3, 1, 0, 2, 2, 2, 2, 4, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 3, 5, 7, 0, 4, 4, 4, 4, 4, 1, 7, 1, 7, 2, 2, 3, 3, 4, 3, 2, 7, 5, 2, 2, 2, 2, 4, 3, 7, 3, 7, 2, 2, 3, 3, 4, 3, 5, 7, 4, 4, 4, 4, 4, 4, 3, 5, 7, 5, 5, 2, 2, 2, 4, 3, 6, 7, 6, 2, 6, 2, 2, 4, 3, 7, 7, 7, 2, 2, 7, 2, 4, 3, 8, 8, 8, 2, 2, 2, 8],
  demands := [(0, 1), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0145_valid : lpqSparseCertificateCheck lpqK7Order9Cert0145 = true := by
  decide +kernel

theorem lpqK7Order9Cert0145_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0145 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0145_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0145.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0145 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0145 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0145 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0145 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0145 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0145 lpqK7Order9Cert0145_semantic_valid) s

theorem lpqK7Order9Cert0145_real_primal_bound (x : Fin lpqK7Order9Cert0145.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0145 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0145 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0145 lpqK7Order9Cert0145_valid x h

def lpqK7Order9Cert0146 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 411,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 1, 1, 3, 2, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 3, 3, 1, 1, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 3, 3, 1, 1, 3, 1, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 3, 1, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0],
  parents := [0, 6, 5, 6, 3, 1, 0, 6, 6, 6, 1, 5, 5, 2, 1, 1, 6, 6, 6, 5, 2, 4, 2, 2, 3, 4, 4, 6, 5, 4, 3, 3, 3, 3, 4, 4, 6, 5, 4, 4, 4, 2, 3, 4, 4, 6, 5, 5, 5, 2, 5, 1, 6, 6, 6, 6, 5, 6, 3, 1, 6, 6, 6, 6, 6, 4, 4, 7, 2, 7, 7, 4, 6, 6, 4, 4, 8, 2, 8, 4, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0146_valid : lpqSparseCertificateCheck lpqK7Order9Cert0146 = true := by
  decide +kernel

theorem lpqK7Order9Cert0146_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0146 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0146_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0146.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0146 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0146 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0146 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0146 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0146 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0146 lpqK7Order9Cert0146_semantic_valid) s

theorem lpqK7Order9Cert0146_real_primal_bound (x : Fin lpqK7Order9Cert0146.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0146 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0146 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0146 lpqK7Order9Cert0146_valid x h

def lpqK7Order9Cert0147 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 412,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 1, 2, 2, 2, 2, 3, 0, 2, 3, 2, 1, 1, 1, 1, 3, 2, 0, 1, 2, 3, 3, 1, 1, 2, 3, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 1, 1, 1, 2, 1, 3, 2, 1, 0, 2, 2, 2, 2, 1, 3, 2, 1, 2, 0, 2, 2, 2, 1, 1, 2, 1, 2, 2, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 5, 3, 4, 0, 4, 4, 4, 4, 4, 1, 7, 4, 5, 1, 1, 1, 1, 4, 7, 2, 2, 3, 4, 4, 2, 2, 4, 7, 3, 3, 3, 4, 4, 2, 2, 4, 5, 3, 4, 4, 4, 4, 4, 4, 4, 5, 7, 4, 5, 5, 1, 1, 1, 4, 6, 7, 4, 6, 1, 6, 1, 1, 4, 7, 7, 2, 7, 1, 1, 7, 1, 4, 8, 8, 2, 8, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0147_valid : lpqSparseCertificateCheck lpqK7Order9Cert0147 = true := by
  decide +kernel

theorem lpqK7Order9Cert0147_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0147 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0147_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0147.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0147 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0147 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0147 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0147 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0147 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0147 lpqK7Order9Cert0147_semantic_valid) s

theorem lpqK7Order9Cert0147_real_primal_bound (x : Fin lpqK7Order9Cert0147.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0147 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0147 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0147 lpqK7Order9Cert0147_valid x h

def lpqK7Order9Cert0148 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 415,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 1, 1, 3, 0, 4, 2, 3, 1, 2, 2, 2, 3, 4, 0, 2, 1, 3, 2, 2, 2, 3, 2, 2, 0, 1, 1, 2, 2, 2, 2, 3, 1, 1, 0, 2, 1, 1, 1, 2, 1, 3, 1, 2, 0, 1, 1, 1, 1, 2, 2, 2, 1, 1, 0, 2, 2, 1, 2, 2, 2, 1, 1, 2, 0, 2, 1, 2, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 5, 4, 4, 6, 6, 0, 0, 0, 6, 1, 4, 5, 3, 1, 5, 5, 5, 6, 5, 2, 4, 2, 3, 4, 4, 4, 6, 5, 4, 3, 3, 3, 4, 4, 4, 6, 5, 4, 4, 4, 3, 4, 4, 4, 6, 5, 4, 5, 3, 5, 5, 5, 5, 6, 5, 4, 4, 6, 6, 6, 0, 0, 7, 5, 4, 4, 7, 7, 0, 7, 0, 8, 5, 4, 4, 8, 8, 0, 0, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0148_valid : lpqSparseCertificateCheck lpqK7Order9Cert0148 = true := by
  decide +kernel

theorem lpqK7Order9Cert0148_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0148 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0148_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0148.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0148 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0148 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0148 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0148 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0148 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0148 lpqK7Order9Cert0148_semantic_valid) s

theorem lpqK7Order9Cert0148_real_primal_bound (x : Fin lpqK7Order9Cert0148.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0148 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0148 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0148 lpqK7Order9Cert0148_valid x h

def lpqK7Order9Cert0149 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 416,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 3, 1, 1, 1, 3, 0, 3, 1, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 1, 1, 1, 1, 3, 2, 1, 1, 0, 2, 2, 2, 2, 3, 2, 1, 1, 2, 0, 2, 2, 2, 1, 2, 1, 1, 2, 2, 0, 2, 2, 1, 2, 1, 1, 2, 2, 2, 0, 2, 1, 2, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 3, 6, 6, 2, 2, 0, 0, 0, 6, 1, 4, 1, 3, 3, 3, 3, 3, 6, 3, 2, 4, 2, 2, 2, 2, 2, 6, 3, 4, 3, 3, 3, 3, 3, 3, 6, 3, 4, 4, 4, 2, 2, 2, 2, 6, 3, 5, 5, 2, 5, 2, 2, 2, 6, 3, 6, 6, 2, 2, 6, 0, 0, 7, 3, 7, 7, 2, 2, 0, 7, 0, 8, 3, 8, 8, 2, 2, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0149_valid : lpqSparseCertificateCheck lpqK7Order9Cert0149 = true := by
  decide +kernel

theorem lpqK7Order9Cert0149_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0149 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0149_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0149.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0149 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0149 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0149 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0149 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0149 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0149 lpqK7Order9Cert0149_semantic_valid) s

theorem lpqK7Order9Cert0149_real_primal_bound (x : Fin lpqK7Order9Cert0149.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0149 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0149 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0149 lpqK7Order9Cert0149_valid x h

def lpqK7Order9Cert0150 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 418,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 5, 4, 1, 6, 6, 2, 2, 3, 0, 2, 1, 2, 3, 3, 1, 1, 5, 2, 0, 1, 4, 1, 1, 3, 3, 4, 1, 1, 0, 3, 2, 2, 2, 2, 1, 2, 4, 3, 0, 5, 5, 1, 1, 6, 3, 1, 2, 5, 0, 2, 4, 4, 6, 3, 1, 2, 5, 2, 0, 4, 4, 2, 1, 3, 2, 1, 4, 4, 0, 2, 2, 1, 3, 2, 1, 4, 4, 2, 0],
  parents := [0, 7, 3, 1, 0, 2, 2, 4, 4, 4, 1, 3, 1, 7, 2, 2, 1, 1, 4, 3, 2, 2, 7, 2, 2, 1, 1, 4, 3, 3, 3, 7, 2, 2, 1, 1, 4, 7, 3, 1, 4, 2, 2, 4, 4, 4, 3, 5, 2, 7, 5, 2, 1, 1, 4, 3, 6, 2, 7, 2, 6, 1, 1, 4, 7, 3, 1, 7, 2, 2, 7, 1, 4, 8, 3, 1, 8, 2, 2, 1, 8],
  demands := [(0, 3), (0, 5), (0, 6), (2, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(54, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0150_valid : lpqSparseCertificateCheck lpqK7Order9Cert0150 = true := by
  decide +kernel

theorem lpqK7Order9Cert0150_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0150 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0150_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0150.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0150 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0150 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0150 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0150 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0150 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0150 lpqK7Order9Cert0150_semantic_valid) s

theorem lpqK7Order9Cert0150_real_primal_bound (x : Fin lpqK7Order9Cert0150.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0150 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0150 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0150 lpqK7Order9Cert0150_valid x h

def lpqK7Order9Cert0151 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 419,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 5, 5, 1, 1, 1, 2, 0, 2, 1, 3, 3, 1, 1, 1, 4, 2, 0, 1, 1, 1, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 2, 5, 3, 1, 2, 0, 2, 4, 4, 4, 5, 3, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 2, 4, 4, 0, 2, 2, 1, 1, 3, 2, 4, 4, 2, 0, 2, 1, 1, 3, 2, 4, 4, 2, 2, 0],
  parents := [0, 6, 3, 1, 2, 2, 0, 0, 0, 6, 1, 3, 1, 2, 2, 1, 1, 1, 6, 3, 2, 2, 2, 2, 1, 1, 1, 6, 3, 3, 3, 2, 2, 1, 1, 1, 6, 3, 4, 2, 4, 2, 1, 1, 1, 6, 3, 5, 2, 2, 5, 1, 1, 1, 6, 6, 3, 1, 2, 2, 6, 0, 0, 7, 7, 3, 1, 2, 2, 0, 7, 0, 8, 8, 3, 1, 2, 2, 0, 0, 8],
  demands := [(0, 2), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0151_valid : lpqSparseCertificateCheck lpqK7Order9Cert0151 = true := by
  decide +kernel

theorem lpqK7Order9Cert0151_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0151 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0151_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0151.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0151 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0151 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0151 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0151 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0151 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0151 lpqK7Order9Cert0151_semantic_valid) s

theorem lpqK7Order9Cert0151_real_primal_bound (x : Fin lpqK7Order9Cert0151.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0151 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0151 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0151 lpqK7Order9Cert0151_valid x h

def lpqK7Order9Cert0152 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 420,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 6, 3, 5, 1, 2, 2, 4, 4, 6, 0, 3, 1, 5, 4, 4, 2, 2, 3, 3, 0, 2, 2, 1, 1, 1, 1, 5, 1, 2, 0, 4, 3, 3, 1, 1, 1, 5, 2, 4, 0, 1, 1, 3, 3, 2, 4, 1, 3, 1, 0, 2, 2, 2, 2, 4, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 1, 3, 2, 2, 0, 2, 4, 2, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 3, 5, 7, 0, 4, 4, 2, 2, 4, 1, 7, 1, 5, 2, 2, 3, 3, 4, 3, 2, 7, 5, 2, 2, 2, 2, 4, 3, 7, 3, 5, 2, 2, 3, 3, 4, 3, 5, 7, 4, 4, 4, 2, 2, 4, 3, 5, 7, 5, 5, 2, 2, 2, 4, 3, 6, 7, 6, 2, 6, 2, 2, 4, 3, 7, 7, 5, 2, 2, 7, 2, 4, 3, 8, 8, 5, 2, 2, 2, 8],
  demands := [(0, 1), (0, 7), (0, 8), (1, 5), (1, 6), (3, 4)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(197, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0152_valid : lpqSparseCertificateCheck lpqK7Order9Cert0152 = true := by
  decide +kernel

theorem lpqK7Order9Cert0152_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0152 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0152_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0152.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0152 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0152 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0152 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0152 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0152 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0152 lpqK7Order9Cert0152_semantic_valid) s

theorem lpqK7Order9Cert0152_real_primal_bound (x : Fin lpqK7Order9Cert0152.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0152 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0152 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0152 lpqK7Order9Cert0152_valid x h

def lpqK7Order9Cert0153 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 421,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 4, 3, 3, 1, 1, 1, 5, 0, 3, 1, 2, 2, 4, 4, 4, 2, 3, 0, 2, 1, 1, 1, 1, 1, 4, 1, 2, 0, 1, 1, 3, 3, 3, 3, 2, 1, 1, 0, 2, 2, 2, 2, 3, 2, 1, 1, 2, 0, 2, 2, 2, 1, 4, 1, 3, 2, 2, 0, 2, 2, 1, 4, 1, 3, 2, 2, 2, 0, 2, 1, 4, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 3, 6, 4, 2, 2, 0, 0, 0, 6, 1, 4, 1, 3, 3, 2, 2, 2, 6, 3, 2, 4, 2, 2, 2, 2, 2, 6, 3, 4, 3, 3, 3, 2, 2, 2, 6, 3, 4, 4, 4, 2, 2, 2, 2, 6, 3, 5, 5, 2, 5, 2, 2, 2, 6, 3, 6, 4, 2, 2, 6, 0, 0, 7, 3, 7, 4, 2, 2, 0, 7, 0, 8, 3, 8, 4, 2, 2, 0, 0, 8],
  demands := [(0, 3), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0153_valid : lpqSparseCertificateCheck lpqK7Order9Cert0153 = true := by
  decide +kernel

theorem lpqK7Order9Cert0153_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0153 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0153_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0153.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0153 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0153 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0153 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0153 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0153 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0153 lpqK7Order9Cert0153_semantic_valid) s

theorem lpqK7Order9Cert0153_real_primal_bound (x : Fin lpqK7Order9Cert0153.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0153 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0153 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0153 lpqK7Order9Cert0153_valid x h

def lpqK7Order9Cert0154 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 422,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 3, 3, 1, 1, 1, 4, 0, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 1, 1, 1, 1, 1, 1, 3, 1, 1, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 3, 6, 2, 2, 2, 0, 0, 0, 6, 1, 3, 1, 1, 1, 2, 2, 2, 6, 3, 2, 2, 2, 2, 2, 2, 2, 6, 3, 3, 3, 1, 1, 2, 2, 2, 6, 4, 4, 1, 4, 1, 2, 2, 2, 6, 5, 5, 1, 1, 5, 2, 2, 2, 6, 3, 6, 2, 2, 2, 6, 0, 0, 7, 3, 7, 2, 2, 2, 0, 7, 0, 8, 3, 8, 2, 2, 2, 0, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0154_valid : lpqSparseCertificateCheck lpqK7Order9Cert0154 = true := by
  decide +kernel

theorem lpqK7Order9Cert0154_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0154 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0154_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0154.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0154 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0154 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0154 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0154 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0154 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0154 lpqK7Order9Cert0154_semantic_valid) s

theorem lpqK7Order9Cert0154_real_primal_bound (x : Fin lpqK7Order9Cert0154.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0154 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0154 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0154 lpqK7Order9Cert0154_valid x h

def lpqK7Order9Cert0155 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 423,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  sideColors := [0, 0, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 4, 4, 1, 1, 1, 2, 0, 1, 2, 2, 2, 1, 1, 1, 3, 1, 0, 1, 1, 1, 2, 2, 2, 4, 2, 1, 0, 2, 2, 3, 3, 3, 4, 2, 1, 2, 0, 2, 3, 3, 3, 4, 2, 1, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 2, 1, 1, 2, 3, 3, 3, 2, 0, 2, 1, 1, 2, 3, 3, 3, 2, 2, 0],
  parents := [0, 6, 1, 2, 2, 2, 0, 0, 0, 6, 1, 1, 2, 2, 2, 1, 1, 1, 6, 2, 2, 2, 2, 2, 1, 1, 1, 6, 2, 3, 3, 2, 2, 1, 1, 1, 6, 2, 4, 2, 4, 2, 1, 1, 1, 6, 2, 5, 2, 2, 5, 1, 1, 1, 6, 6, 1, 2, 2, 2, 6, 0, 0, 7, 7, 1, 2, 2, 2, 0, 7, 0, 8, 8, 1, 2, 2, 2, 0, 0, 8],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(30, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0155_valid : lpqSparseCertificateCheck lpqK7Order9Cert0155 = true := by
  decide +kernel

theorem lpqK7Order9Cert0155_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0155 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0155_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0155.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0155 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0155 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0155 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0155 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0155 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0155 lpqK7Order9Cert0155_semantic_valid) s

theorem lpqK7Order9Cert0155_real_primal_bound (x : Fin lpqK7Order9Cert0155.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0155 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0155 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0155 lpqK7Order9Cert0155_valid x h

def lpqK7Order9Cert0156 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 424,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 3, 3, 1, 1, 3, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 3, 3, 1, 1, 2, 1, 2, 0, 1, 1, 1, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 2, 3, 2, 3, 1, 2, 0, 2, 4, 4, 3, 2, 3, 1, 2, 2, 0, 4, 4, 1, 2, 1, 3, 2, 4, 4, 0, 2, 1, 2, 1, 3, 2, 4, 4, 2, 0],
  parents := [0, 2, 4, 4, 0, 3, 3, 0, 0, 4, 1, 1, 1, 2, 3, 3, 2, 2, 4, 2, 2, 1, 2, 3, 3, 2, 2, 4, 3, 1, 3, 3, 3, 3, 2, 2, 4, 2, 4, 4, 4, 3, 3, 0, 0, 4, 3, 1, 5, 3, 5, 3, 2, 2, 4, 3, 1, 6, 3, 3, 6, 2, 2, 7, 2, 7, 4, 0, 3, 3, 7, 0, 8, 2, 8, 4, 0, 3, 3, 0, 8],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0156_valid : lpqSparseCertificateCheck lpqK7Order9Cert0156 = true := by
  decide +kernel

theorem lpqK7Order9Cert0156_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0156 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0156_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0156.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0156 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0156 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0156 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0156 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0156 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0156 lpqK7Order9Cert0156_semantic_valid) s

theorem lpqK7Order9Cert0156_real_primal_bound (x : Fin lpqK7Order9Cert0156.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0156 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0156 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0156 lpqK7Order9Cert0156_valid x h

def lpqK7Order9Cert0157 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 425,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 3, 1, 4, 4, 4, 0, 4, 2, 3, 1, 3, 2, 2, 2, 4, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 3, 3, 1, 1, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 3, 3, 4, 2, 2, 2, 1, 1, 3, 0, 2, 4, 2, 2, 2, 1, 1, 3, 2, 0],
  parents := [0, 5, 6, 6, 2, 3, 0, 4, 4, 6, 1, 4, 5, 3, 1, 3, 5, 5, 6, 5, 2, 4, 2, 3, 2, 4, 4, 6, 5, 4, 3, 3, 3, 3, 4, 4, 6, 5, 4, 4, 4, 3, 2, 4, 4, 6, 5, 4, 5, 3, 5, 3, 5, 5, 6, 5, 6, 6, 2, 3, 6, 4, 4, 6, 5, 4, 4, 7, 7, 2, 7, 4, 6, 5, 4, 4, 8, 8, 2, 4, 8],
  demands := [(0, 1), (0, 7), (0, 8), (1, 2)],
  weights := [25, 25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0157_valid : lpqSparseCertificateCheck lpqK7Order9Cert0157 = true := by
  decide +kernel

theorem lpqK7Order9Cert0157_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0157 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0157_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0157.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0157 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0157 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0157 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0157 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0157 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0157 lpqK7Order9Cert0157_semantic_valid) s

theorem lpqK7Order9Cert0157_real_primal_bound (x : Fin lpqK7Order9Cert0157.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0157 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0157 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0157 lpqK7Order9Cert0157_valid x h

def lpqK7Order9Cert0158 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 426,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 1, 2, 2, 4, 4, 3, 0, 2, 3, 2, 1, 1, 1, 1, 3, 2, 0, 1, 2, 3, 3, 1, 1, 2, 3, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 1, 3, 3, 2, 1, 3, 2, 1, 0, 2, 2, 2, 2, 1, 3, 2, 1, 2, 0, 2, 2, 4, 1, 1, 2, 3, 2, 2, 0, 2, 4, 1, 1, 2, 3, 2, 2, 2, 0],
  parents := [0, 5, 3, 4, 0, 4, 4, 2, 2, 4, 1, 7, 4, 5, 1, 1, 1, 1, 4, 7, 2, 2, 3, 4, 4, 2, 2, 4, 7, 3, 3, 3, 4, 4, 2, 2, 4, 5, 3, 4, 4, 4, 4, 2, 2, 4, 5, 7, 4, 5, 5, 1, 1, 1, 4, 6, 7, 4, 6, 1, 6, 1, 1, 4, 7, 7, 2, 5, 1, 1, 7, 1, 4, 8, 8, 2, 5, 1, 1, 1, 8],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0158_valid : lpqSparseCertificateCheck lpqK7Order9Cert0158 = true := by
  decide +kernel

theorem lpqK7Order9Cert0158_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0158 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0158_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0158.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0158 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0158 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0158 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0158 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0158 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0158 lpqK7Order9Cert0158_semantic_valid) s

theorem lpqK7Order9Cert0158_real_primal_bound (x : Fin lpqK7Order9Cert0158.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0158 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0158 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0158 lpqK7Order9Cert0158_valid x h

def lpqK7Order9Cert0159 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 427,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 1, 2, 2, 4, 4, 3, 0, 2, 1, 2, 3, 3, 1, 1, 3, 2, 0, 1, 2, 1, 1, 1, 1, 2, 1, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 1, 3, 3, 2, 3, 1, 2, 1, 0, 2, 2, 2, 2, 3, 1, 2, 1, 2, 0, 2, 2, 4, 1, 1, 2, 3, 2, 2, 0, 2, 4, 1, 1, 2, 3, 2, 2, 2, 0],
  parents := [0, 3, 3, 4, 0, 4, 4, 1, 1, 4, 1, 3, 1, 3, 2, 2, 1, 1, 4, 3, 2, 2, 3, 2, 2, 2, 2, 4, 3, 3, 3, 3, 2, 2, 1, 1, 4, 3, 3, 4, 4, 4, 4, 1, 1, 4, 3, 5, 2, 5, 5, 2, 2, 2, 4, 3, 6, 2, 6, 2, 6, 2, 2, 4, 7, 7, 1, 3, 2, 2, 7, 1, 4, 8, 8, 1, 3, 2, 2, 1, 8],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0159_valid : lpqSparseCertificateCheck lpqK7Order9Cert0159 = true := by
  decide +kernel

theorem lpqK7Order9Cert0159_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0159 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0159_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0159.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0159 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0159 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0159 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0159 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0159 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0159 lpqK7Order9Cert0159_semantic_valid) s

theorem lpqK7Order9Cert0159_real_primal_bound (x : Fin lpqK7Order9Cert0159.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0159 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0159 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0159 lpqK7Order9Cert0159_valid x h

def lpqK7Order9Cert0160 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 428,
  edges := [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 1, 1, 2, 2, 2, 1, 0, 1, 1, 2, 2, 3, 3, 3, 2, 1, 0, 2, 3, 3, 4, 4, 4, 2, 1, 2, 0, 3, 3, 4, 4, 4, 1, 2, 3, 3, 0, 2, 1, 1, 1, 1, 2, 3, 3, 2, 0, 1, 1, 1, 2, 3, 4, 4, 1, 1, 0, 2, 2, 2, 3, 4, 4, 1, 1, 2, 0, 2, 2, 3, 4, 4, 1, 1, 2, 2, 0],
  parents := [0, 0, 1, 1, 0, 0, 4, 4, 4, 1, 1, 1, 1, 0, 0, 4, 4, 4, 1, 2, 2, 1, 0, 0, 4, 4, 4, 1, 3, 1, 3, 0, 0, 4, 4, 4, 4, 0, 1, 1, 4, 0, 4, 4, 4, 5, 0, 1, 1, 0, 5, 5, 5, 5, 4, 0, 1, 1, 6, 6, 6, 4, 4, 4, 0, 1, 1, 7, 7, 4, 7, 4, 4, 0, 1, 1, 8, 8, 4, 4, 8],
  demands := [(2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(7, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0160_valid : lpqSparseCertificateCheck lpqK7Order9Cert0160 = true := by
  decide +kernel

theorem lpqK7Order9Cert0160_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0160 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0160_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0160.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0160 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0160 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0160 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0160 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0160 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0160 lpqK7Order9Cert0160_semantic_valid) s

theorem lpqK7Order9Cert0160_real_primal_bound (x : Fin lpqK7Order9Cert0160.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0160 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0160 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0160 lpqK7Order9Cert0160_valid x h

def lpqK7Order9Cert0161 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 429,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 4, 4, 4, 3, 0, 2, 3, 1, 2, 1, 1, 1, 3, 2, 0, 1, 3, 2, 1, 1, 1, 2, 3, 1, 0, 2, 1, 2, 2, 2, 2, 1, 3, 2, 0, 1, 2, 2, 2, 1, 2, 2, 1, 1, 0, 3, 3, 3, 4, 1, 1, 2, 2, 3, 0, 2, 2, 4, 1, 1, 2, 2, 3, 2, 0, 2, 4, 1, 1, 2, 2, 3, 2, 2, 0],
  parents := [0, 4, 3, 5, 5, 0, 2, 2, 2, 5, 1, 6, 5, 1, 4, 1, 1, 1, 5, 6, 2, 2, 5, 3, 2, 2, 2, 5, 6, 3, 3, 5, 3, 2, 2, 2, 5, 4, 6, 5, 4, 4, 1, 1, 1, 5, 4, 3, 5, 5, 5, 2, 2, 2, 5, 6, 6, 2, 1, 4, 6, 1, 1, 5, 7, 7, 2, 1, 4, 1, 7, 1, 5, 8, 8, 2, 1, 4, 1, 1, 8],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0161_valid : lpqSparseCertificateCheck lpqK7Order9Cert0161 = true := by
  decide +kernel

theorem lpqK7Order9Cert0161_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0161 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0161_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0161.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0161 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0161 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0161 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0161 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0161 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0161 lpqK7Order9Cert0161_semantic_valid) s

theorem lpqK7Order9Cert0161_real_primal_bound (x : Fin lpqK7Order9Cert0161.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0161 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0161 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0161 lpqK7Order9Cert0161_valid x h

def lpqK7Order9Cert0162 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 430,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 4, 4, 4, 3, 0, 3, 2, 1, 2, 1, 1, 1, 2, 3, 0, 1, 2, 1, 2, 2, 2, 3, 2, 1, 0, 1, 2, 1, 1, 1, 2, 1, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 3, 3, 3, 4, 1, 2, 1, 2, 3, 0, 2, 2, 4, 1, 2, 1, 2, 3, 2, 0, 2, 4, 1, 2, 1, 2, 3, 2, 2, 0],
  parents := [0, 4, 5, 2, 5, 0, 3, 3, 3, 5, 1, 3, 4, 1, 4, 1, 1, 1, 5, 4, 2, 2, 3, 2, 3, 3, 3, 5, 4, 3, 3, 3, 2, 3, 3, 3, 5, 4, 3, 4, 4, 4, 1, 1, 1, 5, 4, 5, 2, 5, 5, 3, 3, 3, 5, 6, 3, 6, 1, 4, 6, 1, 1, 5, 7, 3, 7, 1, 4, 1, 7, 1, 5, 8, 3, 8, 1, 4, 1, 1, 8],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0162_valid : lpqSparseCertificateCheck lpqK7Order9Cert0162 = true := by
  decide +kernel

theorem lpqK7Order9Cert0162_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0162 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0162_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0162.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0162 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0162 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0162 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0162 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0162 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0162 lpqK7Order9Cert0162_semantic_valid) s

theorem lpqK7Order9Cert0162_real_primal_bound (x : Fin lpqK7Order9Cert0162.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0162 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0162 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0162 lpqK7Order9Cert0162_valid x h

def lpqK7Order9Cert0163 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 431,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 1, 1, 1, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 2, 2, 2, 2, 0, 2, 1, 1, 3, 2, 2, 2, 2, 2, 0],
  parents := [0, 6, 4, 2, 0, 0, 0, 0, 0, 6, 1, 3, 1, 2, 2, 1, 1, 1, 4, 3, 2, 2, 2, 2, 1, 1, 1, 6, 3, 3, 3, 2, 2, 1, 1, 1, 4, 6, 4, 2, 4, 0, 0, 0, 0, 5, 6, 5, 2, 0, 5, 0, 0, 0, 6, 6, 4, 1, 0, 0, 6, 0, 0, 7, 7, 4, 1, 0, 0, 0, 7, 0, 8, 8, 4, 1, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0163_valid : lpqSparseCertificateCheck lpqK7Order9Cert0163 = true := by
  decide +kernel

theorem lpqK7Order9Cert0163_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0163 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0163_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0163.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0163 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0163 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0163 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0163 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0163 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0163 lpqK7Order9Cert0163_semantic_valid) s

theorem lpqK7Order9Cert0163_real_primal_bound (x : Fin lpqK7Order9Cert0163.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0163 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0163 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0163 lpqK7Order9Cert0163_valid x h

def lpqK7Order9Cert0164 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 432,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 3, 3, 0, 1, 1, 0, 0, 0, 3, 1, 3, 1, 1, 1, 0, 0, 0, 3, 3, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1, 0, 0, 0, 3, 4, 4, 1, 4, 1, 2, 2, 2, 3, 5, 5, 1, 1, 5, 2, 2, 2, 6, 3, 6, 0, 2, 2, 6, 0, 0, 7, 3, 7, 0, 2, 2, 0, 7, 0, 8, 3, 8, 0, 2, 2, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0164_valid : lpqSparseCertificateCheck lpqK7Order9Cert0164 = true := by
  decide +kernel

theorem lpqK7Order9Cert0164_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0164 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0164_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0164.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0164 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0164 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0164 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0164 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0164 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0164 lpqK7Order9Cert0164_semantic_valid) s

theorem lpqK7Order9Cert0164_real_primal_bound (x : Fin lpqK7Order9Cert0164.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0164 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0164 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0164 lpqK7Order9Cert0164_valid x h

def lpqK7Order9Cert0165 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 433,
  edges := [(0, 4), (1, 2), (1, 7), (1, 8), (2, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 3, 3, 1, 1, 4, 1, 0, 1, 3, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 1, 1, 2, 3, 2, 0, 1, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 2, 2, 2, 3, 2, 1, 1, 2, 0, 2, 2, 2, 1, 2, 1, 1, 2, 2, 0, 2, 2, 1, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 3, 5, 0, 4, 4, 4, 4, 4, 1, 1, 2, 7, 3, 3, 1, 1, 4, 2, 2, 2, 7, 3, 3, 1, 1, 4, 2, 3, 3, 5, 3, 3, 3, 3, 4, 7, 3, 5, 4, 4, 4, 4, 4, 4, 2, 3, 5, 5, 5, 3, 3, 3, 4, 2, 3, 6, 6, 3, 6, 3, 3, 4, 7, 1, 7, 7, 3, 3, 7, 1, 4, 8, 1, 8, 8, 3, 3, 1, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0165_valid : lpqSparseCertificateCheck lpqK7Order9Cert0165 = true := by
  decide +kernel

theorem lpqK7Order9Cert0165_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0165 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0165_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0165.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0165 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0165 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0165 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0165 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0165 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0165 lpqK7Order9Cert0165_semantic_valid) s

theorem lpqK7Order9Cert0165_real_primal_bound (x : Fin lpqK7Order9Cert0165.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0165 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0165 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0165 lpqK7Order9Cert0165_valid x h

def lpqK7Order9Cert0166 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 434,
  edges := [(0, 1), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 1, 3, 3, 2, 2, 4, 4, 4, 1, 0, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 0, 4, 4, 1, 1, 2, 2, 2, 1, 1, 4, 4, 1, 1, 2, 2, 2, 1, 4, 2, 4, 2, 2, 2, 2, 2, 1, 4, 4, 3, 3, 3, 3, 3, 3, 1, 4, 4, 4, 4, 1, 2, 2, 2, 1, 5, 5, 5, 1, 5, 2, 2, 2, 1, 4, 6, 6, 2, 2, 6, 2, 2, 1, 4, 7, 7, 2, 2, 2, 7, 2, 1, 4, 8, 8, 2, 2, 2, 2, 8],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0166_valid : lpqSparseCertificateCheck lpqK7Order9Cert0166 = true := by
  decide +kernel

theorem lpqK7Order9Cert0166_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0166 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0166_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0166.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0166 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0166 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0166 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0166 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0166 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0166 lpqK7Order9Cert0166_semantic_valid) s

theorem lpqK7Order9Cert0166_real_primal_bound (x : Fin lpqK7Order9Cert0166.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0166 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0166 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0166 lpqK7Order9Cert0166_valid x h

def lpqK7Order9Cert0167 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 435,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 2, 3, 1, 1, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 3, 3, 3, 2, 2, 2, 1, 1, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 2, 2, 0],
  parents := [0, 5, 4, 2, 0, 0, 4, 4, 4, 5, 1, 3, 1, 2, 1, 3, 3, 3, 4, 3, 2, 2, 2, 2, 3, 3, 3, 5, 3, 3, 3, 2, 1, 3, 3, 3, 4, 5, 4, 2, 4, 0, 4, 4, 4, 5, 5, 5, 1, 0, 5, 4, 4, 4, 4, 3, 3, 6, 6, 1, 6, 3, 3, 4, 3, 3, 7, 7, 1, 3, 7, 3, 4, 3, 3, 8, 8, 1, 3, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0167_valid : lpqSparseCertificateCheck lpqK7Order9Cert0167 = true := by
  decide +kernel

theorem lpqK7Order9Cert0167_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0167 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0167_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0167.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0167 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0167 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0167 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0167 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0167 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0167 lpqK7Order9Cert0167_semantic_valid) s

theorem lpqK7Order9Cert0167_real_primal_bound (x : Fin lpqK7Order9Cert0167.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0167 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0167 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0167 lpqK7Order9Cert0167_valid x h

def lpqK7Order9Cert0168 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 436,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 1, 1, 1, 1, 2, 0, 1, 2, 1, 1, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 2, 2, 2, 2, 1, 1, 2, 1, 2, 0, 2, 2, 2, 1, 3, 2, 1, 2, 2, 0, 2, 2, 1, 3, 2, 1, 2, 2, 2, 0, 2, 1, 3, 2, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 1, 4, 0, 0, 0, 0, 0, 4, 1, 1, 2, 1, 1, 3, 3, 3, 4, 2, 2, 2, 1, 1, 3, 3, 3, 4, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 1, 4, 4, 0, 0, 0, 0, 5, 5, 1, 5, 0, 5, 0, 0, 0, 6, 4, 3, 6, 0, 0, 6, 0, 0, 7, 4, 3, 7, 0, 0, 0, 7, 0, 8, 4, 3, 8, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0168_valid : lpqSparseCertificateCheck lpqK7Order9Cert0168 = true := by
  decide +kernel

theorem lpqK7Order9Cert0168_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0168 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0168_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0168.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0168 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0168 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0168 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0168 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0168 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0168 lpqK7Order9Cert0168_semantic_valid) s

theorem lpqK7Order9Cert0168_real_primal_bound (x : Fin lpqK7Order9Cert0168.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0168 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0168 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0168 lpqK7Order9Cert0168_valid x h

def lpqK7Order9Cert0169 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 437,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 1, 1, 1, 1, 1, 1, 3, 1, 1, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 1, 1, 1, 0, 0, 0, 6, 1, 3, 1, 1, 1, 1, 1, 1, 6, 3, 2, 2, 2, 2, 2, 2, 2, 6, 3, 3, 3, 1, 1, 1, 1, 1, 6, 4, 4, 1, 4, 1, 1, 1, 1, 6, 5, 5, 1, 1, 5, 1, 1, 1, 6, 6, 6, 1, 1, 1, 6, 0, 0, 7, 7, 7, 1, 1, 1, 0, 7, 0, 8, 8, 8, 1, 1, 1, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0169_valid : lpqSparseCertificateCheck lpqK7Order9Cert0169 = true := by
  decide +kernel

theorem lpqK7Order9Cert0169_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0169 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0169_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0169.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0169 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0169 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0169 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0169 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0169 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0169 lpqK7Order9Cert0169_semantic_valid) s

theorem lpqK7Order9Cert0169_real_primal_bound (x : Fin lpqK7Order9Cert0169.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0169 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0169 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0169 lpqK7Order9Cert0169_valid x h

def lpqK7Order9Cert0170 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 442,
  edges := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (1, 7), (1, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 4, 4, 1, 1, 2, 2, 2, 3, 0, 1, 1, 2, 2, 1, 1, 1, 4, 1, 0, 2, 3, 3, 2, 2, 2, 4, 1, 2, 0, 3, 3, 2, 2, 2, 1, 2, 3, 3, 0, 2, 1, 1, 1, 1, 2, 3, 3, 2, 0, 1, 1, 1, 2, 1, 2, 2, 1, 1, 0, 2, 2, 2, 1, 2, 2, 1, 1, 2, 0, 2, 2, 1, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 6, 1, 1, 0, 0, 4, 4, 4, 4, 1, 1, 1, 6, 6, 1, 1, 1, 4, 2, 2, 1, 6, 6, 1, 1, 1, 4, 3, 1, 3, 6, 6, 1, 1, 1, 4, 6, 1, 1, 4, 0, 4, 4, 4, 5, 6, 1, 1, 0, 5, 5, 5, 5, 4, 6, 1, 1, 6, 6, 6, 1, 1, 4, 7, 1, 1, 7, 7, 1, 7, 1, 4, 8, 1, 1, 8, 8, 1, 1, 8],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0170_valid : lpqSparseCertificateCheck lpqK7Order9Cert0170 = true := by
  decide +kernel

theorem lpqK7Order9Cert0170_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0170 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0170_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0170.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0170 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0170 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0170 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0170 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0170 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0170 lpqK7Order9Cert0170_semantic_valid) s

theorem lpqK7Order9Cert0170_real_primal_bound (x : Fin lpqK7Order9Cert0170.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0170 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0170 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0170 lpqK7Order9Cert0170_valid x h

def lpqK7Order9Cert0171 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 443,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 2, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 0, 0, 0, 0, 0, 0, 5, 1, 5, 0, 0, 1, 1, 1, 1, 5, 5, 2, 0, 0, 2, 2, 2, 2, 3, 5, 5, 3, 0, 0, 0, 0, 0, 4, 5, 5, 0, 4, 0, 0, 0, 0, 5, 5, 5, 0, 0, 5, 0, 0, 0, 6, 6, 6, 0, 0, 0, 6, 0, 0, 7, 7, 7, 0, 0, 0, 0, 7, 0, 8, 8, 8, 0, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0171_valid : lpqSparseCertificateCheck lpqK7Order9Cert0171 = true := by
  decide +kernel

theorem lpqK7Order9Cert0171_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0171 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0171_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0171.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0171 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0171 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0171 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0171 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0171 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0171 lpqK7Order9Cert0171_semantic_valid) s

theorem lpqK7Order9Cert0171_real_primal_bound (x : Fin lpqK7Order9Cert0171.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0171 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0171 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0171 lpqK7Order9Cert0171_valid x h

def lpqK7Order9Cert0172 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 447,
  edges := [(0, 5), (1, 4), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 1, 2, 2, 2, 4, 0, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 1, 3, 3, 2, 2, 2, 3, 3, 1, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 4, 3, 6, 6, 0, 5, 5, 5, 5, 1, 3, 6, 1, 6, 4, 4, 4, 5, 4, 2, 2, 6, 6, 3, 3, 3, 5, 4, 3, 3, 6, 6, 3, 3, 3, 5, 4, 3, 6, 4, 6, 4, 4, 4, 5, 4, 3, 6, 6, 5, 5, 5, 5, 5, 4, 3, 6, 6, 6, 6, 3, 3, 5, 4, 3, 7, 7, 7, 3, 7, 3, 5, 4, 3, 8, 8, 8, 3, 3, 8],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (255, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0172_valid : lpqSparseCertificateCheck lpqK7Order9Cert0172 = true := by
  decide +kernel

theorem lpqK7Order9Cert0172_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0172 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0172_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0172.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0172 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0172 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0172 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0172 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0172 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0172 lpqK7Order9Cert0172_semantic_valid) s

theorem lpqK7Order9Cert0172_real_primal_bound (x : Fin lpqK7Order9Cert0172.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0172 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0172 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0172 lpqK7Order9Cert0172_valid x h

def lpqK7Order9Cert0173 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 448,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 1, 2, 2, 2, 4, 0, 3, 4, 1, 3, 2, 2, 2, 3, 3, 0, 1, 2, 2, 1, 1, 1, 2, 4, 1, 0, 3, 1, 2, 2, 2, 3, 1, 2, 3, 0, 2, 1, 1, 1, 1, 3, 2, 1, 2, 0, 1, 1, 1, 2, 2, 1, 2, 1, 1, 0, 2, 2, 2, 2, 1, 2, 1, 1, 2, 0, 2, 2, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 4, 3, 5, 6, 0, 5, 5, 5, 5, 1, 6, 2, 1, 6, 4, 4, 4, 5, 4, 2, 2, 6, 3, 2, 2, 2, 5, 4, 3, 3, 6, 3, 2, 2, 2, 5, 4, 6, 2, 4, 6, 4, 4, 4, 5, 4, 3, 5, 6, 5, 5, 5, 5, 5, 4, 6, 2, 6, 6, 6, 2, 2, 5, 4, 7, 2, 7, 7, 2, 7, 2, 5, 4, 8, 2, 8, 8, 2, 2, 8],
  demands := [(0, 1), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0173_valid : lpqSparseCertificateCheck lpqK7Order9Cert0173 = true := by
  decide +kernel

theorem lpqK7Order9Cert0173_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0173 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0173_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0173.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0173 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0173 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0173 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0173 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0173 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0173 lpqK7Order9Cert0173_semantic_valid) s

theorem lpqK7Order9Cert0173_real_primal_bound (x : Fin lpqK7Order9Cert0173.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0173 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0173 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0173 lpqK7Order9Cert0173_valid x h

def lpqK7Order9Cert0174 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 449,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 4, 2, 2, 0, 1, 1, 3, 2, 2, 3, 3, 1, 1, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 0, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 6, 6, 5, 2, 1, 0, 6, 6, 6, 1, 6, 5, 3, 1, 1, 5, 5, 6, 6, 2, 4, 2, 3, 2, 4, 4, 6, 5, 4, 3, 3, 3, 2, 4, 4, 6, 6, 4, 4, 4, 3, 2, 4, 4, 6, 5, 6, 5, 3, 5, 1, 5, 5, 6, 6, 6, 5, 2, 1, 6, 6, 6, 6, 5, 4, 4, 7, 7, 7, 7, 4, 6, 5, 4, 4, 8, 8, 8, 4, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0174_valid : lpqSparseCertificateCheck lpqK7Order9Cert0174 = true := by
  decide +kernel

theorem lpqK7Order9Cert0174_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0174 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0174_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0174.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0174 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0174 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0174 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0174 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0174 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0174 lpqK7Order9Cert0174_semantic_valid) s

theorem lpqK7Order9Cert0174_real_primal_bound (x : Fin lpqK7Order9Cert0174.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0174 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0174 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0174 lpqK7Order9Cert0174_valid x h

def lpqK7Order9Cert0175 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 450,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 2, 2, 2, 3, 0, 2, 3, 1, 2, 1, 1, 1, 3, 2, 0, 1, 3, 2, 1, 1, 1, 2, 3, 1, 0, 2, 1, 2, 2, 2, 2, 1, 3, 2, 0, 1, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 1, 1, 2, 1, 1, 2, 2, 1, 0, 2, 2, 2, 1, 1, 2, 2, 1, 2, 0, 2, 2, 1, 1, 2, 2, 1, 2, 2, 0],
  parents := [0, 4, 3, 5, 5, 0, 5, 5, 5, 5, 1, 6, 5, 1, 4, 1, 1, 1, 5, 6, 2, 2, 5, 3, 2, 2, 2, 5, 6, 3, 3, 5, 3, 2, 2, 2, 5, 4, 6, 5, 4, 4, 1, 1, 1, 5, 4, 3, 5, 5, 5, 5, 5, 5, 5, 6, 6, 2, 1, 6, 6, 1, 1, 5, 7, 7, 2, 1, 7, 1, 7, 1, 5, 8, 8, 2, 1, 8, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0175_valid : lpqSparseCertificateCheck lpqK7Order9Cert0175 = true := by
  decide +kernel

theorem lpqK7Order9Cert0175_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0175 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0175_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0175.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0175 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0175 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0175 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0175 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0175 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0175 lpqK7Order9Cert0175_semantic_valid) s

theorem lpqK7Order9Cert0175_real_primal_bound (x : Fin lpqK7Order9Cert0175.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0175 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0175 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0175 lpqK7Order9Cert0175_valid x h

def lpqK7Order9Cert0176 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 452,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 1, 1, 1, 3, 0, 4, 3, 1, 2, 2, 2, 2, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 1, 1, 2, 1, 3, 2, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2, 2, 1, 2, 2, 1, 1, 2, 0, 2, 2, 1, 2, 2, 1, 1, 2, 2, 0, 2, 1, 2, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 4, 3, 5, 5, 0, 0, 0, 0, 5, 1, 3, 5, 1, 4, 4, 4, 4, 5, 4, 2, 2, 5, 3, 3, 3, 3, 5, 4, 3, 3, 5, 3, 3, 3, 3, 5, 4, 3, 5, 4, 4, 4, 4, 4, 5, 4, 3, 5, 5, 5, 0, 0, 0, 6, 4, 3, 6, 6, 0, 6, 0, 0, 7, 4, 3, 7, 7, 0, 0, 7, 0, 8, 4, 3, 8, 8, 0, 0, 0, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0176_valid : lpqSparseCertificateCheck lpqK7Order9Cert0176 = true := by
  decide +kernel

theorem lpqK7Order9Cert0176_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0176 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0176_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0176.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0176 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0176 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0176 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0176 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0176 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0176 lpqK7Order9Cert0176_semantic_valid) s

theorem lpqK7Order9Cert0176_real_primal_bound (x : Fin lpqK7Order9Cert0176.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0176 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0176 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0176 lpqK7Order9Cert0176_valid x h

def lpqK7Order9Cert0177 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 453,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 1, 1, 1, 3, 0, 3, 2, 1, 2, 2, 2, 2, 2, 3, 0, 1, 2, 1, 1, 1, 1, 3, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 0, 2, 2, 2, 1, 2, 1, 2, 1, 2, 0, 2, 2, 1, 2, 1, 2, 1, 2, 2, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 4, 5, 2, 5, 0, 0, 0, 0, 5, 1, 3, 4, 1, 4, 4, 4, 4, 5, 4, 2, 2, 3, 2, 2, 2, 2, 5, 4, 3, 3, 3, 2, 2, 2, 2, 5, 4, 3, 4, 4, 4, 4, 4, 4, 5, 4, 5, 2, 5, 5, 0, 0, 0, 6, 4, 6, 2, 6, 0, 6, 0, 0, 7, 4, 7, 2, 7, 0, 0, 7, 0, 8, 4, 8, 2, 8, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0177_valid : lpqSparseCertificateCheck lpqK7Order9Cert0177 = true := by
  decide +kernel

theorem lpqK7Order9Cert0177_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0177 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0177_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0177.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0177 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0177 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0177 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0177 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0177 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0177 lpqK7Order9Cert0177_semantic_valid) s

theorem lpqK7Order9Cert0177_real_primal_bound (x : Fin lpqK7Order9Cert0177.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0177 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0177 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0177 lpqK7Order9Cert0177_valid x h

def lpqK7Order9Cert0178 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 454,
  edges := [(0, 3), (0, 4), (0, 7), (0, 8), (1, 5), (1, 6), (2, 5), (2, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 1, 1, 2, 2, 1, 1, 3, 0, 2, 4, 4, 1, 1, 2, 2, 3, 2, 0, 4, 4, 1, 1, 2, 2, 1, 4, 4, 0, 2, 3, 3, 2, 2, 1, 4, 4, 2, 0, 3, 3, 2, 2, 2, 1, 1, 3, 3, 0, 2, 1, 1, 2, 1, 1, 3, 3, 2, 0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 0, 2, 1, 2, 2, 2, 2, 1, 1, 2, 0],
  parents := [0, 5, 5, 0, 0, 7, 7, 0, 0, 7, 1, 5, 0, 0, 1, 1, 5, 5, 7, 5, 2, 0, 0, 2, 2, 5, 5, 3, 5, 5, 3, 0, 7, 7, 0, 0, 4, 5, 5, 0, 4, 7, 7, 0, 0, 7, 5, 5, 0, 0, 5, 1, 5, 5, 7, 6, 6, 0, 0, 1, 6, 6, 6, 7, 5, 5, 0, 0, 7, 7, 7, 0, 8, 5, 5, 0, 0, 8, 8, 0, 8],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0178_valid : lpqSparseCertificateCheck lpqK7Order9Cert0178 = true := by
  decide +kernel

theorem lpqK7Order9Cert0178_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0178 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0178_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0178.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0178 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0178 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0178 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0178 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0178 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0178 lpqK7Order9Cert0178_semantic_valid) s

theorem lpqK7Order9Cert0178_real_primal_bound (x : Fin lpqK7Order9Cert0178.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0178 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0178 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0178 lpqK7Order9Cert0178_valid x h

def lpqK7Order9Cert0179 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 455,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 3, 1, 2, 2, 4, 0, 4, 2, 3, 1, 3, 2, 2, 2, 4, 0, 2, 1, 3, 1, 2, 2, 4, 2, 2, 0, 1, 1, 3, 2, 2, 3, 3, 1, 1, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 0, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 5, 6, 4, 2, 7, 0, 6, 6, 6, 1, 4, 5, 3, 1, 7, 5, 5, 6, 5, 2, 4, 2, 3, 2, 4, 4, 6, 5, 4, 3, 3, 3, 2, 4, 4, 6, 5, 4, 4, 4, 3, 2, 4, 4, 6, 5, 4, 5, 3, 5, 7, 5, 5, 6, 5, 6, 4, 2, 7, 6, 6, 6, 6, 5, 4, 4, 7, 7, 7, 7, 4, 6, 5, 4, 4, 8, 8, 8, 4, 8],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0179_valid : lpqSparseCertificateCheck lpqK7Order9Cert0179 = true := by
  decide +kernel

theorem lpqK7Order9Cert0179_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0179 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0179_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0179.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0179 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0179 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0179 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0179 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0179 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0179 lpqK7Order9Cert0179_semantic_valid) s

theorem lpqK7Order9Cert0179_real_primal_bound (x : Fin lpqK7Order9Cert0179.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0179 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0179 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0179 lpqK7Order9Cert0179_valid x h

def lpqK7Order9Cert0180 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 456,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 4, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 3, 3, 1, 1, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 3, 3, 4, 2, 2, 2, 1, 1, 3, 0, 2, 4, 2, 2, 2, 1, 1, 3, 2, 0],
  parents := [0, 6, 6, 6, 2, 1, 0, 5, 5, 6, 1, 6, 5, 3, 1, 1, 5, 5, 6, 6, 2, 4, 2, 3, 2, 4, 4, 6, 5, 4, 3, 3, 3, 3, 4, 4, 6, 6, 4, 4, 4, 3, 2, 4, 4, 6, 5, 6, 5, 3, 5, 1, 5, 5, 6, 6, 6, 6, 2, 1, 6, 5, 5, 6, 5, 4, 4, 7, 7, 2, 7, 4, 6, 5, 4, 4, 8, 8, 2, 4, 8],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0180_valid : lpqSparseCertificateCheck lpqK7Order9Cert0180 = true := by
  decide +kernel

theorem lpqK7Order9Cert0180_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0180 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0180_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0180.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0180 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0180 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0180 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0180 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0180 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0180 lpqK7Order9Cert0180_semantic_valid) s

theorem lpqK7Order9Cert0180_real_primal_bound (x : Fin lpqK7Order9Cert0180.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0180 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0180 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0180 lpqK7Order9Cert0180_valid x h

def lpqK7Order9Cert0181 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 457,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 1, 4, 4, 2, 2, 3, 0, 3, 2, 2, 1, 1, 1, 1, 2, 3, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 3, 3, 1, 1, 4, 1, 2, 1, 3, 0, 2, 2, 2, 4, 1, 2, 1, 3, 2, 0, 2, 2, 2, 1, 2, 1, 1, 2, 2, 0, 2, 2, 1, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 4, 2, 0, 3, 3, 4, 4, 4, 1, 3, 5, 7, 1, 1, 1, 1, 4, 5, 2, 2, 2, 3, 3, 3, 3, 4, 5, 3, 3, 2, 3, 3, 3, 3, 4, 7, 4, 2, 4, 3, 3, 4, 4, 4, 5, 3, 5, 7, 5, 1, 1, 1, 4, 6, 3, 6, 7, 1, 6, 1, 1, 4, 7, 3, 7, 7, 1, 1, 7, 1, 4, 8, 3, 8, 8, 1, 1, 1, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0181_valid : lpqSparseCertificateCheck lpqK7Order9Cert0181 = true := by
  decide +kernel

theorem lpqK7Order9Cert0181_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0181 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0181_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0181.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0181 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0181 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0181 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0181 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0181 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0181 lpqK7Order9Cert0181_semantic_valid) s

theorem lpqK7Order9Cert0181_real_primal_bound (x : Fin lpqK7Order9Cert0181.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0181 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0181 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0181 lpqK7Order9Cert0181_valid x h

def lpqK7Order9Cert0182 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 458,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 1, 1, 1, 1, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 1, 3, 2, 2, 2, 2, 0, 2, 1, 1, 3, 2, 2, 2, 2, 2, 0],
  parents := [0, 7, 5, 2, 2, 0, 0, 0, 0, 7, 1, 3, 1, 1, 2, 2, 1, 1, 5, 3, 2, 2, 2, 2, 2, 1, 1, 7, 3, 3, 3, 1, 2, 2, 1, 1, 7, 4, 4, 1, 4, 2, 2, 1, 1, 5, 7, 5, 2, 2, 5, 0, 0, 0, 6, 7, 6, 2, 2, 0, 6, 0, 0, 7, 7, 5, 1, 1, 0, 0, 7, 0, 8, 8, 5, 1, 1, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0182_valid : lpqSparseCertificateCheck lpqK7Order9Cert0182 = true := by
  decide +kernel

theorem lpqK7Order9Cert0182_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0182 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0182_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0182.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0182 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0182 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0182 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0182 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0182 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0182 lpqK7Order9Cert0182_semantic_valid) s

theorem lpqK7Order9Cert0182_real_primal_bound (x : Fin lpqK7Order9Cert0182.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0182 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0182 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0182 lpqK7Order9Cert0182_valid x h

def lpqK7Order9Cert0183 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 459,
  edges := [(0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 3, 3, 1, 1, 1, 2, 1, 2, 0, 1, 1, 3, 3, 2, 1, 2, 3, 1, 0, 2, 2, 2, 2, 1, 2, 3, 1, 2, 0, 2, 2, 2, 1, 2, 1, 3, 2, 2, 0, 2, 2, 1, 2, 1, 3, 2, 2, 2, 0],
  parents := [0, 2, 3, 0, 0, 4, 4, 3, 3, 3, 1, 1, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 3, 3, 0, 4, 4, 3, 3, 4, 2, 4, 0, 4, 4, 4, 3, 3, 4, 5, 1, 2, 5, 5, 1, 1, 1, 4, 6, 1, 2, 6, 1, 6, 1, 1, 3, 7, 1, 7, 2, 1, 1, 7, 1, 3, 8, 1, 8, 2, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0183_valid : lpqSparseCertificateCheck lpqK7Order9Cert0183 = true := by
  decide +kernel

theorem lpqK7Order9Cert0183_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0183 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0183_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0183.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0183 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0183 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0183 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0183 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0183 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0183 lpqK7Order9Cert0183_semantic_valid) s

theorem lpqK7Order9Cert0183_real_primal_bound (x : Fin lpqK7Order9Cert0183.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0183 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0183 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0183 lpqK7Order9Cert0183_valid x h

def lpqK7Order9Cert0184 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 460,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 1, 1, 1, 1, 1, 1, 3, 1, 1, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 7, 5, 2, 2, 0, 0, 0, 0, 7, 1, 3, 1, 1, 2, 2, 1, 1, 5, 3, 2, 2, 2, 2, 2, 2, 2, 7, 3, 3, 3, 1, 2, 2, 1, 1, 7, 4, 4, 1, 4, 2, 2, 1, 1, 5, 7, 5, 2, 2, 5, 0, 0, 0, 6, 7, 6, 2, 2, 0, 6, 0, 0, 7, 7, 7, 1, 1, 0, 0, 7, 0, 8, 8, 8, 1, 1, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0184_valid : lpqSparseCertificateCheck lpqK7Order9Cert0184 = true := by
  decide +kernel

theorem lpqK7Order9Cert0184_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0184 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0184_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0184.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0184 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0184 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0184 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0184 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0184 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0184 lpqK7Order9Cert0184_semantic_valid) s

theorem lpqK7Order9Cert0184_real_primal_bound (x : Fin lpqK7Order9Cert0184.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0184 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0184 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0184 lpqK7Order9Cert0184_valid x h

def lpqK7Order9Cert0185 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 461,
  edges := [(0, 5), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 1, 2, 2, 2, 2, 0, 3, 2, 1, 1, 2, 2, 2, 3, 3, 0, 1, 2, 2, 1, 1, 1, 4, 2, 1, 0, 1, 3, 2, 2, 2, 3, 1, 2, 1, 0, 2, 1, 1, 1, 1, 1, 2, 3, 2, 0, 1, 1, 1, 2, 2, 1, 2, 1, 1, 0, 2, 2, 2, 2, 1, 2, 1, 1, 2, 0, 2, 2, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 5, 6, 4, 1, 0, 5, 5, 5, 5, 1, 3, 4, 1, 1, 4, 4, 4, 5, 4, 2, 2, 3, 6, 2, 2, 2, 5, 4, 3, 3, 3, 6, 2, 2, 2, 5, 4, 3, 4, 4, 1, 4, 4, 4, 5, 5, 6, 4, 1, 5, 5, 5, 5, 5, 4, 6, 2, 6, 6, 6, 2, 2, 5, 4, 7, 2, 7, 7, 2, 7, 2, 5, 4, 8, 2, 8, 8, 2, 2, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0185_valid : lpqSparseCertificateCheck lpqK7Order9Cert0185 = true := by
  decide +kernel

theorem lpqK7Order9Cert0185_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0185 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0185_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0185.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0185 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0185 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0185 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0185 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0185 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0185 lpqK7Order9Cert0185_semantic_valid) s

theorem lpqK7Order9Cert0185_real_primal_bound (x : Fin lpqK7Order9Cert0185.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0185 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0185 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0185 lpqK7Order9Cert0185_valid x h

def lpqK7Order9Cert0186 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 462,
  edges := [(0, 1), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 1, 4, 4, 3, 3, 2, 2, 2, 1, 0, 3, 3, 2, 2, 1, 1, 1, 4, 3, 0, 2, 1, 1, 2, 2, 2, 4, 3, 2, 0, 1, 1, 2, 2, 2, 3, 2, 1, 1, 0, 2, 1, 1, 1, 3, 2, 1, 1, 2, 0, 1, 1, 1, 2, 1, 2, 2, 1, 1, 0, 2, 2, 2, 1, 2, 2, 1, 1, 2, 0, 2, 2, 1, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 0, 4, 4, 6, 6, 1, 1, 1, 1, 1, 4, 4, 6, 6, 1, 1, 1, 1, 6, 2, 4, 2, 2, 4, 4, 4, 1, 6, 4, 3, 3, 3, 4, 4, 4, 1, 6, 4, 4, 4, 2, 4, 4, 4, 1, 6, 5, 5, 2, 5, 5, 5, 5, 1, 6, 4, 4, 6, 6, 6, 1, 1, 1, 7, 4, 4, 7, 7, 1, 7, 1, 1, 8, 4, 4, 8, 8, 1, 1, 8],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0186_valid : lpqSparseCertificateCheck lpqK7Order9Cert0186 = true := by
  decide +kernel

theorem lpqK7Order9Cert0186_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0186 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0186_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0186.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0186 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0186 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0186 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0186 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0186 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0186 lpqK7Order9Cert0186_semantic_valid) s

theorem lpqK7Order9Cert0186_real_primal_bound (x : Fin lpqK7Order9Cert0186.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0186 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0186 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0186 lpqK7Order9Cert0186_valid x h

def lpqK7Order9Cert0187 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 463,
  edges := [(0, 3), (0, 4), (1, 2), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 1, 3, 1, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 3, 3, 1, 1, 2, 2, 1, 1, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 4, 5, 0, 0, 3, 3, 3, 3, 4, 1, 1, 5, 1, 2, 2, 2, 2, 4, 2, 2, 5, 1, 2, 2, 2, 2, 3, 4, 5, 3, 0, 3, 3, 3, 3, 4, 4, 1, 0, 4, 3, 3, 4, 4, 3, 2, 5, 5, 1, 5, 2, 2, 2, 3, 2, 6, 6, 1, 2, 6, 2, 2, 3, 2, 7, 7, 7, 2, 2, 7, 2, 3, 2, 8, 8, 8, 2, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0187_valid : lpqSparseCertificateCheck lpqK7Order9Cert0187 = true := by
  decide +kernel

theorem lpqK7Order9Cert0187_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0187 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0187_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0187.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0187 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0187 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0187 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0187 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0187 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0187 lpqK7Order9Cert0187_semantic_valid) s

theorem lpqK7Order9Cert0187_real_primal_bound (x : Fin lpqK7Order9Cert0187.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0187 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0187 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0187 lpqK7Order9Cert0187_valid x h

def lpqK7Order9Cert0188 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 464,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 1, 1, 1, 1, 2, 0, 1, 2, 3, 3, 1, 1, 1, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 3, 2, 1, 0, 2, 2, 2, 2, 1, 3, 2, 1, 2, 0, 2, 2, 2, 1, 1, 2, 1, 2, 2, 0, 2, 2, 1, 1, 2, 1, 2, 2, 2, 0, 2, 1, 1, 2, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 3, 4, 0, 0, 0, 0, 0, 6, 1, 1, 2, 3, 3, 1, 1, 1, 6, 2, 2, 2, 3, 3, 1, 1, 1, 4, 2, 3, 3, 3, 3, 3, 3, 3, 4, 6, 3, 4, 4, 0, 0, 0, 0, 5, 6, 3, 5, 0, 5, 0, 0, 0, 6, 6, 1, 6, 0, 0, 6, 0, 0, 7, 7, 1, 7, 0, 0, 0, 7, 0, 8, 8, 1, 8, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0188_valid : lpqSparseCertificateCheck lpqK7Order9Cert0188 = true := by
  decide +kernel

theorem lpqK7Order9Cert0188_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0188 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0188_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0188.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0188 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0188 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0188 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0188 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0188 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0188 lpqK7Order9Cert0188_semantic_valid) s

theorem lpqK7Order9Cert0188_real_primal_bound (x : Fin lpqK7Order9Cert0188.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0188 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0188 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0188 lpqK7Order9Cert0188_valid x h

def lpqK7Order9Cert0189 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 465,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 1, 1, 1, 3, 0, 2, 1, 1, 2, 2, 2, 2, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 1, 1, 2, 1, 1, 2, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2, 2, 1, 2, 2, 1, 1, 2, 0, 2, 2, 1, 2, 2, 1, 1, 2, 2, 0, 2, 1, 2, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 3, 3, 5, 5, 0, 0, 0, 0, 5, 1, 3, 1, 1, 3, 3, 3, 3, 5, 3, 2, 2, 2, 3, 3, 3, 3, 5, 3, 3, 3, 1, 3, 3, 3, 3, 5, 4, 4, 1, 4, 4, 4, 4, 4, 5, 3, 3, 5, 5, 5, 0, 0, 0, 6, 3, 3, 6, 6, 0, 6, 0, 0, 7, 3, 3, 7, 7, 0, 0, 7, 0, 8, 3, 3, 8, 8, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0189_valid : lpqSparseCertificateCheck lpqK7Order9Cert0189 = true := by
  decide +kernel

theorem lpqK7Order9Cert0189_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0189 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0189_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0189.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0189 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0189 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0189 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0189 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0189 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0189 lpqK7Order9Cert0189_semantic_valid) s

theorem lpqK7Order9Cert0189_real_primal_bound (x : Fin lpqK7Order9Cert0189.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0189 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0189 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0189 lpqK7Order9Cert0189_valid x h

def lpqK7Order9Cert0190 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 467,
  edges := [(0, 3), (0, 4), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 1, 2, 2, 2, 2, 4, 0, 1, 3, 3, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 2, 5, 0, 0, 3, 3, 3, 3, 3, 1, 1, 5, 5, 2, 2, 2, 2, 3, 2, 2, 5, 5, 2, 2, 2, 2, 3, 2, 5, 3, 0, 3, 3, 3, 3, 4, 2, 5, 0, 4, 4, 4, 4, 4, 3, 2, 5, 5, 5, 5, 2, 2, 2, 3, 2, 6, 6, 6, 2, 6, 2, 2, 3, 2, 7, 7, 7, 2, 2, 7, 2, 3, 2, 8, 8, 8, 2, 2, 2, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0190_valid : lpqSparseCertificateCheck lpqK7Order9Cert0190 = true := by
  decide +kernel

theorem lpqK7Order9Cert0190_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0190 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0190_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0190.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0190 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0190 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0190 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0190 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0190 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0190 lpqK7Order9Cert0190_semantic_valid) s

theorem lpqK7Order9Cert0190_real_primal_bound (x : Fin lpqK7Order9Cert0190.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0190 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0190 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0190 lpqK7Order9Cert0190_valid x h

def lpqK7Order9Cert0191 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 468,
  edges := [(0, 1), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 1, 3, 3, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 0, 4, 4, 1, 1, 1, 1, 1, 1, 1, 4, 4, 1, 1, 1, 1, 1, 1, 4, 2, 4, 2, 2, 2, 2, 2, 1, 4, 4, 3, 3, 3, 3, 3, 3, 1, 4, 4, 4, 4, 1, 1, 1, 1, 1, 5, 5, 5, 1, 5, 1, 1, 1, 1, 6, 6, 6, 1, 1, 6, 1, 1, 1, 7, 7, 7, 1, 1, 1, 7, 1, 1, 8, 8, 8, 1, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0191_valid : lpqSparseCertificateCheck lpqK7Order9Cert0191 = true := by
  decide +kernel

theorem lpqK7Order9Cert0191_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0191 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0191_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0191.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0191 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0191 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0191 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0191 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0191 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0191 lpqK7Order9Cert0191_semantic_valid) s

theorem lpqK7Order9Cert0191_real_primal_bound (x : Fin lpqK7Order9Cert0191.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0191 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0191 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0191 lpqK7Order9Cert0191_valid x h

end Erdos23
