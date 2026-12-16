module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0624 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1534,
  edges := [(0, 8), (1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 2, 2, 2, 3, 1, 4, 0, 3, 3, 2, 2, 2, 1, 3, 3, 3, 0, 2, 3, 1, 1, 2, 2, 3, 3, 2, 0, 1, 3, 1, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 2, 2, 1, 3, 2, 0, 2, 1, 1, 2, 2, 1, 1, 2, 2, 0, 1, 1, 3, 1, 2, 2, 1, 1, 1, 0, 2, 1, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 7, 5, 4, 8, 8, 8, 4, 0, 8, 1, 5, 4, 7, 7, 7, 1, 4, 8, 7, 2, 6, 7, 2, 2, 5, 5, 8, 7, 6, 3, 3, 7, 3, 4, 4, 8, 7, 6, 4, 4, 7, 3, 4, 4, 8, 7, 5, 6, 7, 5, 2, 5, 5, 8, 7, 6, 6, 3, 2, 6, 6, 6, 8, 7, 5, 4, 7, 7, 7, 7, 4, 8, 7, 5, 4, 8, 8, 8, 4, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0624_valid : lpqSparseCertificateCheck lpqK7Order9Cert0624 = true := by
  decide +kernel

theorem lpqK7Order9Cert0624_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0624 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0624_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0624.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0624 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0624 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0624 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0624 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0624 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0624 lpqK7Order9Cert0624_semantic_valid) s

theorem lpqK7Order9Cert0624_real_primal_bound (x : Fin lpqK7Order9Cert0624.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0624 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0624 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0624 lpqK7Order9Cert0624_valid x h

def lpqK7Order9Cert0625 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1556,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 5, 2, 4, 4, 1, 3, 3, 5, 0, 4, 3, 3, 1, 4, 2, 2, 5, 4, 0, 3, 1, 3, 4, 2, 2, 2, 3, 3, 0, 2, 2, 1, 1, 1, 4, 3, 1, 2, 0, 2, 3, 1, 1, 4, 1, 3, 2, 2, 0, 3, 1, 1, 1, 4, 4, 1, 3, 3, 0, 2, 2, 3, 2, 2, 1, 1, 1, 2, 0, 2, 3, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 5, 4, 6, 7, 7, 0, 3, 3, 6, 1, 4, 7, 7, 1, 3, 5, 5, 6, 5, 2, 7, 2, 7, 3, 4, 4, 6, 5, 4, 3, 7, 7, 3, 3, 3, 6, 5, 4, 7, 4, 7, 3, 4, 4, 6, 5, 4, 7, 7, 5, 3, 5, 5, 6, 5, 4, 6, 7, 7, 6, 3, 3, 6, 5, 4, 7, 7, 7, 3, 7, 3, 6, 5, 4, 8, 8, 8, 3, 3, 8],
  demands := [(0, 4), (0, 5), (1, 2), (1, 6), (2, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(223, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0625_valid : lpqSparseCertificateCheck lpqK7Order9Cert0625 = true := by
  decide +kernel

theorem lpqK7Order9Cert0625_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0625 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0625_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0625.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0625 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0625 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0625 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0625 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0625 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0625 lpqK7Order9Cert0625_semantic_valid) s

theorem lpqK7Order9Cert0625_real_primal_bound (x : Fin lpqK7Order9Cert0625.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0625 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0625 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0625 lpqK7Order9Cert0625_valid x h

def lpqK7Order9Cert0626 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1557,
  edges := [(0, 8), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 4, 2, 2, 3, 1, 4, 0, 3, 3, 4, 2, 2, 1, 3, 3, 3, 0, 2, 1, 3, 1, 2, 2, 3, 3, 2, 0, 1, 1, 3, 2, 2, 4, 4, 1, 1, 0, 2, 2, 3, 3, 2, 2, 3, 1, 2, 0, 2, 1, 1, 2, 2, 1, 3, 2, 2, 0, 1, 1, 3, 1, 2, 2, 3, 1, 1, 0, 2, 1, 3, 2, 2, 3, 1, 1, 2, 0],
  parents := [0, 7, 6, 5, 3, 8, 8, 5, 0, 8, 1, 6, 5, 3, 7, 7, 1, 5, 8, 7, 2, 4, 2, 3, 2, 6, 6, 8, 7, 4, 3, 3, 3, 2, 5, 5, 8, 7, 4, 4, 4, 3, 2, 6, 6, 8, 7, 4, 5, 3, 5, 7, 5, 5, 8, 7, 6, 4, 2, 7, 6, 6, 6, 8, 7, 6, 5, 3, 7, 7, 7, 5, 8, 7, 6, 5, 3, 8, 8, 5, 8],
  demands := [(0, 1), (0, 4), (1, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0626_valid : lpqSparseCertificateCheck lpqK7Order9Cert0626 = true := by
  decide +kernel

theorem lpqK7Order9Cert0626_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0626 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0626_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0626.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0626 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0626 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0626 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0626 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0626 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0626 lpqK7Order9Cert0626_semantic_valid) s

theorem lpqK7Order9Cert0626_real_primal_bound (x : Fin lpqK7Order9Cert0626.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0626 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0626 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0626 lpqK7Order9Cert0626_valid x h

def lpqK7Order9Cert0627 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1558,
  edges := [(0, 7), (1, 6), (2, 3), (2, 8), (3, 5), (4, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 4, 2, 3, 3, 1, 2, 4, 0, 3, 4, 2, 3, 1, 3, 2, 3, 3, 0, 1, 3, 2, 2, 2, 1, 4, 4, 1, 0, 2, 1, 3, 3, 2, 2, 2, 3, 2, 0, 1, 1, 1, 2, 3, 3, 2, 1, 1, 0, 2, 2, 1, 3, 1, 2, 3, 1, 2, 0, 2, 1, 1, 3, 2, 3, 1, 2, 2, 0, 1, 2, 2, 1, 2, 2, 1, 1, 1, 0],
  parents := [0, 6, 8, 5, 7, 4, 4, 0, 7, 7, 1, 8, 5, 6, 4, 1, 4, 6, 7, 6, 2, 2, 5, 3, 8, 8, 2, 7, 6, 3, 3, 5, 3, 8, 8, 2, 7, 6, 3, 5, 4, 4, 4, 4, 5, 7, 6, 3, 5, 5, 5, 4, 4, 5, 7, 6, 8, 5, 6, 4, 6, 4, 6, 7, 6, 8, 5, 7, 4, 4, 7, 7, 7, 6, 8, 2, 5, 8, 8, 8, 8],
  demands := [(0, 1), (0, 3), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0627_valid : lpqSparseCertificateCheck lpqK7Order9Cert0627 = true := by
  decide +kernel

theorem lpqK7Order9Cert0627_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0627 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0627_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0627.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0627 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0627 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0627 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0627 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0627 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0627 lpqK7Order9Cert0627_semantic_valid) s

theorem lpqK7Order9Cert0627_real_primal_bound (x : Fin lpqK7Order9Cert0627.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0627 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0627 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0627 lpqK7Order9Cert0627_valid x h

def lpqK7Order9Cert0628 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1564,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 2, 3, 1, 2, 0, 2, 2, 3, 3, 2, 1, 1, 4, 2, 0, 2, 3, 1, 2, 1, 3, 4, 2, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 1, 2, 2, 3, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 3, 1, 3, 1, 1, 1, 2, 2, 3, 0, 2, 1, 1, 3, 3, 2, 2, 1, 2, 0],
  parents := [0, 8, 7, 7, 6, 6, 8, 1, 0, 8, 1, 7, 7, 3, 2, 8, 1, 1, 8, 7, 2, 7, 6, 2, 5, 2, 6, 8, 7, 7, 3, 3, 6, 4, 3, 6, 8, 7, 7, 4, 4, 6, 4, 3, 6, 8, 7, 5, 7, 6, 5, 5, 2, 6, 8, 8, 5, 4, 6, 6, 6, 3, 6, 8, 7, 7, 7, 3, 2, 8, 7, 1, 8, 8, 7, 7, 6, 6, 8, 1, 8],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0628_valid : lpqSparseCertificateCheck lpqK7Order9Cert0628 = true := by
  decide +kernel

theorem lpqK7Order9Cert0628_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0628 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0628_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0628.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0628 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0628 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0628 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0628 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0628 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0628 lpqK7Order9Cert0628_semantic_valid) s

theorem lpqK7Order9Cert0628_real_primal_bound (x : Fin lpqK7Order9Cert0628.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0628 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0628 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0628 lpqK7Order9Cert0628_valid x h

def lpqK7Order9Cert0629 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1567,
  edges := [(0, 7), (0, 8), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (5, 6)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 5, 2, 4, 4, 3, 1, 1, 5, 0, 4, 3, 3, 1, 2, 4, 4, 5, 4, 0, 3, 1, 3, 2, 4, 4, 2, 3, 3, 0, 2, 2, 1, 1, 1, 4, 3, 1, 2, 0, 2, 1, 3, 3, 4, 1, 3, 2, 2, 0, 1, 3, 3, 3, 2, 2, 1, 1, 1, 0, 2, 2, 1, 4, 4, 1, 3, 3, 2, 0, 2, 1, 4, 4, 1, 3, 3, 2, 2, 0],
  parents := [0, 5, 4, 7, 6, 6, 3, 0, 0, 7, 1, 4, 6, 6, 1, 5, 3, 3, 7, 5, 2, 6, 2, 6, 4, 3, 3, 7, 5, 4, 3, 6, 6, 3, 3, 3, 7, 5, 4, 6, 4, 6, 4, 3, 3, 7, 5, 4, 6, 6, 5, 5, 3, 3, 7, 5, 4, 6, 6, 6, 6, 3, 3, 7, 5, 4, 7, 6, 6, 3, 7, 0, 8, 5, 4, 8, 6, 6, 3, 0, 8],
  demands := [(0, 4), (0, 5), (1, 2), (1, 7), (1, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (2 : ℚ))), (17, ((25 : ℚ) / (2 : ℚ))), (59, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0629_valid : lpqSparseCertificateCheck lpqK7Order9Cert0629 = true := by
  decide +kernel

theorem lpqK7Order9Cert0629_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0629 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0629_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0629.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0629 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0629 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0629 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0629 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0629 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0629 lpqK7Order9Cert0629_semantic_valid) s

theorem lpqK7Order9Cert0629_real_primal_bound (x : Fin lpqK7Order9Cert0629.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0629 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0629 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0629 lpqK7Order9Cert0629_valid x h

def lpqK7Order9Cert0630 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1569,
  edges := [(0, 3), (1, 2), (2, 4), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 2, 4, 4, 3, 3, 4, 0, 1, 3, 2, 4, 4, 3, 3, 3, 1, 0, 2, 1, 3, 3, 2, 2, 1, 3, 2, 0, 1, 3, 3, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 4, 4, 3, 3, 2, 0, 2, 1, 1, 4, 4, 3, 3, 2, 2, 0, 1, 1, 3, 3, 2, 2, 1, 1, 1, 0, 2, 3, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 2, 4, 0, 3, 7, 7, 4, 4, 3, 1, 1, 4, 2, 7, 7, 4, 4, 3, 2, 2, 4, 2, 7, 7, 4, 4, 3, 2, 4, 3, 3, 7, 7, 4, 4, 3, 2, 4, 4, 4, 7, 7, 4, 4, 3, 2, 4, 4, 7, 5, 7, 5, 5, 3, 2, 4, 4, 7, 7, 6, 6, 6, 3, 2, 4, 4, 7, 7, 7, 7, 4, 3, 2, 4, 4, 8, 8, 8, 4, 8],
  demands := [(0, 1), (0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0630_valid : lpqSparseCertificateCheck lpqK7Order9Cert0630 = true := by
  decide +kernel

theorem lpqK7Order9Cert0630_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0630 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0630_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0630.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0630 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0630 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0630 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0630 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0630 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0630 lpqK7Order9Cert0630_semantic_valid) s

theorem lpqK7Order9Cert0630_real_primal_bound (x : Fin lpqK7Order9Cert0630.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0630 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0630 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0630 lpqK7Order9Cert0630_valid x h

def lpqK7Order9Cert0631 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1571,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 3, 3, 1, 1, 4, 0, 6, 2, 4, 5, 1, 3, 3, 4, 6, 0, 4, 2, 1, 5, 3, 3, 2, 2, 4, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 1, 3, 1, 1, 3, 5, 1, 3, 1, 0, 4, 2, 2, 3, 1, 5, 1, 3, 4, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 5, 7, 7, 4, 3, 0, 0, 7, 1, 5, 6, 7, 4, 1, 3, 3, 7, 6, 2, 7, 5, 2, 3, 4, 4, 7, 6, 5, 3, 7, 4, 3, 3, 3, 7, 6, 5, 7, 4, 4, 3, 4, 4, 7, 6, 5, 7, 5, 5, 3, 4, 4, 7, 6, 5, 6, 7, 4, 6, 3, 3, 7, 6, 5, 7, 7, 4, 3, 7, 0, 8, 6, 5, 8, 8, 4, 3, 0, 8],
  demands := [(0, 1), (0, 2), (1, 2), (1, 4), (2, 3), (5, 6)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0631_valid : lpqSparseCertificateCheck lpqK7Order9Cert0631 = true := by
  decide +kernel

theorem lpqK7Order9Cert0631_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0631 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0631_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0631.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0631 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0631 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0631 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0631 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0631 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0631 lpqK7Order9Cert0631_semantic_valid) s

theorem lpqK7Order9Cert0631_real_primal_bound (x : Fin lpqK7Order9Cert0631.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0631 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0631 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0631 lpqK7Order9Cert0631_valid x h

def lpqK7Order9Cert0632 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1572,
  edges := [(0, 7), (0, 8), (1, 6), (2, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 3, 2, 3, 1, 1, 4, 0, 4, 2, 3, 2, 1, 3, 3, 4, 4, 0, 4, 1, 2, 3, 3, 3, 2, 2, 4, 0, 3, 2, 1, 1, 1, 3, 3, 1, 3, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 3, 1, 3, 1, 2, 1, 0, 2, 2, 1, 3, 3, 1, 2, 1, 2, 0, 2, 1, 3, 3, 1, 2, 1, 2, 2, 0],
  parents := [0, 6, 4, 7, 5, 7, 3, 0, 0, 7, 1, 4, 6, 5, 6, 1, 3, 3, 7, 6, 2, 6, 2, 4, 5, 5, 5, 7, 6, 4, 3, 5, 6, 3, 3, 3, 7, 6, 4, 6, 4, 4, 5, 5, 5, 7, 6, 4, 6, 5, 5, 5, 5, 5, 7, 6, 4, 6, 5, 6, 6, 3, 3, 7, 6, 4, 7, 5, 7, 3, 7, 0, 8, 6, 4, 8, 5, 8, 3, 0, 8],
  demands := [(0, 1), (0, 2), (1, 2), (2, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0632_valid : lpqSparseCertificateCheck lpqK7Order9Cert0632 = true := by
  decide +kernel

theorem lpqK7Order9Cert0632_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0632 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0632_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0632.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0632 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0632 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0632 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0632 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0632 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0632 lpqK7Order9Cert0632_semantic_valid) s

theorem lpqK7Order9Cert0632_real_primal_bound (x : Fin lpqK7Order9Cert0632.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0632 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0632 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0632 lpqK7Order9Cert0632_valid x h

def lpqK7Order9Cert0633 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1576,
  edges := [(0, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (5, 6)],
  sideColors := [0, 1, 1, 1, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 5, 3, 4, 1, 2, 4, 4, 3, 0, 2, 2, 3, 2, 1, 1, 1, 5, 2, 0, 2, 1, 4, 3, 1, 1, 3, 2, 2, 0, 1, 2, 1, 3, 3, 4, 3, 1, 1, 0, 3, 2, 2, 2, 1, 2, 4, 2, 3, 0, 1, 3, 3, 2, 1, 3, 1, 2, 1, 0, 2, 2, 4, 1, 1, 3, 2, 3, 2, 0, 2, 4, 1, 1, 3, 2, 3, 2, 2, 0],
  parents := [0, 6, 7, 6, 3, 0, 5, 1, 1, 5, 1, 7, 6, 3, 6, 1, 1, 1, 5, 7, 2, 4, 2, 6, 3, 2, 2, 5, 6, 4, 3, 3, 6, 3, 2, 2, 5, 7, 4, 4, 4, 6, 3, 2, 2, 5, 6, 7, 6, 3, 5, 5, 1, 1, 5, 6, 7, 6, 3, 6, 6, 1, 1, 5, 7, 7, 6, 2, 6, 1, 7, 1, 5, 8, 8, 6, 2, 6, 1, 1, 8],
  demands := [(0, 4), (0, 7), (0, 8), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0633_valid : lpqSparseCertificateCheck lpqK7Order9Cert0633 = true := by
  decide +kernel

theorem lpqK7Order9Cert0633_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0633 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0633_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0633.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0633 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0633 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0633 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0633 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0633 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0633 lpqK7Order9Cert0633_semantic_valid) s

theorem lpqK7Order9Cert0633_real_primal_bound (x : Fin lpqK7Order9Cert0633.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0633 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0633 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0633 lpqK7Order9Cert0633_valid x h

def lpqK7Order9Cert0634 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1577,
  edges := [(0, 5), (0, 6), (1, 4), (2, 3), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 1, 1, 2, 2, 4, 0, 4, 3, 1, 3, 3, 2, 2, 4, 4, 0, 1, 3, 3, 3, 2, 2, 3, 3, 1, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 4, 3, 7, 7, 0, 0, 5, 5, 5, 1, 3, 7, 1, 7, 7, 4, 4, 5, 4, 2, 2, 7, 7, 7, 3, 3, 5, 4, 3, 3, 7, 7, 7, 3, 3, 5, 4, 3, 7, 4, 7, 7, 4, 4, 5, 4, 3, 7, 7, 5, 0, 5, 5, 6, 4, 3, 7, 7, 0, 6, 6, 6, 5, 4, 3, 7, 7, 7, 7, 7, 3, 5, 4, 3, 8, 8, 8, 8, 3, 8],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0634_valid : lpqSparseCertificateCheck lpqK7Order9Cert0634 = true := by
  decide +kernel

theorem lpqK7Order9Cert0634_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0634 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0634_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0634.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0634 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0634 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0634 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0634 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0634 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0634 lpqK7Order9Cert0634_semantic_valid) s

theorem lpqK7Order9Cert0634_real_primal_bound (x : Fin lpqK7Order9Cert0634.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0634 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0634 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0634 lpqK7Order9Cert0634_valid x h

def lpqK7Order9Cert0635 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1582,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 1, 2, 0, 2, 3, 1, 2, 1, 3, 3, 2, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 1, 2, 2, 2, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 3, 1, 1, 1, 1, 1, 2, 2, 3, 0, 2, 2, 1, 3, 3, 2, 2, 1, 2, 0, 2, 1, 3, 3, 2, 2, 1, 2, 2, 0],
  parents := [0, 6, 6, 2, 1, 7, 0, 0, 0, 6, 1, 6, 5, 1, 4, 1, 5, 5, 6, 6, 2, 2, 5, 3, 2, 5, 5, 6, 6, 3, 3, 5, 3, 2, 5, 5, 6, 4, 6, 5, 4, 4, 1, 5, 5, 7, 4, 3, 5, 5, 5, 2, 5, 5, 6, 6, 6, 2, 1, 7, 6, 0, 0, 7, 6, 6, 5, 5, 7, 0, 7, 0, 8, 6, 6, 5, 5, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0635_valid : lpqSparseCertificateCheck lpqK7Order9Cert0635 = true := by
  decide +kernel

theorem lpqK7Order9Cert0635_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0635 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0635_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0635.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0635 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0635 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0635 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0635 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0635 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0635 lpqK7Order9Cert0635_semantic_valid) s

theorem lpqK7Order9Cert0635_real_primal_bound (x : Fin lpqK7Order9Cert0635.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0635 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0635 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0635 lpqK7Order9Cert0635_valid x h

def lpqK7Order9Cert0636 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1583,
  edges := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 1, 3, 2, 4, 4, 3, 0, 2, 3, 2, 2, 1, 1, 1, 3, 2, 0, 1, 2, 2, 1, 3, 3, 4, 3, 1, 0, 3, 1, 2, 2, 2, 1, 2, 2, 3, 0, 2, 1, 3, 3, 3, 2, 2, 1, 2, 0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 0, 2, 2, 4, 1, 3, 2, 3, 1, 2, 0, 2, 4, 1, 3, 2, 3, 1, 2, 2, 0],
  parents := [0, 6, 6, 2, 0, 6, 4, 1, 1, 4, 1, 6, 2, 6, 6, 1, 1, 1, 4, 6, 2, 2, 6, 3, 2, 5, 5, 4, 6, 3, 3, 6, 3, 2, 5, 5, 4, 6, 6, 2, 4, 6, 4, 1, 1, 4, 6, 3, 5, 6, 5, 5, 5, 5, 4, 6, 6, 2, 6, 6, 6, 1, 1, 4, 7, 6, 5, 6, 7, 1, 7, 1, 4, 8, 6, 5, 6, 8, 1, 1, 8],
  demands := [(0, 3), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0636_valid : lpqSparseCertificateCheck lpqK7Order9Cert0636 = true := by
  decide +kernel

theorem lpqK7Order9Cert0636_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0636 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0636_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0636.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0636 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0636 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0636 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0636 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0636 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0636 lpqK7Order9Cert0636_semantic_valid) s

theorem lpqK7Order9Cert0636_real_primal_bound (x : Fin lpqK7Order9Cert0636.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0636 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0636 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0636 lpqK7Order9Cert0636_valid x h

def lpqK7Order9Cert0637 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1584,
  edges := [(0, 6), (1, 6), (1, 8), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 2, 3, 2, 0, 2, 2, 3, 3, 1, 2, 1, 4, 2, 0, 2, 3, 1, 3, 2, 1, 4, 2, 2, 0, 1, 3, 3, 2, 1, 3, 3, 3, 1, 0, 2, 2, 1, 2, 3, 3, 1, 3, 2, 0, 2, 1, 2, 1, 1, 3, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 3, 1, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 6, 8, 8, 7, 7, 0, 6, 1, 6, 1, 8, 8, 7, 7, 1, 6, 1, 6, 8, 2, 8, 7, 2, 7, 5, 2, 6, 8, 8, 3, 3, 7, 7, 4, 3, 6, 8, 8, 4, 4, 7, 7, 4, 3, 6, 8, 5, 8, 7, 5, 7, 5, 2, 6, 6, 8, 8, 7, 7, 6, 6, 1, 6, 6, 5, 4, 7, 7, 7, 7, 7, 6, 8, 8, 8, 3, 2, 1, 8, 8],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0637_valid : lpqSparseCertificateCheck lpqK7Order9Cert0637 = true := by
  decide +kernel

theorem lpqK7Order9Cert0637_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0637 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0637_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0637.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0637 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0637 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0637 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0637 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0637 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0637 lpqK7Order9Cert0637_semantic_valid) s

theorem lpqK7Order9Cert0637_real_primal_bound (x : Fin lpqK7Order9Cert0637.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0637 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0637 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0637 lpqK7Order9Cert0637_valid x h

def lpqK7Order9Cert0638 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1585,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 1, 2, 0, 2, 3, 1, 2, 1, 3, 3, 2, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 1, 2, 2, 2, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 0, 2, 2, 1, 3, 3, 2, 2, 1, 2, 0, 2, 1, 3, 3, 2, 2, 1, 2, 2, 0],
  parents := [0, 6, 6, 2, 1, 6, 0, 0, 0, 6, 1, 6, 5, 1, 4, 1, 5, 5, 6, 6, 2, 2, 5, 3, 2, 5, 5, 6, 6, 3, 3, 5, 3, 2, 5, 5, 6, 4, 6, 5, 4, 4, 1, 5, 5, 6, 4, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 2, 1, 6, 6, 0, 0, 7, 6, 6, 5, 5, 7, 0, 7, 0, 8, 6, 6, 5, 5, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0638_valid : lpqSparseCertificateCheck lpqK7Order9Cert0638 = true := by
  decide +kernel

theorem lpqK7Order9Cert0638_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0638 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0638_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0638.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0638 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0638 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0638 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0638 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0638 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0638 lpqK7Order9Cert0638_semantic_valid) s

theorem lpqK7Order9Cert0638_real_primal_bound (x : Fin lpqK7Order9Cert0638.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0638 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0638 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0638 lpqK7Order9Cert0638_valid x h

def lpqK7Order9Cert0639 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1586,
  edges := [(0, 8), (1, 6), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 3, 2, 1, 4, 0, 3, 2, 3, 4, 1, 2, 3, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 1, 2, 1, 3, 3, 2, 1, 0, 1, 2, 1, 2, 2, 4, 1, 2, 1, 0, 3, 2, 1, 3, 1, 2, 1, 2, 3, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 3, 2, 1, 2, 1, 2, 1, 0],
  parents := [0, 6, 5, 8, 3, 8, 3, 8, 0, 8, 1, 7, 6, 3, 4, 1, 6, 3, 8, 6, 2, 4, 5, 2, 7, 2, 5, 8, 6, 5, 3, 3, 4, 3, 4, 3, 8, 6, 5, 4, 4, 4, 3, 4, 3, 8, 6, 5, 4, 5, 5, 7, 2, 5, 8, 6, 7, 6, 3, 4, 6, 6, 3, 8, 6, 7, 4, 7, 2, 7, 7, 7, 8, 6, 5, 8, 3, 8, 3, 8, 8],
  demands := [(0, 1), (1, 5)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0639_valid : lpqSparseCertificateCheck lpqK7Order9Cert0639 = true := by
  decide +kernel

theorem lpqK7Order9Cert0639_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0639 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0639_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0639.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0639 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0639 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0639 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0639 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0639 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0639 lpqK7Order9Cert0639_semantic_valid) s

theorem lpqK7Order9Cert0639_real_primal_bound (x : Fin lpqK7Order9Cert0639.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0639 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0639 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0639 lpqK7Order9Cert0639_valid x h

def lpqK7Order9Cert0640 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1591,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 2, 2, 3, 1, 2, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 0, 3, 2, 1, 1, 2, 2, 4, 2, 3, 0, 1, 2, 2, 1, 3, 3, 3, 2, 1, 0, 3, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 2, 2, 1, 2, 1, 2, 0, 1, 1, 3, 1, 2, 1, 2, 1, 1, 0, 2, 1, 1, 2, 3, 2, 1, 1, 2, 0],
  parents := [0, 8, 5, 7, 6, 8, 8, 1, 0, 8, 1, 5, 7, 3, 7, 7, 1, 1, 8, 7, 2, 7, 6, 2, 2, 5, 5, 8, 7, 6, 3, 3, 7, 4, 3, 6, 8, 7, 6, 4, 4, 7, 4, 3, 6, 8, 7, 5, 7, 6, 5, 2, 5, 5, 8, 7, 6, 4, 6, 2, 6, 6, 6, 8, 7, 5, 7, 3, 7, 7, 7, 1, 8, 8, 5, 7, 6, 8, 8, 1, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0640_valid : lpqSparseCertificateCheck lpqK7Order9Cert0640 = true := by
  decide +kernel

theorem lpqK7Order9Cert0640_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0640 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0640_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0640.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0640 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0640 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0640 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0640 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0640 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0640 lpqK7Order9Cert0640_semantic_valid) s

theorem lpqK7Order9Cert0640_real_primal_bound (x : Fin lpqK7Order9Cert0640.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0640 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0640 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0640 lpqK7Order9Cert0640_valid x h

def lpqK7Order9Cert0641 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1592,
  edges := [(0, 4), (1, 2), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 1, 2, 2, 3, 3, 4, 0, 1, 2, 3, 4, 4, 3, 3, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 4, 3, 2, 1, 0, 2, 1, 1, 2, 4, 3, 2, 1, 2, 0, 1, 1, 3, 3, 2, 1, 2, 1, 1, 0, 2, 3, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 2, 3, 4, 0, 4, 4, 3, 3, 4, 1, 1, 2, 3, 4, 4, 3, 3, 4, 2, 2, 2, 3, 4, 4, 3, 3, 4, 2, 3, 3, 3, 4, 4, 3, 3, 4, 2, 3, 4, 4, 4, 4, 3, 3, 4, 2, 3, 4, 5, 5, 4, 5, 5, 4, 2, 3, 4, 6, 4, 6, 6, 6, 4, 2, 3, 7, 3, 7, 7, 7, 3, 4, 2, 3, 8, 3, 8, 8, 3, 8],
  demands := [(0, 1), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(3, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0641_valid : lpqSparseCertificateCheck lpqK7Order9Cert0641 = true := by
  decide +kernel

theorem lpqK7Order9Cert0641_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0641 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0641_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0641.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0641 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0641 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0641 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0641 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0641 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0641 lpqK7Order9Cert0641_semantic_valid) s

theorem lpqK7Order9Cert0641_real_primal_bound (x : Fin lpqK7Order9Cert0641.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0641 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0641 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0641 lpqK7Order9Cert0641_valid x h

def lpqK7Order9Cert0642 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1594,
  edges := [(0, 3), (1, 2), (1, 7), (1, 8), (2, 4), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 2, 4, 4, 3, 3, 4, 0, 1, 3, 2, 2, 2, 1, 1, 3, 1, 0, 2, 1, 3, 3, 2, 2, 1, 3, 2, 0, 1, 3, 3, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 4, 2, 3, 3, 2, 0, 2, 1, 1, 4, 2, 3, 3, 2, 2, 0, 1, 1, 3, 1, 2, 2, 1, 1, 1, 0, 2, 3, 1, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 2, 4, 0, 3, 7, 7, 4, 4, 3, 1, 1, 4, 2, 7, 7, 1, 1, 3, 2, 2, 4, 2, 7, 7, 1, 1, 3, 2, 4, 3, 3, 7, 7, 4, 4, 3, 2, 4, 4, 4, 7, 7, 4, 4, 3, 7, 1, 4, 7, 5, 7, 5, 5, 3, 7, 1, 4, 7, 7, 6, 6, 6, 3, 7, 1, 4, 7, 7, 7, 7, 1, 3, 8, 1, 4, 8, 8, 8, 1, 8],
  demands := [(0, 1), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0642_valid : lpqSparseCertificateCheck lpqK7Order9Cert0642 = true := by
  decide +kernel

theorem lpqK7Order9Cert0642_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0642 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0642_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0642.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0642 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0642 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0642 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0642 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0642 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0642 lpqK7Order9Cert0642_semantic_valid) s

theorem lpqK7Order9Cert0642_real_primal_bound (x : Fin lpqK7Order9Cert0642.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0642 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0642 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0642 lpqK7Order9Cert0642_valid x h

def lpqK7Order9Cert0643 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1595,
  edges := [(0, 8), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 8), (6, 7)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 4, 3, 1, 4, 0, 3, 2, 3, 4, 2, 1, 3, 3, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 3, 3, 2, 1, 0, 1, 1, 2, 2, 2, 4, 1, 2, 1, 0, 2, 3, 1, 4, 2, 1, 2, 1, 2, 0, 1, 3, 3, 1, 2, 1, 2, 3, 1, 0, 2, 1, 3, 2, 1, 2, 1, 3, 2, 0],
  parents := [0, 7, 5, 8, 3, 8, 4, 3, 0, 8, 1, 6, 7, 3, 4, 7, 1, 3, 8, 7, 2, 4, 5, 2, 2, 6, 5, 8, 7, 5, 3, 3, 4, 4, 3, 3, 8, 7, 5, 4, 4, 4, 4, 3, 3, 8, 7, 5, 4, 5, 5, 2, 6, 5, 8, 7, 6, 4, 6, 2, 6, 6, 5, 8, 7, 6, 7, 3, 4, 7, 7, 3, 8, 7, 5, 8, 3, 8, 4, 3, 8],
  demands := [(0, 1), (0, 6), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0643_valid : lpqSparseCertificateCheck lpqK7Order9Cert0643 = true := by
  decide +kernel

theorem lpqK7Order9Cert0643_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0643 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0643_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0643.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0643 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0643 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0643 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0643 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0643 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0643 lpqK7Order9Cert0643_semantic_valid) s

theorem lpqK7Order9Cert0643_real_primal_bound (x : Fin lpqK7Order9Cert0643.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0643 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0643 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0643 lpqK7Order9Cert0643_valid x h

def lpqK7Order9Cert0644 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1596,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 3, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 1, 3, 1, 1, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 6, 4, 0, 2, 2, 6, 1, 7, 5, 5, 1, 4, 3, 3, 6, 5, 2, 7, 6, 4, 2, 2, 2, 6, 5, 7, 3, 5, 3, 4, 3, 3, 6, 5, 6, 5, 4, 4, 4, 4, 4, 6, 5, 7, 5, 5, 5, 4, 3, 3, 6, 5, 6, 7, 6, 4, 6, 2, 2, 6, 5, 7, 7, 7, 3, 2, 7, 2, 6, 5, 8, 8, 8, 3, 2, 2, 8],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0644_valid : lpqSparseCertificateCheck lpqK7Order9Cert0644 = true := by
  decide +kernel

theorem lpqK7Order9Cert0644_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0644 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0644_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0644.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0644 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0644 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0644 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0644 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0644 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0644 lpqK7Order9Cert0644_semantic_valid) s

theorem lpqK7Order9Cert0644_real_primal_bound (x : Fin lpqK7Order9Cert0644.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0644 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0644 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0644 lpqK7Order9Cert0644_valid x h

def lpqK7Order9Cert0645 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1599,
  edges := [(0, 3), (0, 6), (1, 2), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 1, 2, 2, 1, 3, 3, 2, 0, 1, 3, 2, 2, 1, 3, 3, 3, 1, 0, 4, 3, 1, 2, 2, 2, 1, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 1, 2, 2, 1, 3, 2, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2, 3, 3, 2, 2, 1, 1, 2, 0, 2, 3, 3, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 6, 1, 0, 3, 6, 0, 4, 4, 6, 1, 1, 0, 6, 2, 1, 5, 5, 6, 2, 2, 0, 6, 2, 1, 5, 5, 3, 6, 1, 3, 3, 6, 0, 4, 4, 3, 6, 1, 4, 4, 6, 4, 4, 4, 6, 2, 5, 0, 6, 5, 5, 5, 5, 6, 6, 1, 0, 6, 6, 6, 4, 4, 3, 6, 5, 4, 7, 7, 4, 7, 4, 3, 6, 5, 4, 8, 8, 4, 4, 8],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0645_valid : lpqSparseCertificateCheck lpqK7Order9Cert0645 = true := by
  decide +kernel

theorem lpqK7Order9Cert0645_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0645 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0645_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0645.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0645 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0645 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0645 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0645 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0645 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0645 lpqK7Order9Cert0645_semantic_valid) s

theorem lpqK7Order9Cert0645_real_primal_bound (x : Fin lpqK7Order9Cert0645.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0645 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0645 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0645 lpqK7Order9Cert0645_valid x h

def lpqK7Order9Cert0646 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1614,
  edges := [(0, 8), (1, 4), (2, 7), (2, 8), (3, 6), (3, 7), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 4, 4, 2, 3, 3, 1, 5, 0, 5, 3, 1, 3, 2, 4, 4, 2, 5, 0, 2, 4, 2, 3, 1, 1, 4, 3, 2, 0, 2, 2, 1, 1, 3, 4, 1, 4, 2, 0, 2, 1, 3, 3, 2, 3, 2, 2, 2, 0, 1, 1, 1, 3, 2, 3, 1, 1, 1, 0, 2, 2, 3, 4, 1, 1, 3, 1, 2, 0, 2, 1, 4, 1, 3, 3, 1, 2, 2, 0],
  parents := [0, 4, 8, 7, 6, 8, 5, 2, 0, 8, 1, 7, 6, 1, 6, 4, 3, 5, 8, 4, 2, 7, 6, 7, 3, 2, 2, 8, 4, 7, 3, 6, 6, 3, 3, 5, 8, 4, 7, 6, 4, 6, 4, 3, 5, 8, 4, 7, 6, 6, 5, 5, 5, 5, 8, 4, 7, 6, 6, 6, 6, 3, 5, 8, 4, 7, 7, 6, 7, 3, 7, 2, 8, 4, 8, 7, 6, 8, 5, 2, 8],
  demands := [(0, 3), (0, 4), (1, 7), (1, 8), (2, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(45, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0646_valid : lpqSparseCertificateCheck lpqK7Order9Cert0646 = true := by
  decide +kernel

theorem lpqK7Order9Cert0646_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0646 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0646_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0646.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0646 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0646 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0646 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0646 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0646 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0646 lpqK7Order9Cert0646_semantic_valid) s

theorem lpqK7Order9Cert0646_real_primal_bound (x : Fin lpqK7Order9Cert0646.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0646 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0646 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0646 lpqK7Order9Cert0646_valid x h

def lpqK7Order9Cert0647 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1615,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 7), (3, 4), (3, 6), (4, 5), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 4, 5, 2, 3, 1, 2, 0, 2, 3, 4, 3, 2, 1, 1, 4, 2, 0, 3, 2, 1, 2, 1, 3, 3, 3, 3, 0, 1, 2, 1, 2, 2, 4, 4, 2, 1, 0, 1, 2, 3, 3, 5, 3, 1, 2, 1, 0, 3, 2, 4, 2, 2, 2, 1, 2, 3, 0, 1, 1, 3, 1, 1, 2, 3, 2, 1, 0, 2, 1, 1, 3, 2, 3, 4, 1, 2, 0],
  parents := [0, 8, 7, 6, 3, 2, 8, 1, 0, 8, 1, 7, 6, 5, 2, 7, 1, 1, 8, 7, 2, 4, 5, 2, 7, 2, 1, 8, 7, 5, 3, 3, 4, 3, 6, 6, 8, 7, 5, 4, 4, 4, 3, 6, 6, 8, 7, 5, 4, 5, 5, 7, 2, 1, 8, 7, 7, 6, 3, 4, 6, 6, 6, 8, 7, 7, 6, 5, 2, 7, 7, 1, 8, 8, 7, 6, 3, 2, 8, 1, 8],
  demands := [(0, 2), (0, 4), (1, 4), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0647_valid : lpqSparseCertificateCheck lpqK7Order9Cert0647 = true := by
  decide +kernel

theorem lpqK7Order9Cert0647_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0647 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0647_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0647.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0647 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0647 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0647 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0647 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0647 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0647 lpqK7Order9Cert0647_semantic_valid) s

theorem lpqK7Order9Cert0647_real_primal_bound (x : Fin lpqK7Order9Cert0647.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0647 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0647 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0647 lpqK7Order9Cert0647_valid x h

def lpqK7Order9Cert0648 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1616,
  edges := [(0, 8), (1, 5), (1, 8), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 2, 3, 1, 2, 0, 2, 4, 3, 1, 2, 3, 1, 4, 2, 0, 2, 3, 1, 2, 1, 3, 4, 4, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 4, 1, 2, 2, 3, 1, 1, 3, 4, 0, 3, 2, 2, 2, 2, 2, 2, 1, 3, 0, 1, 1, 3, 3, 1, 1, 2, 2, 1, 0, 2, 1, 1, 3, 3, 2, 2, 1, 2, 0],
  parents := [0, 8, 5, 4, 6, 1, 8, 6, 0, 8, 1, 5, 7, 6, 1, 8, 2, 1, 8, 5, 2, 7, 3, 2, 7, 2, 1, 8, 8, 7, 3, 3, 2, 4, 3, 6, 8, 8, 7, 4, 4, 2, 4, 3, 6, 8, 5, 5, 7, 6, 5, 8, 2, 1, 8, 8, 7, 4, 6, 2, 6, 6, 6, 8, 5, 7, 7, 3, 2, 7, 7, 6, 8, 8, 5, 4, 6, 1, 8, 6, 8],
  demands := [(0, 2), (0, 3), (1, 3), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(110, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0648_valid : lpqSparseCertificateCheck lpqK7Order9Cert0648 = true := by
  decide +kernel

theorem lpqK7Order9Cert0648_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0648 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0648_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0648.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0648 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0648 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0648 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0648 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0648 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0648 lpqK7Order9Cert0648_semantic_valid) s

theorem lpqK7Order9Cert0648_real_primal_bound (x : Fin lpqK7Order9Cert0648.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0648 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0648 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0648 lpqK7Order9Cert0648_valid x h

def lpqK7Order9Cert0649 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1617,
  edges := [(0, 5), (1, 7), (1, 8), (2, 5), (2, 8), (3, 4), (3, 7), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 6, 5, 1, 4, 5, 3, 4, 0, 2, 2, 3, 3, 2, 1, 1, 2, 2, 0, 4, 3, 1, 2, 3, 1, 6, 2, 4, 0, 1, 5, 2, 1, 3, 5, 3, 3, 1, 0, 4, 1, 2, 2, 1, 3, 1, 5, 4, 0, 3, 4, 2, 4, 2, 2, 2, 1, 3, 0, 1, 1, 5, 1, 3, 1, 2, 4, 1, 0, 2, 3, 1, 1, 3, 2, 2, 1, 2, 0],
  parents := [0, 8, 5, 7, 6, 0, 8, 1, 2, 5, 1, 8, 7, 3, 2, 7, 1, 1, 5, 8, 2, 7, 6, 2, 8, 1, 2, 5, 7, 8, 3, 3, 2, 4, 3, 6, 5, 7, 8, 4, 4, 2, 4, 3, 6, 5, 8, 5, 7, 6, 5, 8, 1, 2, 5, 7, 8, 4, 6, 2, 6, 6, 6, 5, 7, 8, 7, 3, 2, 7, 7, 1, 5, 8, 8, 7, 6, 2, 8, 1, 8],
  demands := [(0, 1), (0, 3), (0, 6), (2, 3), (4, 5), (5, 7)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(237, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0649_valid : lpqSparseCertificateCheck lpqK7Order9Cert0649 = true := by
  decide +kernel

theorem lpqK7Order9Cert0649_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0649 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0649_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0649.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0649 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0649 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0649 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0649 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0649 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0649 lpqK7Order9Cert0649_semantic_valid) s

theorem lpqK7Order9Cert0649_real_primal_bound (x : Fin lpqK7Order9Cert0649.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0649 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0649 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0649 lpqK7Order9Cert0649_valid x h

def lpqK7Order9Cert0650 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1618,
  edges := [(0, 7), (1, 6), (1, 7), (2, 5), (2, 6), (3, 4), (3, 8), (4, 5), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 4, 3, 3, 1, 2, 2, 0, 2, 3, 4, 3, 1, 1, 2, 4, 2, 0, 3, 2, 1, 1, 3, 2, 3, 3, 3, 0, 1, 2, 2, 2, 1, 4, 4, 2, 1, 0, 1, 3, 3, 2, 3, 3, 1, 2, 1, 0, 2, 2, 1, 3, 1, 1, 2, 3, 2, 0, 2, 1, 1, 1, 3, 2, 3, 2, 2, 0, 1, 2, 2, 2, 1, 2, 1, 1, 1, 0],
  parents := [0, 7, 6, 8, 3, 8, 1, 0, 7, 7, 1, 6, 8, 5, 2, 1, 1, 6, 7, 6, 2, 4, 5, 2, 2, 8, 5, 7, 6, 5, 3, 3, 4, 8, 8, 3, 7, 6, 5, 4, 4, 4, 8, 8, 3, 7, 6, 5, 4, 5, 5, 2, 8, 5, 7, 6, 6, 8, 5, 2, 6, 1, 6, 7, 7, 6, 8, 3, 8, 1, 7, 7, 7, 6, 5, 8, 3, 8, 8, 8, 8],
  demands := [(0, 2), (0, 4), (1, 4)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0650_valid : lpqSparseCertificateCheck lpqK7Order9Cert0650 = true := by
  decide +kernel

theorem lpqK7Order9Cert0650_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0650 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0650_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0650.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0650 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0650 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0650 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0650 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0650 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0650 lpqK7Order9Cert0650_semantic_valid) s

theorem lpqK7Order9Cert0650_real_primal_bound (x : Fin lpqK7Order9Cert0650.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0650 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0650 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0650 lpqK7Order9Cert0650_valid x h

def lpqK7Order9Cert0651 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1628,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 6), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 2, 3, 2, 1, 2, 0, 3, 2, 3, 2, 1, 2, 1, 3, 3, 0, 3, 2, 1, 2, 1, 2, 4, 2, 3, 0, 1, 2, 1, 2, 3, 3, 3, 2, 1, 0, 1, 2, 1, 2, 2, 2, 1, 2, 1, 0, 3, 2, 1, 3, 1, 2, 1, 2, 3, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 3, 2, 1, 2, 1, 0],
  parents := [0, 8, 5, 6, 5, 8, 1, 8, 0, 8, 1, 7, 6, 3, 8, 1, 6, 1, 8, 8, 2, 4, 5, 2, 7, 2, 5, 8, 6, 5, 3, 3, 4, 3, 4, 5, 8, 6, 5, 4, 4, 4, 3, 4, 5, 8, 8, 5, 4, 5, 5, 7, 2, 5, 8, 6, 7, 6, 3, 8, 6, 6, 1, 8, 6, 7, 4, 7, 2, 7, 7, 7, 8, 8, 5, 6, 5, 8, 1, 8, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0651_valid : lpqSparseCertificateCheck lpqK7Order9Cert0651 = true := by
  decide +kernel

theorem lpqK7Order9Cert0651_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0651 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0651_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0651.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0651 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0651 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0651 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0651 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0651 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0651 lpqK7Order9Cert0651_semantic_valid) s

theorem lpqK7Order9Cert0651_real_primal_bound (x : Fin lpqK7Order9Cert0651.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0651 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0651 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0651 lpqK7Order9Cert0651_valid x h

def lpqK7Order9Cert0652 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1648,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 4, 2, 3, 1, 2, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 3, 3, 2, 1, 0, 1, 1, 2, 2, 4, 2, 1, 2, 1, 0, 2, 1, 3, 2, 2, 1, 2, 1, 2, 0, 1, 1, 3, 1, 2, 1, 2, 1, 1, 0, 2, 1, 1, 2, 1, 2, 3, 1, 2, 0],
  parents := [0, 8, 6, 8, 3, 7, 8, 1, 0, 8, 1, 5, 7, 3, 7, 7, 1, 1, 8, 7, 2, 4, 5, 2, 2, 5, 6, 8, 7, 5, 3, 3, 4, 4, 3, 3, 8, 7, 5, 4, 4, 4, 4, 3, 3, 8, 7, 5, 4, 5, 5, 2, 5, 6, 8, 7, 6, 4, 6, 2, 6, 6, 6, 8, 7, 5, 7, 3, 7, 7, 7, 1, 8, 8, 6, 8, 3, 7, 8, 1, 8],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0652_valid : lpqSparseCertificateCheck lpqK7Order9Cert0652 = true := by
  decide +kernel

theorem lpqK7Order9Cert0652_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0652 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0652_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0652.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0652 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0652 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0652 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0652 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0652 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0652 lpqK7Order9Cert0652_semantic_valid) s

theorem lpqK7Order9Cert0652_real_primal_bound (x : Fin lpqK7Order9Cert0652.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0652 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0652 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0652 lpqK7Order9Cert0652_valid x h

def lpqK7Order9Cert0653 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1659,
  edges := [(0, 8), (1, 6), (1, 8), (2, 3), (2, 7), (3, 5), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 2, 3, 3, 2, 1, 2, 0, 3, 4, 2, 3, 1, 2, 1, 3, 3, 0, 1, 3, 2, 2, 1, 2, 4, 4, 1, 0, 2, 1, 3, 2, 3, 2, 2, 3, 2, 0, 1, 1, 2, 1, 3, 3, 2, 1, 1, 0, 2, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 1, 1, 2, 3, 1, 2, 2, 1, 0],
  parents := [0, 8, 7, 5, 8, 4, 1, 8, 0, 8, 1, 7, 5, 6, 4, 1, 6, 1, 8, 6, 2, 2, 5, 3, 7, 2, 7, 8, 6, 3, 3, 5, 3, 7, 2, 7, 8, 6, 3, 5, 4, 4, 4, 5, 4, 8, 6, 3, 5, 5, 5, 4, 5, 4, 8, 6, 7, 5, 6, 4, 6, 6, 1, 8, 6, 7, 2, 5, 7, 7, 7, 7, 8, 8, 7, 5, 8, 4, 1, 8, 8],
  demands := [(0, 3), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0653_valid : lpqSparseCertificateCheck lpqK7Order9Cert0653 = true := by
  decide +kernel

theorem lpqK7Order9Cert0653_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0653 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0653_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0653.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0653 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0653 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0653 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0653 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0653 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0653 lpqK7Order9Cert0653_semantic_valid) s

theorem lpqK7Order9Cert0653_real_primal_bound (x : Fin lpqK7Order9Cert0653.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0653 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0653 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0653 lpqK7Order9Cert0653_valid x h

def lpqK7Order9Cert0654 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1663,
  edges := [(0, 8), (1, 7), (1, 8), (2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (4, 8), (5, 6), (5, 7)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 2, 4, 3, 3, 1, 2, 0, 2, 3, 2, 2, 3, 1, 1, 4, 2, 0, 3, 2, 2, 1, 1, 3, 3, 3, 3, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 3, 1, 4, 2, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 3, 1, 1, 2, 3, 1, 2, 0, 2, 1, 1, 3, 2, 1, 3, 2, 2, 0],
  parents := [0, 8, 7, 4, 8, 7, 4, 1, 0, 8, 1, 7, 5, 8, 7, 2, 1, 1, 8, 7, 2, 4, 6, 6, 2, 2, 4, 8, 8, 6, 3, 3, 3, 4, 5, 4, 8, 8, 6, 4, 4, 3, 4, 5, 4, 8, 7, 6, 5, 3, 5, 5, 5, 4, 8, 7, 6, 4, 6, 6, 6, 2, 4, 8, 7, 7, 5, 8, 7, 2, 7, 1, 8, 8, 7, 4, 8, 7, 4, 1, 8],
  demands := [(0, 2), (0, 5)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0654_valid : lpqSparseCertificateCheck lpqK7Order9Cert0654 = true := by
  decide +kernel

theorem lpqK7Order9Cert0654_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0654 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0654_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0654.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0654 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0654 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0654 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0654 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0654 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0654 lpqK7Order9Cert0654_semantic_valid) s

theorem lpqK7Order9Cert0654_real_primal_bound (x : Fin lpqK7Order9Cert0654.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0654 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0654 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0654 lpqK7Order9Cert0654_valid x h

def lpqK7Order9Cert0655 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1665,
  edges := [(0, 6), (1, 6), (1, 8), (2, 5), (2, 8), (3, 4), (3, 7), (4, 5), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 4, 3, 1, 2, 3, 2, 0, 2, 3, 2, 3, 1, 2, 1, 4, 2, 0, 3, 2, 1, 3, 2, 1, 3, 3, 3, 0, 1, 2, 2, 1, 2, 4, 2, 2, 1, 0, 1, 3, 2, 1, 3, 3, 1, 2, 1, 0, 2, 1, 2, 1, 1, 3, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 3, 1, 1, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 8, 7, 8, 7, 0, 6, 1, 6, 1, 8, 7, 8, 7, 1, 6, 1, 6, 8, 2, 4, 5, 2, 7, 5, 2, 6, 8, 5, 3, 3, 4, 7, 3, 4, 6, 8, 5, 4, 4, 4, 7, 3, 4, 6, 8, 5, 4, 5, 5, 7, 5, 2, 6, 6, 8, 7, 8, 7, 6, 6, 1, 6, 6, 5, 7, 3, 7, 7, 7, 7, 6, 8, 8, 4, 8, 2, 1, 8, 8],
  demands := [(0, 2), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0655_valid : lpqSparseCertificateCheck lpqK7Order9Cert0655 = true := by
  decide +kernel

theorem lpqK7Order9Cert0655_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0655 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0655_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0655.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0655 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0655 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0655 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0655 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0655 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0655 lpqK7Order9Cert0655_semantic_valid) s

theorem lpqK7Order9Cert0655_real_primal_bound (x : Fin lpqK7Order9Cert0655.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0655 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0655 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0655 lpqK7Order9Cert0655_valid x h

def lpqK7Order9Cert0656 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1666,
  edges := [(0, 7), (0, 8), (1, 6), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 2, 3, 1, 1, 4, 0, 2, 2, 3, 2, 1, 3, 3, 2, 2, 0, 2, 3, 2, 1, 1, 1, 4, 2, 2, 0, 1, 2, 1, 3, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 3, 1, 1, 1, 2, 1, 0, 2, 2, 1, 3, 1, 3, 2, 1, 2, 0, 2, 1, 3, 1, 3, 2, 1, 2, 2, 0],
  parents := [0, 6, 7, 6, 5, 7, 2, 0, 0, 7, 1, 6, 6, 3, 6, 1, 2, 2, 7, 6, 2, 6, 3, 6, 2, 2, 2, 7, 6, 6, 3, 3, 4, 3, 5, 5, 7, 6, 6, 4, 4, 4, 3, 5, 5, 7, 6, 6, 4, 5, 5, 5, 5, 5, 7, 6, 6, 6, 3, 6, 6, 2, 2, 7, 6, 7, 6, 5, 7, 2, 7, 0, 8, 6, 8, 6, 5, 8, 2, 0, 8],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0656_valid : lpqSparseCertificateCheck lpqK7Order9Cert0656 = true := by
  decide +kernel

theorem lpqK7Order9Cert0656_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0656 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0656_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0656.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0656 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0656 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0656 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0656 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0656 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0656 lpqK7Order9Cert0656_semantic_valid) s

theorem lpqK7Order9Cert0656_real_primal_bound (x : Fin lpqK7Order9Cert0656.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0656 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0656 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0656 lpqK7Order9Cert0656_valid x h

def lpqK7Order9Cert0657 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1671,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (5, 6)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 4, 4, 3, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 3, 2, 1, 1, 3, 2, 2, 0, 1, 1, 2, 3, 3, 2, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 3, 3, 4, 1, 1, 3, 2, 2, 3, 0, 2, 4, 1, 1, 3, 2, 2, 3, 2, 0],
  parents := [0, 5, 4, 4, 6, 6, 0, 2, 2, 6, 1, 7, 5, 3, 1, 5, 1, 1, 6, 7, 2, 4, 2, 3, 4, 2, 2, 6, 5, 4, 3, 3, 3, 4, 2, 2, 6, 7, 4, 4, 4, 3, 4, 2, 2, 6, 5, 7, 5, 3, 5, 5, 1, 1, 6, 5, 4, 4, 6, 6, 6, 2, 2, 6, 7, 7, 5, 2, 1, 5, 7, 1, 6, 8, 8, 5, 2, 1, 5, 1, 8],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0657_valid : lpqSparseCertificateCheck lpqK7Order9Cert0657 = true := by
  decide +kernel

theorem lpqK7Order9Cert0657_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0657 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0657_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0657.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0657 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0657 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0657 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0657 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0657 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0657 lpqK7Order9Cert0657_semantic_valid) s

theorem lpqK7Order9Cert0657_real_primal_bound (x : Fin lpqK7Order9Cert0657.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0657 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0657 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0657 lpqK7Order9Cert0657_valid x h

def lpqK7Order9Cert0658 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1672,
  edges := [(0, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6)],
  sideColors := [0, 1, 1, 1, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 1, 2, 4, 4, 3, 0, 2, 2, 3, 2, 1, 1, 1, 3, 2, 0, 2, 1, 2, 1, 3, 3, 3, 2, 2, 0, 1, 2, 1, 1, 1, 2, 3, 1, 1, 0, 1, 2, 2, 2, 1, 2, 2, 2, 1, 0, 1, 3, 3, 2, 1, 1, 1, 2, 1, 0, 2, 2, 4, 1, 3, 1, 2, 3, 2, 0, 2, 4, 1, 3, 1, 2, 3, 2, 2, 0],
  parents := [0, 6, 4, 4, 5, 0, 5, 3, 3, 5, 1, 6, 6, 2, 6, 1, 1, 1, 5, 6, 2, 4, 2, 4, 2, 3, 3, 5, 6, 4, 3, 3, 4, 3, 3, 3, 5, 6, 4, 4, 4, 4, 2, 3, 3, 5, 6, 4, 4, 5, 5, 5, 3, 3, 5, 6, 6, 6, 2, 6, 6, 1, 1, 5, 7, 6, 7, 3, 6, 1, 7, 1, 5, 8, 6, 8, 3, 6, 1, 1, 8],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0658_valid : lpqSparseCertificateCheck lpqK7Order9Cert0658 = true := by
  decide +kernel

theorem lpqK7Order9Cert0658_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0658 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0658_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0658.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0658 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0658 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0658 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0658 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0658 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0658 lpqK7Order9Cert0658_semantic_valid) s

theorem lpqK7Order9Cert0658_real_primal_bound (x : Fin lpqK7Order9Cert0658.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0658 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0658 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0658 lpqK7Order9Cert0658_valid x h

def lpqK7Order9Cert0659 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1673,
  edges := [(0, 8), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 5, 2, 4, 3, 3, 1, 2, 0, 4, 3, 2, 2, 3, 1, 1, 4, 4, 0, 1, 2, 2, 1, 3, 3, 5, 3, 1, 0, 3, 1, 2, 2, 4, 2, 2, 2, 3, 0, 2, 1, 1, 1, 4, 2, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 3, 1, 3, 2, 1, 1, 2, 0, 2, 1, 1, 3, 4, 1, 3, 2, 2, 0],
  parents := [0, 8, 6, 5, 8, 7, 4, 1, 0, 8, 1, 6, 5, 7, 7, 4, 1, 1, 8, 7, 2, 2, 6, 3, 2, 5, 4, 8, 7, 3, 3, 6, 3, 2, 5, 4, 8, 7, 6, 2, 4, 6, 4, 4, 4, 8, 7, 3, 5, 6, 5, 5, 5, 4, 8, 7, 6, 2, 6, 6, 6, 4, 4, 8, 7, 6, 5, 7, 7, 4, 7, 1, 8, 8, 6, 5, 8, 7, 4, 1, 8],
  demands := [(0, 2), (0, 5), (1, 2), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(54, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0659_valid : lpqSparseCertificateCheck lpqK7Order9Cert0659 = true := by
  decide +kernel

theorem lpqK7Order9Cert0659_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0659 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0659_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0659.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0659 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0659 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0659 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0659 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0659 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0659 lpqK7Order9Cert0659_semantic_valid) s

theorem lpqK7Order9Cert0659_real_primal_bound (x : Fin lpqK7Order9Cert0659.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0659 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0659 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0659 lpqK7Order9Cert0659_valid x h

def lpqK7Order9Cert0660 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1674,
  edges := [(0, 7), (0, 8), (1, 6), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 3, 3, 1, 1, 4, 0, 2, 4, 2, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 3, 1, 1, 4, 2, 2, 2, 0, 1, 1, 3, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 6, 3, 2, 0, 0, 7, 1, 6, 7, 6, 4, 1, 2, 2, 7, 6, 2, 7, 6, 4, 2, 2, 2, 7, 6, 7, 3, 5, 3, 4, 3, 3, 7, 6, 6, 5, 4, 4, 4, 3, 3, 7, 6, 7, 5, 5, 5, 4, 3, 3, 7, 6, 6, 7, 6, 4, 6, 2, 2, 7, 6, 7, 7, 6, 3, 2, 7, 0, 8, 6, 8, 8, 6, 3, 2, 0, 8],
  demands := [(0, 1), (0, 4), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0660_valid : lpqSparseCertificateCheck lpqK7Order9Cert0660 = true := by
  decide +kernel

theorem lpqK7Order9Cert0660_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0660 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0660_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0660.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0660 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0660 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0660 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0660 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0660 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0660 lpqK7Order9Cert0660_semantic_valid) s

theorem lpqK7Order9Cert0660_real_primal_bound (x : Fin lpqK7Order9Cert0660.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0660 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0660 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0660 lpqK7Order9Cert0660_valid x h

def lpqK7Order9Cert0661 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1675,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 3, 4, 5, 2, 2, 1, 1, 6, 0, 3, 2, 1, 4, 4, 5, 5, 3, 3, 0, 1, 2, 1, 1, 2, 2, 4, 2, 1, 0, 1, 2, 2, 3, 3, 5, 1, 2, 1, 0, 3, 3, 4, 4, 2, 4, 1, 2, 3, 0, 2, 1, 1, 2, 4, 1, 2, 3, 2, 0, 1, 1, 1, 5, 2, 3, 4, 1, 1, 0, 2, 1, 5, 2, 3, 4, 1, 1, 2, 0],
  parents := [0, 4, 5, 2, 3, 7, 7, 0, 0, 7, 1, 3, 4, 1, 2, 2, 5, 5, 7, 4, 2, 2, 3, 2, 2, 5, 5, 7, 4, 3, 3, 3, 2, 2, 5, 5, 7, 4, 3, 4, 4, 2, 2, 5, 5, 7, 4, 5, 2, 3, 5, 2, 5, 5, 7, 4, 6, 2, 3, 2, 6, 6, 6, 7, 4, 5, 2, 3, 7, 7, 7, 0, 8, 4, 5, 2, 3, 8, 8, 0, 8],
  demands := [(0, 1), (0, 3), (1, 5), (1, 6), (4, 7), (4, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(13, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0661_valid : lpqSparseCertificateCheck lpqK7Order9Cert0661 = true := by
  decide +kernel

theorem lpqK7Order9Cert0661_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0661 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0661_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0661.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0661 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0661 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0661 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0661 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0661 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0661 lpqK7Order9Cert0661_semantic_valid) s

theorem lpqK7Order9Cert0661_real_primal_bound (x : Fin lpqK7Order9Cert0661.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0661 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0661 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0661 lpqK7Order9Cert0661_valid x h

def lpqK7Order9Cert0662 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1676,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 3, 3, 1, 1, 4, 0, 4, 2, 2, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 5, 7, 2, 4, 0, 0, 7, 1, 5, 6, 6, 3, 1, 4, 4, 7, 6, 2, 5, 5, 2, 3, 2, 2, 7, 6, 5, 3, 5, 3, 3, 2, 2, 7, 6, 5, 5, 4, 4, 4, 4, 4, 7, 6, 5, 5, 5, 5, 3, 2, 2, 7, 6, 5, 6, 6, 3, 6, 4, 4, 7, 6, 7, 5, 7, 2, 4, 7, 0, 8, 6, 8, 5, 8, 2, 4, 0, 8],
  demands := [(0, 1), (0, 3), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0662_valid : lpqSparseCertificateCheck lpqK7Order9Cert0662 = true := by
  decide +kernel

theorem lpqK7Order9Cert0662_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0662 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0662_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0662.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0662 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0662 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0662 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0662 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0662 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0662 lpqK7Order9Cert0662_semantic_valid) s

theorem lpqK7Order9Cert0662_real_primal_bound (x : Fin lpqK7Order9Cert0662.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0662 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0662 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0662 lpqK7Order9Cert0662_valid x h

def lpqK7Order9Cert0663 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1684,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 1, 2, 0, 4, 3, 1, 2, 3, 1, 1, 2, 4, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 1, 2, 4, 4, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 3, 3, 1, 3, 1, 2, 2, 1, 0, 2, 2, 1, 1, 3, 4, 2, 3, 2, 0, 2, 1, 1, 3, 4, 2, 3, 2, 2, 0],
  parents := [0, 7, 6, 2, 5, 6, 0, 0, 0, 7, 1, 3, 5, 1, 4, 5, 1, 1, 6, 4, 2, 2, 5, 3, 2, 0, 0, 6, 4, 3, 3, 5, 3, 2, 0, 0, 7, 4, 3, 5, 4, 4, 5, 1, 1, 6, 4, 3, 5, 5, 5, 5, 1, 1, 6, 7, 6, 2, 5, 6, 6, 0, 0, 7, 7, 6, 2, 1, 6, 0, 7, 0, 8, 8, 6, 2, 1, 6, 0, 0, 8],
  demands := [(1, 2), (3, 7), (3, 8)],
  weights := [25, 25, 25],
  dualCuts := [(62, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0663_valid : lpqSparseCertificateCheck lpqK7Order9Cert0663 = true := by
  decide +kernel

theorem lpqK7Order9Cert0663_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0663 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0663_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0663.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0663 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0663 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0663 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0663 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0663 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0663 lpqK7Order9Cert0663_semantic_valid) s

theorem lpqK7Order9Cert0663_real_primal_bound (x : Fin lpqK7Order9Cert0663.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0663 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0663 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0663 lpqK7Order9Cert0663_valid x h

def lpqK7Order9Cert0664 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1685,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 1, 1, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 3, 3, 3, 2, 1, 0, 3, 1, 2, 4, 4, 2, 1, 2, 3, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 1, 3, 3, 1, 2, 1, 2, 1, 1, 0, 2, 2, 1, 2, 3, 4, 1, 3, 2, 0, 2, 1, 2, 3, 4, 1, 3, 2, 2, 0],
  parents := [0, 4, 6, 2, 6, 6, 0, 0, 0, 6, 1, 6, 5, 1, 1, 4, 4, 4, 6, 5, 2, 2, 6, 3, 2, 0, 0, 6, 5, 3, 3, 6, 3, 2, 0, 0, 6, 4, 6, 5, 4, 1, 4, 4, 4, 6, 5, 3, 5, 1, 5, 5, 4, 4, 6, 4, 6, 2, 6, 6, 6, 0, 0, 7, 4, 6, 2, 7, 6, 0, 7, 0, 8, 4, 6, 2, 8, 6, 0, 0, 8],
  demands := [(3, 7), (3, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0664_valid : lpqSparseCertificateCheck lpqK7Order9Cert0664 = true := by
  decide +kernel

theorem lpqK7Order9Cert0664_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0664 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0664_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0664.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0664 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0664 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0664 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0664 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0664 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0664 lpqK7Order9Cert0664_semantic_valid) s

theorem lpqK7Order9Cert0664_real_primal_bound (x : Fin lpqK7Order9Cert0664.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0664 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0664 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0664 lpqK7Order9Cert0664_valid x h

def lpqK7Order9Cert0665 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1702,
  edges := [(0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 4, 4, 3, 3, 2, 0, 2, 1, 1, 2, 2, 3, 3, 2, 2, 0, 1, 1, 2, 2, 1, 1, 3, 1, 1, 0, 2, 1, 1, 2, 2, 1, 1, 1, 2, 0, 3, 3, 2, 2, 4, 2, 2, 1, 3, 0, 2, 1, 1, 4, 2, 2, 1, 3, 2, 0, 1, 1, 3, 3, 1, 2, 2, 1, 1, 0, 2, 3, 3, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 4, 4, 1, 0, 3, 3, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 2, 4, 3, 2, 2, 2, 3, 3, 2, 2, 4, 3, 3, 3, 1, 3, 3, 2, 2, 4, 4, 4, 1, 4, 3, 3, 2, 2, 4, 3, 3, 5, 1, 5, 3, 5, 5, 4, 3, 3, 6, 1, 3, 6, 6, 6, 4, 3, 7, 2, 2, 7, 7, 7, 2, 4, 3, 8, 2, 2, 8, 8, 2, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0665_valid : lpqSparseCertificateCheck lpqK7Order9Cert0665 = true := by
  decide +kernel

theorem lpqK7Order9Cert0665_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0665 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0665_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0665.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0665 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0665 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0665 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0665 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0665 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0665 lpqK7Order9Cert0665_semantic_valid) s

theorem lpqK7Order9Cert0665_real_primal_bound (x : Fin lpqK7Order9Cert0665.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0665 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0665 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0665 lpqK7Order9Cert0665_valid x h

def lpqK7Order9Cert0666 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1705,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 2, 2, 1, 1, 2, 0, 1, 2, 1, 4, 4, 3, 3, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 3, 3, 2, 2, 2, 4, 3, 2, 3, 0, 2, 1, 1, 2, 4, 3, 2, 3, 2, 0, 1, 1, 1, 3, 2, 1, 2, 1, 1, 0, 2, 1, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 4, 1, 4, 0, 7, 7, 0, 0, 4, 1, 1, 2, 1, 7, 7, 3, 3, 4, 2, 2, 2, 1, 7, 7, 3, 3, 4, 2, 3, 3, 3, 7, 7, 3, 3, 4, 4, 1, 4, 4, 7, 7, 0, 0, 7, 4, 3, 7, 0, 5, 7, 5, 5, 7, 4, 3, 7, 0, 7, 6, 6, 6, 7, 4, 3, 7, 0, 7, 7, 7, 0, 8, 4, 3, 8, 0, 8, 8, 0, 8],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0666_valid : lpqSparseCertificateCheck lpqK7Order9Cert0666 = true := by
  decide +kernel

theorem lpqK7Order9Cert0666_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0666 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0666_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0666.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0666 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0666 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0666 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0666 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0666 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0666 lpqK7Order9Cert0666_semantic_valid) s

theorem lpqK7Order9Cert0666_real_primal_bound (x : Fin lpqK7Order9Cert0666.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0666 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0666 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0666 lpqK7Order9Cert0666_valid x h

def lpqK7Order9Cert0667 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1706,
  edges := [(0, 4), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 3, 3, 2, 2, 4, 0, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 1, 3, 3, 2, 2, 3, 1, 1, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 3, 4, 2, 0, 7, 7, 4, 4, 4, 1, 3, 1, 2, 1, 1, 3, 3, 4, 3, 2, 2, 2, 1, 1, 3, 3, 4, 3, 3, 3, 2, 1, 1, 3, 3, 4, 3, 4, 2, 4, 7, 7, 4, 4, 4, 5, 3, 1, 7, 5, 1, 5, 5, 4, 6, 3, 1, 7, 1, 6, 6, 6, 4, 3, 3, 7, 7, 7, 7, 7, 3, 4, 3, 3, 8, 8, 8, 8, 3, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0667_valid : lpqSparseCertificateCheck lpqK7Order9Cert0667 = true := by
  decide +kernel

theorem lpqK7Order9Cert0667_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0667 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0667_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0667.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0667 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0667 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0667 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0667 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0667 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0667 lpqK7Order9Cert0667_semantic_valid) s

theorem lpqK7Order9Cert0667_real_primal_bound (x : Fin lpqK7Order9Cert0667.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0667 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0667 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0667 lpqK7Order9Cert0667_valid x h

def lpqK7Order9Cert0668 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1725,
  edges := [(0, 4), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 4, 4, 3, 3, 3, 0, 3, 1, 2, 5, 5, 4, 4, 2, 3, 0, 2, 1, 2, 2, 1, 1, 2, 1, 2, 0, 1, 4, 4, 3, 3, 1, 2, 1, 1, 0, 3, 3, 2, 2, 4, 5, 2, 4, 3, 0, 2, 1, 1, 4, 5, 2, 4, 3, 2, 0, 1, 1, 3, 4, 1, 3, 2, 1, 1, 0, 2, 3, 4, 1, 3, 2, 1, 1, 2, 0],
  parents := [0, 3, 4, 4, 0, 7, 7, 2, 2, 4, 1, 4, 1, 3, 7, 7, 2, 2, 4, 3, 2, 4, 2, 7, 7, 2, 2, 4, 3, 4, 3, 3, 7, 7, 2, 2, 4, 3, 4, 4, 4, 7, 7, 2, 2, 4, 3, 7, 4, 2, 5, 7, 5, 5, 4, 3, 7, 4, 2, 7, 6, 6, 6, 4, 3, 7, 4, 2, 7, 7, 7, 2, 4, 3, 8, 4, 2, 8, 8, 2, 8],
  demands := [(0, 5), (0, 6), (1, 7), (1, 8), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(242, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0668_valid : lpqSparseCertificateCheck lpqK7Order9Cert0668 = true := by
  decide +kernel

theorem lpqK7Order9Cert0668_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0668 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0668_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0668.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0668 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0668 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0668 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0668 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0668 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0668 lpqK7Order9Cert0668_semantic_valid) s

theorem lpqK7Order9Cert0668_real_primal_bound (x : Fin lpqK7Order9Cert0668.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0668 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0668 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0668 lpqK7Order9Cert0668_valid x h

def lpqK7Order9Cert0669 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1726,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 5, 4, 3, 4, 1, 1, 5, 0, 3, 2, 3, 2, 1, 4, 4, 2, 3, 0, 3, 2, 1, 2, 1, 1, 5, 2, 3, 0, 1, 2, 1, 4, 4, 4, 3, 2, 1, 0, 1, 2, 3, 3, 3, 2, 1, 2, 1, 0, 1, 2, 2, 4, 1, 2, 1, 2, 1, 0, 3, 3, 1, 4, 1, 4, 3, 2, 3, 0, 2, 1, 4, 1, 4, 3, 2, 3, 2, 0],
  parents := [0, 6, 7, 4, 5, 2, 5, 0, 0, 7, 1, 5, 6, 3, 6, 1, 2, 2, 7, 6, 2, 4, 5, 2, 5, 2, 2, 7, 6, 5, 3, 3, 4, 3, 2, 2, 7, 6, 5, 4, 4, 4, 3, 2, 2, 7, 6, 5, 4, 5, 5, 5, 2, 2, 7, 6, 5, 6, 3, 6, 6, 2, 2, 7, 6, 7, 4, 5, 2, 5, 7, 0, 8, 6, 8, 4, 5, 2, 5, 0, 8],
  demands := [(0, 4), (0, 6), (1, 7), (1, 8), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0669_valid : lpqSparseCertificateCheck lpqK7Order9Cert0669 = true := by
  decide +kernel

theorem lpqK7Order9Cert0669_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0669 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0669_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0669.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0669 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0669 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0669 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0669 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0669 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0669 lpqK7Order9Cert0669_semantic_valid) s

theorem lpqK7Order9Cert0669_real_primal_bound (x : Fin lpqK7Order9Cert0669.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0669 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0669 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0669 lpqK7Order9Cert0669_valid x h

def lpqK7Order9Cert0670 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1727,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 6, 6, 5, 5, 4, 0, 2, 1, 3, 2, 2, 1, 1, 2, 2, 0, 1, 1, 4, 4, 3, 3, 3, 1, 1, 0, 2, 3, 3, 2, 2, 1, 3, 1, 2, 0, 5, 5, 4, 4, 6, 2, 4, 3, 5, 0, 2, 1, 1, 6, 2, 4, 3, 5, 2, 0, 1, 1, 5, 1, 3, 2, 4, 1, 1, 0, 2, 5, 1, 3, 2, 4, 1, 1, 2, 0],
  parents := [0, 3, 4, 2, 0, 7, 7, 1, 1, 4, 1, 3, 1, 2, 7, 7, 1, 1, 4, 3, 2, 2, 2, 7, 7, 1, 1, 4, 3, 3, 3, 2, 7, 7, 1, 1, 4, 3, 4, 2, 4, 7, 7, 1, 1, 4, 7, 3, 1, 2, 5, 7, 5, 5, 4, 7, 3, 1, 2, 7, 6, 6, 6, 4, 7, 3, 1, 2, 7, 7, 7, 1, 4, 8, 3, 1, 2, 8, 8, 1, 8],
  demands := [(0, 1), (0, 5), (0, 6), (2, 5), (2, 6), (4, 7), (4, 8)],
  weights := [25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(241, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0670_valid : lpqSparseCertificateCheck lpqK7Order9Cert0670 = true := by
  decide +kernel

theorem lpqK7Order9Cert0670_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0670 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0670_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0670.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0670 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0670 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0670 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0670 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0670 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0670 lpqK7Order9Cert0670_semantic_valid) s

theorem lpqK7Order9Cert0670_real_primal_bound (x : Fin lpqK7Order9Cert0670.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0670 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0670 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0670 lpqK7Order9Cert0670_valid x h

def lpqK7Order9Cert0671 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1728,
  edges := [(0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 4, 4, 3, 3, 2, 0, 1, 2, 1, 4, 4, 3, 3, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 3, 3, 2, 2, 4, 4, 3, 2, 3, 0, 2, 1, 1, 4, 4, 3, 2, 3, 2, 0, 1, 1, 3, 3, 2, 1, 2, 1, 1, 0, 2, 3, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 4, 1, 4, 0, 7, 7, 3, 3, 4, 1, 1, 2, 1, 7, 7, 3, 3, 4, 2, 2, 2, 1, 7, 7, 3, 3, 4, 2, 3, 3, 3, 7, 7, 3, 3, 4, 4, 1, 4, 4, 7, 7, 3, 3, 4, 2, 3, 7, 3, 5, 7, 5, 5, 4, 2, 3, 7, 3, 7, 6, 6, 6, 4, 2, 3, 7, 3, 7, 7, 7, 3, 4, 2, 3, 8, 3, 8, 8, 3, 8],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(240, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0671_valid : lpqSparseCertificateCheck lpqK7Order9Cert0671 = true := by
  decide +kernel

theorem lpqK7Order9Cert0671_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0671 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0671_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0671.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0671 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0671 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0671 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0671 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0671 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0671 lpqK7Order9Cert0671_semantic_valid) s

theorem lpqK7Order9Cert0671_real_primal_bound (x : Fin lpqK7Order9Cert0671.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0671 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0671 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0671 lpqK7Order9Cert0671_valid x h

end Erdos23
