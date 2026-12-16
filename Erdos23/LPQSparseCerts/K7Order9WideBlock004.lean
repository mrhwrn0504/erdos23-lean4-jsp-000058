module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0192 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 469,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 1, 1, 3, 2, 2, 2, 3, 1, 1, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 0, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 5, 4, 2, 0, 0, 4, 4, 4, 5, 1, 3, 1, 2, 1, 3, 3, 3, 4, 3, 2, 2, 2, 1, 3, 3, 3, 5, 3, 3, 3, 2, 1, 3, 3, 3, 4, 5, 4, 2, 4, 0, 4, 4, 4, 5, 5, 4, 1, 0, 5, 5, 5, 5, 4, 3, 3, 6, 6, 6, 6, 3, 3, 4, 3, 3, 7, 7, 7, 3, 7, 3, 4, 3, 3, 8, 8, 8, 3, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0192_valid : lpqSparseCertificateCheck lpqK7Order9Cert0192 = true := by
  decide +kernel

theorem lpqK7Order9Cert0192_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0192 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0192_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0192.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0192 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0192 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0192 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0192 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0192 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0192 lpqK7Order9Cert0192_semantic_valid) s

theorem lpqK7Order9Cert0192_real_primal_bound (x : Fin lpqK7Order9Cert0192.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0192 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0192 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0192 lpqK7Order9Cert0192_valid x h

def lpqK7Order9Cert0193 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 470,
  edges := [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 1, 2, 1, 1, 1, 1, 2, 0, 1, 3, 2, 1, 1, 1, 1, 3, 1, 0, 2, 1, 2, 2, 2, 2, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 0, 2, 2, 2, 1, 1, 2, 2, 1, 2, 0, 2, 2, 1, 1, 2, 2, 1, 2, 2, 0, 2, 1, 1, 2, 2, 1, 2, 2, 2, 0],
  parents := [0, 5, 4, 0, 3, 0, 0, 0, 0, 5, 1, 1, 4, 2, 1, 1, 1, 1, 5, 2, 2, 4, 2, 1, 1, 1, 1, 3, 5, 4, 3, 3, 0, 0, 0, 0, 3, 2, 4, 4, 4, 4, 4, 4, 4, 5, 5, 1, 0, 5, 5, 0, 0, 0, 6, 6, 1, 0, 6, 0, 6, 0, 0, 7, 7, 1, 0, 7, 0, 0, 7, 0, 8, 8, 1, 0, 8, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0193_valid : lpqSparseCertificateCheck lpqK7Order9Cert0193 = true := by
  decide +kernel

theorem lpqK7Order9Cert0193_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0193 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0193_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0193.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0193 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0193 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0193 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0193 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0193 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0193 lpqK7Order9Cert0193_semantic_valid) s

theorem lpqK7Order9Cert0193_real_primal_bound (x : Fin lpqK7Order9Cert0193.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0193 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0193 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0193 lpqK7Order9Cert0193_valid x h

def lpqK7Order9Cert0194 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 471,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 1, 1, 1, 1, 3, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 2, 2, 2, 2, 1, 2, 1, 1, 2, 0, 2, 2, 2, 1, 2, 1, 1, 2, 2, 0, 2, 2, 1, 2, 1, 1, 2, 2, 2, 0, 2, 1, 2, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 2, 4, 4, 0, 0, 0, 0, 0, 4, 1, 1, 1, 2, 2, 2, 2, 2, 4, 2, 2, 1, 2, 2, 2, 2, 2, 4, 3, 1, 3, 3, 3, 3, 3, 3, 4, 2, 4, 4, 4, 0, 0, 0, 0, 5, 2, 5, 5, 0, 5, 0, 0, 0, 6, 2, 6, 6, 0, 0, 6, 0, 0, 7, 2, 7, 7, 0, 0, 0, 7, 0, 8, 2, 8, 8, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0194_valid : lpqSparseCertificateCheck lpqK7Order9Cert0194 = true := by
  decide +kernel

theorem lpqK7Order9Cert0194_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0194 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0194_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0194.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0194 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0194 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0194 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0194 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0194 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0194 lpqK7Order9Cert0194_semantic_valid) s

theorem lpqK7Order9Cert0194_real_primal_bound (x : Fin lpqK7Order9Cert0194.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0194 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0194 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0194 lpqK7Order9Cert0194_valid x h

def lpqK7Order9Cert0195 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 472,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 3, 3, 0, 0, 0, 0, 0, 0, 3, 1, 3, 1, 1, 1, 1, 1, 1, 3, 3, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 0, 0, 0, 0, 5, 5, 5, 0, 0, 5, 0, 0, 0, 6, 6, 6, 0, 0, 0, 6, 0, 0, 7, 7, 7, 0, 0, 0, 0, 7, 0, 8, 8, 8, 0, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0195_valid : lpqSparseCertificateCheck lpqK7Order9Cert0195 = true := by
  decide +kernel

theorem lpqK7Order9Cert0195_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0195 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0195_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0195.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0195 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0195 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0195 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0195 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0195 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0195 lpqK7Order9Cert0195_semantic_valid) s

theorem lpqK7Order9Cert0195_real_primal_bound (x : Fin lpqK7Order9Cert0195.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0195 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0195 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0195 lpqK7Order9Cert0195_valid x h

def lpqK7Order9Cert0196 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 482,
  edges := [(0, 5), (1, 4), (2, 3), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 1, 2, 3, 3, 4, 0, 4, 3, 1, 3, 2, 3, 3, 4, 4, 0, 1, 3, 3, 2, 3, 3, 3, 3, 1, 0, 2, 2, 1, 2, 2, 3, 1, 3, 2, 0, 2, 1, 2, 2, 1, 3, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 3, 3, 3, 2, 2, 2, 1, 0, 2, 3, 3, 3, 2, 2, 2, 1, 2, 0],
  parents := [0, 4, 3, 6, 6, 0, 5, 6, 6, 5, 1, 3, 6, 1, 6, 4, 6, 6, 5, 4, 2, 2, 6, 6, 3, 6, 6, 5, 4, 3, 3, 6, 6, 3, 6, 6, 5, 4, 3, 6, 4, 6, 4, 6, 6, 5, 4, 3, 6, 6, 5, 5, 6, 6, 5, 4, 3, 6, 6, 6, 6, 6, 6, 5, 4, 3, 6, 6, 6, 7, 7, 6, 5, 4, 3, 6, 6, 6, 8, 6, 8],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (239, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0196_valid : lpqSparseCertificateCheck lpqK7Order9Cert0196 = true := by
  decide +kernel

theorem lpqK7Order9Cert0196_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0196 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0196_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0196.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0196 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0196 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0196 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0196 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0196 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0196 lpqK7Order9Cert0196_semantic_valid) s

theorem lpqK7Order9Cert0196_real_primal_bound (x : Fin lpqK7Order9Cert0196.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0196 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0196 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0196 lpqK7Order9Cert0196_valid x h

def lpqK7Order9Cert0197 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 491,
  edges := [(0, 6), (1, 4), (2, 3), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 1, 3, 3, 4, 0, 5, 4, 1, 2, 3, 3, 3, 3, 5, 0, 1, 4, 3, 2, 4, 4, 2, 4, 1, 0, 3, 2, 1, 3, 3, 3, 1, 4, 3, 0, 1, 2, 2, 2, 2, 2, 3, 2, 1, 0, 1, 1, 1, 1, 3, 2, 1, 2, 1, 0, 2, 2, 3, 3, 4, 3, 2, 1, 2, 0, 2, 3, 3, 4, 3, 2, 1, 2, 2, 0],
  parents := [0, 4, 3, 6, 5, 6, 0, 5, 5, 6, 1, 3, 6, 1, 4, 5, 5, 5, 6, 4, 2, 2, 5, 6, 3, 5, 5, 6, 4, 3, 3, 5, 6, 3, 5, 5, 6, 4, 3, 6, 4, 4, 5, 5, 5, 6, 4, 3, 6, 5, 5, 5, 5, 5, 6, 4, 3, 6, 5, 6, 6, 5, 5, 6, 4, 3, 6, 5, 7, 5, 7, 5, 6, 4, 3, 6, 5, 8, 5, 5, 8],
  demands := [(0, 1), (1, 3), (2, 4), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(217, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0197_valid : lpqSparseCertificateCheck lpqK7Order9Cert0197 = true := by
  decide +kernel

theorem lpqK7Order9Cert0197_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0197 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0197_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0197.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0197 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0197 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0197 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0197 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0197 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0197 lpqK7Order9Cert0197_semantic_valid) s

theorem lpqK7Order9Cert0197_real_primal_bound (x : Fin lpqK7Order9Cert0197.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0197 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0197 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0197 lpqK7Order9Cert0197_valid x h

def lpqK7Order9Cert0198 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 494,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (3, 5), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 3, 2, 5, 1, 4, 5, 5, 6, 0, 3, 4, 1, 5, 2, 3, 3, 3, 3, 0, 1, 2, 2, 1, 2, 2, 2, 4, 1, 0, 3, 1, 2, 3, 3, 5, 1, 2, 3, 0, 4, 1, 2, 2, 1, 5, 2, 1, 4, 0, 3, 4, 4, 4, 2, 1, 2, 1, 3, 0, 1, 1, 5, 3, 2, 3, 2, 4, 1, 0, 2, 5, 3, 2, 3, 2, 4, 1, 2, 0],
  parents := [0, 4, 3, 5, 6, 0, 2, 6, 6, 5, 1, 6, 2, 1, 3, 4, 6, 6, 5, 4, 2, 2, 6, 3, 2, 6, 6, 5, 4, 3, 3, 6, 3, 2, 6, 6, 5, 4, 6, 2, 4, 3, 4, 6, 6, 5, 4, 3, 5, 6, 5, 2, 6, 6, 5, 4, 6, 2, 6, 3, 6, 6, 6, 5, 4, 6, 2, 6, 3, 7, 7, 6, 5, 4, 6, 2, 6, 3, 8, 6, 8],
  demands := [(0, 1), (0, 6), (1, 3), (4, 5), (5, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(233, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0198_valid : lpqSparseCertificateCheck lpqK7Order9Cert0198 = true := by
  decide +kernel

theorem lpqK7Order9Cert0198_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0198 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0198_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0198.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0198 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0198 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0198 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0198 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0198 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0198 lpqK7Order9Cert0198_semantic_valid) s

theorem lpqK7Order9Cert0198_real_primal_bound (x : Fin lpqK7Order9Cert0198.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0198 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0198 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0198 lpqK7Order9Cert0198_valid x h

def lpqK7Order9Cert0199 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 495,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 1, 2, 3, 3, 4, 0, 3, 4, 1, 3, 2, 3, 3, 3, 3, 0, 1, 2, 2, 1, 2, 2, 2, 4, 1, 0, 3, 1, 2, 3, 3, 3, 1, 2, 3, 0, 2, 1, 2, 2, 1, 3, 2, 1, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 1, 3, 3, 2, 3, 2, 2, 1, 0, 2, 3, 3, 2, 3, 2, 2, 1, 2, 0],
  parents := [0, 4, 3, 5, 6, 0, 5, 6, 6, 5, 1, 6, 2, 1, 6, 4, 6, 6, 5, 4, 2, 2, 6, 3, 2, 6, 6, 5, 4, 3, 3, 6, 3, 2, 6, 6, 5, 4, 6, 2, 4, 6, 4, 6, 6, 5, 4, 3, 5, 6, 5, 5, 6, 6, 5, 4, 6, 2, 6, 6, 6, 6, 6, 5, 4, 6, 2, 6, 6, 7, 7, 6, 5, 4, 6, 2, 6, 6, 8, 6, 8],
  demands := [(0, 1), (1, 3)],
  weights := [25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0199_valid : lpqSparseCertificateCheck lpqK7Order9Cert0199 = true := by
  decide +kernel

theorem lpqK7Order9Cert0199_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0199 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0199_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0199.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0199 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0199 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0199 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0199 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0199 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0199 lpqK7Order9Cert0199_semantic_valid) s

theorem lpqK7Order9Cert0199_real_primal_bound (x : Fin lpqK7Order9Cert0199.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0199 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0199 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0199 lpqK7Order9Cert0199_valid x h

def lpqK7Order9Cert0200 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 504,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 3, 1, 3, 3, 4, 0, 3, 2, 2, 1, 3, 3, 3, 3, 3, 0, 3, 1, 2, 2, 4, 4, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 2, 3, 3, 4, 1, 3, 2, 2, 0, 2, 3, 3, 4, 1, 3, 2, 2, 2, 0],
  parents := [0, 5, 4, 6, 6, 3, 0, 3, 3, 6, 1, 4, 5, 5, 1, 3, 3, 3, 6, 5, 2, 5, 2, 4, 4, 3, 3, 6, 5, 4, 3, 5, 3, 3, 3, 3, 6, 5, 4, 5, 4, 4, 4, 3, 3, 6, 5, 4, 5, 5, 5, 3, 3, 3, 6, 5, 4, 6, 6, 3, 6, 3, 3, 6, 5, 4, 7, 5, 3, 3, 7, 3, 6, 5, 4, 8, 5, 3, 3, 3, 8],
  demands := [(0, 1), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0200_valid : lpqSparseCertificateCheck lpqK7Order9Cert0200 = true := by
  decide +kernel

theorem lpqK7Order9Cert0200_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0200 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0200_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0200.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0200 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0200 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0200 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0200 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0200 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0200 lpqK7Order9Cert0200_semantic_valid) s

theorem lpqK7Order9Cert0200_real_primal_bound (x : Fin lpqK7Order9Cert0200.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0200 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0200 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0200 lpqK7Order9Cert0200_valid x h

def lpqK7Order9Cert0201 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 505,
  edges := [(0, 6), (1, 3), (2, 4), (2, 5), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 2, 2, 1, 3, 3, 4, 0, 3, 1, 4, 2, 3, 5, 5, 3, 3, 0, 2, 1, 1, 2, 2, 2, 3, 1, 2, 0, 3, 1, 2, 4, 4, 2, 4, 1, 3, 0, 2, 1, 1, 1, 2, 2, 1, 1, 2, 0, 1, 3, 3, 1, 3, 2, 2, 1, 1, 0, 2, 2, 3, 5, 2, 4, 1, 3, 2, 0, 2, 3, 5, 2, 4, 1, 3, 2, 2, 0],
  parents := [0, 3, 4, 5, 6, 6, 0, 4, 4, 6, 1, 5, 1, 2, 3, 5, 4, 4, 6, 3, 2, 5, 2, 2, 4, 4, 4, 6, 3, 5, 3, 2, 3, 5, 4, 4, 6, 3, 4, 5, 4, 2, 4, 4, 4, 6, 3, 5, 5, 2, 5, 5, 4, 4, 6, 3, 4, 5, 6, 6, 6, 4, 4, 6, 3, 4, 5, 7, 2, 4, 7, 4, 6, 3, 4, 5, 8, 2, 4, 4, 8],
  demands := [(0, 1), (1, 4), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0201_valid : lpqSparseCertificateCheck lpqK7Order9Cert0201 = true := by
  decide +kernel

theorem lpqK7Order9Cert0201_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0201 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0201_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0201.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0201 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0201 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0201 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0201 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0201 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0201 lpqK7Order9Cert0201_semantic_valid) s

theorem lpqK7Order9Cert0201_real_primal_bound (x : Fin lpqK7Order9Cert0201.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0201 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0201 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0201 lpqK7Order9Cert0201_valid x h

def lpqK7Order9Cert0202 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 506,
  edges := [(0, 5), (1, 4), (2, 3), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 1, 2, 3, 3, 4, 0, 3, 2, 1, 3, 2, 3, 3, 3, 3, 0, 1, 2, 2, 1, 2, 2, 2, 2, 1, 0, 1, 1, 2, 3, 3, 3, 1, 2, 1, 0, 2, 1, 2, 2, 1, 3, 2, 1, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 1, 3, 3, 2, 3, 2, 2, 1, 0, 2, 3, 3, 2, 3, 2, 2, 1, 2, 0],
  parents := [0, 4, 3, 5, 3, 0, 5, 6, 6, 5, 1, 3, 4, 1, 3, 4, 6, 6, 5, 4, 2, 2, 3, 3, 2, 6, 6, 5, 4, 3, 3, 3, 3, 2, 6, 6, 5, 4, 3, 4, 4, 3, 4, 6, 6, 5, 4, 3, 5, 3, 5, 5, 6, 6, 5, 4, 6, 2, 6, 6, 6, 6, 6, 5, 4, 6, 2, 6, 6, 7, 7, 6, 5, 4, 6, 2, 6, 6, 8, 6, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0202_valid : lpqSparseCertificateCheck lpqK7Order9Cert0202 = true := by
  decide +kernel

theorem lpqK7Order9Cert0202_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0202 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0202_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0202.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0202 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0202 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0202 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0202 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0202 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0202 lpqK7Order9Cert0202_semantic_valid) s

theorem lpqK7Order9Cert0202_real_primal_bound (x : Fin lpqK7Order9Cert0202.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0202 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0202 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0202 lpqK7Order9Cert0202_valid x h

def lpqK7Order9Cert0203 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 514,
  edges := [(0, 6), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 4, 1, 5, 5, 2, 0, 2, 3, 1, 2, 1, 3, 3, 2, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 1, 2, 2, 2, 3, 1, 3, 2, 0, 1, 2, 2, 2, 4, 2, 2, 1, 1, 0, 3, 1, 1, 1, 1, 1, 2, 2, 3, 0, 4, 4, 5, 3, 3, 2, 2, 1, 4, 0, 2, 5, 3, 3, 2, 2, 1, 4, 2, 0],
  parents := [0, 6, 6, 2, 1, 4, 0, 5, 5, 6, 1, 6, 5, 1, 4, 1, 5, 5, 6, 6, 2, 2, 5, 3, 2, 5, 5, 6, 6, 3, 3, 5, 3, 2, 5, 5, 6, 4, 6, 5, 4, 4, 1, 5, 5, 6, 4, 3, 5, 5, 5, 2, 5, 5, 6, 6, 6, 2, 1, 4, 6, 5, 5, 6, 4, 3, 5, 5, 7, 2, 7, 5, 6, 4, 3, 5, 5, 8, 2, 5, 8],
  demands := [(0, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(223, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0203_valid : lpqSparseCertificateCheck lpqK7Order9Cert0203 = true := by
  decide +kernel

theorem lpqK7Order9Cert0203_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0203 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0203_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0203.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0203 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0203 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0203 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0203 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0203 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0203 lpqK7Order9Cert0203_semantic_valid) s

theorem lpqK7Order9Cert0203_real_primal_bound (x : Fin lpqK7Order9Cert0203.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0203 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0203 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0203 lpqK7Order9Cert0203_valid x h

def lpqK7Order9Cert0204 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 517,
  edges := [(0, 6), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 3, 3, 2, 0, 2, 3, 1, 2, 1, 3, 3, 2, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 1, 2, 2, 2, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 0, 2, 2, 3, 3, 3, 2, 2, 1, 2, 0, 2, 3, 3, 3, 2, 2, 1, 2, 2, 0],
  parents := [0, 6, 6, 2, 1, 6, 0, 5, 5, 6, 1, 6, 5, 1, 4, 1, 5, 5, 6, 6, 2, 2, 5, 3, 2, 5, 5, 6, 6, 3, 3, 5, 3, 2, 5, 5, 6, 4, 6, 5, 4, 4, 1, 5, 5, 6, 4, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 2, 1, 6, 6, 5, 5, 6, 4, 3, 5, 5, 7, 5, 7, 5, 6, 4, 3, 5, 5, 8, 5, 5, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0204_valid : lpqSparseCertificateCheck lpqK7Order9Cert0204 = true := by
  decide +kernel

theorem lpqK7Order9Cert0204_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0204 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0204_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0204.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0204 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0204 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0204 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0204 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0204 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0204 lpqK7Order9Cert0204_semantic_valid) s

theorem lpqK7Order9Cert0204_real_primal_bound (x : Fin lpqK7Order9Cert0204.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0204 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0204 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0204 lpqK7Order9Cert0204_valid x h

def lpqK7Order9Cert0205 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 527,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 7), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 2, 2, 2, 3, 1, 4, 0, 5, 5, 2, 4, 4, 1, 3, 3, 5, 0, 4, 3, 3, 1, 4, 2, 3, 5, 4, 0, 3, 1, 3, 4, 2, 2, 2, 3, 3, 0, 2, 2, 1, 1, 2, 4, 3, 1, 2, 0, 2, 3, 1, 2, 4, 1, 3, 2, 2, 0, 3, 1, 3, 1, 4, 4, 1, 3, 3, 0, 2, 1, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 7, 6, 5, 8, 8, 8, 4, 0, 8, 1, 6, 5, 7, 8, 8, 1, 4, 8, 7, 2, 5, 8, 8, 2, 4, 6, 8, 7, 6, 3, 8, 3, 8, 4, 5, 8, 7, 6, 5, 4, 8, 8, 4, 4, 8, 7, 6, 5, 8, 5, 8, 4, 5, 8, 7, 6, 5, 8, 8, 6, 4, 6, 8, 7, 6, 5, 7, 8, 8, 7, 4, 8, 7, 6, 5, 8, 8, 8, 4, 8],
  demands := [(0, 1), (1, 5), (1, 6), (2, 3), (2, 7), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0205_valid : lpqSparseCertificateCheck lpqK7Order9Cert0205 = true := by
  decide +kernel

theorem lpqK7Order9Cert0205_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0205 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0205_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0205.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0205 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0205 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0205 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0205 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0205 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0205 lpqK7Order9Cert0205_semantic_valid) s

theorem lpqK7Order9Cert0205_real_primal_bound (x : Fin lpqK7Order9Cert0205.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0205 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0205 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0205 lpqK7Order9Cert0205_valid x h

def lpqK7Order9Cert0206 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 530,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 4, 3, 3, 2, 1, 1, 3, 0, 3, 3, 2, 2, 1, 2, 2, 4, 3, 0, 4, 3, 1, 2, 3, 3, 4, 3, 4, 0, 1, 3, 2, 3, 3, 3, 2, 3, 1, 0, 2, 1, 2, 2, 3, 2, 1, 3, 2, 0, 1, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 1, 1, 2, 3, 3, 2, 2, 1, 0, 2, 1, 2, 3, 3, 2, 2, 1, 2, 0],
  parents := [0, 6, 5, 4, 6, 6, 7, 0, 0, 7, 1, 5, 4, 6, 6, 1, 6, 6, 7, 6, 2, 4, 6, 2, 5, 6, 6, 7, 6, 5, 3, 3, 6, 4, 6, 6, 7, 6, 5, 4, 4, 6, 4, 6, 6, 7, 6, 5, 4, 6, 5, 5, 6, 6, 7, 6, 5, 4, 6, 6, 6, 6, 6, 7, 6, 5, 4, 6, 6, 7, 7, 0, 8, 6, 5, 4, 6, 6, 8, 0, 8],
  demands := [(0, 2), (0, 3), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0206_valid : lpqSparseCertificateCheck lpqK7Order9Cert0206 = true := by
  decide +kernel

theorem lpqK7Order9Cert0206_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0206 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0206_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0206.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0206 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0206 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0206 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0206 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0206 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0206 lpqK7Order9Cert0206_semantic_valid) s

theorem lpqK7Order9Cert0206_real_primal_bound (x : Fin lpqK7Order9Cert0206.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0206 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0206 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0206 lpqK7Order9Cert0206_valid x h

def lpqK7Order9Cert0207 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 533,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (5, 6)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 3, 3, 3, 0, 4, 3, 3, 1, 2, 4, 4, 3, 4, 0, 3, 1, 3, 2, 4, 4, 2, 3, 3, 0, 2, 2, 1, 1, 1, 2, 3, 1, 2, 0, 2, 1, 3, 3, 2, 1, 3, 2, 2, 0, 1, 3, 3, 1, 2, 2, 1, 1, 1, 0, 2, 2, 3, 4, 4, 1, 3, 3, 2, 0, 2, 3, 4, 4, 1, 3, 3, 2, 2, 0],
  parents := [0, 5, 4, 6, 6, 6, 0, 3, 3, 6, 1, 4, 6, 6, 1, 5, 3, 3, 6, 5, 2, 6, 2, 6, 4, 3, 3, 6, 5, 4, 3, 6, 6, 3, 3, 3, 6, 5, 4, 6, 4, 6, 4, 3, 3, 6, 5, 4, 6, 6, 5, 5, 3, 3, 6, 5, 4, 6, 6, 6, 6, 3, 3, 6, 5, 4, 7, 6, 6, 3, 7, 3, 6, 5, 4, 8, 6, 6, 3, 3, 8],
  demands := [(1, 2), (1, 7), (1, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (196, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0207_valid : lpqSparseCertificateCheck lpqK7Order9Cert0207 = true := by
  decide +kernel

theorem lpqK7Order9Cert0207_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0207 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0207_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0207.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0207 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0207 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0207 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0207 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0207 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0207 lpqK7Order9Cert0207_semantic_valid) s

theorem lpqK7Order9Cert0207_real_primal_bound (x : Fin lpqK7Order9Cert0207.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0207 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0207 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0207 lpqK7Order9Cert0207_valid x h

def lpqK7Order9Cert0208 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 536,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 7), (4, 8), (5, 8), (6, 7)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 3, 2, 2, 4, 3, 1, 4, 0, 3, 5, 2, 4, 2, 1, 3, 5, 3, 0, 6, 3, 5, 1, 2, 4, 3, 5, 6, 0, 3, 1, 5, 4, 2, 2, 2, 3, 3, 0, 2, 2, 1, 1, 2, 4, 5, 1, 2, 0, 4, 3, 1, 4, 2, 1, 5, 2, 4, 0, 1, 3, 3, 1, 2, 4, 1, 3, 1, 0, 2, 1, 3, 4, 2, 1, 1, 3, 2, 0],
  parents := [0, 7, 6, 5, 8, 8, 7, 4, 0, 8, 1, 6, 5, 7, 8, 7, 1, 4, 8, 7, 2, 5, 7, 8, 2, 6, 4, 8, 7, 6, 3, 8, 3, 7, 4, 5, 8, 7, 6, 5, 4, 8, 7, 4, 4, 8, 7, 6, 5, 8, 5, 7, 4, 5, 8, 7, 6, 5, 7, 8, 6, 6, 4, 8, 7, 6, 5, 7, 8, 7, 7, 4, 8, 7, 6, 5, 8, 8, 7, 4, 8],
  demands := [(0, 1), (0, 6), (1, 5), (2, 3), (2, 8), (3, 7), (5, 6)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0208_valid : lpqSparseCertificateCheck lpqK7Order9Cert0208 = true := by
  decide +kernel

theorem lpqK7Order9Cert0208_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0208 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0208_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0208.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0208 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0208 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0208 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0208 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0208 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0208 lpqK7Order9Cert0208_semantic_valid) s

theorem lpqK7Order9Cert0208_real_primal_bound (x : Fin lpqK7Order9Cert0208.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0208 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0208 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0208 lpqK7Order9Cert0208_valid x h

def lpqK7Order9Cert0209 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 537,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 2, 2, 2, 3, 1, 4, 0, 3, 5, 2, 4, 2, 1, 3, 3, 3, 0, 4, 3, 3, 1, 2, 2, 3, 5, 4, 0, 3, 1, 3, 4, 2, 2, 2, 3, 3, 0, 2, 2, 1, 1, 2, 4, 3, 1, 2, 0, 2, 3, 1, 2, 2, 1, 3, 2, 2, 0, 1, 1, 3, 1, 2, 4, 1, 3, 1, 0, 2, 1, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 7, 6, 5, 8, 8, 8, 4, 0, 8, 1, 6, 5, 7, 8, 7, 1, 4, 8, 7, 2, 5, 7, 8, 2, 6, 6, 8, 7, 6, 3, 8, 3, 8, 4, 5, 8, 7, 6, 5, 4, 8, 7, 4, 4, 8, 7, 6, 5, 8, 5, 8, 4, 5, 8, 7, 6, 5, 7, 8, 6, 6, 6, 8, 7, 6, 5, 7, 8, 7, 7, 4, 8, 7, 6, 5, 8, 8, 8, 4, 8],
  demands := [(0, 1), (1, 5), (2, 3), (3, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0209_valid : lpqSparseCertificateCheck lpqK7Order9Cert0209 = true := by
  decide +kernel

theorem lpqK7Order9Cert0209_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0209 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0209_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0209.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0209 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0209 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0209 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0209 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0209 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0209 lpqK7Order9Cert0209_semantic_valid) s

theorem lpqK7Order9Cert0209_real_primal_bound (x : Fin lpqK7Order9Cert0209.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0209 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0209 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0209 lpqK7Order9Cert0209_valid x h

def lpqK7Order9Cert0210 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 539,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 7), (3, 8), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 5, 3, 3, 2, 4, 1, 2, 2, 5, 0, 6, 2, 5, 1, 4, 3, 3, 3, 6, 0, 4, 1, 5, 2, 3, 3, 3, 2, 4, 0, 3, 1, 2, 1, 1, 2, 5, 1, 3, 0, 4, 1, 2, 2, 4, 1, 5, 1, 4, 0, 3, 2, 2, 1, 4, 2, 2, 1, 3, 0, 1, 1, 2, 3, 3, 1, 2, 2, 1, 0, 2, 2, 3, 3, 1, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 7, 6, 3, 0, 6, 6, 6, 1, 4, 5, 6, 1, 7, 3, 3, 6, 5, 2, 7, 2, 3, 4, 6, 6, 6, 5, 4, 3, 6, 3, 7, 3, 3, 6, 5, 4, 7, 4, 3, 4, 6, 6, 6, 5, 4, 5, 6, 5, 7, 3, 3, 6, 5, 4, 7, 6, 3, 6, 6, 6, 6, 5, 4, 7, 6, 3, 7, 7, 3, 6, 5, 4, 8, 6, 3, 8, 3, 8],
  demands := [(0, 5), (1, 2), (1, 6), (2, 3), (4, 5)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0210_valid : lpqSparseCertificateCheck lpqK7Order9Cert0210 = true := by
  decide +kernel

theorem lpqK7Order9Cert0210_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0210 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0210_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0210.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0210 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0210 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0210 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0210 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0210 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0210 lpqK7Order9Cert0210_semantic_valid) s

theorem lpqK7Order9Cert0210_real_primal_bound (x : Fin lpqK7Order9Cert0210.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0210 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0210 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0210 lpqK7Order9Cert0210_valid x h

def lpqK7Order9Cert0211 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 540,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 4, 2, 3, 1, 2, 3, 3, 3, 4, 0, 4, 1, 3, 2, 3, 3, 3, 2, 4, 0, 3, 1, 2, 1, 1, 2, 3, 1, 3, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 3, 3, 1, 2, 2, 1, 0, 2, 2, 3, 3, 1, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 5, 6, 6, 0, 6, 6, 6, 1, 4, 5, 6, 1, 5, 3, 3, 6, 5, 2, 5, 2, 6, 4, 6, 6, 6, 5, 4, 3, 6, 3, 5, 3, 3, 6, 5, 4, 5, 4, 6, 4, 6, 6, 6, 5, 4, 5, 6, 5, 5, 3, 3, 6, 5, 4, 5, 6, 6, 6, 6, 6, 6, 5, 4, 7, 6, 3, 7, 7, 3, 6, 5, 4, 8, 6, 3, 8, 3, 8],
  demands := [(1, 2), (2, 3)],
  weights := [25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0211_valid : lpqSparseCertificateCheck lpqK7Order9Cert0211 = true := by
  decide +kernel

theorem lpqK7Order9Cert0211_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0211 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0211_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0211.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0211 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0211 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0211 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0211 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0211 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0211 lpqK7Order9Cert0211_semantic_valid) s

theorem lpqK7Order9Cert0211_real_primal_bound (x : Fin lpqK7Order9Cert0211.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0211 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0211 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0211 lpqK7Order9Cert0211_valid x h

def lpqK7Order9Cert0212 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 544,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 3, 2, 1, 5, 5, 3, 0, 5, 3, 4, 1, 2, 6, 6, 4, 5, 0, 2, 1, 4, 3, 1, 1, 2, 3, 2, 0, 1, 2, 1, 3, 3, 3, 4, 1, 1, 0, 3, 2, 2, 2, 2, 1, 4, 2, 3, 0, 1, 5, 5, 1, 2, 3, 1, 2, 1, 0, 4, 4, 5, 6, 1, 3, 2, 5, 4, 0, 2, 5, 6, 1, 3, 2, 5, 4, 2, 0],
  parents := [0, 5, 4, 6, 3, 6, 0, 2, 2, 6, 1, 4, 6, 3, 1, 5, 2, 2, 6, 5, 2, 4, 2, 6, 3, 2, 2, 6, 5, 4, 3, 3, 6, 3, 2, 2, 6, 5, 4, 4, 4, 6, 3, 2, 2, 6, 5, 4, 6, 3, 5, 5, 2, 2, 6, 5, 4, 6, 3, 6, 6, 2, 2, 6, 5, 7, 4, 2, 6, 3, 7, 2, 6, 5, 8, 4, 2, 6, 3, 2, 8],
  demands := [(0, 2), (1, 4), (1, 7), (1, 8), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(202, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0212_valid : lpqSparseCertificateCheck lpqK7Order9Cert0212 = true := by
  decide +kernel

theorem lpqK7Order9Cert0212_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0212 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0212_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0212.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0212 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0212 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0212 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0212 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0212 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0212 lpqK7Order9Cert0212_semantic_valid) s

theorem lpqK7Order9Cert0212_real_primal_bound (x : Fin lpqK7Order9Cert0212.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0212 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0212 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0212 lpqK7Order9Cert0212_valid x h

def lpqK7Order9Cert0213 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 549,
  edges := [(0, 6), (1, 4), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 3, 3, 3, 0, 3, 4, 1, 3, 2, 4, 4, 2, 3, 0, 1, 2, 2, 1, 3, 3, 3, 4, 1, 0, 3, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 3, 3, 2, 3, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 3, 4, 3, 2, 3, 1, 2, 0, 2, 3, 4, 3, 2, 3, 1, 2, 2, 0],
  parents := [0, 4, 6, 2, 6, 6, 0, 5, 5, 6, 1, 6, 2, 1, 6, 4, 5, 5, 6, 4, 2, 2, 6, 3, 2, 5, 5, 6, 4, 3, 3, 6, 3, 2, 5, 5, 6, 4, 6, 2, 4, 6, 4, 5, 5, 6, 4, 3, 5, 6, 5, 5, 5, 5, 6, 4, 6, 2, 6, 6, 6, 5, 5, 6, 4, 3, 5, 6, 7, 5, 7, 5, 6, 4, 3, 5, 6, 8, 5, 5, 8],
  demands := [(1, 3), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0213_valid : lpqSparseCertificateCheck lpqK7Order9Cert0213 = true := by
  decide +kernel

theorem lpqK7Order9Cert0213_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0213 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0213_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0213.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0213 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0213 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0213 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0213 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0213 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0213 lpqK7Order9Cert0213_semantic_valid) s

theorem lpqK7Order9Cert0213_real_primal_bound (x : Fin lpqK7Order9Cert0213.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0213 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0213 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0213 lpqK7Order9Cert0213_valid x h

def lpqK7Order9Cert0214 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 551,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 2, 2, 2, 3, 1, 4, 0, 3, 3, 2, 2, 2, 1, 3, 3, 3, 0, 4, 3, 3, 1, 2, 2, 3, 3, 4, 0, 3, 1, 3, 2, 2, 2, 2, 3, 3, 0, 2, 2, 1, 1, 2, 2, 3, 1, 2, 0, 2, 1, 1, 2, 2, 1, 3, 2, 2, 0, 1, 1, 3, 1, 2, 2, 1, 1, 1, 0, 2, 1, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 7, 6, 5, 8, 8, 8, 4, 0, 8, 1, 6, 5, 7, 7, 7, 1, 4, 8, 7, 2, 5, 7, 7, 2, 6, 6, 8, 7, 6, 3, 7, 3, 7, 5, 5, 8, 7, 6, 5, 4, 7, 7, 4, 4, 8, 7, 6, 5, 7, 5, 7, 5, 5, 8, 7, 6, 5, 7, 7, 6, 6, 6, 8, 7, 6, 5, 7, 7, 7, 7, 4, 8, 7, 6, 5, 8, 8, 8, 4, 8],
  demands := [(0, 1), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0214_valid : lpqSparseCertificateCheck lpqK7Order9Cert0214 = true := by
  decide +kernel

theorem lpqK7Order9Cert0214_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0214 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0214_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0214.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0214 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0214 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0214 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0214 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0214 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0214 lpqK7Order9Cert0214_semantic_valid) s

theorem lpqK7Order9Cert0214_real_primal_bound (x : Fin lpqK7Order9Cert0214.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0214 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0214 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0214 lpqK7Order9Cert0214_valid x h

def lpqK7Order9Cert0215 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 552,
  edges := [(0, 6), (1, 5), (2, 4), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 4, 2, 3, 1, 2, 3, 3, 3, 4, 0, 2, 1, 3, 2, 3, 3, 3, 2, 2, 0, 1, 1, 2, 1, 1, 2, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 3, 3, 1, 2, 2, 1, 0, 2, 2, 3, 3, 1, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 4, 6, 6, 0, 6, 6, 6, 1, 4, 5, 3, 1, 5, 3, 3, 6, 5, 2, 4, 2, 3, 4, 3, 3, 6, 5, 4, 3, 3, 3, 4, 3, 3, 6, 5, 4, 4, 4, 3, 4, 3, 3, 6, 5, 4, 5, 3, 5, 5, 3, 3, 6, 5, 4, 4, 6, 6, 6, 6, 6, 6, 5, 4, 7, 3, 3, 7, 7, 3, 6, 5, 4, 8, 3, 3, 8, 3, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0215_valid : lpqSparseCertificateCheck lpqK7Order9Cert0215 = true := by
  decide +kernel

theorem lpqK7Order9Cert0215_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0215 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0215_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0215.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0215 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0215 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0215 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0215 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0215 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0215 lpqK7Order9Cert0215_semantic_valid) s

theorem lpqK7Order9Cert0215_real_primal_bound (x : Fin lpqK7Order9Cert0215.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0215 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0215 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0215 lpqK7Order9Cert0215_valid x h

def lpqK7Order9Cert0216 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 559,
  edges := [(0, 5), (1, 4), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 1, 2, 5, 5, 4, 0, 4, 3, 1, 3, 2, 5, 5, 4, 4, 0, 1, 3, 3, 2, 1, 1, 3, 3, 1, 0, 2, 2, 1, 2, 2, 3, 1, 3, 2, 0, 2, 1, 4, 4, 1, 3, 3, 2, 2, 0, 1, 4, 4, 2, 2, 2, 1, 1, 1, 0, 3, 3, 5, 5, 1, 2, 4, 4, 3, 0, 2, 5, 5, 1, 2, 4, 4, 3, 2, 0],
  parents := [0, 4, 3, 6, 6, 0, 5, 2, 2, 5, 1, 3, 6, 1, 6, 4, 2, 2, 5, 4, 2, 2, 6, 6, 3, 2, 2, 5, 4, 3, 3, 6, 6, 3, 2, 2, 5, 4, 3, 6, 4, 6, 4, 2, 2, 5, 4, 3, 6, 6, 5, 5, 2, 2, 5, 4, 3, 6, 6, 6, 6, 2, 2, 5, 4, 7, 2, 6, 6, 3, 7, 2, 5, 4, 8, 2, 6, 6, 3, 2, 8],
  demands := [(0, 1), (0, 2), (1, 2), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (2 : ℚ))), (194, ((25 : ℚ) / (2 : ℚ))), (239, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0216_valid : lpqSparseCertificateCheck lpqK7Order9Cert0216 = true := by
  decide +kernel

theorem lpqK7Order9Cert0216_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0216 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0216_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0216.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0216 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0216 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0216 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0216 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0216 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0216 lpqK7Order9Cert0216_semantic_valid) s

theorem lpqK7Order9Cert0216_real_primal_bound (x : Fin lpqK7Order9Cert0216.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0216 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0216 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0216 lpqK7Order9Cert0216_valid x h

def lpqK7Order9Cert0217 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 561,
  edges := [(0, 5), (1, 4), (2, 3), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 4, 3, 1, 2, 3, 3, 4, 0, 5, 4, 1, 3, 2, 3, 3, 5, 5, 0, 1, 4, 4, 3, 2, 2, 4, 4, 1, 0, 3, 3, 2, 1, 1, 3, 1, 4, 3, 0, 2, 1, 2, 2, 1, 3, 4, 3, 2, 0, 1, 2, 2, 2, 2, 3, 2, 1, 1, 0, 1, 1, 3, 3, 2, 1, 2, 2, 1, 0, 2, 3, 3, 2, 1, 2, 2, 1, 2, 0],
  parents := [0, 4, 3, 7, 6, 0, 5, 6, 6, 5, 1, 3, 7, 1, 6, 4, 6, 6, 5, 4, 2, 2, 6, 6, 7, 3, 3, 5, 4, 3, 3, 6, 6, 7, 3, 3, 5, 4, 3, 7, 4, 6, 4, 6, 6, 5, 4, 3, 7, 6, 5, 5, 6, 6, 5, 4, 3, 7, 6, 6, 6, 6, 6, 5, 4, 3, 7, 6, 6, 7, 7, 3, 5, 4, 3, 8, 6, 6, 8, 3, 8],
  demands := [(0, 1), (0, 3), (1, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ))), (239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0217_valid : lpqSparseCertificateCheck lpqK7Order9Cert0217 = true := by
  decide +kernel

theorem lpqK7Order9Cert0217_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0217 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0217_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0217.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0217 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0217 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0217 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0217 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0217 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0217 lpqK7Order9Cert0217_semantic_valid) s

theorem lpqK7Order9Cert0217_real_primal_bound (x : Fin lpqK7Order9Cert0217.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0217 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0217 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0217 lpqK7Order9Cert0217_valid x h

def lpqK7Order9Cert0218 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 564,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 2, 1, 1, 1, 4, 0, 4, 3, 1, 2, 3, 3, 3, 4, 4, 0, 1, 3, 2, 3, 3, 3, 3, 3, 1, 0, 2, 1, 2, 2, 2, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 3, 3, 2, 2, 1, 0, 2, 2, 1, 3, 3, 2, 2, 1, 2, 0, 2, 1, 3, 3, 2, 2, 1, 2, 2, 0],
  parents := [0, 4, 3, 5, 5, 6, 0, 0, 0, 6, 1, 3, 5, 1, 4, 5, 5, 5, 6, 4, 2, 2, 5, 3, 5, 5, 5, 6, 4, 3, 3, 5, 3, 5, 5, 5, 6, 4, 3, 5, 4, 4, 5, 5, 5, 6, 4, 3, 5, 5, 5, 5, 5, 5, 6, 4, 3, 5, 5, 6, 6, 0, 0, 7, 4, 3, 5, 5, 7, 0, 7, 0, 8, 4, 3, 5, 5, 8, 0, 0, 8],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0218_valid : lpqSparseCertificateCheck lpqK7Order9Cert0218 = true := by
  decide +kernel

theorem lpqK7Order9Cert0218_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0218 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0218_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0218.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0218 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0218 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0218 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0218 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0218 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0218 lpqK7Order9Cert0218_semantic_valid) s

theorem lpqK7Order9Cert0218_real_primal_bound (x : Fin lpqK7Order9Cert0218.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0218 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0218 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0218 lpqK7Order9Cert0218_valid x h

def lpqK7Order9Cert0219 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 565,
  edges := [(0, 6), (1, 5), (2, 3), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 2, 1, 3, 3, 3, 0, 5, 4, 3, 1, 2, 2, 2, 4, 5, 0, 1, 2, 4, 3, 3, 3, 3, 4, 1, 0, 1, 3, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 1, 4, 3, 2, 0, 1, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 2, 3, 2, 3, 2, 1, 1, 2, 0, 2, 3, 2, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 5, 3, 4, 6, 6, 0, 4, 4, 6, 1, 3, 4, 6, 1, 5, 5, 5, 6, 5, 2, 2, 3, 6, 4, 4, 4, 6, 5, 3, 3, 3, 6, 4, 4, 4, 6, 5, 3, 4, 4, 6, 4, 4, 4, 6, 5, 3, 4, 6, 5, 5, 5, 5, 6, 5, 3, 4, 6, 6, 6, 4, 4, 6, 5, 3, 4, 7, 7, 4, 7, 4, 6, 5, 3, 4, 8, 8, 4, 4, 8],
  demands := [(0, 2), (1, 3), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0219_valid : lpqSparseCertificateCheck lpqK7Order9Cert0219 = true := by
  decide +kernel

theorem lpqK7Order9Cert0219_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0219 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0219_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0219.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0219 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0219 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0219 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0219 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0219 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0219 lpqK7Order9Cert0219_semantic_valid) s

theorem lpqK7Order9Cert0219_real_primal_bound (x : Fin lpqK7Order9Cert0219.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0219 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0219 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0219 lpqK7Order9Cert0219_valid x h

def lpqK7Order9Cert0220 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 567,
  edges := [(0, 5), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 2, 1, 5, 3, 3, 3, 2, 4, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 1, 3, 1, 1, 1, 5, 1, 3, 1, 0, 4, 2, 2, 2, 1, 5, 1, 3, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 5, 6, 3, 0, 2, 2, 2, 5, 1, 6, 4, 1, 2, 3, 3, 3, 5, 4, 2, 6, 3, 2, 2, 2, 2, 5, 4, 6, 3, 3, 2, 3, 3, 3, 5, 4, 6, 4, 4, 2, 3, 3, 3, 5, 4, 5, 6, 3, 5, 2, 2, 2, 5, 4, 6, 6, 3, 2, 6, 2, 2, 5, 4, 7, 7, 3, 2, 2, 7, 2, 5, 4, 8, 8, 3, 2, 2, 2, 8],
  demands := [(0, 1), (0, 3), (1, 2), (4, 5)],
  weights := [49, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ))), (239, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0220_valid : lpqSparseCertificateCheck lpqK7Order9Cert0220 = true := by
  decide +kernel

theorem lpqK7Order9Cert0220_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0220 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0220_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0220.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0220 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0220 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0220 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0220 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0220 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0220 lpqK7Order9Cert0220_semantic_valid) s

theorem lpqK7Order9Cert0220_real_primal_bound (x : Fin lpqK7Order9Cert0220.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0220 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0220 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0220 lpqK7Order9Cert0220_valid x h

def lpqK7Order9Cert0221 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 568,
  edges := [(0, 5), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 2, 1, 3, 3, 3, 4, 0, 4, 1, 2, 3, 3, 3, 3, 2, 4, 0, 3, 2, 1, 1, 1, 1, 3, 1, 3, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 3, 1, 2, 1, 0, 2, 2, 2, 3, 3, 1, 2, 1, 2, 0, 2, 2, 3, 3, 1, 2, 1, 2, 2, 0, 2, 3, 3, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 3, 5, 4, 5, 0, 2, 2, 2, 5, 1, 5, 1, 3, 4, 4, 4, 4, 5, 3, 2, 4, 5, 2, 2, 2, 2, 5, 3, 5, 3, 3, 4, 4, 4, 4, 5, 3, 5, 4, 4, 4, 4, 4, 4, 5, 3, 5, 4, 5, 5, 2, 2, 2, 5, 3, 6, 4, 6, 2, 6, 2, 2, 5, 3, 7, 4, 7, 2, 2, 7, 2, 5, 3, 8, 4, 8, 2, 2, 2, 8],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0221_valid : lpqSparseCertificateCheck lpqK7Order9Cert0221 = true := by
  decide +kernel

theorem lpqK7Order9Cert0221_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0221 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0221_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0221.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0221 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0221 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0221 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0221 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0221 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0221 lpqK7Order9Cert0221_semantic_valid) s

theorem lpqK7Order9Cert0221_real_primal_bound (x : Fin lpqK7Order9Cert0221.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0221 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0221 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0221 lpqK7Order9Cert0221_valid x h

def lpqK7Order9Cert0222 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 572,
  edges := [(0, 3), (1, 2), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 2, 2, 3, 3, 3, 4, 0, 1, 3, 2, 2, 3, 3, 3, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2, 1, 1, 2, 0, 1, 1, 1, 3, 3, 2, 2, 1, 1, 0, 2, 2, 3, 3, 2, 2, 1, 1, 2, 0, 2, 3, 3, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 2, 4, 0, 3, 3, 4, 4, 4, 3, 1, 1, 4, 2, 2, 4, 4, 4, 3, 2, 2, 4, 2, 2, 4, 4, 4, 3, 2, 4, 3, 3, 3, 4, 4, 4, 3, 2, 4, 4, 4, 2, 4, 4, 4, 3, 2, 5, 5, 2, 5, 5, 5, 5, 3, 2, 4, 4, 6, 6, 6, 4, 4, 3, 2, 4, 4, 7, 7, 4, 7, 4, 3, 2, 4, 4, 8, 8, 4, 4, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0222_valid : lpqSparseCertificateCheck lpqK7Order9Cert0222 = true := by
  decide +kernel

theorem lpqK7Order9Cert0222_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0222 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0222_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0222.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0222 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0222 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0222 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0222 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0222 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0222 lpqK7Order9Cert0222_semantic_valid) s

theorem lpqK7Order9Cert0222_real_primal_bound (x : Fin lpqK7Order9Cert0222.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0222 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0222 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0222 lpqK7Order9Cert0222_valid x h

def lpqK7Order9Cert0223 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 579,
  edges := [(0, 6), (1, 3), (2, 5), (2, 6), (3, 5), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 4, 2, 3, 1, 3, 3, 5, 0, 3, 1, 3, 2, 4, 4, 4, 2, 3, 0, 2, 2, 1, 1, 3, 3, 4, 1, 2, 0, 2, 1, 3, 3, 3, 2, 3, 2, 2, 0, 1, 1, 1, 1, 3, 2, 1, 1, 1, 0, 2, 2, 2, 1, 4, 1, 3, 1, 2, 0, 2, 2, 3, 4, 3, 3, 1, 2, 2, 0, 2, 3, 4, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 3, 6, 5, 6, 2, 0, 4, 4, 6, 1, 5, 1, 5, 3, 2, 4, 4, 6, 3, 2, 5, 5, 2, 2, 4, 4, 6, 3, 5, 3, 5, 3, 2, 4, 4, 6, 3, 5, 5, 4, 4, 4, 4, 4, 6, 3, 5, 5, 5, 5, 2, 4, 4, 6, 3, 6, 5, 6, 2, 6, 4, 4, 6, 3, 5, 5, 7, 4, 4, 7, 4, 6, 3, 5, 5, 8, 4, 4, 4, 8],
  demands := [(0, 3), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0223_valid : lpqSparseCertificateCheck lpqK7Order9Cert0223 = true := by
  decide +kernel

theorem lpqK7Order9Cert0223_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0223 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0223_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0223.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0223 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0223 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0223 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0223 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0223 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0223 lpqK7Order9Cert0223_semantic_valid) s

theorem lpqK7Order9Cert0223_real_primal_bound (x : Fin lpqK7Order9Cert0223.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0223 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0223 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0223 lpqK7Order9Cert0223_valid x h

def lpqK7Order9Cert0224 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 580,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 6), (3, 4), (3, 5)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 4, 3, 5, 1, 7, 7, 6, 0, 4, 2, 3, 1, 5, 1, 1, 2, 4, 0, 2, 1, 3, 1, 5, 5, 4, 2, 2, 0, 1, 1, 3, 3, 3, 3, 3, 1, 1, 0, 2, 2, 4, 4, 5, 1, 3, 1, 2, 0, 4, 2, 2, 1, 5, 1, 3, 2, 4, 0, 6, 6, 7, 1, 5, 3, 4, 2, 6, 0, 2, 7, 1, 5, 3, 4, 2, 6, 2, 0],
  parents := [0, 5, 6, 4, 2, 3, 0, 1, 1, 6, 1, 4, 5, 3, 1, 2, 1, 1, 6, 5, 2, 4, 2, 3, 2, 1, 1, 6, 5, 4, 3, 3, 3, 2, 1, 1, 6, 5, 4, 4, 4, 3, 2, 1, 1, 6, 5, 4, 5, 3, 5, 2, 1, 1, 6, 5, 6, 4, 2, 3, 6, 1, 1, 6, 7, 4, 5, 3, 1, 2, 7, 1, 6, 8, 4, 5, 3, 1, 2, 1, 8],
  demands := [(0, 1), (0, 3), (1, 2), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  weights := [49, 25, 25, 25, 25, 25, 49, 49],
  dualCuts := [(213, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0224_valid : lpqSparseCertificateCheck lpqK7Order9Cert0224 = true := by
  decide +kernel

theorem lpqK7Order9Cert0224_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0224 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0224_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0224.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0224 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0224 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0224 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0224 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0224 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0224 lpqK7Order9Cert0224_semantic_valid) s

theorem lpqK7Order9Cert0224_real_primal_bound (x : Fin lpqK7Order9Cert0224.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0224 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0224 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0224 lpqK7Order9Cert0224_valid x h

def lpqK7Order9Cert0225 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 581,
  edges := [(0, 6), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 2, 1, 3, 3, 2, 0, 3, 2, 1, 2, 1, 3, 3, 3, 3, 0, 1, 2, 1, 2, 2, 2, 4, 2, 1, 0, 1, 2, 3, 3, 3, 3, 1, 2, 1, 0, 3, 2, 4, 4, 2, 2, 1, 2, 3, 0, 1, 1, 1, 1, 1, 2, 3, 2, 1, 0, 2, 2, 3, 3, 2, 3, 4, 1, 2, 0, 2, 3, 3, 2, 3, 4, 1, 2, 2, 0],
  parents := [0, 6, 5, 4, 1, 6, 0, 5, 5, 6, 1, 3, 4, 1, 6, 1, 5, 5, 6, 4, 2, 2, 3, 2, 5, 5, 5, 6, 4, 3, 3, 3, 2, 5, 5, 5, 6, 4, 3, 4, 4, 6, 1, 5, 5, 6, 6, 5, 2, 3, 5, 5, 5, 5, 6, 6, 5, 4, 1, 6, 6, 5, 5, 6, 6, 5, 2, 3, 7, 5, 7, 5, 6, 6, 5, 2, 3, 8, 5, 5, 8],
  demands := [(0, 3), (4, 7), (4, 8)],
  weights := [25, 25, 25],
  dualCuts := [(214, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0225_valid : lpqSparseCertificateCheck lpqK7Order9Cert0225 = true := by
  decide +kernel

theorem lpqK7Order9Cert0225_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0225 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0225_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0225.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0225 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0225 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0225 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0225 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0225 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0225 lpqK7Order9Cert0225_semantic_valid) s

theorem lpqK7Order9Cert0225_real_primal_bound (x : Fin lpqK7Order9Cert0225.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0225 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0225 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0225 lpqK7Order9Cert0225_valid x h

def lpqK7Order9Cert0226 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 582,
  edges := [(0, 4), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 5, 1, 4, 3, 5, 5, 2, 0, 2, 3, 1, 2, 1, 3, 3, 4, 2, 0, 1, 3, 2, 1, 3, 3, 5, 3, 1, 0, 4, 1, 2, 2, 2, 1, 1, 3, 4, 0, 3, 2, 4, 4, 4, 2, 2, 1, 3, 0, 1, 1, 1, 3, 1, 1, 2, 2, 1, 0, 2, 2, 5, 3, 3, 2, 4, 1, 2, 0, 2, 5, 3, 3, 2, 4, 1, 2, 2, 0],
  parents := [0, 4, 6, 2, 0, 6, 1, 5, 5, 4, 1, 6, 2, 1, 6, 1, 5, 5, 4, 6, 2, 2, 1, 3, 2, 5, 5, 4, 6, 3, 3, 1, 3, 2, 5, 5, 4, 4, 6, 2, 4, 6, 1, 5, 5, 4, 6, 3, 5, 1, 5, 5, 5, 5, 4, 6, 6, 2, 1, 6, 6, 5, 5, 4, 6, 3, 5, 1, 7, 5, 7, 5, 4, 6, 3, 5, 1, 8, 5, 5, 8],
  demands := [(0, 2), (0, 5), (3, 4), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(246, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0226_valid : lpqSparseCertificateCheck lpqK7Order9Cert0226 = true := by
  decide +kernel

theorem lpqK7Order9Cert0226_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0226 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0226_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0226.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0226 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0226 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0226 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0226 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0226 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0226 lpqK7Order9Cert0226_semantic_valid) s

theorem lpqK7Order9Cert0226_real_primal_bound (x : Fin lpqK7Order9Cert0226.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0226 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0226 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0226 lpqK7Order9Cert0226_valid x h

def lpqK7Order9Cert0227 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 583,
  edges := [(0, 5), (1, 4), (1, 5), (2, 3), (2, 6), (3, 4), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 1, 2, 3, 3, 2, 0, 3, 2, 1, 1, 2, 3, 3, 3, 3, 0, 1, 2, 2, 1, 2, 2, 4, 2, 1, 0, 1, 3, 2, 3, 3, 3, 1, 2, 1, 0, 2, 1, 2, 2, 1, 1, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 1, 3, 3, 2, 3, 2, 2, 1, 0, 2, 3, 3, 2, 3, 2, 2, 1, 2, 0],
  parents := [0, 5, 6, 4, 1, 0, 5, 6, 6, 5, 1, 3, 4, 1, 1, 4, 6, 6, 5, 4, 2, 2, 3, 6, 2, 6, 6, 5, 4, 3, 3, 3, 6, 2, 6, 6, 5, 4, 3, 4, 4, 1, 4, 6, 6, 5, 5, 6, 4, 1, 5, 5, 6, 6, 5, 4, 6, 2, 6, 6, 6, 6, 6, 5, 4, 6, 2, 6, 6, 7, 7, 6, 5, 4, 6, 2, 6, 6, 8, 6, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0227_valid : lpqSparseCertificateCheck lpqK7Order9Cert0227 = true := by
  decide +kernel

theorem lpqK7Order9Cert0227_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0227 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0227_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0227.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0227 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0227 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0227 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0227 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0227 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0227 lpqK7Order9Cert0227_semantic_valid) s

theorem lpqK7Order9Cert0227_real_primal_bound (x : Fin lpqK7Order9Cert0227.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0227 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0227 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0227 lpqK7Order9Cert0227_valid x h

def lpqK7Order9Cert0228 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 594,
  edges := [(0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 2, 3, 1, 5, 5, 2, 0, 3, 2, 2, 1, 1, 3, 3, 3, 3, 0, 1, 1, 2, 2, 2, 2, 4, 2, 1, 0, 2, 1, 3, 1, 1, 2, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 1, 1, 2, 3, 1, 2, 0, 4, 4, 5, 3, 2, 1, 3, 2, 4, 0, 2, 5, 3, 2, 1, 3, 2, 4, 2, 0],
  parents := [0, 6, 4, 5, 6, 1, 0, 3, 3, 6, 1, 3, 5, 5, 1, 1, 3, 3, 6, 5, 2, 2, 2, 3, 4, 3, 3, 6, 5, 3, 3, 2, 3, 4, 3, 3, 6, 5, 4, 2, 4, 4, 4, 3, 3, 6, 5, 3, 5, 5, 5, 1, 3, 3, 6, 6, 4, 5, 6, 1, 6, 3, 3, 6, 5, 3, 7, 2, 3, 4, 7, 3, 6, 5, 3, 8, 2, 3, 4, 3, 8],
  demands := [(0, 3), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(223, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0228_valid : lpqSparseCertificateCheck lpqK7Order9Cert0228 = true := by
  decide +kernel

theorem lpqK7Order9Cert0228_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0228 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0228_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0228.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0228 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0228 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0228 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0228 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0228 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0228 lpqK7Order9Cert0228_semantic_valid) s

theorem lpqK7Order9Cert0228_real_primal_bound (x : Fin lpqK7Order9Cert0228.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0228 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0228 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0228 lpqK7Order9Cert0228_valid x h

def lpqK7Order9Cert0229 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 595,
  edges := [(0, 6), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 2, 1, 3, 3, 2, 0, 3, 2, 1, 2, 1, 3, 3, 3, 3, 0, 1, 2, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 1, 3, 3, 3, 1, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 0, 2, 2, 3, 3, 2, 3, 2, 1, 2, 0, 2, 3, 3, 2, 3, 2, 1, 2, 2, 0],
  parents := [0, 6, 3, 6, 1, 6, 0, 5, 5, 6, 1, 3, 4, 1, 4, 1, 5, 5, 6, 4, 2, 2, 3, 2, 3, 5, 5, 6, 4, 3, 3, 3, 2, 3, 5, 5, 6, 4, 3, 4, 4, 4, 1, 5, 5, 6, 4, 5, 2, 5, 5, 5, 5, 5, 6, 6, 3, 6, 1, 6, 6, 5, 5, 6, 4, 5, 2, 5, 7, 5, 7, 5, 6, 4, 5, 2, 5, 8, 5, 5, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0229_valid : lpqSparseCertificateCheck lpqK7Order9Cert0229 = true := by
  decide +kernel

theorem lpqK7Order9Cert0229_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0229 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0229_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0229.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0229 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0229 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0229 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0229 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0229 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0229 lpqK7Order9Cert0229_semantic_valid) s

theorem lpqK7Order9Cert0229_real_primal_bound (x : Fin lpqK7Order9Cert0229.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0229 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0229 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0229 lpqK7Order9Cert0229_valid x h

def lpqK7Order9Cert0230 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 606,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6)],
  sideColors := [0, 0, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 2, 2, 3, 4, 3, 1, 4, 0, 7, 2, 4, 5, 6, 1, 3, 5, 7, 0, 5, 3, 2, 1, 6, 4, 2, 2, 5, 0, 2, 3, 4, 1, 1, 2, 4, 3, 2, 0, 1, 2, 3, 1, 3, 5, 2, 3, 1, 0, 1, 4, 2, 4, 6, 1, 4, 2, 1, 0, 5, 3, 3, 1, 6, 1, 3, 4, 5, 0, 2, 1, 3, 4, 1, 1, 2, 3, 2, 0],
  parents := [0, 7, 6, 8, 8, 4, 5, 3, 0, 8, 1, 6, 7, 8, 4, 5, 1, 3, 8, 7, 2, 8, 5, 6, 2, 3, 4, 8, 7, 6, 3, 8, 4, 5, 3, 3, 8, 7, 6, 8, 4, 4, 5, 3, 4, 8, 7, 6, 8, 5, 5, 5, 3, 4, 8, 7, 6, 8, 5, 6, 6, 3, 4, 8, 7, 6, 7, 8, 4, 5, 7, 3, 8, 7, 6, 8, 8, 4, 5, 3, 8],
  demands := [(0, 1), (0, 6), (1, 4), (1, 6), (2, 7), (2, 8), (3, 6), (5, 7)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(58, ((25 : ℚ) / (1 : ℚ))), (65, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0230_valid : lpqSparseCertificateCheck lpqK7Order9Cert0230 = true := by
  decide +kernel

theorem lpqK7Order9Cert0230_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0230 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0230_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0230.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0230 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0230 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0230 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0230 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0230 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0230 lpqK7Order9Cert0230_semantic_valid) s

theorem lpqK7Order9Cert0230_real_primal_bound (x : Fin lpqK7Order9Cert0230.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0230 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0230 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0230 lpqK7Order9Cert0230_valid x h

def lpqK7Order9Cert0231 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 607,
  edges := [(0, 8), (1, 7), (2, 6), (3, 6), (3, 8), (4, 5), (4, 8), (5, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 2, 3, 3, 2, 1, 3, 0, 5, 3, 3, 2, 4, 1, 2, 4, 5, 0, 2, 4, 5, 1, 4, 3, 2, 3, 2, 0, 2, 3, 1, 2, 1, 2, 3, 4, 2, 0, 1, 3, 2, 1, 3, 2, 5, 3, 1, 0, 4, 1, 2, 3, 4, 1, 1, 3, 4, 0, 3, 2, 2, 1, 4, 2, 2, 1, 3, 0, 1, 1, 2, 3, 1, 1, 2, 2, 1, 0],
  parents := [0, 7, 6, 8, 8, 4, 3, 8, 0, 8, 1, 6, 8, 5, 7, 3, 1, 7, 8, 7, 2, 6, 8, 4, 2, 8, 3, 8, 7, 6, 3, 8, 4, 3, 8, 3, 8, 7, 6, 8, 4, 4, 3, 5, 4, 8, 7, 6, 8, 5, 5, 3, 5, 4, 8, 7, 6, 6, 8, 4, 6, 8, 3, 8, 7, 6, 8, 5, 7, 3, 7, 7, 8, 7, 6, 8, 8, 4, 3, 8, 8],
  demands := [(0, 2), (1, 6), (2, 4), (2, 7), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0231_valid : lpqSparseCertificateCheck lpqK7Order9Cert0231 = true := by
  decide +kernel

theorem lpqK7Order9Cert0231_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0231 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0231_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0231.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0231 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0231 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0231 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0231 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0231 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0231 lpqK7Order9Cert0231_semantic_valid) s

theorem lpqK7Order9Cert0231_real_primal_bound (x : Fin lpqK7Order9Cert0231.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0231 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0231 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0231 lpqK7Order9Cert0231_valid x h

def lpqK7Order9Cert0232 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 609,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 5, 4, 2, 3, 1, 1, 4, 0, 3, 3, 2, 2, 1, 3, 3, 3, 3, 0, 4, 3, 1, 2, 2, 2, 5, 3, 4, 0, 1, 3, 2, 4, 4, 4, 2, 3, 1, 0, 2, 1, 3, 3, 2, 2, 1, 3, 2, 0, 1, 1, 1, 3, 1, 2, 2, 1, 1, 0, 2, 2, 1, 3, 2, 4, 3, 1, 2, 0, 2, 1, 3, 2, 4, 3, 1, 2, 2, 0],
  parents := [0, 6, 5, 4, 6, 7, 5, 0, 0, 7, 1, 5, 4, 6, 6, 1, 5, 5, 7, 6, 2, 4, 6, 2, 5, 5, 5, 7, 6, 5, 3, 3, 6, 4, 5, 5, 7, 6, 5, 4, 4, 6, 4, 5, 5, 7, 6, 5, 4, 6, 5, 5, 5, 5, 7, 6, 5, 4, 6, 6, 6, 5, 5, 7, 6, 5, 4, 6, 7, 5, 7, 0, 8, 6, 5, 4, 6, 8, 5, 0, 8],
  demands := [(0, 1), (0, 4), (2, 3), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(45, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0232_valid : lpqSparseCertificateCheck lpqK7Order9Cert0232 = true := by
  decide +kernel

theorem lpqK7Order9Cert0232_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0232 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0232_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0232.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0232 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0232 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0232 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0232 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0232 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0232 lpqK7Order9Cert0232_semantic_valid) s

theorem lpqK7Order9Cert0232_real_primal_bound (x : Fin lpqK7Order9Cert0232.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0232 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0232 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0232 lpqK7Order9Cert0232_valid x h

def lpqK7Order9Cert0233 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 610,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 6, 3, 4, 5, 2, 1, 1, 3, 0, 5, 2, 3, 4, 1, 2, 2, 6, 5, 0, 3, 2, 1, 4, 5, 5, 3, 2, 3, 0, 1, 2, 1, 2, 2, 4, 3, 2, 1, 0, 1, 2, 3, 3, 5, 4, 1, 2, 1, 0, 3, 4, 4, 2, 1, 4, 1, 2, 3, 0, 1, 1, 1, 2, 5, 2, 3, 4, 1, 0, 2, 1, 2, 5, 2, 3, 4, 1, 2, 0],
  parents := [0, 6, 5, 6, 3, 4, 7, 0, 0, 7, 1, 5, 6, 3, 4, 1, 6, 6, 7, 6, 2, 4, 5, 2, 3, 6, 6, 7, 6, 5, 3, 3, 4, 3, 6, 6, 7, 6, 5, 4, 4, 4, 3, 6, 6, 7, 6, 5, 4, 5, 5, 3, 6, 6, 7, 6, 5, 6, 3, 4, 6, 6, 6, 7, 6, 5, 6, 3, 4, 7, 7, 0, 8, 6, 5, 6, 3, 4, 8, 0, 8],
  demands := [(0, 2), (0, 4), (1, 5), (2, 6), (5, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0233_valid : lpqSparseCertificateCheck lpqK7Order9Cert0233 = true := by
  decide +kernel

theorem lpqK7Order9Cert0233_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0233 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0233_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0233.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0233 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0233 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0233 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0233 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0233 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0233 lpqK7Order9Cert0233_semantic_valid) s

theorem lpqK7Order9Cert0233_real_primal_bound (x : Fin lpqK7Order9Cert0233.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0233 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0233 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0233 lpqK7Order9Cert0233_valid x h

def lpqK7Order9Cert0234 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 611,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 4, 3, 2, 1, 1, 3, 0, 3, 2, 3, 2, 1, 2, 2, 4, 3, 0, 3, 2, 1, 2, 3, 3, 3, 2, 3, 0, 1, 2, 1, 2, 2, 4, 3, 2, 1, 0, 1, 2, 3, 3, 3, 2, 1, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 3, 2, 3, 2, 1, 0, 2, 1, 2, 3, 2, 3, 2, 1, 2, 0],
  parents := [0, 6, 5, 6, 3, 6, 7, 0, 0, 7, 1, 5, 6, 3, 6, 1, 6, 6, 7, 6, 2, 4, 5, 2, 5, 6, 6, 7, 6, 5, 3, 3, 4, 3, 6, 6, 7, 6, 5, 4, 4, 4, 3, 6, 6, 7, 6, 5, 4, 5, 5, 5, 6, 6, 7, 6, 5, 6, 3, 6, 6, 6, 6, 7, 6, 5, 6, 3, 6, 7, 7, 0, 8, 6, 5, 6, 3, 6, 8, 0, 8],
  demands := [(0, 2), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0234_valid : lpqSparseCertificateCheck lpqK7Order9Cert0234 = true := by
  decide +kernel

theorem lpqK7Order9Cert0234_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0234 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0234_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0234.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0234 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0234 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0234 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0234 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0234 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0234 lpqK7Order9Cert0234_semantic_valid) s

theorem lpqK7Order9Cert0234_real_primal_bound (x : Fin lpqK7Order9Cert0234.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0234 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0234 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0234 lpqK7Order9Cert0234_valid x h

def lpqK7Order9Cert0235 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 619,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 3, 2, 1, 3, 3, 3, 0, 3, 3, 2, 1, 2, 4, 4, 4, 3, 0, 4, 1, 2, 3, 5, 5, 2, 3, 4, 0, 3, 2, 1, 1, 1, 3, 2, 1, 3, 0, 1, 2, 4, 4, 2, 1, 2, 2, 1, 0, 1, 3, 3, 1, 2, 3, 1, 2, 1, 0, 2, 2, 3, 4, 5, 1, 4, 3, 2, 0, 2, 3, 4, 5, 1, 4, 3, 2, 2, 0],
  parents := [0, 5, 4, 6, 5, 6, 0, 3, 3, 6, 1, 4, 6, 5, 1, 5, 3, 3, 6, 5, 2, 6, 2, 4, 5, 3, 3, 6, 5, 4, 3, 5, 6, 3, 3, 3, 6, 5, 4, 6, 4, 4, 5, 3, 3, 6, 5, 4, 6, 5, 5, 5, 3, 3, 6, 5, 4, 6, 5, 6, 6, 3, 3, 6, 5, 4, 7, 5, 6, 3, 7, 3, 6, 5, 4, 8, 5, 6, 3, 3, 8],
  demands := [(0, 2), (1, 7), (1, 8), (2, 3), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(27, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0235_valid : lpqSparseCertificateCheck lpqK7Order9Cert0235 = true := by
  decide +kernel

theorem lpqK7Order9Cert0235_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0235 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0235_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0235.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0235 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0235 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0235 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0235 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0235 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0235 lpqK7Order9Cert0235_semantic_valid) s

theorem lpqK7Order9Cert0235_real_primal_bound (x : Fin lpqK7Order9Cert0235.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0235 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0235 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0235 lpqK7Order9Cert0235_valid x h

def lpqK7Order9Cert0236 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 620,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 2, 3, 4, 1, 3, 3, 5, 0, 5, 3, 2, 1, 4, 6, 6, 2, 5, 0, 2, 3, 4, 1, 1, 1, 2, 3, 2, 0, 1, 2, 1, 3, 3, 3, 2, 3, 1, 0, 1, 2, 4, 4, 4, 1, 4, 2, 1, 0, 3, 5, 5, 1, 4, 1, 1, 2, 3, 0, 2, 2, 3, 6, 1, 3, 4, 5, 2, 0, 2, 3, 6, 1, 3, 4, 5, 2, 2, 0],
  parents := [0, 5, 6, 6, 3, 4, 0, 2, 2, 6, 1, 6, 4, 5, 1, 3, 2, 2, 6, 5, 2, 6, 3, 4, 2, 2, 2, 6, 5, 6, 3, 3, 4, 3, 2, 2, 6, 5, 6, 4, 4, 4, 3, 2, 2, 6, 5, 6, 4, 5, 5, 3, 2, 2, 6, 5, 6, 6, 3, 4, 6, 2, 2, 6, 5, 7, 6, 3, 4, 2, 7, 2, 6, 5, 8, 6, 3, 4, 2, 2, 8],
  demands := [(0, 5), (1, 6), (1, 7), (1, 8), (2, 5), (4, 7), (4, 8)],
  weights := [25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(25, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0236_valid : lpqSparseCertificateCheck lpqK7Order9Cert0236 = true := by
  decide +kernel

theorem lpqK7Order9Cert0236_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0236 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0236_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0236.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0236 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0236 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0236 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0236 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0236 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0236 lpqK7Order9Cert0236_semantic_valid) s

theorem lpqK7Order9Cert0236_real_primal_bound (x : Fin lpqK7Order9Cert0236.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0236 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0236 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0236 lpqK7Order9Cert0236_valid x h

def lpqK7Order9Cert0237 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 621,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 2, 1, 3, 3, 3, 0, 3, 3, 2, 1, 2, 4, 4, 2, 3, 0, 2, 3, 2, 1, 1, 1, 2, 3, 2, 0, 1, 2, 1, 3, 3, 3, 2, 3, 1, 0, 1, 2, 4, 4, 2, 1, 2, 2, 1, 0, 1, 3, 3, 1, 2, 1, 1, 2, 1, 0, 2, 2, 3, 4, 1, 3, 4, 3, 2, 0, 2, 3, 4, 1, 3, 4, 3, 2, 2, 0],
  parents := [0, 5, 6, 6, 3, 6, 0, 2, 2, 6, 1, 6, 4, 5, 1, 5, 2, 2, 6, 5, 2, 6, 3, 6, 2, 2, 2, 6, 5, 6, 3, 3, 4, 3, 2, 2, 6, 5, 6, 4, 4, 4, 3, 2, 2, 6, 5, 6, 4, 5, 5, 5, 2, 2, 6, 5, 6, 6, 3, 6, 6, 2, 2, 6, 5, 7, 6, 3, 6, 2, 7, 2, 6, 5, 8, 6, 3, 6, 2, 2, 8],
  demands := [(1, 7), (1, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(194, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0237_valid : lpqSparseCertificateCheck lpqK7Order9Cert0237 = true := by
  decide +kernel

theorem lpqK7Order9Cert0237_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0237 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0237_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0237.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0237 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0237 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0237 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0237 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0237 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0237 lpqK7Order9Cert0237_semantic_valid) s

theorem lpqK7Order9Cert0237_real_primal_bound (x : Fin lpqK7Order9Cert0237.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0237 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0237 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0237 lpqK7Order9Cert0237_valid x h

def lpqK7Order9Cert0238 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 626,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 2, 3, 1, 4, 0, 5, 2, 3, 2, 4, 1, 3, 3, 5, 0, 3, 2, 3, 1, 4, 2, 2, 2, 3, 0, 3, 2, 2, 1, 1, 3, 3, 2, 3, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 4, 1, 2, 1, 2, 0, 3, 1, 3, 1, 4, 1, 2, 1, 3, 0, 2, 1, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 7, 6, 8, 5, 8, 8, 3, 0, 8, 1, 6, 7, 5, 7, 8, 1, 3, 8, 7, 2, 8, 6, 4, 2, 5, 6, 8, 7, 6, 3, 5, 7, 8, 3, 3, 8, 7, 6, 7, 4, 4, 4, 5, 5, 8, 7, 6, 7, 5, 5, 4, 5, 5, 8, 7, 6, 8, 6, 4, 6, 5, 6, 8, 7, 6, 7, 5, 7, 8, 7, 3, 8, 7, 6, 8, 5, 8, 8, 3, 8],
  demands := [(0, 1), (1, 6), (2, 7)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0238_valid : lpqSparseCertificateCheck lpqK7Order9Cert0238 = true := by
  decide +kernel

theorem lpqK7Order9Cert0238_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0238 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0238_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0238.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0238 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0238 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0238 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0238 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0238 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0238 lpqK7Order9Cert0238_semantic_valid) s

theorem lpqK7Order9Cert0238_real_primal_bound (x : Fin lpqK7Order9Cert0238.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0238 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0238 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0238 lpqK7Order9Cert0238_valid x h

def lpqK7Order9Cert0239 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 627,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 3, 2, 1, 3, 3, 3, 0, 3, 3, 4, 1, 2, 2, 2, 4, 3, 0, 2, 1, 2, 3, 1, 1, 2, 3, 2, 0, 1, 2, 1, 3, 3, 3, 4, 1, 1, 0, 3, 2, 2, 2, 2, 1, 2, 2, 3, 0, 1, 1, 1, 1, 2, 3, 1, 2, 1, 0, 2, 2, 3, 2, 1, 3, 2, 1, 2, 0, 2, 3, 2, 1, 3, 2, 1, 2, 2, 0],
  parents := [0, 5, 4, 6, 3, 6, 0, 5, 5, 6, 1, 7, 6, 3, 1, 5, 5, 5, 6, 5, 2, 4, 2, 7, 3, 2, 2, 6, 5, 4, 3, 3, 6, 3, 2, 2, 6, 5, 4, 4, 4, 7, 3, 2, 2, 6, 5, 7, 6, 3, 5, 5, 5, 5, 6, 5, 4, 6, 3, 6, 6, 5, 5, 6, 5, 7, 4, 2, 7, 5, 7, 2, 6, 5, 8, 4, 2, 8, 5, 2, 8],
  demands := [(0, 2), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0239_valid : lpqSparseCertificateCheck lpqK7Order9Cert0239 = true := by
  decide +kernel

theorem lpqK7Order9Cert0239_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0239 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0239_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0239.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0239 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0239 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0239 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0239 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0239 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0239 lpqK7Order9Cert0239_semantic_valid) s

theorem lpqK7Order9Cert0239_real_primal_bound (x : Fin lpqK7Order9Cert0239.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0239 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0239 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0239 lpqK7Order9Cert0239_valid x h

end Erdos23
