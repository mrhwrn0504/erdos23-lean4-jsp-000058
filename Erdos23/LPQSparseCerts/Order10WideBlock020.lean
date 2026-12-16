module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0960 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2837,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 3, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 8, 8, 8, 8, 1, 0, 1, 3, 7, 8, 2, 8, 8, 8, 0, 2, 2, 3, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 6, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 3, 8, 8, 8, 9, 9, 8, 0, 0, 3, 9],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0960_valid : lpqSparseCertificateCheck lpqOrder10Cert0960 = true := by
  decide +kernel

theorem lpqOrder10Cert0960_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0960 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0960_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0960.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0960 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0960 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0960 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0960 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0960 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0960 lpqOrder10Cert0960_semantic_valid) s

theorem lpqOrder10Cert0960_real_primal_bound (x : Fin lpqOrder10Cert0960.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0960 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0960 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0960 lpqOrder10Cert0960_valid x h

def lpqOrder10Cert0961 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2842,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 3, 2, 1, 4, 2, 1, 2, 0, 3, 5, 3, 4, 1, 4, 2, 3, 3, 3, 0, 2, 2, 5, 2, 1, 1, 4, 5, 5, 2, 0, 4, 7, 4, 1, 3, 6, 3, 3, 2, 4, 0, 5, 2, 3, 1, 4, 2, 4, 5, 7, 5, 0, 3, 6, 4, 1, 1, 1, 2, 4, 2, 3, 0, 3, 1, 2, 4, 4, 1, 1, 3, 6, 3, 0, 2, 5, 2, 2, 1, 3, 1, 4, 1, 2, 0, 3, 1, 3, 4, 6, 4, 1, 2, 5, 3, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 6, 0, 6, 1, 8, 7, 8, 9, 1, 2, 6, 0, 6, 6, 2, 7, 8, 9, 8, 2, 2, 0, 6, 6, 7, 3, 8, 9, 8, 3, 2, 0, 6, 6, 8, 7, 4, 9, 8, 2, 4, 0, 9, 6, 8, 7, 8, 5, 0, 2, 6, 5, 6, 6, 8, 7, 8, 9, 6, 2, 6, 0, 6, 6, 7, 7, 8, 9, 8, 7, 2, 0, 6, 6, 8, 7, 8, 9, 8, 2, 8, 0, 9, 6, 8, 7, 8, 9, 0, 2, 6, 9],
  demands := [(0, 7), (1, 5), (1, 7), (2, 9), (3, 4), (3, 6), (3, 9), (4, 9), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 49, 25],
  dualCuts := [(68, ((49 : ℚ) / (2 : ℚ))), (239, ((49 : ℚ) / (2 : ℚ))), (340, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0961_valid : lpqSparseCertificateCheck lpqOrder10Cert0961 = true := by
  decide +kernel

theorem lpqOrder10Cert0961_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0961 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0961_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0961.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0961 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0961 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0961 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0961 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0961 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0961 lpqOrder10Cert0961_semantic_valid) s

theorem lpqOrder10Cert0961_real_primal_bound (x : Fin lpqOrder10Cert0961.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0961 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0961 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0961 lpqOrder10Cert0961_valid x h

def lpqOrder10Cert0962 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2844,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 4, 3, 3, 3, 1, 3, 2, 4, 2, 4, 0, 5, 5, 5, 3, 1, 4, 6, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 4, 4, 4, 2, 0, 3, 5, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 4, 4, 6, 1, 1, 3, 3, 5, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 3, 6, 1, 7, 8, 8, 8, 1, 0, 6, 3, 7, 6, 2, 8, 8, 8, 0, 2, 6, 3, 6, 6, 7, 3, 8, 8, 8, 0, 3, 3, 6, 6, 7, 8, 4, 8, 8, 0, 4, 4, 6, 6, 7, 8, 8, 5, 8, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 3, 7, 6, 7, 8, 8, 8, 0, 7, 6, 3, 6, 6, 7, 8, 8, 8, 8, 0, 8, 3, 6, 6, 7, 9, 9, 8, 8, 0, 3, 9],
  demands := [(0, 9), (1, 2), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(1, ((1 : ℚ) / (2 : ℚ))), (2, ((24 : ℚ) / (1 : ℚ))), (412, ((49 : ℚ) / (2 : ℚ))), (445, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0962_valid : lpqSparseCertificateCheck lpqOrder10Cert0962 = true := by
  decide +kernel

theorem lpqOrder10Cert0962_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0962 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0962_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0962.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0962 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0962 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0962 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0962 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0962 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0962 lpqOrder10Cert0962_semantic_valid) s

theorem lpqOrder10Cert0962_real_primal_bound (x : Fin lpqOrder10Cert0962.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0962 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0962 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0962 lpqOrder10Cert0962_valid x h

def lpqOrder10Cert0963 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2849,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 5, 1, 1, 2, 4, 2, 0, 4, 3, 3, 5, 1, 3, 2, 4, 2, 4, 0, 3, 3, 5, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 1, 3, 5, 5, 5, 2, 4, 0, 4, 4, 3, 1, 1, 1, 3, 2, 2, 4, 0, 2, 1, 3, 1, 3, 1, 2, 2, 4, 2, 0, 1, 3, 2, 2, 2, 1, 1, 3, 1, 1, 0, 2, 4, 4, 4, 1, 3, 1, 3, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 3, 6, 1, 7, 8, 8, 9, 1, 0, 6, 3, 7, 6, 2, 8, 8, 9, 0, 2, 7, 3, 6, 6, 7, 3, 8, 9, 8, 8, 3, 3, 6, 6, 7, 8, 4, 9, 8, 8, 4, 3, 6, 6, 7, 9, 8, 5, 8, 8, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 3, 7, 6, 7, 8, 8, 9, 0, 7, 7, 3, 6, 6, 7, 8, 8, 9, 8, 8, 8, 3, 6, 6, 7, 9, 8, 9, 8, 8, 3, 9],
  demands := [(0, 9), (1, 2), (1, 9), (2, 9), (4, 5), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0963_valid : lpqSparseCertificateCheck lpqOrder10Cert0963 = true := by
  decide +kernel

theorem lpqOrder10Cert0963_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0963 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0963_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0963.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0963 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0963 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0963 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0963 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0963 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0963 lpqOrder10Cert0963_semantic_valid) s

theorem lpqOrder10Cert0963_real_primal_bound (x : Fin lpqOrder10Cert0963.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0963 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0963 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0963 lpqOrder10Cert0963_valid x h

def lpqOrder10Cert0964 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2850,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 4, 3, 3, 3, 1, 3, 2, 4, 2, 4, 0, 3, 3, 3, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 3, 6, 1, 7, 8, 8, 8, 1, 0, 6, 3, 7, 6, 2, 8, 8, 8, 0, 2, 7, 3, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 3, 7, 6, 7, 8, 8, 8, 0, 7, 7, 3, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 6, 6, 7, 9, 9, 8, 8, 8, 3, 9],
  demands := [(0, 9), (1, 2), (1, 9), (2, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (256, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0964_valid : lpqSparseCertificateCheck lpqOrder10Cert0964 = true := by
  decide +kernel

theorem lpqOrder10Cert0964_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0964 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0964_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0964.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0964 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0964 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0964 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0964 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0964 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0964 lpqOrder10Cert0964_semantic_valid) s

theorem lpqOrder10Cert0964_real_primal_bound (x : Fin lpqOrder10Cert0964.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0964 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0964 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0964 lpqOrder10Cert0964_valid x h

def lpqOrder10Cert0965 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2854,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 3, 5, 1, 4, 2, 4, 2, 0, 3, 5, 3, 5, 1, 4, 2, 4, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 5, 5, 2, 0, 4, 4, 4, 1, 3, 3, 3, 3, 2, 4, 0, 4, 2, 3, 1, 3, 5, 5, 2, 4, 4, 0, 4, 3, 3, 1, 1, 1, 2, 4, 2, 4, 0, 3, 1, 3, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 4, 4, 1, 3, 3, 1, 3, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 6, 2, 6, 1, 8, 7, 8, 9, 1, 2, 6, 2, 6, 6, 2, 7, 8, 9, 8, 2, 2, 2, 6, 6, 7, 3, 8, 9, 8, 3, 2, 2, 6, 6, 8, 7, 4, 9, 8, 2, 4, 2, 6, 6, 9, 7, 8, 5, 8, 2, 2, 5, 6, 6, 8, 7, 8, 9, 6, 2, 6, 2, 6, 6, 7, 7, 8, 9, 8, 7, 2, 2, 6, 6, 8, 7, 8, 9, 8, 2, 8, 2, 6, 6, 9, 7, 8, 9, 8, 2, 2, 9],
  demands := [(0, 7), (0, 9), (1, 7), (1, 9), (3, 4), (3, 5), (3, 6), (4, 5), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (342, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0965_valid : lpqSparseCertificateCheck lpqOrder10Cert0965 = true := by
  decide +kernel

theorem lpqOrder10Cert0965_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0965 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0965_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0965.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0965 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0965 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0965 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0965 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0965 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0965 lpqOrder10Cert0965_semantic_valid) s

theorem lpqOrder10Cert0965_real_primal_bound (x : Fin lpqOrder10Cert0965.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0965 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0965 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0965 lpqOrder10Cert0965_valid x h

def lpqOrder10Cert0966 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2855,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 3, 7, 1, 4, 2, 6, 2, 0, 3, 5, 3, 7, 1, 4, 2, 6, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 5, 5, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 6, 2, 3, 1, 5, 7, 7, 4, 2, 6, 0, 6, 3, 5, 1, 1, 1, 2, 4, 2, 6, 0, 3, 1, 5, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 5, 1, 2, 0, 4, 6, 6, 3, 1, 5, 1, 5, 2, 4, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 6, 3, 6, 1, 8, 7, 8, 9, 1, 2, 6, 3, 6, 6, 2, 7, 8, 9, 8, 2, 2, 3, 6, 6, 7, 3, 8, 9, 8, 3, 2, 3, 6, 6, 8, 7, 4, 9, 8, 2, 4, 3, 6, 6, 7, 9, 8, 5, 8, 3, 2, 5, 6, 6, 8, 7, 8, 9, 6, 2, 6, 3, 6, 6, 7, 7, 8, 9, 8, 7, 2, 3, 6, 6, 8, 7, 8, 9, 8, 2, 8, 3, 6, 6, 7, 9, 8, 9, 8, 3, 2, 9],
  demands := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6), (8, 9)],
  weights := [25, 49, 25, 49, 25, 25, 25, 49, 49, 25],
  dualCuts := [(340, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0966_valid : lpqSparseCertificateCheck lpqOrder10Cert0966 = true := by
  decide +kernel

theorem lpqOrder10Cert0966_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0966 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0966_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0966.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0966 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0966 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0966 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0966 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0966 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0966 lpqOrder10Cert0966_semantic_valid) s

theorem lpqOrder10Cert0966_real_primal_bound (x : Fin lpqOrder10Cert0966.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0966 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0966 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0966 lpqOrder10Cert0966_valid x h

def lpqOrder10Cert0967 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2856,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 5, 1, 4, 2, 4, 2, 0, 3, 3, 3, 5, 1, 4, 2, 4, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 4, 2, 1, 1, 3, 3, 3, 2, 2, 0, 4, 2, 3, 1, 3, 5, 5, 2, 4, 4, 0, 4, 3, 3, 1, 1, 1, 2, 2, 2, 4, 0, 3, 1, 3, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 4, 4, 1, 3, 3, 1, 3, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 6, 2, 6, 1, 8, 8, 8, 9, 1, 2, 6, 2, 6, 6, 2, 7, 8, 9, 8, 2, 2, 2, 6, 6, 7, 3, 8, 9, 8, 3, 3, 2, 6, 6, 8, 8, 4, 9, 8, 2, 4, 2, 6, 6, 9, 7, 8, 5, 8, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 6, 2, 6, 6, 7, 7, 8, 9, 8, 7, 2, 2, 6, 6, 8, 8, 8, 9, 8, 2, 8, 2, 6, 6, 9, 7, 8, 9, 8, 2, 2, 9],
  demands := [(0, 7), (0, 9), (1, 7), (1, 9), (3, 5), (4, 5), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(338, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0967_valid : lpqSparseCertificateCheck lpqOrder10Cert0967 = true := by
  decide +kernel

theorem lpqOrder10Cert0967_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0967 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0967_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0967.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0967 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0967 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0967 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0967 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0967 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0967 lpqOrder10Cert0967_semantic_valid) s

theorem lpqOrder10Cert0967_real_primal_bound (x : Fin lpqOrder10Cert0967.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0967 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0967 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0967 lpqOrder10Cert0967_valid x h

def lpqOrder10Cert0968 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2857,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 5, 5, 1, 1, 3, 4, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 5, 3, 3, 3, 0, 2, 4, 4, 2, 1, 5, 3, 3, 3, 2, 0, 4, 4, 2, 1, 1, 1, 3, 3, 4, 4, 0, 2, 2, 3, 1, 3, 1, 3, 4, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 4, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 8, 6, 1, 8, 8, 9, 9, 1, 0, 1, 8, 7, 8, 2, 8, 9, 9, 0, 2, 2, 8, 6, 8, 8, 3, 9, 9, 1, 2, 3, 8, 6, 8, 8, 8, 4, 9, 1, 2, 9, 4, 6, 8, 8, 8, 9, 5, 1, 2, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 8, 7, 6, 7, 8, 9, 9, 0, 7, 2, 8, 6, 8, 8, 8, 9, 9, 1, 2, 8, 8, 6, 8, 8, 8, 9, 9, 1, 2, 9, 9],
  demands := [(0, 3), (0, 9), (4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0968_valid : lpqSparseCertificateCheck lpqOrder10Cert0968 = true := by
  decide +kernel

theorem lpqOrder10Cert0968_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0968 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0968_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0968.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0968 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0968 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0968 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0968 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0968 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0968 lpqOrder10Cert0968_semantic_valid) s

theorem lpqOrder10Cert0968_real_primal_bound (x : Fin lpqOrder10Cert0968.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0968 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0968 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0968 lpqOrder10Cert0968_valid x h

def lpqOrder10Cert0969 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2858,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 3, 3, 3, 3, 2, 0, 4, 4, 2, 1, 1, 1, 3, 3, 4, 4, 0, 2, 2, 3, 1, 3, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 8, 6, 1, 8, 8, 9, 9, 1, 0, 1, 8, 7, 8, 2, 8, 9, 9, 0, 2, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 8, 8, 8, 8, 4, 9, 0, 0, 9, 4, 8, 8, 8, 8, 9, 5, 0, 0, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 8, 7, 6, 7, 8, 9, 9, 0, 7, 0, 8, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 8, 8, 8, 8, 9, 9, 0, 0, 9, 9],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0969_valid : lpqSparseCertificateCheck lpqOrder10Cert0969 = true := by
  decide +kernel

theorem lpqOrder10Cert0969_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0969 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0969_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0969.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0969 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0969 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0969 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0969 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0969 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0969 lpqOrder10Cert0969_semantic_valid) s

theorem lpqOrder10Cert0969_real_primal_bound (x : Fin lpqOrder10Cert0969.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0969 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0969 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0969 lpqOrder10Cert0969_valid x h

def lpqOrder10Cert0970 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2860,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 4, 2, 0, 4, 6, 6, 5, 1, 3, 5, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 4, 6, 4, 0, 2, 3, 5, 3, 1, 2, 4, 6, 4, 2, 0, 3, 5, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 5, 5, 4, 0, 2, 4, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 5, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 0, 8, 7, 2, 8, 9, 9, 0, 2, 1, 0, 8, 8, 7, 3, 9, 9, 0, 1, 3, 0, 9, 8, 7, 8, 4, 9, 0, 1, 0, 4, 9, 8, 7, 8, 9, 5, 0, 1, 0, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 0, 8, 8, 7, 8, 9, 9, 0, 1, 8, 0, 9, 8, 7, 8, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (4, ((1 : ℚ) / (2 : ℚ))), (67, ((1 : ℚ) / (2 : ℚ))), (199, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0970_valid : lpqSparseCertificateCheck lpqOrder10Cert0970 = true := by
  decide +kernel

theorem lpqOrder10Cert0970_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0970 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0970_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0970.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0970 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0970 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0970 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0970 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0970 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0970 lpqOrder10Cert0970_semantic_valid) s

theorem lpqOrder10Cert0970_real_primal_bound (x : Fin lpqOrder10Cert0970.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0970 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0970 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0970 lpqOrder10Cert0970_valid x h

def lpqOrder10Cert0971 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2863,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (4, 9), (5, 9), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 4, 4, 1, 1, 2, 3, 2, 0, 4, 3, 4, 4, 1, 3, 2, 3, 2, 4, 0, 3, 4, 4, 3, 1, 2, 3, 3, 3, 3, 0, 3, 3, 2, 2, 1, 2, 4, 4, 4, 3, 0, 2, 3, 3, 2, 1, 4, 4, 4, 3, 2, 0, 3, 3, 2, 1, 1, 1, 3, 2, 3, 3, 0, 2, 1, 2, 1, 3, 1, 2, 3, 3, 2, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 3, 3, 3, 2, 1, 1, 2, 2, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 6, 8, 6, 1, 7, 8, 9, 9, 1, 0, 6, 8, 7, 6, 2, 8, 9, 9, 0, 2, 7, 8, 6, 6, 7, 3, 9, 9, 8, 8, 3, 8, 6, 6, 7, 8, 4, 9, 8, 8, 9, 4, 6, 6, 7, 8, 9, 5, 8, 8, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 6, 8, 7, 6, 7, 8, 9, 9, 0, 7, 7, 8, 6, 6, 7, 8, 9, 9, 8, 8, 8, 8, 6, 6, 7, 8, 9, 9, 8, 8, 9, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0971_valid : lpqSparseCertificateCheck lpqOrder10Cert0971 = true := by
  decide +kernel

theorem lpqOrder10Cert0971_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0971 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0971_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0971.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0971 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0971 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0971 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0971 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0971 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0971 lpqOrder10Cert0971_semantic_valid) s

theorem lpqOrder10Cert0971_real_primal_bound (x : Fin lpqOrder10Cert0971.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0971 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0971 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0971 lpqOrder10Cert0971_valid x h

def lpqOrder10Cert0972 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2872,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 6, 6, 4, 3, 1, 5, 3, 4, 2, 6, 0, 2, 4, 3, 5, 1, 3, 4, 2, 6, 2, 0, 4, 3, 5, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 5, 5, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 1, 0, 6, 8, 7, 3, 8, 9, 1, 0, 3, 1, 6, 8, 7, 8, 4, 9, 1, 0, 4, 1, 9, 9, 7, 8, 8, 5, 0, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 0, 7, 6, 7, 8, 8, 9, 0, 7, 1, 0, 6, 8, 7, 8, 8, 9, 1, 0, 8, 1, 9, 9, 7, 8, 8, 9, 0, 0, 1, 9],
  demands := [(0, 3), (0, 4), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (66, ((1 : ℚ) / (2 : ℚ))), (140, ((49 : ℚ) / (2 : ℚ))), (206, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0972_valid : lpqSparseCertificateCheck lpqOrder10Cert0972 = true := by
  decide +kernel

theorem lpqOrder10Cert0972_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0972 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0972_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0972.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0972 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0972 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0972 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0972 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0972 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0972 lpqOrder10Cert0972_semantic_valid) s

theorem lpqOrder10Cert0972_real_primal_bound (x : Fin lpqOrder10Cert0972.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0972 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0972 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0972 lpqOrder10Cert0972_valid x h

def lpqOrder10Cert0973 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2873,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 4, 4, 0, 2, 3, 5, 3, 1, 4, 2, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 1, 8, 8, 8, 3, 9, 9, 0, 0, 3, 1, 6, 9, 8, 8, 4, 9, 1, 0, 1, 4, 6, 9, 8, 8, 9, 5, 1, 0, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 1, 7, 6, 7, 8, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 6, 9, 8, 8, 9, 9, 1, 0, 1, 9],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0973_valid : lpqSparseCertificateCheck lpqOrder10Cert0973 = true := by
  decide +kernel

theorem lpqOrder10Cert0973_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0973 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0973_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0973.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0973 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0973 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0973 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0973 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0973 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0973 lpqOrder10Cert0973_semantic_valid) s

theorem lpqOrder10Cert0973_real_primal_bound (x : Fin lpqOrder10Cert0973.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0973 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0973 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0973 lpqOrder10Cert0973_valid x h

def lpqOrder10Cert0974 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2874,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 6, 4, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 4, 2, 6, 2, 0, 4, 3, 5, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 9, 8, 9, 0, 2, 1, 0, 9, 8, 7, 3, 8, 9, 1, 0, 3, 3, 6, 8, 7, 8, 4, 9, 1, 0, 4, 1, 9, 9, 7, 9, 8, 5, 0, 0, 1, 5, 6, 6, 7, 9, 8, 9, 6, 0, 1, 0, 7, 6, 7, 9, 8, 9, 0, 7, 1, 0, 6, 8, 7, 8, 8, 9, 1, 0, 8, 1, 9, 9, 7, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (1, 2), (2, 3), (2, 4), (2, 5), (4, 5), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(8, ((49 : ℚ) / (2 : ℚ))), (66, ((49 : ℚ) / (2 : ℚ))), (74, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0974_valid : lpqSparseCertificateCheck lpqOrder10Cert0974 = true := by
  decide +kernel

theorem lpqOrder10Cert0974_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0974 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0974_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0974.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0974 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0974 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0974 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0974 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0974 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0974 lpqOrder10Cert0974_semantic_valid) s

theorem lpqOrder10Cert0974_real_primal_bound (x : Fin lpqOrder10Cert0974.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0974 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0974 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0974 lpqOrder10Cert0974_valid x h

def lpqOrder10Cert0975 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2875,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 2, 4, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 4, 3, 5, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 5, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 3, 2, 4, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 2, 6, 1, 7, 8, 8, 9, 1, 0, 1, 3, 7, 6, 2, 9, 8, 9, 0, 2, 3, 2, 6, 8, 9, 3, 8, 9, 1, 2, 3, 3, 6, 8, 9, 8, 4, 9, 1, 0, 4, 3, 7, 8, 9, 9, 8, 5, 0, 2, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 2, 7, 6, 7, 9, 8, 9, 0, 7, 1, 2, 6, 8, 9, 8, 8, 9, 1, 0, 8, 3, 7, 8, 9, 9, 8, 9, 0, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 4), (4, 5), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (173, ((25 : ℚ) / (2 : ℚ))), (413, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0975_valid : lpqSparseCertificateCheck lpqOrder10Cert0975 = true := by
  decide +kernel

theorem lpqOrder10Cert0975_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0975 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0975_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0975.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0975 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0975 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0975 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0975 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0975 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0975 lpqOrder10Cert0975_semantic_valid) s

theorem lpqOrder10Cert0975_real_primal_bound (x : Fin lpqOrder10Cert0975.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0975 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0975 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0975 lpqOrder10Cert0975_valid x h

def lpqOrder10Cert0976 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2876,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 4, 3, 5, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 3, 2, 4, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 9, 8, 9, 0, 2, 3, 2, 9, 8, 9, 3, 8, 9, 1, 0, 3, 3, 6, 8, 9, 8, 4, 9, 1, 0, 4, 3, 9, 6, 9, 9, 8, 5, 0, 0, 3, 5, 6, 6, 7, 9, 8, 9, 6, 0, 1, 0, 7, 6, 7, 9, 8, 9, 0, 7, 1, 0, 6, 8, 9, 8, 8, 9, 1, 0, 8, 3, 9, 6, 9, 9, 8, 9, 0, 0, 3, 9],
  demands := [(0, 4), (1, 2), (1, 5), (2, 4), (4, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(137, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0976_valid : lpqSparseCertificateCheck lpqOrder10Cert0976 = true := by
  decide +kernel

theorem lpqOrder10Cert0976_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0976 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0976_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0976.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0976 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0976 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0976 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0976 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0976 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0976 lpqOrder10Cert0976_semantic_valid) s

theorem lpqOrder10Cert0976_real_primal_bound (x : Fin lpqOrder10Cert0976.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0976 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0976 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0976 lpqOrder10Cert0976_valid x h

def lpqOrder10Cert0977 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2877,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 4, 3, 5, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 3, 2, 4, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 9, 8, 8, 9, 1, 0, 1, 1, 7, 9, 2, 9, 8, 9, 0, 2, 1, 2, 6, 8, 9, 3, 8, 9, 1, 2, 3, 3, 6, 8, 9, 8, 4, 9, 1, 0, 4, 1, 6, 9, 9, 9, 8, 5, 1, 2, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 9, 8, 9, 0, 7, 1, 2, 6, 8, 9, 8, 8, 9, 1, 0, 8, 1, 6, 9, 9, 9, 8, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (4, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (140, ((25 : ℚ) / (2 : ℚ))), (413, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0977_valid : lpqSparseCertificateCheck lpqOrder10Cert0977 = true := by
  decide +kernel

theorem lpqOrder10Cert0977_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0977 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0977_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0977.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0977 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0977 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0977 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0977 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0977 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0977 lpqOrder10Cert0977_semantic_valid) s

theorem lpqOrder10Cert0977_real_primal_bound (x : Fin lpqOrder10Cert0977.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0977 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0977 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0977 lpqOrder10Cert0977_valid x h

def lpqOrder10Cert0978 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2878,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 4, 3, 5, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 3, 2, 4, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 9, 0, 0, 1, 0, 6, 1, 9, 8, 8, 9, 1, 0, 1, 1, 7, 9, 2, 9, 8, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 9, 1, 0, 3, 3, 6, 8, 9, 8, 4, 9, 1, 0, 4, 1, 9, 9, 9, 9, 8, 5, 0, 0, 1, 5, 6, 6, 7, 9, 8, 9, 6, 0, 1, 0, 7, 6, 7, 9, 8, 9, 0, 7, 1, 0, 6, 8, 9, 8, 8, 9, 1, 0, 8, 1, 9, 9, 9, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (2, 4), (4, 5), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0978_valid : lpqSparseCertificateCheck lpqOrder10Cert0978 = true := by
  decide +kernel

theorem lpqOrder10Cert0978_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0978 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0978_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0978.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0978 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0978 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0978 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0978 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0978 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0978 lpqOrder10Cert0978_semantic_valid) s

theorem lpqOrder10Cert0978_real_primal_bound (x : Fin lpqOrder10Cert0978.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0978 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0978 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0978 lpqOrder10Cert0978_valid x h

def lpqOrder10Cert0979 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2879,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 4, 4, 4, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 9, 9, 9, 0, 2, 1, 0, 9, 8, 7, 3, 8, 9, 1, 0, 3, 3, 9, 8, 7, 8, 4, 9, 1, 0, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 1, 0, 6, 8, 7, 8, 8, 9, 1, 0, 8, 3, 9, 6, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0979_valid : lpqSparseCertificateCheck lpqOrder10Cert0979 = true := by
  decide +kernel

theorem lpqOrder10Cert0979_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0979 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0979_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0979.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0979 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0979 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0979 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0979 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0979 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0979 lpqOrder10Cert0979_semantic_valid) s

theorem lpqOrder10Cert0979_real_primal_bound (x : Fin lpqOrder10Cert0979.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0979 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0979 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0979 lpqOrder10Cert0979_valid x h

def lpqOrder10Cert0980 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2880,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 6, 6, 6, 3, 1, 5, 5, 4, 2, 6, 0, 2, 2, 3, 5, 1, 1, 4, 2, 6, 2, 0, 2, 3, 5, 1, 1, 4, 2, 6, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 5, 5, 5, 2, 0, 4, 4, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 3, 1, 5, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 1, 1, 6, 8, 7, 3, 8, 9, 1, 0, 3, 3, 6, 8, 7, 8, 4, 9, 1, 0, 4, 4, 6, 9, 7, 9, 9, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 8, 8, 9, 0, 7, 1, 1, 6, 8, 7, 8, 8, 9, 1, 0, 8, 1, 6, 9, 7, 9, 9, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0980_valid : lpqSparseCertificateCheck lpqOrder10Cert0980 = true := by
  decide +kernel

theorem lpqOrder10Cert0980_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0980 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0980_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0980.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0980 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0980 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0980 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0980 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0980 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0980 lpqOrder10Cert0980_semantic_valid) s

theorem lpqOrder10Cert0980_real_primal_bound (x : Fin lpqOrder10Cert0980.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0980 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0980 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0980 lpqOrder10Cert0980_valid x h

def lpqOrder10Cert0981 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2881,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 4, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 9, 9, 9, 0, 2, 1, 0, 9, 8, 7, 3, 8, 9, 1, 0, 3, 3, 9, 8, 7, 8, 4, 9, 1, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 1, 0, 6, 8, 7, 8, 8, 9, 1, 0, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0981_valid : lpqSparseCertificateCheck lpqOrder10Cert0981 = true := by
  decide +kernel

theorem lpqOrder10Cert0981_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0981 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0981_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0981.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0981 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0981 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0981 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0981 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0981 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0981 lpqOrder10Cert0981_semantic_valid) s

theorem lpqOrder10Cert0981_real_primal_bound (x : Fin lpqOrder10Cert0981.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0981 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0981 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0981 lpqOrder10Cert0981_valid x h

def lpqOrder10Cert0982 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2882,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 3, 2, 4, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 2, 6, 1, 7, 8, 8, 9, 1, 0, 1, 3, 7, 6, 2, 9, 9, 9, 0, 2, 3, 2, 6, 8, 9, 3, 8, 9, 1, 2, 3, 3, 6, 8, 9, 8, 4, 9, 1, 2, 4, 4, 7, 8, 9, 9, 9, 5, 0, 2, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 2, 7, 6, 7, 9, 9, 9, 0, 7, 1, 2, 6, 8, 9, 8, 8, 9, 1, 0, 8, 3, 7, 8, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0982_valid : lpqSparseCertificateCheck lpqOrder10Cert0982 = true := by
  decide +kernel

theorem lpqOrder10Cert0982_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0982 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0982_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0982.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0982 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0982 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0982 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0982 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0982 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0982 lpqOrder10Cert0982_semantic_valid) s

theorem lpqOrder10Cert0982_real_primal_bound (x : Fin lpqOrder10Cert0982.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0982 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0982 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0982 lpqOrder10Cert0982_valid x h

def lpqOrder10Cert0983 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2883,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 3, 2, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 9, 9, 9, 0, 2, 3, 2, 9, 8, 9, 3, 8, 9, 1, 0, 3, 3, 9, 8, 9, 8, 4, 9, 1, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 1, 0, 6, 8, 9, 8, 8, 9, 1, 0, 8, 3, 9, 6, 9, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 2), (1, 5), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0983_valid : lpqSparseCertificateCheck lpqOrder10Cert0983 = true := by
  decide +kernel

theorem lpqOrder10Cert0983_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0983 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0983_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0983.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0983 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0983 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0983 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0983 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0983 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0983 lpqOrder10Cert0983_semantic_valid) s

theorem lpqOrder10Cert0983_real_primal_bound (x : Fin lpqOrder10Cert0983.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0983 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0983 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0983 lpqOrder10Cert0983_valid x h

def lpqOrder10Cert0984 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2884,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 3, 2, 4, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 9, 8, 8, 9, 1, 0, 1, 1, 7, 9, 2, 9, 9, 9, 0, 2, 1, 2, 6, 8, 9, 3, 8, 9, 1, 2, 3, 3, 6, 8, 9, 8, 4, 9, 1, 2, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 9, 9, 9, 0, 7, 1, 2, 6, 8, 9, 8, 8, 9, 1, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(445, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0984_valid : lpqSparseCertificateCheck lpqOrder10Cert0984 = true := by
  decide +kernel

theorem lpqOrder10Cert0984_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0984 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0984_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0984.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0984 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0984 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0984 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0984 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0984 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0984 lpqOrder10Cert0984_semantic_valid) s

theorem lpqOrder10Cert0984_real_primal_bound (x : Fin lpqOrder10Cert0984.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0984 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0984 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0984 lpqOrder10Cert0984_valid x h

def lpqOrder10Cert0985 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2885,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 3, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 9, 8, 8, 9, 1, 0, 1, 1, 7, 9, 2, 9, 9, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 9, 1, 0, 3, 3, 9, 8, 9, 8, 4, 9, 1, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 1, 0, 6, 8, 9, 8, 8, 9, 1, 0, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0985_valid : lpqSparseCertificateCheck lpqOrder10Cert0985 = true := by
  decide +kernel

theorem lpqOrder10Cert0985_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0985 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0985_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0985.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0985 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0985 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0985 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0985 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0985 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0985 lpqOrder10Cert0985_semantic_valid) s

theorem lpqOrder10Cert0985_real_primal_bound (x : Fin lpqOrder10Cert0985.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0985 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0985 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0985 lpqOrder10Cert0985_valid x h

def lpqOrder10Cert0986 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2897,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 4, 2, 0, 2, 4, 6, 5, 1, 3, 5, 4, 2, 2, 0, 4, 6, 5, 1, 3, 5, 2, 2, 4, 4, 0, 2, 3, 3, 1, 1, 2, 4, 6, 6, 2, 0, 3, 5, 3, 1, 1, 3, 5, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 5, 4, 0, 2, 4, 1, 1, 3, 3, 1, 3, 2, 2, 0, 2, 1, 3, 5, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 7, 7, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 0, 8, 7, 2, 7, 8, 9, 0, 2, 1, 0, 8, 7, 7, 3, 8, 9, 0, 3, 1, 0, 8, 8, 7, 7, 4, 9, 0, 1, 4, 4, 9, 8, 7, 7, 9, 5, 0, 1, 0, 5, 6, 8, 7, 7, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 0, 8, 8, 7, 7, 8, 9, 0, 1, 8, 0, 9, 8, 7, 7, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (0, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(71, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0986_valid : lpqSparseCertificateCheck lpqOrder10Cert0986 = true := by
  decide +kernel

theorem lpqOrder10Cert0986_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0986 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0986_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0986.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0986 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0986 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0986 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0986 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0986 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0986 lpqOrder10Cert0986_semantic_valid) s

theorem lpqOrder10Cert0986_real_primal_bound (x : Fin lpqOrder10Cert0986.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0986 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0986 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0986 lpqOrder10Cert0986_valid x h

def lpqOrder10Cert0987 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2903,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 9, 8, 8, 9, 1, 0, 1, 1, 7, 9, 2, 9, 8, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 1, 6, 9, 9, 9, 8, 5, 1, 2, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 6, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 8, 9, 1, 2, 1, 9],
  demands := [(0, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0987_valid : lpqSparseCertificateCheck lpqOrder10Cert0987 = true := by
  decide +kernel

theorem lpqOrder10Cert0987_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0987 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0987_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0987.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0987 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0987 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0987 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0987 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0987 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0987 lpqOrder10Cert0987_semantic_valid) s

theorem lpqOrder10Cert0987_real_primal_bound (x : Fin lpqOrder10Cert0987.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0987 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0987 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0987 lpqOrder10Cert0987_valid x h

def lpqOrder10Cert0988 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2904,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 9, 8, 8, 9, 1, 0, 1, 1, 7, 9, 2, 9, 8, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0988_valid : lpqSparseCertificateCheck lpqOrder10Cert0988 = true := by
  decide +kernel

theorem lpqOrder10Cert0988_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0988 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0988_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0988.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0988 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0988 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0988 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0988 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0988 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0988 lpqOrder10Cert0988_semantic_valid) s

theorem lpqOrder10Cert0988_real_primal_bound (x : Fin lpqOrder10Cert0988.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0988 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0988 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0988 lpqOrder10Cert0988_valid x h

def lpqOrder10Cert0989 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2905,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 6, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 2, 6, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 5, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 0, 1, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 6, 9, 7, 9, 9, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 6, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 7, 8, 8, 9, 0, 0, 8, 1, 6, 9, 7, 9, 9, 9, 1, 0, 1, 9],
  demands := [(0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0989_valid : lpqSparseCertificateCheck lpqOrder10Cert0989 = true := by
  decide +kernel

theorem lpqOrder10Cert0989_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0989 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0989_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0989.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0989 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0989 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0989 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0989 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0989 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0989 lpqOrder10Cert0989_semantic_valid) s

theorem lpqOrder10Cert0989_real_primal_bound (x : Fin lpqOrder10Cert0989.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0989 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0989 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0989 lpqOrder10Cert0989_valid x h

def lpqOrder10Cert0990 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2906,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0990_valid : lpqSparseCertificateCheck lpqOrder10Cert0990 = true := by
  decide +kernel

theorem lpqOrder10Cert0990_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0990 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0990_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0990.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0990 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0990 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0990 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0990 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0990 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0990 lpqOrder10Cert0990_semantic_valid) s

theorem lpqOrder10Cert0990_real_primal_bound (x : Fin lpqOrder10Cert0990.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0990 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0990 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0990 lpqOrder10Cert0990_valid x h

def lpqOrder10Cert0991 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2907,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 0, 1, 3, 7, 6, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 7, 8, 9, 9, 9, 5, 0, 2, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 6, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 7, 8, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 5), (1, 2), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0991_valid : lpqSparseCertificateCheck lpqOrder10Cert0991 = true := by
  decide +kernel

theorem lpqOrder10Cert0991_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0991 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0991_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0991.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0991 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0991 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0991 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0991 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0991 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0991 lpqOrder10Cert0991_semantic_valid) s

theorem lpqOrder10Cert0991_real_primal_bound (x : Fin lpqOrder10Cert0991.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0991 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0991 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0991 lpqOrder10Cert0991_valid x h

def lpqOrder10Cert0992 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2908,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0992_valid : lpqSparseCertificateCheck lpqOrder10Cert0992 = true := by
  decide +kernel

theorem lpqOrder10Cert0992_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0992 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0992_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0992.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0992 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0992 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0992 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0992 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0992 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0992 lpqOrder10Cert0992_semantic_valid) s

theorem lpqOrder10Cert0992_real_primal_bound (x : Fin lpqOrder10Cert0992.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0992 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0992 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0992 lpqOrder10Cert0992_valid x h

def lpqOrder10Cert0993 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2909,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 9, 8, 8, 9, 1, 0, 1, 1, 7, 9, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 6, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0993_valid : lpqSparseCertificateCheck lpqOrder10Cert0993 = true := by
  decide +kernel

theorem lpqOrder10Cert0993_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0993 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0993_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0993.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0993 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0993 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0993 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0993 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0993 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0993 lpqOrder10Cert0993_semantic_valid) s

theorem lpqOrder10Cert0993_real_primal_bound (x : Fin lpqOrder10Cert0993.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0993 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0993 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0993 lpqOrder10Cert0993_valid x h

def lpqOrder10Cert0994 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2910,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 9, 8, 8, 9, 1, 0, 1, 1, 7, 9, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0994_valid : lpqSparseCertificateCheck lpqOrder10Cert0994 = true := by
  decide +kernel

theorem lpqOrder10Cert0994_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0994 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0994_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0994.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0994 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0994 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0994 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0994 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0994 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0994 lpqOrder10Cert0994_semantic_valid) s

theorem lpqOrder10Cert0994_real_primal_bound (x : Fin lpqOrder10Cert0994.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0994 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0994 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0994 lpqOrder10Cert0994_valid x h

def lpqOrder10Cert0995 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2920,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 2, 6, 8, 8, 3, 8, 9, 1, 2, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 1, 6, 9, 9, 9, 8, 5, 1, 2, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 8, 8, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 6, 9, 9, 9, 8, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0995_valid : lpqSparseCertificateCheck lpqOrder10Cert0995 = true := by
  decide +kernel

theorem lpqOrder10Cert0995_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0995 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0995_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0995.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0995 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0995 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0995 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0995 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0995 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0995 lpqOrder10Cert0995_semantic_valid) s

theorem lpqOrder10Cert0995_real_primal_bound (x : Fin lpqOrder10Cert0995.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0995 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0995 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0995 lpqOrder10Cert0995_valid x h

def lpqOrder10Cert0996 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2921,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 2, 9, 8, 8, 3, 8, 9, 1, 2, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 1, 9, 9, 9, 9, 8, 5, 0, 0, 1, 5, 6, 6, 7, 9, 8, 9, 6, 0, 1, 0, 7, 6, 7, 9, 8, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 9, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0996_valid : lpqSparseCertificateCheck lpqOrder10Cert0996 = true := by
  decide +kernel

theorem lpqOrder10Cert0996_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0996 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0996_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0996.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0996 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0996 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0996 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0996 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0996 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0996 lpqOrder10Cert0996_semantic_valid) s

theorem lpqOrder10Cert0996_real_primal_bound (x : Fin lpqOrder10Cert0996.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0996 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0996 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0996 lpqOrder10Cert0996_valid x h

def lpqOrder10Cert0997 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2922,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 9, 8, 8, 3, 8, 9, 1, 2, 3, 3, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0997_valid : lpqSparseCertificateCheck lpqOrder10Cert0997 = true := by
  decide +kernel

theorem lpqOrder10Cert0997_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0997 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0997_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0997.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0997 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0997 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0997 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0997 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0997 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0997 lpqOrder10Cert0997_semantic_valid) s

theorem lpqOrder10Cert0997_real_primal_bound (x : Fin lpqOrder10Cert0997.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0997 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0997 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0997 lpqOrder10Cert0997_valid x h

def lpqOrder10Cert0998 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2923,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 2, 6, 8, 8, 3, 8, 9, 1, 2, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 8, 8, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(511, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0998_valid : lpqSparseCertificateCheck lpqOrder10Cert0998 = true := by
  decide +kernel

theorem lpqOrder10Cert0998_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0998 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0998_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0998.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0998 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0998 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0998 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0998 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0998 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0998 lpqOrder10Cert0998_semantic_valid) s

theorem lpqOrder10Cert0998_real_primal_bound (x : Fin lpqOrder10Cert0998.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0998 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0998 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0998 lpqOrder10Cert0998_valid x h

def lpqOrder10Cert0999 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2924,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 2, 9, 8, 8, 3, 8, 9, 1, 2, 3, 3, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0999_valid : lpqSparseCertificateCheck lpqOrder10Cert0999 = true := by
  decide +kernel

theorem lpqOrder10Cert0999_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0999 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0999_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0999.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0999 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0999 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0999 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0999 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0999 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0999 lpqOrder10Cert0999_semantic_valid) s

theorem lpqOrder10Cert0999_real_primal_bound (x : Fin lpqOrder10Cert0999.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0999 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0999 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0999 lpqOrder10Cert0999_valid x h

def lpqOrder10Cert1000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2928,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1000_valid : lpqSparseCertificateCheck lpqOrder10Cert1000 = true := by
  decide +kernel

theorem lpqOrder10Cert1000_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1000 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1000_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1000.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1000 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1000 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1000 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1000 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1000 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1000 lpqOrder10Cert1000_semantic_valid) s

theorem lpqOrder10Cert1000_real_primal_bound (x : Fin lpqOrder10Cert1000.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1000 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1000 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1000 lpqOrder10Cert1000_valid x h

def lpqOrder10Cert1001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2929,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 6, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1001_valid : lpqSparseCertificateCheck lpqOrder10Cert1001 = true := by
  decide +kernel

theorem lpqOrder10Cert1001_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1001 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1001_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1001.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1001 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1001 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1001 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1001 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1001 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1001 lpqOrder10Cert1001_semantic_valid) s

theorem lpqOrder10Cert1001_real_primal_bound (x : Fin lpqOrder10Cert1001.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1001 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1001 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1001 lpqOrder10Cert1001_valid x h

def lpqOrder10Cert1002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2930,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1002_valid : lpqSparseCertificateCheck lpqOrder10Cert1002 = true := by
  decide +kernel

theorem lpqOrder10Cert1002_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1002 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1002_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1002.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1002 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1002 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1002 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1002 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1002 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1002 lpqOrder10Cert1002_semantic_valid) s

theorem lpqOrder10Cert1002_real_primal_bound (x : Fin lpqOrder10Cert1002.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1002 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1002 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1002 lpqOrder10Cert1002_valid x h

def lpqOrder10Cert1003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2932,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 6, 6, 1, 1, 3, 5, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 6, 4, 4, 2, 0, 2, 5, 5, 3, 1, 6, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 3, 1, 3, 5, 5, 2, 0, 2, 4, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 5, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 3, 6, 1, 8, 8, 9, 9, 1, 0, 1, 3, 7, 8, 2, 8, 9, 9, 0, 2, 2, 3, 6, 8, 8, 3, 9, 9, 1, 2, 3, 3, 6, 8, 8, 9, 4, 9, 1, 2, 3, 4, 6, 8, 8, 9, 9, 5, 1, 2, 3, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 3, 7, 6, 7, 8, 9, 9, 0, 7, 2, 3, 6, 8, 8, 8, 9, 9, 1, 2, 8, 3, 6, 8, 8, 9, 9, 9, 1, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 49, 49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1003_valid : lpqSparseCertificateCheck lpqOrder10Cert1003 = true := by
  decide +kernel

theorem lpqOrder10Cert1003_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1003 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1003_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1003.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1003 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1003 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1003 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1003 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1003 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1003 lpqOrder10Cert1003_semantic_valid) s

theorem lpqOrder10Cert1003_real_primal_bound (x : Fin lpqOrder10Cert1003.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1003 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1003 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1003 lpqOrder10Cert1003_valid x h

def lpqOrder10Cert1004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2933,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 2, 5, 5, 3, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 3, 1, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 3, 6, 1, 8, 8, 9, 9, 1, 0, 1, 3, 7, 8, 2, 8, 9, 9, 0, 2, 2, 3, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 8, 8, 8, 9, 4, 9, 0, 0, 3, 4, 8, 8, 8, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 3, 7, 6, 7, 8, 9, 9, 0, 7, 0, 3, 8, 8, 8, 8, 9, 9, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1004_valid : lpqSparseCertificateCheck lpqOrder10Cert1004 = true := by
  decide +kernel

theorem lpqOrder10Cert1004_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1004 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1004_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1004.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1004 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1004 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1004 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1004 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1004 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1004 lpqOrder10Cert1004_semantic_valid) s

theorem lpqOrder10Cert1004_real_primal_bound (x : Fin lpqOrder10Cert1004.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1004 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1004 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1004 lpqOrder10Cert1004_valid x h

def lpqOrder10Cert1005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2934,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 6, 1, 1, 3, 5, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 6, 6, 8, 3, 1, 5, 7, 4, 2, 6, 0, 2, 2, 3, 5, 1, 1, 4, 2, 6, 2, 0, 2, 3, 5, 1, 1, 6, 4, 8, 2, 2, 0, 5, 7, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 5, 5, 7, 2, 0, 4, 6, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 5, 3, 7, 1, 1, 1, 4, 6, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 3, 6, 1, 7, 8, 8, 9, 1, 0, 1, 3, 7, 6, 2, 8, 8, 9, 0, 2, 1, 3, 6, 8, 7, 3, 8, 9, 1, 0, 3, 3, 6, 8, 7, 8, 4, 9, 1, 0, 4, 4, 6, 8, 7, 9, 9, 5, 1, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 3, 7, 6, 7, 8, 8, 9, 0, 7, 1, 3, 6, 8, 7, 8, 8, 9, 1, 0, 8, 3, 6, 8, 7, 9, 9, 9, 1, 0, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 8), (7, 9)],
  weights := [25, 25, 49, 25, 25, 49, 49, 81, 25, 25, 49],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (412, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1005_valid : lpqSparseCertificateCheck lpqOrder10Cert1005 = true := by
  decide +kernel

theorem lpqOrder10Cert1005_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1005 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1005_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1005.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1005 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1005 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1005 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1005 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1005 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1005 lpqOrder10Cert1005_semantic_valid) s

theorem lpqOrder10Cert1005_real_primal_bound (x : Fin lpqOrder10Cert1005.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1005 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1005 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1005 lpqOrder10Cert1005_valid x h

def lpqOrder10Cert1006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2935,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 4, 4, 6, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 4, 6, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 7, 8, 8, 9, 1, 0, 1, 3, 7, 6, 2, 8, 8, 9, 0, 2, 0, 3, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 8, 8, 7, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 6, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 8, 8, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (33, ((1 : ℚ) / (2 : ℚ))), (66, ((24 : ℚ) / (1 : ℚ))), (284, ((24 : ℚ) / (1 : ℚ))), (413, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((149 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1006_valid : lpqSparseCertificateCheck lpqOrder10Cert1006 = true := by
  decide +kernel

theorem lpqOrder10Cert1006_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1006 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1006_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1006.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1006 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1006 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1006 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1006 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1006 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1006 lpqOrder10Cert1006_semantic_valid) s

theorem lpqOrder10Cert1006_real_primal_bound (x : Fin lpqOrder10Cert1006.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1006 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1006 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1006 lpqOrder10Cert1006_valid x h

def lpqOrder10Cert1007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2936,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 6, 1, 1, 3, 5, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 6, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 5, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 3, 6, 1, 8, 8, 8, 9, 1, 0, 1, 3, 7, 8, 2, 8, 8, 9, 0, 2, 2, 3, 6, 8, 8, 3, 8, 9, 1, 2, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 4, 6, 8, 8, 9, 9, 5, 1, 2, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 3, 7, 6, 7, 8, 8, 9, 0, 7, 2, 3, 6, 8, 8, 8, 8, 9, 1, 2, 8, 3, 6, 8, 8, 9, 9, 9, 1, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1007_valid : lpqSparseCertificateCheck lpqOrder10Cert1007 = true := by
  decide +kernel

theorem lpqOrder10Cert1007_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1007 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1007_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1007.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1007 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1007 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1007 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1007 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1007 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1007 lpqOrder10Cert1007_semantic_valid) s

theorem lpqOrder10Cert1007_real_primal_bound (x : Fin lpqOrder10Cert1007.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1007 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1007 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1007 lpqOrder10Cert1007_valid x h

end Erdos23
