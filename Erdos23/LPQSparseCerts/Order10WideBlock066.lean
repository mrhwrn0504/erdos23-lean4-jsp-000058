module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3168 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9389,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 9, 8, 0, 0, 2, 0, 0, 5, 1, 8, 9, 8, 1, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 9, 9, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 5, 8, 9, 8, 5, 0, 2, 0, 0, 6, 6, 8, 9, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 9, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3168_valid : lpqSparseCertificateCheck lpqOrder10Cert3168 = true := by
  decide +kernel

theorem lpqOrder10Cert3168_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3168 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3168_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3168.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3168 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3168 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3168 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3168 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3168 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3168 lpqOrder10Cert3168_semantic_valid) s

theorem lpqOrder10Cert3168_real_primal_bound (x : Fin lpqOrder10Cert3168.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3168 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3168 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3168 lpqOrder10Cert3168_valid x h

def lpqOrder10Cert3169 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9395,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 2, 4, 1, 1, 3, 5, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 7, 0, 0, 2, 0, 2, 6, 1, 8, 7, 7, 0, 1, 2, 1, 2, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 2, 3, 8, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 6, 8, 7, 7, 5, 0, 2, 0, 2, 6, 6, 8, 7, 7, 0, 6, 2, 0, 2, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 7, 7, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3169_valid : lpqSparseCertificateCheck lpqOrder10Cert3169 = true := by
  decide +kernel

theorem lpqOrder10Cert3169_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3169 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3169_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3169.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3169 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3169 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3169 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3169 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3169 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3169 lpqOrder10Cert3169_semantic_valid) s

theorem lpqOrder10Cert3169_real_primal_bound (x : Fin lpqOrder10Cert3169.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3169 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3169 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3169 lpqOrder10Cert3169_valid x h

def lpqOrder10Cert3170 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9396,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 4, 2, 0, 2, 4, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 5, 1, 3, 1, 1, 5, 5, 3, 3, 0, 6, 2, 4, 2, 5, 1, 1, 3, 5, 6, 0, 4, 2, 4, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 3, 0, 7, 1, 6, 8, 7, 0, 1, 3, 1, 3, 7, 6, 2, 8, 7, 0, 2, 3, 2, 3, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 3, 4, 5, 8, 8, 7, 7, 5, 1, 0, 3, 0, 7, 6, 6, 8, 7, 0, 6, 3, 1, 3, 7, 8, 8, 7, 7, 0, 1, 7, 3, 0, 7, 8, 8, 8, 7, 0, 1, 3, 8, 3, 9, 8, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 1), (0, 2), (1, 4), (2, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3170_valid : lpqSparseCertificateCheck lpqOrder10Cert3170 = true := by
  decide +kernel

theorem lpqOrder10Cert3170_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3170 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3170_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3170.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3170 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3170 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3170 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3170 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3170 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3170 lpqOrder10Cert3170_semantic_valid) s

theorem lpqOrder10Cert3170_real_primal_bound (x : Fin lpqOrder10Cert3170.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3170 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3170 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3170 lpqOrder10Cert3170_valid x h

def lpqOrder10Cert3171 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9397,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 1, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 8, 8, 9, 0, 0, 2, 0, 2, 5, 1, 8, 8, 9, 1, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 3, 8, 8, 9, 9, 4, 0, 0, 2, 2, 4, 5, 5, 8, 8, 9, 5, 0, 2, 0, 2, 6, 6, 8, 8, 9, 0, 6, 2, 0, 2, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3171_valid : lpqSparseCertificateCheck lpqOrder10Cert3171 = true := by
  decide +kernel

theorem lpqOrder10Cert3171_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3171 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3171_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3171.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3171 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3171 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3171 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3171 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3171 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3171 lpqOrder10Cert3171_semantic_valid) s

theorem lpqOrder10Cert3171_real_primal_bound (x : Fin lpqOrder10Cert3171.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3171 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3171 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3171 lpqOrder10Cert3171_valid x h

def lpqOrder10Cert3172 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9398,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 4, 1, 2, 1, 3, 0, 2, 5, 5, 2, 1, 4, 1, 4, 3, 2, 0, 5, 5, 2, 1, 4, 1, 4, 2, 5, 5, 0, 2, 3, 6, 1, 4, 1, 2, 5, 5, 2, 0, 3, 6, 1, 4, 1, 1, 2, 2, 3, 3, 0, 3, 2, 1, 2, 4, 1, 1, 6, 6, 3, 0, 5, 2, 5, 1, 4, 4, 1, 1, 2, 5, 0, 3, 2, 2, 1, 1, 4, 4, 1, 2, 3, 0, 3, 1, 4, 4, 1, 1, 2, 5, 2, 3, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 5, 0, 5, 1, 6, 7, 7, 8, 1, 0, 1, 0, 5, 6, 2, 7, 7, 8, 2, 0, 2, 0, 7, 8, 8, 3, 7, 0, 1, 3, 5, 3, 7, 8, 8, 7, 4, 0, 1, 4, 5, 4, 5, 8, 8, 7, 7, 5, 1, 0, 5, 0, 5, 6, 6, 7, 7, 8, 6, 0, 1, 0, 7, 8, 8, 7, 7, 0, 1, 7, 5, 0, 5, 8, 8, 7, 7, 8, 1, 0, 8, 0, 9, 8, 8, 9, 9, 0, 1, 0, 5, 9],
  demands := [(0, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 6), (3, 8), (4, 6), (4, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 49, 25],
  dualCuts := [(163, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3172_valid : lpqSparseCertificateCheck lpqOrder10Cert3172 = true := by
  decide +kernel

theorem lpqOrder10Cert3172_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3172 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3172_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3172.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3172 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3172 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3172 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3172 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3172 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3172 lpqOrder10Cert3172_semantic_valid) s

theorem lpqOrder10Cert3172_real_primal_bound (x : Fin lpqOrder10Cert3172.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3172 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3172 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3172 lpqOrder10Cert3172_valid x h

def lpqOrder10Cert3173 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9399,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 4, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 5, 3, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 8, 7, 8, 0, 0, 2, 0, 2, 5, 1, 8, 7, 8, 1, 1, 2, 1, 2, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 5, 8, 7, 8, 5, 0, 2, 0, 2, 6, 6, 8, 7, 8, 0, 6, 2, 0, 2, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 7, 8, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 3), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(326, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3173_valid : lpqSparseCertificateCheck lpqOrder10Cert3173 = true := by
  decide +kernel

theorem lpqOrder10Cert3173_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3173 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3173_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3173.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3173 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3173 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3173 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3173 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3173 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3173 lpqOrder10Cert3173_semantic_valid) s

theorem lpqOrder10Cert3173_real_primal_bound (x : Fin lpqOrder10Cert3173.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3173 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3173 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3173 lpqOrder10Cert3173_valid x h

def lpqOrder10Cert3174 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9401,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 4, 4, 1, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 3, 5, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 9, 9, 0, 0, 2, 2, 0, 5, 1, 9, 9, 9, 1, 1, 2, 2, 0, 9, 5, 2, 7, 8, 0, 0, 2, 2, 2, 9, 5, 7, 3, 8, 0, 0, 3, 3, 3, 9, 5, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 5, 7, 7, 8, 0, 0, 7, 2, 2, 9, 5, 8, 8, 8, 0, 0, 2, 8, 2, 9, 5, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3174_valid : lpqSparseCertificateCheck lpqOrder10Cert3174 = true := by
  decide +kernel

theorem lpqOrder10Cert3174_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3174 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3174_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3174.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3174 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3174 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3174 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3174 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3174 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3174 lpqOrder10Cert3174_semantic_valid) s

theorem lpqOrder10Cert3174_real_primal_bound (x : Fin lpqOrder10Cert3174.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3174 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3174 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3174 lpqOrder10Cert3174_valid x h

def lpqOrder10Cert3175 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9402,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 9, 9, 0, 0, 2, 2, 0, 5, 1, 9, 9, 9, 1, 1, 2, 2, 1, 9, 9, 2, 7, 8, 0, 0, 2, 2, 2, 9, 9, 7, 3, 8, 0, 0, 3, 3, 3, 9, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 9, 7, 7, 8, 0, 0, 7, 2, 2, 9, 9, 8, 8, 8, 0, 0, 2, 8, 2, 9, 9, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3175_valid : lpqSparseCertificateCheck lpqOrder10Cert3175 = true := by
  decide +kernel

theorem lpqOrder10Cert3175_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3175 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3175_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3175.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3175 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3175 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3175 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3175 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3175 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3175 lpqOrder10Cert3175_semantic_valid) s

theorem lpqOrder10Cert3175_real_primal_bound (x : Fin lpqOrder10Cert3175.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3175 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3175 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3175 lpqOrder10Cert3175_valid x h

def lpqOrder10Cert3176 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9403,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 7)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 1, 2, 0, 2, 4, 4, 6, 1, 5, 1, 3, 2, 2, 0, 4, 4, 6, 1, 5, 1, 3, 2, 4, 4, 0, 2, 2, 3, 1, 3, 1, 2, 4, 4, 2, 0, 2, 3, 1, 3, 1, 4, 6, 6, 2, 2, 0, 5, 1, 5, 3, 1, 1, 1, 3, 3, 5, 0, 4, 2, 2, 3, 5, 5, 1, 1, 1, 4, 0, 4, 2, 1, 1, 1, 3, 3, 5, 2, 4, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 9, 7, 0, 3, 0, 0, 6, 1, 6, 9, 9, 7, 1, 3, 1, 0, 6, 6, 2, 9, 9, 7, 2, 3, 2, 0, 9, 6, 6, 3, 7, 7, 0, 3, 0, 3, 9, 6, 6, 7, 4, 7, 0, 4, 0, 4, 9, 6, 6, 7, 7, 5, 0, 5, 0, 3, 6, 6, 6, 9, 9, 7, 6, 3, 0, 0, 9, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 8, 8, 9, 9, 7, 0, 3, 8, 0, 9, 6, 6, 9, 9, 7, 0, 3, 0, 9],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3176_valid : lpqSparseCertificateCheck lpqOrder10Cert3176 = true := by
  decide +kernel

theorem lpqOrder10Cert3176_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3176 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3176_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3176.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3176 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3176 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3176 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3176 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3176 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3176 lpqOrder10Cert3176_semantic_valid) s

theorem lpqOrder10Cert3176_real_primal_bound (x : Fin lpqOrder10Cert3176.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3176 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3176 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3176 lpqOrder10Cert3176_valid x h

def lpqOrder10Cert3177 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9406,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 1, 5, 1, 9, 9, 9, 1, 1, 2, 0, 1, 8, 9, 2, 7, 8, 0, 0, 2, 2, 2, 8, 9, 7, 3, 8, 0, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 1, 6, 6, 8, 8, 8, 0, 6, 2, 0, 1, 8, 9, 7, 7, 8, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 5, 9, 9, 9, 9, 1, 1, 2, 2, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3177_valid : lpqSparseCertificateCheck lpqOrder10Cert3177 = true := by
  decide +kernel

theorem lpqOrder10Cert3177_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3177 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3177_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3177.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3177 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3177 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3177 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3177 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3177 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3177 lpqOrder10Cert3177_semantic_valid) s

theorem lpqOrder10Cert3177_real_primal_bound (x : Fin lpqOrder10Cert3177.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3177 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3177 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3177 lpqOrder10Cert3177_valid x h

def lpqOrder10Cert3178 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9407,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 9, 9, 9, 1, 1, 2, 0, 1, 8, 9, 2, 7, 8, 0, 0, 2, 2, 2, 8, 9, 7, 3, 8, 0, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 9, 7, 7, 8, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3178_valid : lpqSparseCertificateCheck lpqOrder10Cert3178 = true := by
  decide +kernel

theorem lpqOrder10Cert3178_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3178 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3178_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3178.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3178 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3178 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3178 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3178 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3178 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3178 lpqOrder10Cert3178_semantic_valid) s

theorem lpqOrder10Cert3178_real_primal_bound (x : Fin lpqOrder10Cert3178.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3178 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3178 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3178 lpqOrder10Cert3178_valid x h

def lpqOrder10Cert3179 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9411,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 8, 8, 8, 1, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3179_valid : lpqSparseCertificateCheck lpqOrder10Cert3179 = true := by
  decide +kernel

theorem lpqOrder10Cert3179_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3179 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3179_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3179.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3179 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3179 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3179 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3179 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3179 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3179 lpqOrder10Cert3179_semantic_valid) s

theorem lpqOrder10Cert3179_real_primal_bound (x : Fin lpqOrder10Cert3179.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3179 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3179 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3179 lpqOrder10Cert3179_valid x h

def lpqOrder10Cert3180 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9417,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 9, 0, 0, 0, 1, 0, 6, 1, 6, 8, 8, 0, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 2, 2, 0, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 9, 9, 5, 0, 0, 1, 0, 6, 6, 6, 9, 9, 0, 6, 0, 1, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 3, 9, 6, 6, 9, 9, 0, 0, 0, 3, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3180_valid : lpqSparseCertificateCheck lpqOrder10Cert3180 = true := by
  decide +kernel

theorem lpqOrder10Cert3180_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3180 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3180_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3180.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3180 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3180 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3180 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3180 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3180 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3180 lpqOrder10Cert3180_semantic_valid) s

theorem lpqOrder10Cert3180_real_primal_bound (x : Fin lpqOrder10Cert3180.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3180 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3180 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3180 lpqOrder10Cert3180_valid x h

def lpqOrder10Cert3181 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9420,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 7, 7, 9, 9, 1, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 7, 7, 4, 9, 0, 0, 0, 4, 9, 9, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3181_valid : lpqSparseCertificateCheck lpqOrder10Cert3181 = true := by
  decide +kernel

theorem lpqOrder10Cert3181_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3181 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3181_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3181.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3181 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3181 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3181 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3181 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3181 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3181 lpqOrder10Cert3181_semantic_valid) s

theorem lpqOrder10Cert3181_real_primal_bound (x : Fin lpqOrder10Cert3181.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3181 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3181 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3181 lpqOrder10Cert3181_valid x h

def lpqOrder10Cert3182 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9421,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 0, 0, 6, 1, 6, 8, 8, 0, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 2, 2, 0, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 0, 0, 6, 6, 6, 8, 8, 0, 6, 0, 0, 0, 7, 7, 7, 8, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3182_valid : lpqSparseCertificateCheck lpqOrder10Cert3182 = true := by
  decide +kernel

theorem lpqOrder10Cert3182_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3182 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3182_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3182.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3182 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3182 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3182 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3182 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3182 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3182 lpqOrder10Cert3182_semantic_valid) s

theorem lpqOrder10Cert3182_real_primal_bound (x : Fin lpqOrder10Cert3182.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3182 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3182 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3182 lpqOrder10Cert3182_valid x h

def lpqOrder10Cert3183 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9422,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 0, 0, 6, 1, 6, 8, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 0, 0, 6, 6, 6, 8, 8, 0, 6, 0, 0, 0, 7, 7, 7, 8, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3183_valid : lpqSparseCertificateCheck lpqOrder10Cert3183 = true := by
  decide +kernel

theorem lpqOrder10Cert3183_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3183 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3183_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3183.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3183 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3183 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3183 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3183 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3183 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3183 lpqOrder10Cert3183_semantic_valid) s

theorem lpqOrder10Cert3183_real_primal_bound (x : Fin lpqOrder10Cert3183.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3183 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3183 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3183 lpqOrder10Cert3183_valid x h

def lpqOrder10Cert3184 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9424,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 1, 1, 1, 0, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3184_valid : lpqSparseCertificateCheck lpqOrder10Cert3184 = true := by
  decide +kernel

theorem lpqOrder10Cert3184_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3184 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3184_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3184.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3184 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3184 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3184 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3184 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3184 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3184 lpqOrder10Cert3184_semantic_valid) s

theorem lpqOrder10Cert3184_real_primal_bound (x : Fin lpqOrder10Cert3184.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3184 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3184 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3184 lpqOrder10Cert3184_valid x h

def lpqOrder10Cert3185 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9426,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3185_valid : lpqSparseCertificateCheck lpqOrder10Cert3185 = true := by
  decide +kernel

theorem lpqOrder10Cert3185_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3185 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3185_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3185.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3185 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3185 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3185 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3185 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3185 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3185 lpqOrder10Cert3185_semantic_valid) s

theorem lpqOrder10Cert3185_real_primal_bound (x : Fin lpqOrder10Cert3185.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3185 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3185 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3185 lpqOrder10Cert3185_valid x h

def lpqOrder10Cert3186 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9433,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 1, 1, 6, 1, 6, 8, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 2, 2, 2, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 1, 1, 6, 6, 6, 8, 8, 0, 6, 0, 1, 1, 7, 7, 7, 8, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3186_valid : lpqSparseCertificateCheck lpqOrder10Cert3186 = true := by
  decide +kernel

theorem lpqOrder10Cert3186_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3186 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3186_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3186.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3186 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3186 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3186 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3186 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3186 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3186 lpqOrder10Cert3186_semantic_valid) s

theorem lpqOrder10Cert3186_real_primal_bound (x : Fin lpqOrder10Cert3186.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3186 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3186 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3186 lpqOrder10Cert3186_valid x h

def lpqOrder10Cert3187 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9434,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 9, 0, 0, 2, 0, 0, 5, 1, 8, 8, 9, 1, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 2, 9, 9, 7, 7, 4, 0, 0, 4, 2, 4, 5, 5, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3187_valid : lpqSparseCertificateCheck lpqOrder10Cert3187 = true := by
  decide +kernel

theorem lpqOrder10Cert3187_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3187 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3187_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3187.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3187 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3187 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3187 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3187 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3187 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3187 lpqOrder10Cert3187_semantic_valid) s

theorem lpqOrder10Cert3187_real_primal_bound (x : Fin lpqOrder10Cert3187.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3187 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3187 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3187 lpqOrder10Cert3187_valid x h

def lpqOrder10Cert3188 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9435,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 0, 0, 0, 2, 5, 1, 7, 7, 8, 1, 1, 1, 1, 2, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 7, 7, 8, 5, 0, 0, 0, 2, 6, 6, 7, 7, 8, 0, 6, 0, 0, 2, 7, 7, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 7, 7, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3188_valid : lpqSparseCertificateCheck lpqOrder10Cert3188 = true := by
  decide +kernel

theorem lpqOrder10Cert3188_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3188 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3188_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3188.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3188 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3188 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3188 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3188 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3188 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3188 lpqOrder10Cert3188_semantic_valid) s

theorem lpqOrder10Cert3188_real_primal_bound (x : Fin lpqOrder10Cert3188.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3188 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3188 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3188 lpqOrder10Cert3188_valid x h

def lpqOrder10Cert3189 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9439,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 4, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 1, 1, 1, 3, 5, 5, 0, 2, 4, 2, 4, 1, 1, 3, 5, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 8, 7, 7, 0, 0, 2, 0, 2, 5, 1, 8, 7, 7, 1, 1, 2, 1, 2, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 2, 3, 8, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 5, 8, 7, 7, 5, 0, 2, 0, 2, 6, 6, 8, 7, 7, 0, 6, 2, 0, 2, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 7, 7, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3189_valid : lpqSparseCertificateCheck lpqOrder10Cert3189 = true := by
  decide +kernel

theorem lpqOrder10Cert3189_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3189 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3189_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3189.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3189 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3189 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3189 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3189 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3189 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3189 lpqOrder10Cert3189_semantic_valid) s

theorem lpqOrder10Cert3189_real_primal_bound (x : Fin lpqOrder10Cert3189.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3189 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3189 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3189 lpqOrder10Cert3189_valid x h

def lpqOrder10Cert3190 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9440,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 1, 1, 1, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 8, 8, 7, 0, 0, 2, 0, 2, 5, 1, 8, 8, 7, 1, 1, 2, 1, 2, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 5, 8, 8, 7, 5, 0, 2, 0, 2, 6, 6, 8, 8, 7, 0, 6, 2, 0, 2, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 7, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3190_valid : lpqSparseCertificateCheck lpqOrder10Cert3190 = true := by
  decide +kernel

theorem lpqOrder10Cert3190_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3190 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3190_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3190.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3190 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3190 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3190 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3190 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3190 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3190 lpqOrder10Cert3190_semantic_valid) s

theorem lpqOrder10Cert3190_real_primal_bound (x : Fin lpqOrder10Cert3190.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3190 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3190 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3190 lpqOrder10Cert3190_valid x h

def lpqOrder10Cert3191 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9442,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 4, 4, 1, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 5, 1, 1, 1, 4, 4, 0, 2, 2, 3, 5, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 9, 9, 0, 0, 2, 2, 0, 5, 1, 9, 9, 9, 1, 1, 2, 2, 0, 9, 5, 2, 7, 7, 0, 0, 2, 2, 2, 9, 5, 7, 3, 7, 0, 0, 3, 3, 3, 9, 5, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 5, 7, 7, 7, 0, 0, 7, 2, 2, 9, 5, 8, 8, 8, 0, 0, 2, 8, 2, 9, 5, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3191_valid : lpqSparseCertificateCheck lpqOrder10Cert3191 = true := by
  decide +kernel

theorem lpqOrder10Cert3191_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3191 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3191_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3191.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3191 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3191 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3191 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3191 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3191 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3191 lpqOrder10Cert3191_semantic_valid) s

theorem lpqOrder10Cert3191_real_primal_bound (x : Fin lpqOrder10Cert3191.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3191 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3191 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3191 lpqOrder10Cert3191_valid x h

def lpqOrder10Cert3192 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9443,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 9, 9, 0, 0, 2, 2, 0, 5, 1, 9, 9, 9, 1, 1, 2, 2, 1, 9, 9, 2, 7, 7, 0, 0, 2, 2, 2, 9, 9, 7, 3, 7, 0, 0, 3, 3, 3, 9, 9, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 9, 7, 7, 7, 0, 0, 7, 2, 2, 9, 9, 8, 8, 8, 0, 0, 2, 8, 2, 9, 9, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3192_valid : lpqSparseCertificateCheck lpqOrder10Cert3192 = true := by
  decide +kernel

theorem lpqOrder10Cert3192_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3192 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3192_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3192.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3192 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3192 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3192 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3192 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3192 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3192 lpqOrder10Cert3192_semantic_valid) s

theorem lpqOrder10Cert3192_real_primal_bound (x : Fin lpqOrder10Cert3192.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3192 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3192 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3192 lpqOrder10Cert3192_valid x h

def lpqOrder10Cert3193 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9444,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 0, 0, 6, 6, 2, 8, 8, 8, 2, 2, 0, 0, 8, 6, 6, 3, 8, 8, 0, 0, 3, 3, 8, 6, 6, 8, 4, 8, 0, 0, 4, 4, 8, 6, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3193_valid : lpqSparseCertificateCheck lpqOrder10Cert3193 = true := by
  decide +kernel

theorem lpqOrder10Cert3193_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3193 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3193_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3193.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3193 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3193 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3193 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3193 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3193 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3193 lpqOrder10Cert3193_semantic_valid) s

theorem lpqOrder10Cert3193_real_primal_bound (x : Fin lpqOrder10Cert3193.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3193 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3193 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3193 lpqOrder10Cert3193_valid x h

def lpqOrder10Cert3194 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9445,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 1, 5, 1, 9, 9, 9, 1, 1, 2, 0, 1, 8, 9, 2, 7, 7, 0, 0, 2, 2, 2, 8, 9, 7, 3, 7, 0, 0, 3, 3, 3, 8, 9, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 1, 6, 6, 8, 8, 8, 0, 6, 2, 0, 1, 8, 9, 7, 7, 7, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 5, 9, 9, 9, 9, 1, 1, 2, 2, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3194_valid : lpqSparseCertificateCheck lpqOrder10Cert3194 = true := by
  decide +kernel

theorem lpqOrder10Cert3194_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3194 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3194_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3194.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3194 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3194 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3194 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3194 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3194 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3194 lpqOrder10Cert3194_semantic_valid) s

theorem lpqOrder10Cert3194_real_primal_bound (x : Fin lpqOrder10Cert3194.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3194 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3194 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3194 lpqOrder10Cert3194_valid x h

def lpqOrder10Cert3195 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9446,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 9, 9, 9, 1, 1, 2, 0, 1, 8, 9, 2, 7, 7, 0, 0, 2, 2, 2, 8, 9, 7, 3, 7, 0, 0, 3, 3, 3, 8, 9, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 9, 7, 7, 7, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3195_valid : lpqSparseCertificateCheck lpqOrder10Cert3195 = true := by
  decide +kernel

theorem lpqOrder10Cert3195_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3195 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3195_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3195.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3195 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3195 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3195 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3195 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3195 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3195 lpqOrder10Cert3195_semantic_valid) s

theorem lpqOrder10Cert3195_real_primal_bound (x : Fin lpqOrder10Cert3195.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3195 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3195 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3195 lpqOrder10Cert3195_valid x h

def lpqOrder10Cert3196 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9450,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 8, 8, 8, 1, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3196_valid : lpqSparseCertificateCheck lpqOrder10Cert3196 = true := by
  decide +kernel

theorem lpqOrder10Cert3196_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3196 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3196_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3196.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3196 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3196 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3196 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3196 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3196 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3196 lpqOrder10Cert3196_semantic_valid) s

theorem lpqOrder10Cert3196_real_primal_bound (x : Fin lpqOrder10Cert3196.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3196 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3196 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3196 lpqOrder10Cert3196_valid x h

def lpqOrder10Cert3197 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9452,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3197_valid : lpqSparseCertificateCheck lpqOrder10Cert3197 = true := by
  decide +kernel

theorem lpqOrder10Cert3197_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3197 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3197_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3197.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3197 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3197 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3197 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3197 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3197 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3197 lpqOrder10Cert3197_semantic_valid) s

theorem lpqOrder10Cert3197_real_primal_bound (x : Fin lpqOrder10Cert3197.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3197 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3197 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3197 lpqOrder10Cert3197_valid x h

def lpqOrder10Cert3198 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9454,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 7, 7, 7, 5, 0, 0, 1, 0, 6, 6, 7, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3198_valid : lpqSparseCertificateCheck lpqOrder10Cert3198 = true := by
  decide +kernel

theorem lpqOrder10Cert3198_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3198 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3198_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3198.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3198 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3198 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3198 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3198 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3198 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3198 lpqOrder10Cert3198_semantic_valid) s

theorem lpqOrder10Cert3198_real_primal_bound (x : Fin lpqOrder10Cert3198.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3198 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3198 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3198 lpqOrder10Cert3198_valid x h

def lpqOrder10Cert3199 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9467,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 7, 7, 8, 0, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 1, 2, 2, 0, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 7, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3199_valid : lpqSparseCertificateCheck lpqOrder10Cert3199 = true := by
  decide +kernel

theorem lpqOrder10Cert3199_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3199 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3199_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3199.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3199 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3199 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3199 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3199 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3199 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3199 lpqOrder10Cert3199_semantic_valid) s

theorem lpqOrder10Cert3199_real_primal_bound (x : Fin lpqOrder10Cert3199.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3199 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3199 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3199 lpqOrder10Cert3199_valid x h

def lpqOrder10Cert3200 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9468,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 1, 2, 1, 2, 0, 2, 2, 3, 3, 1, 1, 2, 3, 2, 2, 0, 2, 3, 3, 1, 3, 2, 1, 2, 2, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 2, 1, 3, 3, 3, 2, 0, 2, 2, 1, 2, 1, 1, 1, 3, 2, 2, 0, 2, 1, 2, 1, 1, 3, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 1, 1, 3, 1, 1, 2, 2, 2, 2, 1, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 5, 0, 6, 1, 6, 7, 8, 0, 1, 1, 6, 0, 6, 6, 2, 9, 8, 0, 2, 0, 6, 2, 7, 7, 9, 3, 8, 0, 0, 3, 7, 3, 5, 6, 6, 7, 4, 8, 8, 8, 4, 8, 5, 6, 6, 7, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 0, 6, 0, 6, 0, 7, 7, 6, 7, 8, 0, 0, 7, 7, 0, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 6, 9, 9, 8, 0, 0, 0, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3200_valid : lpqSparseCertificateCheck lpqOrder10Cert3200 = true := by
  decide +kernel

theorem lpqOrder10Cert3200_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3200 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3200_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3200.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3200 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3200 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3200 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3200 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3200 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3200 lpqOrder10Cert3200_semantic_valid) s

theorem lpqOrder10Cert3200_real_primal_bound (x : Fin lpqOrder10Cert3200.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3200 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3200 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3200 lpqOrder10Cert3200_valid x h

def lpqOrder10Cert3201 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9470,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 3, 1, 3, 3, 3, 5, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 2, 5, 6, 6, 7, 8, 5, 0, 0, 1, 0, 6, 6, 6, 7, 8, 0, 6, 0, 1, 0, 7, 7, 6, 7, 8, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 6, 9, 9, 8, 0, 0, 0, 2, 9],
  demands := [(0, 4), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3201_valid : lpqSparseCertificateCheck lpqOrder10Cert3201 = true := by
  decide +kernel

theorem lpqOrder10Cert3201_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3201 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3201_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3201.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3201 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3201 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3201 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3201 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3201 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3201 lpqOrder10Cert3201_semantic_valid) s

theorem lpqOrder10Cert3201_real_primal_bound (x : Fin lpqOrder10Cert3201.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3201 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3201 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3201 lpqOrder10Cert3201_valid x h

def lpqOrder10Cert3202 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9472,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 0, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 8, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3202_valid : lpqSparseCertificateCheck lpqOrder10Cert3202 = true := by
  decide +kernel

theorem lpqOrder10Cert3202_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3202 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3202_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3202.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3202 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3202 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3202 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3202 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3202 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3202 lpqOrder10Cert3202_semantic_valid) s

theorem lpqOrder10Cert3202_real_primal_bound (x : Fin lpqOrder10Cert3202.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3202 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3202 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3202 lpqOrder10Cert3202_valid x h

def lpqOrder10Cert3203 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9474,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 6, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 2, 1, 1, 6, 1, 8, 9, 8, 0, 1, 2, 1, 1, 6, 8, 2, 7, 8, 0, 1, 2, 2, 3, 6, 9, 7, 3, 9, 0, 1, 3, 2, 3, 6, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 6, 8, 9, 8, 5, 0, 2, 1, 1, 6, 6, 8, 9, 8, 0, 6, 2, 1, 1, 6, 8, 7, 7, 8, 0, 1, 7, 2, 3, 6, 8, 8, 9, 8, 0, 1, 2, 8, 1, 6, 9, 8, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3203_valid : lpqSparseCertificateCheck lpqOrder10Cert3203 = true := by
  decide +kernel

theorem lpqOrder10Cert3203_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3203 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3203_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3203.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3203 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3203 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3203 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3203 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3203 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3203 lpqOrder10Cert3203_semantic_valid) s

theorem lpqOrder10Cert3203_real_primal_bound (x : Fin lpqOrder10Cert3203.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3203 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3203 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3203 lpqOrder10Cert3203_valid x h

def lpqOrder10Cert3204 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9475,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0, 5, 5, 5, 3, 1, 1, 1, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 1, 3, 5, 2, 0, 2, 2, 4, 3, 1, 1, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 3, 5, 1, 7, 8, 9, 1, 0, 1, 1, 3, 6, 7, 2, 8, 9, 0, 2, 2, 2, 3, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 8, 8, 8, 9, 4, 0, 0, 1, 3, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 3, 6, 5, 6, 8, 9, 0, 6, 2, 0, 3, 5, 7, 7, 8, 9, 1, 2, 7, 1, 3, 8, 8, 8, 8, 9, 0, 0, 1, 8, 3, 8, 8, 8, 9, 9, 0, 0, 1, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3204_valid : lpqSparseCertificateCheck lpqOrder10Cert3204 = true := by
  decide +kernel

theorem lpqOrder10Cert3204_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3204 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3204_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3204.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3204 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3204 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3204 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3204 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3204 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3204 lpqOrder10Cert3204_semantic_valid) s

theorem lpqOrder10Cert3204_real_primal_bound (x : Fin lpqOrder10Cert3204.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3204 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3204 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3204 lpqOrder10Cert3204_valid x h

def lpqOrder10Cert3205 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9476,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 4, 4, 3, 1, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 5, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 3, 5, 1, 7, 8, 8, 1, 0, 1, 1, 3, 6, 7, 2, 8, 8, 0, 2, 2, 0, 3, 8, 8, 6, 3, 8, 0, 0, 1, 3, 3, 8, 8, 6, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 3, 6, 5, 6, 8, 8, 0, 6, 2, 0, 3, 5, 7, 7, 8, 8, 1, 2, 7, 1, 3, 8, 8, 6, 8, 8, 0, 0, 1, 8, 3, 8, 8, 6, 9, 9, 0, 0, 1, 3, 9],
  demands := [(2, 3), (2, 4), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3205_valid : lpqSparseCertificateCheck lpqOrder10Cert3205 = true := by
  decide +kernel

theorem lpqOrder10Cert3205_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3205 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3205_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3205.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3205 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3205 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3205 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3205 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3205 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3205 lpqOrder10Cert3205_semantic_valid) s

theorem lpqOrder10Cert3205_real_primal_bound (x : Fin lpqOrder10Cert3205.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3205 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3205 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3205 lpqOrder10Cert3205_valid x h

def lpqOrder10Cert3206 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9477,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 3, 5, 1, 7, 8, 8, 1, 0, 1, 1, 3, 6, 7, 2, 8, 8, 0, 2, 2, 2, 3, 8, 8, 8, 3, 8, 0, 0, 1, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 3, 6, 5, 6, 8, 8, 0, 6, 2, 0, 3, 5, 7, 7, 8, 8, 1, 2, 7, 1, 3, 8, 8, 8, 8, 8, 0, 0, 1, 8, 3, 8, 8, 8, 9, 9, 0, 0, 1, 3, 9],
  demands := [(5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3206_valid : lpqSparseCertificateCheck lpqOrder10Cert3206 = true := by
  decide +kernel

theorem lpqOrder10Cert3206_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3206 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3206_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3206.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3206 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3206 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3206 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3206 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3206 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3206 lpqOrder10Cert3206_semantic_valid) s

theorem lpqOrder10Cert3206_real_primal_bound (x : Fin lpqOrder10Cert3206.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3206 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3206 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3206 lpqOrder10Cert3206_valid x h

def lpqOrder10Cert3207 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9480,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 4, 2, 4, 0, 2, 5, 3, 3, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 2, 6, 1, 8, 8, 9, 9, 1, 0, 1, 2, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 2, 7, 8, 9, 7, 4, 9, 0, 2, 2, 4, 7, 8, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 2, 7, 6, 7, 7, 9, 9, 0, 7, 2, 2, 6, 8, 8, 8, 9, 9, 1, 2, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3207_valid : lpqSparseCertificateCheck lpqOrder10Cert3207 = true := by
  decide +kernel

theorem lpqOrder10Cert3207_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3207 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3207_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3207.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3207 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3207 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3207 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3207 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3207 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3207 lpqOrder10Cert3207_semantic_valid) s

theorem lpqOrder10Cert3207_real_primal_bound (x : Fin lpqOrder10Cert3207.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3207 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3207 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3207 lpqOrder10Cert3207_valid x h

def lpqOrder10Cert3208 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9481,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 2, 3, 3, 3, 0, 2, 4, 4, 4, 2, 1, 3, 3, 3, 2, 0, 4, 4, 4, 2, 1, 1, 1, 3, 4, 4, 0, 2, 2, 2, 3, 1, 3, 1, 4, 4, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 3, 3, 3, 1, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 0, 8, 5, 1, 7, 9, 9, 1, 0, 1, 1, 8, 6, 7, 2, 9, 9, 0, 2, 2, 2, 8, 8, 8, 8, 3, 9, 0, 0, 1, 9, 3, 8, 8, 8, 9, 4, 0, 0, 1, 9, 4, 5, 5, 6, 9, 9, 5, 0, 1, 0, 8, 6, 5, 6, 9, 9, 0, 6, 2, 0, 8, 5, 7, 7, 9, 9, 1, 2, 7, 1, 8, 8, 8, 8, 9, 9, 0, 0, 1, 8, 8, 8, 8, 8, 9, 9, 0, 0, 1, 9, 9],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3208_valid : lpqSparseCertificateCheck lpqOrder10Cert3208 = true := by
  decide +kernel

theorem lpqOrder10Cert3208_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3208 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3208_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3208.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3208 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3208 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3208 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3208 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3208 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3208 lpqOrder10Cert3208_semantic_valid) s

theorem lpqOrder10Cert3208_real_primal_bound (x : Fin lpqOrder10Cert3208.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3208 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3208 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3208 lpqOrder10Cert3208_valid x h

def lpqOrder10Cert3209 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9483,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 9, 9, 0, 2, 2, 0, 2, 8, 8, 9, 3, 8, 0, 0, 1, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 8, 8, 1, 2, 7, 1, 1, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3209_valid : lpqSparseCertificateCheck lpqOrder10Cert3209 = true := by
  decide +kernel

theorem lpqOrder10Cert3209_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3209 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3209_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3209.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3209 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3209 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3209 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3209 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3209 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3209 lpqOrder10Cert3209_semantic_valid) s

theorem lpqOrder10Cert3209_real_primal_bound (x : Fin lpqOrder10Cert3209.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3209 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3209 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3209 lpqOrder10Cert3209_valid x h

def lpqOrder10Cert3210 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9488,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 8, 8, 0, 2, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 1, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 8, 8, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3210_valid : lpqSparseCertificateCheck lpqOrder10Cert3210 = true := by
  decide +kernel

theorem lpqOrder10Cert3210_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3210 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3210_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3210.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3210 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3210 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3210 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3210 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3210 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3210 lpqOrder10Cert3210_semantic_valid) s

theorem lpqOrder10Cert3210_real_primal_bound (x : Fin lpqOrder10Cert3210.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3210 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3210 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3210 lpqOrder10Cert3210_valid x h

def lpqOrder10Cert3211 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9493,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 1, 8, 7, 2, 7, 7, 0, 1, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 1, 9, 7, 7, 7, 4, 0, 1, 4, 1, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 9, 8, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3211_valid : lpqSparseCertificateCheck lpqOrder10Cert3211 = true := by
  decide +kernel

theorem lpqOrder10Cert3211_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3211 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3211_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3211.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3211 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3211 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3211 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3211 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3211 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3211 lpqOrder10Cert3211_semantic_valid) s

theorem lpqOrder10Cert3211_real_primal_bound (x : Fin lpqOrder10Cert3211.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3211 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3211 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3211 lpqOrder10Cert3211_valid x h

def lpqOrder10Cert3212 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9494,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 0, 1, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 8, 8, 0, 2, 2, 2, 2, 9, 8, 8, 3, 8, 1, 2, 1, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 9, 9, 5, 0, 0, 1, 0, 6, 5, 6, 9, 9, 0, 6, 0, 2, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3212_valid : lpqSparseCertificateCheck lpqOrder10Cert3212 = true := by
  decide +kernel

theorem lpqOrder10Cert3212_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3212 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3212_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3212.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3212 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3212 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3212 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3212 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3212 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3212 lpqOrder10Cert3212_semantic_valid) s

theorem lpqOrder10Cert3212_real_primal_bound (x : Fin lpqOrder10Cert3212.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3212 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3212 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3212 lpqOrder10Cert3212_valid x h

def lpqOrder10Cert3213 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9502,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 3, 1, 3, 4, 2, 0, 4, 2, 1, 3, 1, 3, 1, 2, 2, 4, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 2, 3, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 2, 3, 8, 6, 2, 7, 8, 0, 2, 1, 2, 0, 9, 7, 6, 3, 9, 0, 1, 3, 0, 3, 8, 6, 8, 9, 4, 0, 2, 3, 4, 4, 5, 6, 8, 9, 8, 5, 2, 3, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 2, 3, 9, 7, 6, 7, 9, 0, 1, 7, 2, 3, 8, 6, 8, 9, 8, 0, 2, 3, 8, 0, 9, 7, 8, 9, 9, 0, 2, 3, 0, 9],
  demands := [(0, 1), (1, 4), (2, 3), (5, 6), (5, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3213_valid : lpqSparseCertificateCheck lpqOrder10Cert3213 = true := by
  decide +kernel

theorem lpqOrder10Cert3213_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3213 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3213_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3213.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3213 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3213 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3213 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3213 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3213 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3213 lpqOrder10Cert3213_semantic_valid) s

theorem lpqOrder10Cert3213_real_primal_bound (x : Fin lpqOrder10Cert3213.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3213 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3213 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3213 lpqOrder10Cert3213_valid x h

def lpqOrder10Cert3214 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9503,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 4, 2, 3, 1, 3, 3, 1, 2, 2, 4, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 0, 1, 3, 0, 0, 8, 1, 6, 8, 9, 0, 1, 3, 1, 2, 9, 6, 2, 8, 9, 0, 2, 4, 1, 2, 8, 8, 9, 3, 7, 0, 1, 3, 3, 4, 9, 8, 9, 7, 4, 0, 2, 4, 3, 4, 5, 8, 9, 8, 9, 5, 1, 3, 0, 0, 8, 6, 6, 8, 9, 0, 6, 3, 1, 2, 8, 8, 9, 7, 7, 0, 1, 7, 3, 4, 8, 8, 9, 8, 9, 0, 1, 3, 8, 0, 9, 8, 9, 8, 9, 0, 2, 4, 0, 9],
  demands := [(1, 4), (2, 3), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (35, ((25 : ℚ) / (2 : ℚ))), (76, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3214_valid : lpqSparseCertificateCheck lpqOrder10Cert3214 = true := by
  decide +kernel

theorem lpqOrder10Cert3214_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3214 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3214_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3214.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3214 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3214 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3214 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3214 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3214 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3214 lpqOrder10Cert3214_semantic_valid) s

theorem lpqOrder10Cert3214_real_primal_bound (x : Fin lpqOrder10Cert3214.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3214 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3214 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3214 lpqOrder10Cert3214_valid x h

def lpqOrder10Cert3215 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9504,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 2, 0, 5, 1, 9, 7, 9, 1, 0, 1, 3, 1, 6, 9, 2, 8, 9, 0, 2, 3, 2, 2, 5, 7, 8, 3, 9, 1, 2, 3, 3, 1, 9, 9, 9, 7, 4, 0, 0, 1, 2, 4, 5, 5, 6, 7, 9, 5, 0, 1, 2, 0, 6, 5, 6, 8, 9, 0, 6, 1, 2, 0, 5, 7, 9, 7, 9, 1, 0, 7, 3, 1, 6, 9, 8, 8, 9, 0, 2, 3, 8, 2, 9, 9, 9, 7, 9, 0, 0, 1, 2, 9],
  demands := [(0, 3), (3, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(196, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3215_valid : lpqSparseCertificateCheck lpqOrder10Cert3215 = true := by
  decide +kernel

theorem lpqOrder10Cert3215_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3215 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3215_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3215.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3215 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3215 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3215 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3215 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3215 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3215 lpqOrder10Cert3215_semantic_valid) s

theorem lpqOrder10Cert3215_real_primal_bound (x : Fin lpqOrder10Cert3215.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3215 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3215 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3215 lpqOrder10Cert3215_valid x h

end Erdos23
