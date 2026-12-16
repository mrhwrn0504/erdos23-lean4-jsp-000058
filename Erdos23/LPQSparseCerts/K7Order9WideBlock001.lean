module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0048 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 194,
  edges := [(0, 1), (1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 3, 3, 3, 3, 3, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 1, 1, 1, 1, 3, 2, 1, 1, 0, 2, 2, 2, 2, 3, 2, 1, 1, 2, 0, 2, 2, 2, 3, 2, 1, 1, 2, 2, 0, 2, 2, 3, 2, 1, 1, 2, 2, 2, 0, 2, 3, 2, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 1, 3, 1, 3, 3, 3, 3, 3, 3, 1, 2, 4, 4, 4, 2, 2, 2, 2, 1, 2, 5, 5, 2, 5, 2, 2, 2, 1, 2, 6, 6, 2, 2, 6, 2, 2, 1, 2, 7, 7, 2, 2, 2, 7, 2, 1, 2, 8, 8, 2, 2, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0048_valid : lpqSparseCertificateCheck lpqK7Order9Cert0048 = true := by
  decide +kernel

theorem lpqK7Order9Cert0048_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0048 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0048_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0048.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0048 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0048 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0048 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0048 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0048 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0048 lpqK7Order9Cert0048_semantic_valid) s

theorem lpqK7Order9Cert0048_real_primal_bound (x : Fin lpqK7Order9Cert0048.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0048 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0048 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0048 lpqK7Order9Cert0048_valid x h

def lpqK7Order9Cert0049 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 202,
  edges := [(0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 1, 4, 4, 4, 4, 3, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 3, 3, 3, 3, 1, 2, 1, 2, 0, 3, 3, 3, 3, 4, 1, 2, 3, 3, 0, 2, 2, 2, 4, 1, 2, 3, 3, 2, 0, 2, 2, 4, 1, 2, 3, 3, 2, 2, 0, 2, 4, 1, 2, 3, 3, 2, 2, 2, 0],
  parents := [0, 2, 3, 0, 0, 1, 1, 1, 1, 3, 1, 1, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 3, 3, 0, 1, 1, 1, 1, 4, 2, 4, 0, 4, 1, 1, 1, 1, 3, 5, 1, 2, 2, 5, 1, 1, 1, 3, 6, 1, 2, 2, 1, 6, 1, 1, 3, 7, 1, 2, 2, 1, 1, 7, 1, 3, 8, 1, 2, 2, 1, 1, 1, 8],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(241, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0049_valid : lpqSparseCertificateCheck lpqK7Order9Cert0049 = true := by
  decide +kernel

theorem lpqK7Order9Cert0049_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0049 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0049_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0049.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0049 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0049 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0049 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0049 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0049 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0049 lpqK7Order9Cert0049_semantic_valid) s

theorem lpqK7Order9Cert0049_real_primal_bound (x : Fin lpqK7Order9Cert0049.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0049 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0049 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0049 lpqK7Order9Cert0049_valid x h

def lpqK7Order9Cert0050 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 203,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 3, 3, 3, 3, 2, 2, 0, 1, 1, 3, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 3, 3, 2, 2, 2, 2, 0, 2, 1, 3, 3, 2, 2, 2, 2, 2, 0],
  parents := [0, 3, 3, 0, 0, 0, 0, 0, 0, 3, 1, 3, 1, 1, 0, 0, 0, 0, 3, 3, 2, 2, 2, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 4, 4, 4, 0, 4, 0, 0, 0, 0, 5, 3, 3, 0, 0, 5, 0, 0, 0, 6, 3, 3, 0, 0, 0, 6, 0, 0, 7, 3, 3, 0, 0, 0, 0, 7, 0, 8, 3, 3, 0, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0050_valid : lpqSparseCertificateCheck lpqK7Order9Cert0050 = true := by
  decide +kernel

theorem lpqK7Order9Cert0050_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0050 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0050_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0050.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0050 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0050 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0050 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0050 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0050 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0050 lpqK7Order9Cert0050_semantic_valid) s

theorem lpqK7Order9Cert0050_real_primal_bound (x : Fin lpqK7Order9Cert0050.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0050 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0050 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0050 lpqK7Order9Cert0050_valid x h

def lpqK7Order9Cert0051 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 213,
  edges := [(0, 4), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 1, 2, 4, 4, 4, 4, 0, 3, 1, 3, 2, 4, 4, 4, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 0, 2, 1, 3, 3, 3, 1, 3, 2, 2, 0, 1, 3, 3, 3, 2, 2, 1, 1, 1, 0, 2, 2, 2, 4, 4, 1, 3, 3, 2, 0, 2, 2, 4, 4, 1, 3, 3, 2, 2, 0, 2, 4, 4, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 3, 5, 5, 0, 4, 2, 2, 2, 4, 1, 5, 1, 5, 3, 2, 2, 2, 4, 3, 2, 5, 5, 2, 2, 2, 2, 4, 3, 5, 3, 5, 3, 2, 2, 2, 4, 3, 5, 5, 4, 4, 2, 2, 2, 4, 3, 5, 5, 5, 5, 2, 2, 2, 4, 3, 6, 5, 5, 2, 6, 2, 2, 4, 3, 7, 5, 5, 2, 2, 7, 2, 4, 3, 8, 5, 5, 2, 2, 2, 8],
  demands := [(0, 1), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (226, ((25 : ℚ) / (2 : ℚ))), (247, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0051_valid : lpqSparseCertificateCheck lpqK7Order9Cert0051 = true := by
  decide +kernel

theorem lpqK7Order9Cert0051_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0051 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0051_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0051.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0051 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0051 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0051 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0051 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0051 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0051 lpqK7Order9Cert0051_semantic_valid) s

theorem lpqK7Order9Cert0051_real_primal_bound (x : Fin lpqK7Order9Cert0051.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0051 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0051 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0051 lpqK7Order9Cert0051_valid x h

def lpqK7Order9Cert0052 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 214,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 5, 2, 3, 4, 1, 6, 6, 6, 5, 0, 3, 2, 1, 4, 1, 1, 1, 2, 3, 0, 1, 2, 1, 4, 4, 4, 3, 2, 1, 0, 1, 2, 3, 3, 3, 4, 1, 2, 1, 0, 3, 2, 2, 2, 1, 4, 1, 2, 3, 0, 5, 5, 5, 6, 1, 4, 3, 2, 5, 0, 2, 2, 6, 1, 4, 3, 2, 5, 2, 0, 2, 6, 1, 4, 3, 2, 5, 2, 2, 0],
  parents := [0, 4, 5, 2, 3, 0, 1, 1, 1, 5, 1, 3, 4, 1, 2, 1, 1, 1, 5, 4, 2, 2, 3, 2, 1, 1, 1, 5, 4, 3, 3, 3, 2, 1, 1, 1, 5, 4, 3, 4, 4, 2, 1, 1, 1, 5, 4, 5, 2, 3, 5, 1, 1, 1, 5, 6, 3, 4, 1, 2, 6, 1, 1, 5, 7, 3, 4, 1, 2, 1, 7, 1, 5, 8, 3, 4, 1, 2, 1, 1, 8],
  demands := [(0, 4), (0, 6), (0, 7), (0, 8), (1, 5), (2, 6), (2, 7), (2, 8)],
  weights := [25, 49, 49, 49, 25, 25, 25, 25],
  dualCuts := [(233, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0052_valid : lpqSparseCertificateCheck lpqK7Order9Cert0052 = true := by
  decide +kernel

theorem lpqK7Order9Cert0052_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0052 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0052_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0052.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0052 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0052 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0052 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0052 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0052 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0052 lpqK7Order9Cert0052_semantic_valid) s

theorem lpqK7Order9Cert0052_real_primal_bound (x : Fin lpqK7Order9Cert0052.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0052 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0052 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0052 lpqK7Order9Cert0052_valid x h

def lpqK7Order9Cert0053 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 215,
  edges := [(0, 3), (1, 2), (1, 5), (2, 4), (3, 5), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 4, 1, 3, 2, 4, 4, 4, 3, 0, 1, 2, 2, 1, 3, 3, 3, 4, 1, 0, 3, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 3, 3, 3, 3, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 2, 4, 3, 2, 3, 1, 2, 0, 2, 2, 4, 3, 2, 3, 1, 2, 2, 0, 2, 4, 3, 2, 3, 1, 2, 2, 2, 0],
  parents := [0, 5, 1, 0, 5, 3, 4, 4, 4, 3, 1, 1, 5, 2, 1, 4, 4, 4, 3, 2, 2, 5, 2, 1, 4, 4, 4, 3, 5, 1, 3, 5, 3, 4, 4, 4, 3, 2, 4, 5, 4, 4, 4, 4, 4, 3, 5, 1, 5, 5, 5, 4, 4, 4, 3, 2, 4, 5, 6, 4, 6, 4, 4, 3, 2, 4, 5, 7, 4, 4, 7, 4, 3, 2, 4, 5, 8, 4, 4, 4, 8],
  demands := [(0, 2), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0053_valid : lpqSparseCertificateCheck lpqK7Order9Cert0053 = true := by
  decide +kernel

theorem lpqK7Order9Cert0053_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0053 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0053_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0053.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0053 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0053 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0053 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0053 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0053 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0053 lpqK7Order9Cert0053_semantic_valid) s

theorem lpqK7Order9Cert0053_real_primal_bound (x : Fin lpqK7Order9Cert0053.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0053 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0053 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0053 lpqK7Order9Cert0053_valid x h

def lpqK7Order9Cert0054 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 216,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 1, 1, 3, 4, 4, 4, 3, 1, 1, 0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 0, 2, 3, 3, 3, 1, 1, 3, 2, 2, 0, 1, 1, 1, 2, 2, 4, 3, 3, 1, 0, 2, 2, 2, 2, 4, 3, 3, 1, 2, 0, 2, 2, 2, 4, 3, 3, 1, 2, 2, 0],
  parents := [0, 5, 4, 2, 0, 0, 5, 5, 5, 5, 1, 3, 1, 2, 1, 5, 5, 5, 4, 3, 2, 2, 2, 1, 5, 5, 5, 5, 3, 3, 3, 2, 1, 5, 5, 5, 4, 5, 4, 2, 4, 0, 5, 5, 5, 5, 5, 4, 1, 0, 5, 5, 5, 5, 5, 5, 4, 1, 0, 6, 6, 5, 5, 5, 5, 4, 1, 0, 7, 5, 7, 5, 5, 5, 4, 1, 0, 8, 5, 5, 8],
  demands := [(2, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(245, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0054_valid : lpqSparseCertificateCheck lpqK7Order9Cert0054 = true := by
  decide +kernel

theorem lpqK7Order9Cert0054_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0054 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0054_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0054.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0054 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0054 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0054 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0054 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0054 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0054 lpqK7Order9Cert0054_semantic_valid) s

theorem lpqK7Order9Cert0054_real_primal_bound (x : Fin lpqK7Order9Cert0054.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0054 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0054 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0054 lpqK7Order9Cert0054_valid x h

def lpqK7Order9Cert0055 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 217,
  edges := [(0, 3), (0, 5), (1, 2), (1, 5), (2, 4), (3, 4), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 1, 2, 1, 2, 2, 2, 2, 0, 1, 3, 2, 1, 2, 2, 2, 3, 1, 0, 2, 1, 2, 3, 3, 3, 1, 3, 2, 0, 1, 2, 3, 3, 3, 2, 2, 1, 1, 0, 1, 2, 2, 2, 1, 1, 2, 2, 1, 0, 1, 1, 1, 2, 2, 3, 3, 2, 1, 0, 2, 2, 2, 2, 3, 3, 2, 1, 2, 0, 2, 2, 2, 3, 3, 2, 1, 2, 2, 0],
  parents := [0, 5, 4, 0, 3, 0, 5, 5, 5, 5, 1, 1, 4, 2, 1, 5, 5, 5, 5, 2, 2, 4, 2, 1, 5, 5, 5, 3, 5, 4, 3, 3, 0, 5, 5, 5, 3, 2, 4, 4, 4, 4, 5, 5, 5, 5, 5, 1, 0, 5, 5, 5, 5, 5, 5, 5, 1, 0, 5, 6, 6, 5, 5, 5, 5, 1, 0, 5, 7, 5, 7, 5, 5, 5, 1, 0, 5, 8, 5, 5, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0055_valid : lpqSparseCertificateCheck lpqK7Order9Cert0055 = true := by
  decide +kernel

theorem lpqK7Order9Cert0055_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0055 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0055_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0055.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0055 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0055 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0055 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0055 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0055 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0055 lpqK7Order9Cert0055_semantic_valid) s

theorem lpqK7Order9Cert0055_real_primal_bound (x : Fin lpqK7Order9Cert0055.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0055 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0055 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0055 lpqK7Order9Cert0055_valid x h

def lpqK7Order9Cert0056 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 220,
  edges := [(0, 5), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 1, 3, 5, 5, 5, 2, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 1, 1, 3, 3, 3, 3, 1, 3, 1, 0, 2, 4, 4, 4, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 5, 1, 3, 4, 2, 0, 2, 2, 3, 5, 1, 3, 4, 2, 2, 0, 2, 3, 5, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 4, 5, 5, 3, 0, 2, 2, 2, 5, 1, 5, 4, 1, 3, 2, 2, 2, 5, 4, 2, 5, 3, 2, 2, 2, 2, 5, 4, 5, 3, 3, 3, 2, 2, 2, 5, 4, 5, 4, 4, 3, 2, 2, 2, 5, 4, 5, 5, 3, 5, 2, 2, 2, 5, 4, 6, 5, 3, 2, 6, 2, 2, 5, 4, 7, 5, 3, 2, 2, 7, 2, 5, 4, 8, 5, 3, 2, 2, 2, 8],
  demands := [(0, 1), (1, 2), (4, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0056_valid : lpqSparseCertificateCheck lpqK7Order9Cert0056 = true := by
  decide +kernel

theorem lpqK7Order9Cert0056_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0056 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0056_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0056.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0056 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0056 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0056 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0056 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0056 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0056 lpqK7Order9Cert0056_semantic_valid) s

theorem lpqK7Order9Cert0056_real_primal_bound (x : Fin lpqK7Order9Cert0056.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0056 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0056 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0056 lpqK7Order9Cert0056_valid x h

def lpqK7Order9Cert0057 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 224,
  edges := [(0, 5), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 5, 5, 2, 0, 3, 3, 3, 5, 1, 4, 4, 1, 2, 3, 3, 3, 5, 4, 2, 4, 2, 2, 3, 3, 3, 5, 4, 4, 3, 3, 3, 3, 3, 3, 5, 4, 4, 4, 4, 2, 3, 3, 3, 5, 4, 5, 5, 2, 5, 3, 3, 3, 5, 4, 4, 6, 3, 3, 6, 3, 3, 5, 4, 4, 7, 3, 3, 3, 7, 3, 5, 4, 4, 8, 3, 3, 3, 3, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0057_valid : lpqSparseCertificateCheck lpqK7Order9Cert0057 = true := by
  decide +kernel

theorem lpqK7Order9Cert0057_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0057 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0057_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0057.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0057 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0057 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0057 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0057 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0057 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0057 lpqK7Order9Cert0057_semantic_valid) s

theorem lpqK7Order9Cert0057_real_primal_bound (x : Fin lpqK7Order9Cert0057.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0057 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0057 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0057 lpqK7Order9Cert0057_valid x h

def lpqK7Order9Cert0058 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 231,
  edges := [(0, 5), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (4, 5)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 4, 4, 4, 3, 0, 3, 2, 1, 2, 1, 1, 1, 2, 3, 0, 1, 2, 1, 4, 4, 4, 3, 2, 1, 0, 1, 2, 3, 3, 3, 2, 1, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 3, 3, 3, 4, 1, 4, 3, 2, 3, 0, 2, 2, 4, 1, 4, 3, 2, 3, 2, 0, 2, 4, 1, 4, 3, 2, 3, 2, 2, 0],
  parents := [0, 4, 5, 2, 5, 0, 1, 1, 1, 5, 1, 3, 4, 1, 4, 1, 1, 1, 5, 4, 2, 2, 3, 2, 1, 1, 1, 5, 4, 3, 3, 3, 2, 1, 1, 1, 5, 4, 3, 4, 4, 4, 1, 1, 1, 5, 4, 5, 2, 5, 5, 1, 1, 1, 5, 6, 3, 4, 1, 4, 6, 1, 1, 5, 7, 3, 4, 1, 4, 1, 7, 1, 5, 8, 3, 4, 1, 4, 1, 1, 8],
  demands := [(0, 6), (0, 7), (0, 8), (2, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(225, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0058_valid : lpqSparseCertificateCheck lpqK7Order9Cert0058 = true := by
  decide +kernel

theorem lpqK7Order9Cert0058_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0058 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0058_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0058.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0058 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0058 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0058 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0058 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0058 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0058 lpqK7Order9Cert0058_semantic_valid) s

theorem lpqK7Order9Cert0058_real_primal_bound (x : Fin lpqK7Order9Cert0058.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0058 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0058 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0058 lpqK7Order9Cert0058_valid x h

def lpqK7Order9Cert0059 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 232,
  edges := [(0, 4), (0, 5), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 1, 3, 3, 3, 3, 0, 3, 1, 2, 2, 4, 4, 4, 2, 3, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 2, 1, 2, 1, 1, 2, 0, 2, 2, 2, 3, 4, 1, 3, 2, 2, 0, 2, 2, 3, 4, 1, 3, 2, 2, 2, 0, 2, 3, 4, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 3, 4, 4, 0, 0, 2, 2, 2, 4, 1, 4, 1, 3, 3, 2, 2, 2, 4, 3, 2, 4, 2, 2, 2, 2, 2, 4, 3, 4, 3, 3, 3, 2, 2, 2, 4, 3, 4, 4, 4, 0, 2, 2, 2, 5, 3, 5, 5, 0, 5, 2, 2, 2, 4, 3, 6, 4, 2, 2, 6, 2, 2, 4, 3, 7, 4, 2, 2, 2, 7, 2, 4, 3, 8, 4, 2, 2, 2, 2, 8],
  demands := [(1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0059_valid : lpqSparseCertificateCheck lpqK7Order9Cert0059 = true := by
  decide +kernel

theorem lpqK7Order9Cert0059_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0059 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0059_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0059.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0059 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0059 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0059 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0059 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0059 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0059 lpqK7Order9Cert0059_semantic_valid) s

theorem lpqK7Order9Cert0059_real_primal_bound (x : Fin lpqK7Order9Cert0059.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0059 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0059 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0059 lpqK7Order9Cert0059_valid x h

def lpqK7Order9Cert0060 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 233,
  edges := [(0, 4), (0, 5), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 1, 5, 5, 5, 4, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 1, 1, 1, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 4, 4, 4, 1, 3, 1, 2, 2, 0, 4, 4, 4, 5, 1, 3, 2, 4, 4, 0, 2, 2, 5, 1, 3, 2, 4, 4, 2, 0, 2, 5, 1, 3, 2, 4, 4, 2, 2, 0],
  parents := [0, 3, 4, 2, 0, 0, 1, 1, 1, 4, 1, 3, 1, 2, 2, 1, 1, 1, 4, 3, 2, 2, 2, 2, 1, 1, 1, 4, 3, 3, 3, 2, 2, 1, 1, 1, 4, 3, 4, 2, 4, 0, 1, 1, 1, 5, 3, 5, 2, 0, 5, 1, 1, 1, 4, 6, 3, 1, 2, 2, 6, 1, 1, 4, 7, 3, 1, 2, 2, 1, 7, 1, 4, 8, 3, 1, 2, 2, 1, 1, 8],
  demands := [(0, 1), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(225, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0060_valid : lpqSparseCertificateCheck lpqK7Order9Cert0060 = true := by
  decide +kernel

theorem lpqK7Order9Cert0060_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0060 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0060_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0060.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0060 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0060 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0060 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0060 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0060 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0060 lpqK7Order9Cert0060_semantic_valid) s

theorem lpqK7Order9Cert0060_real_primal_bound (x : Fin lpqK7Order9Cert0060.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0060 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0060 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0060 lpqK7Order9Cert0060_valid x h

def lpqK7Order9Cert0061 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 234,
  edges := [(0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 1, 2, 2, 2, 2, 0, 1, 2, 3, 1, 4, 4, 4, 3, 1, 0, 1, 2, 2, 3, 3, 3, 2, 2, 1, 0, 1, 1, 2, 2, 2, 1, 3, 2, 1, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 3, 3, 3, 2, 4, 3, 2, 1, 3, 0, 2, 2, 2, 4, 3, 2, 1, 3, 2, 0, 2, 2, 4, 3, 2, 1, 3, 2, 2, 0],
  parents := [0, 5, 3, 4, 0, 0, 4, 4, 4, 5, 1, 1, 2, 3, 1, 4, 4, 4, 5, 2, 2, 2, 3, 1, 4, 4, 4, 4, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 3, 4, 4, 0, 4, 4, 4, 5, 5, 1, 5, 0, 5, 4, 4, 4, 4, 5, 3, 4, 6, 0, 6, 4, 4, 4, 5, 3, 4, 7, 0, 4, 7, 4, 4, 5, 3, 4, 8, 0, 4, 4, 8],
  demands := [(1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(232, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0061_valid : lpqSparseCertificateCheck lpqK7Order9Cert0061 = true := by
  decide +kernel

theorem lpqK7Order9Cert0061_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0061 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0061_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0061.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0061 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0061 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0061 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0061 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0061 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0061 lpqK7Order9Cert0061_semantic_valid) s

theorem lpqK7Order9Cert0061_real_primal_bound (x : Fin lpqK7Order9Cert0061.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0061 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0061 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0061 lpqK7Order9Cert0061_valid x h

def lpqK7Order9Cert0062 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 235,
  edges := [(0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 1, 3, 3, 3, 2, 0, 1, 2, 1, 1, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 2, 2, 2, 2, 1, 1, 2, 1, 2, 0, 2, 2, 2, 3, 3, 2, 1, 2, 2, 0, 2, 2, 3, 3, 2, 1, 2, 2, 2, 0, 2, 3, 3, 2, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 1, 4, 0, 0, 3, 3, 3, 4, 1, 1, 2, 1, 1, 3, 3, 3, 4, 2, 2, 2, 1, 1, 3, 3, 3, 4, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 1, 4, 4, 0, 3, 3, 3, 5, 5, 1, 5, 0, 5, 3, 3, 3, 4, 2, 3, 6, 3, 3, 6, 3, 3, 4, 2, 3, 7, 3, 3, 3, 7, 3, 4, 2, 3, 8, 3, 3, 3, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0062_valid : lpqSparseCertificateCheck lpqK7Order9Cert0062 = true := by
  decide +kernel

theorem lpqK7Order9Cert0062_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0062 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0062_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0062.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0062 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0062 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0062 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0062 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0062 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0062 lpqK7Order9Cert0062_semantic_valid) s

theorem lpqK7Order9Cert0062_real_primal_bound (x : Fin lpqK7Order9Cert0062.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0062 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0062 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0062 lpqK7Order9Cert0062_valid x h

def lpqK7Order9Cert0063 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 239,
  edges := [(0, 3), (1, 2), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 2, 2, 5, 5, 5, 4, 0, 1, 3, 2, 2, 1, 1, 1, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 4, 4, 4, 2, 2, 1, 1, 0, 2, 3, 3, 3, 2, 2, 1, 1, 2, 0, 3, 3, 3, 5, 1, 2, 4, 3, 3, 0, 2, 2, 5, 1, 2, 4, 3, 3, 2, 0, 2, 5, 1, 2, 4, 3, 3, 2, 2, 0],
  parents := [0, 2, 4, 0, 3, 3, 1, 1, 1, 3, 1, 1, 4, 2, 2, 1, 1, 1, 3, 2, 2, 4, 2, 2, 1, 1, 1, 3, 2, 4, 3, 3, 3, 1, 1, 1, 3, 2, 4, 4, 4, 2, 1, 1, 1, 3, 2, 5, 5, 2, 5, 1, 1, 1, 3, 6, 1, 4, 2, 2, 6, 1, 1, 3, 7, 1, 4, 2, 2, 1, 7, 1, 3, 8, 1, 4, 2, 2, 1, 1, 8],
  demands := [(0, 1), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(225, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0063_valid : lpqSparseCertificateCheck lpqK7Order9Cert0063 = true := by
  decide +kernel

theorem lpqK7Order9Cert0063_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0063 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0063_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0063.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0063 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0063 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0063 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0063 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0063 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0063 lpqK7Order9Cert0063_semantic_valid) s

theorem lpqK7Order9Cert0063_real_primal_bound (x : Fin lpqK7Order9Cert0063.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0063 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0063 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0063 lpqK7Order9Cert0063_valid x h

def lpqK7Order9Cert0064 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 241,
  edges := [(0, 3), (1, 2), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 2, 2, 3, 3, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 3, 3, 3, 2, 1, 2, 1, 2, 0, 3, 3, 3, 3, 2, 1, 2, 3, 3, 0, 2, 2, 3, 2, 1, 2, 3, 3, 2, 0, 2, 3, 2, 1, 2, 3, 3, 2, 2, 0],
  parents := [0, 2, 3, 0, 3, 3, 2, 2, 2, 3, 1, 1, 2, 1, 1, 2, 2, 2, 3, 2, 2, 2, 1, 1, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 4, 1, 4, 4, 1, 2, 2, 2, 3, 5, 1, 5, 1, 5, 2, 2, 2, 3, 2, 6, 2, 1, 1, 6, 2, 2, 3, 2, 7, 2, 1, 1, 2, 7, 2, 3, 2, 8, 2, 1, 1, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0064_valid : lpqSparseCertificateCheck lpqK7Order9Cert0064 = true := by
  decide +kernel

theorem lpqK7Order9Cert0064_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0064 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0064_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0064.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0064 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0064 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0064 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0064 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0064 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0064 lpqK7Order9Cert0064_semantic_valid) s

theorem lpqK7Order9Cert0064_real_primal_bound (x : Fin lpqK7Order9Cert0064.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0064 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0064 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0064 lpqK7Order9Cert0064_valid x h

def lpqK7Order9Cert0065 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 252,
  edges := [(0, 5), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 6, 2, 4, 5, 1, 3, 4, 4, 6, 0, 4, 2, 1, 5, 3, 4, 4, 2, 4, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 1, 3, 1, 2, 2, 5, 1, 3, 1, 0, 4, 2, 3, 3, 1, 5, 1, 3, 4, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 1, 1, 4, 4, 2, 2, 3, 3, 1, 0, 2, 4, 4, 2, 2, 3, 3, 1, 2, 0],
  parents := [0, 4, 5, 6, 3, 0, 2, 6, 6, 5, 1, 6, 4, 1, 2, 3, 6, 6, 5, 4, 2, 6, 3, 2, 2, 6, 6, 5, 4, 6, 3, 3, 2, 3, 6, 6, 5, 4, 6, 4, 4, 2, 3, 6, 6, 5, 4, 5, 6, 3, 5, 2, 6, 6, 5, 4, 6, 6, 3, 2, 6, 6, 6, 5, 4, 6, 6, 3, 2, 7, 7, 6, 5, 4, 6, 6, 3, 2, 8, 6, 8],
  demands := [(0, 1), (0, 3), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (4, 5)],
  weights := [49, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (237, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0065_valid : lpqSparseCertificateCheck lpqK7Order9Cert0065 = true := by
  decide +kernel

theorem lpqK7Order9Cert0065_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0065 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0065_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0065.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0065 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0065 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0065 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0065 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0065 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0065 lpqK7Order9Cert0065_semantic_valid) s

theorem lpqK7Order9Cert0065_real_primal_bound (x : Fin lpqK7Order9Cert0065.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0065 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0065 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0065 lpqK7Order9Cert0065_valid x h

def lpqK7Order9Cert0066 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 253,
  edges := [(0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 3, 4, 2, 3, 3, 1, 1, 5, 0, 2, 1, 3, 4, 4, 4, 4, 3, 2, 0, 1, 1, 2, 2, 2, 2, 4, 1, 1, 0, 2, 3, 3, 3, 3, 2, 3, 1, 2, 0, 1, 1, 1, 1, 3, 4, 2, 3, 1, 0, 2, 2, 2, 3, 4, 2, 3, 1, 2, 0, 2, 2, 1, 4, 2, 3, 1, 2, 2, 0, 2, 1, 4, 2, 3, 1, 2, 2, 2, 0],
  parents := [0, 3, 4, 2, 7, 4, 4, 0, 0, 7, 1, 3, 1, 2, 4, 4, 4, 4, 7, 3, 2, 2, 2, 4, 4, 4, 4, 7, 3, 3, 3, 2, 4, 4, 4, 4, 7, 3, 4, 2, 4, 4, 4, 4, 4, 7, 3, 4, 2, 5, 5, 4, 4, 4, 7, 3, 4, 2, 6, 4, 6, 4, 4, 7, 3, 4, 2, 7, 4, 4, 7, 0, 8, 3, 4, 2, 8, 4, 4, 0, 8],
  demands := [(0, 3), (1, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0066_valid : lpqSparseCertificateCheck lpqK7Order9Cert0066 = true := by
  decide +kernel

theorem lpqK7Order9Cert0066_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0066 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0066_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0066.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0066 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0066 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0066 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0066 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0066 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0066 lpqK7Order9Cert0066_semantic_valid) s

theorem lpqK7Order9Cert0066_real_primal_bound (x : Fin lpqK7Order9Cert0066.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0066 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0066 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0066 lpqK7Order9Cert0066_valid x h

def lpqK7Order9Cert0067 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 254,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 3, 3, 3, 1, 1, 4, 0, 2, 3, 3, 1, 1, 3, 3, 2, 2, 0, 1, 1, 1, 1, 1, 1, 3, 3, 1, 0, 2, 2, 2, 2, 2, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 2, 2, 2, 2, 0, 0, 7, 1, 5, 2, 2, 1, 1, 2, 2, 7, 5, 2, 2, 2, 2, 2, 2, 2, 7, 5, 3, 3, 2, 2, 2, 2, 2, 7, 5, 4, 2, 4, 2, 2, 2, 2, 7, 5, 5, 2, 2, 5, 1, 2, 2, 7, 6, 6, 2, 2, 1, 6, 2, 2, 7, 5, 7, 2, 2, 2, 2, 7, 0, 8, 5, 8, 2, 2, 2, 2, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0067_valid : lpqSparseCertificateCheck lpqK7Order9Cert0067 = true := by
  decide +kernel

theorem lpqK7Order9Cert0067_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0067 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0067_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0067.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0067 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0067 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0067 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0067 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0067 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0067 lpqK7Order9Cert0067_semantic_valid) s

theorem lpqK7Order9Cert0067_real_primal_bound (x : Fin lpqK7Order9Cert0067.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0067 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0067 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0067 lpqK7Order9Cert0067_valid x h

def lpqK7Order9Cert0068 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 259,
  edges := [(0, 3), (1, 4), (1, 7), (1, 8), (2, 3), (2, 4), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 1, 3, 4, 4, 5, 5, 4, 0, 2, 3, 1, 2, 2, 1, 1, 2, 2, 0, 1, 1, 2, 2, 3, 3, 1, 3, 1, 0, 2, 3, 3, 4, 4, 3, 1, 1, 2, 0, 1, 1, 2, 2, 4, 2, 2, 3, 1, 0, 2, 3, 3, 4, 2, 2, 3, 1, 2, 0, 3, 3, 5, 1, 3, 4, 2, 3, 3, 0, 2, 5, 1, 3, 4, 2, 3, 3, 2, 0],
  parents := [0, 4, 3, 0, 2, 4, 4, 1, 1, 3, 1, 4, 2, 1, 4, 4, 1, 1, 3, 4, 2, 2, 2, 4, 4, 1, 1, 3, 4, 3, 3, 2, 4, 4, 1, 1, 3, 4, 4, 2, 4, 4, 4, 1, 1, 3, 4, 4, 2, 5, 5, 4, 1, 1, 3, 4, 4, 2, 6, 4, 6, 1, 1, 3, 7, 4, 2, 1, 4, 4, 7, 1, 3, 8, 4, 2, 1, 4, 4, 1, 8],
  demands := [(0, 1), (0, 5), (0, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(249, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0068_valid : lpqSparseCertificateCheck lpqK7Order9Cert0068 = true := by
  decide +kernel

theorem lpqK7Order9Cert0068_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0068 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0068_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0068.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0068 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0068 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0068 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0068 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0068 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0068 lpqK7Order9Cert0068_semantic_valid) s

theorem lpqK7Order9Cert0068_real_primal_bound (x : Fin lpqK7Order9Cert0068.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0068 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0068 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0068 lpqK7Order9Cert0068_valid x h

def lpqK7Order9Cert0069 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 260,
  edges := [(0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 3, 4, 4, 1, 1, 3, 0, 1, 2, 2, 1, 1, 2, 2, 2, 1, 0, 1, 1, 2, 2, 1, 1, 3, 2, 1, 0, 2, 3, 3, 2, 2, 3, 2, 1, 2, 0, 3, 3, 2, 2, 4, 1, 2, 3, 3, 0, 2, 3, 3, 4, 1, 2, 3, 3, 2, 0, 3, 3, 1, 2, 1, 2, 2, 3, 3, 0, 2, 1, 2, 1, 2, 2, 3, 3, 2, 0],
  parents := [0, 2, 7, 2, 2, 1, 1, 0, 0, 7, 1, 1, 2, 2, 1, 1, 2, 2, 7, 2, 2, 2, 2, 1, 1, 2, 2, 7, 2, 3, 3, 2, 1, 1, 2, 2, 7, 2, 4, 2, 4, 1, 1, 2, 2, 7, 5, 1, 2, 2, 5, 1, 2, 2, 7, 6, 1, 2, 2, 1, 6, 2, 2, 7, 2, 7, 2, 2, 1, 1, 7, 0, 8, 2, 8, 2, 2, 1, 1, 0, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0069_valid : lpqSparseCertificateCheck lpqK7Order9Cert0069 = true := by
  decide +kernel

theorem lpqK7Order9Cert0069_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0069 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0069_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0069.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0069 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0069 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0069 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0069 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0069 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0069 lpqK7Order9Cert0069_semantic_valid) s

theorem lpqK7Order9Cert0069_real_primal_bound (x : Fin lpqK7Order9Cert0069.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0069 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0069 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0069 lpqK7Order9Cert0069_valid x h

def lpqK7Order9Cert0070 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 262,
  edges := [(0, 2), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 2, 2, 3, 3, 1, 1, 2, 0, 1, 2, 2, 1, 1, 3, 3, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 3, 3, 3, 3, 2, 2, 1, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 0, 2, 4, 4, 3, 1, 2, 3, 3, 2, 0, 4, 4, 1, 3, 2, 3, 3, 4, 4, 0, 2, 1, 3, 2, 3, 3, 4, 4, 2, 0],
  parents := [0, 2, 0, 2, 2, 1, 1, 0, 0, 2, 1, 1, 2, 2, 1, 1, 0, 0, 2, 2, 2, 2, 2, 1, 1, 0, 0, 2, 2, 3, 3, 2, 1, 1, 0, 0, 2, 2, 4, 2, 4, 1, 1, 0, 0, 2, 5, 1, 2, 2, 5, 1, 0, 0, 2, 6, 1, 2, 2, 1, 6, 0, 0, 7, 2, 0, 2, 2, 1, 1, 7, 0, 8, 2, 0, 2, 2, 1, 1, 0, 8],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0070_valid : lpqSparseCertificateCheck lpqK7Order9Cert0070 = true := by
  decide +kernel

theorem lpqK7Order9Cert0070_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0070 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0070_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0070.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0070 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0070 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0070 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0070 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0070 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0070 lpqK7Order9Cert0070_semantic_valid) s

theorem lpqK7Order9Cert0070_real_primal_bound (x : Fin lpqK7Order9Cert0070.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0070 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0070 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0070 lpqK7Order9Cert0070_valid x h

def lpqK7Order9Cert0071 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 270,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 5, 5, 1, 1, 4, 0, 2, 1, 3, 1, 1, 5, 5, 2, 2, 0, 1, 1, 3, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 4, 4, 1, 3, 1, 2, 0, 4, 4, 2, 2, 5, 1, 3, 2, 4, 0, 2, 6, 6, 5, 1, 3, 2, 4, 2, 0, 6, 6, 1, 5, 3, 4, 2, 6, 6, 0, 2, 1, 5, 3, 4, 2, 6, 6, 2, 0],
  parents := [0, 3, 4, 2, 0, 1, 1, 0, 0, 4, 1, 3, 1, 2, 1, 1, 0, 0, 4, 3, 2, 2, 2, 1, 1, 0, 0, 4, 3, 3, 3, 2, 1, 1, 0, 0, 4, 3, 4, 2, 4, 1, 1, 0, 0, 4, 5, 3, 1, 2, 5, 1, 0, 0, 4, 6, 3, 1, 2, 1, 6, 0, 0, 7, 3, 4, 2, 0, 1, 1, 7, 0, 8, 3, 4, 2, 0, 1, 1, 0, 8],
  demands := [(0, 1), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 49],
  dualCuts := [(53, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0071_valid : lpqSparseCertificateCheck lpqK7Order9Cert0071 = true := by
  decide +kernel

theorem lpqK7Order9Cert0071_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0071 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0071_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0071.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0071 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0071 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0071 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0071 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0071 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0071 lpqK7Order9Cert0071_semantic_valid) s

theorem lpqK7Order9Cert0071_real_primal_bound (x : Fin lpqK7Order9Cert0071.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0071 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0071 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0071 lpqK7Order9Cert0071_valid x h

def lpqK7Order9Cert0072 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 271,
  edges := [(0, 4), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 3, 3, 1, 1, 2, 0, 1, 2, 1, 3, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 4, 4, 2, 2, 1, 0, 1, 1, 1, 3, 3, 1, 1, 2, 1, 0, 2, 2, 2, 2, 3, 3, 2, 1, 2, 0, 2, 4, 4, 3, 3, 2, 1, 2, 2, 0, 4, 4, 1, 3, 4, 3, 2, 4, 4, 0, 2, 1, 3, 4, 3, 2, 4, 4, 2, 0],
  parents := [0, 4, 1, 4, 0, 3, 3, 0, 0, 4, 1, 1, 2, 1, 3, 3, 0, 0, 4, 2, 2, 2, 1, 3, 3, 0, 0, 4, 2, 3, 3, 3, 3, 3, 0, 0, 4, 4, 1, 4, 4, 3, 3, 0, 0, 4, 2, 3, 5, 3, 5, 3, 0, 0, 4, 2, 3, 6, 3, 3, 6, 0, 0, 7, 4, 1, 4, 0, 3, 3, 7, 0, 8, 4, 1, 4, 0, 3, 3, 0, 8],
  demands := [(2, 7), (2, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(63, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0072_valid : lpqSparseCertificateCheck lpqK7Order9Cert0072 = true := by
  decide +kernel

theorem lpqK7Order9Cert0072_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0072 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0072_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0072.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0072 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0072 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0072 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0072 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0072 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0072 lpqK7Order9Cert0072_semantic_valid) s

theorem lpqK7Order9Cert0072_real_primal_bound (x : Fin lpqK7Order9Cert0072.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0072 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0072 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0072 lpqK7Order9Cert0072_valid x h

def lpqK7Order9Cert0073 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 272,
  edges := [(0, 6), (1, 3), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 2, 3, 1, 4, 4, 4, 0, 4, 1, 2, 3, 3, 4, 4, 2, 4, 0, 3, 2, 1, 1, 2, 2, 3, 1, 3, 0, 1, 2, 2, 3, 3, 2, 2, 2, 1, 0, 1, 1, 2, 2, 3, 3, 1, 2, 1, 0, 2, 1, 1, 1, 3, 1, 2, 1, 2, 0, 3, 3, 4, 4, 2, 3, 2, 1, 3, 0, 2, 4, 4, 2, 3, 2, 1, 3, 2, 0],
  parents := [0, 3, 6, 4, 6, 2, 0, 5, 5, 6, 1, 5, 1, 3, 4, 4, 5, 5, 6, 3, 2, 4, 5, 2, 2, 5, 5, 6, 3, 5, 3, 3, 4, 4, 5, 5, 6, 3, 5, 4, 4, 4, 4, 5, 5, 6, 3, 5, 4, 5, 5, 2, 5, 5, 6, 3, 6, 4, 6, 2, 6, 5, 5, 6, 3, 5, 4, 5, 7, 2, 7, 5, 6, 3, 5, 4, 5, 8, 2, 5, 8],
  demands := [(0, 1), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (210, ((25 : ℚ) / (2 : ℚ))), (255, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0073_valid : lpqSparseCertificateCheck lpqK7Order9Cert0073 = true := by
  decide +kernel

theorem lpqK7Order9Cert0073_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0073 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0073_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0073.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0073 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0073 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0073 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0073 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0073 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0073 lpqK7Order9Cert0073_semantic_valid) s

theorem lpqK7Order9Cert0073_real_primal_bound (x : Fin lpqK7Order9Cert0073.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0073 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0073 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0073 lpqK7Order9Cert0073_valid x h

def lpqK7Order9Cert0074 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 273,
  edges := [(0, 6), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 4, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 4, 4, 4, 2, 2, 0, 1, 1, 3, 2, 2, 3, 3, 1, 1, 0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 0, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 3, 3, 4, 2, 4, 2, 3, 1, 3, 0, 2, 4, 2, 4, 2, 3, 1, 3, 2, 0],
  parents := [0, 6, 6, 5, 2, 1, 0, 5, 5, 6, 1, 6, 5, 3, 1, 1, 5, 5, 6, 6, 2, 4, 2, 3, 2, 5, 5, 6, 5, 4, 3, 3, 3, 2, 5, 5, 6, 6, 4, 4, 4, 3, 2, 5, 5, 6, 5, 6, 5, 3, 5, 1, 5, 5, 6, 6, 6, 5, 2, 1, 6, 5, 5, 6, 5, 6, 5, 3, 7, 1, 7, 5, 6, 5, 6, 5, 3, 8, 1, 5, 8],
  demands := [(0, 3), (0, 7), (0, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(212, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0074_valid : lpqSparseCertificateCheck lpqK7Order9Cert0074 = true := by
  decide +kernel

theorem lpqK7Order9Cert0074_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0074 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0074_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0074.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0074 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0074 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0074 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0074 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0074 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0074 lpqK7Order9Cert0074_semantic_valid) s

theorem lpqK7Order9Cert0074_real_primal_bound (x : Fin lpqK7Order9Cert0074.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0074 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0074 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0074 lpqK7Order9Cert0074_valid x h

def lpqK7Order9Cert0075 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 274,
  edges := [(0, 5), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 2, 1, 3, 4, 4, 2, 0, 2, 3, 2, 1, 1, 2, 2, 4, 2, 0, 1, 2, 3, 1, 2, 2, 3, 3, 1, 0, 1, 2, 2, 3, 3, 2, 2, 2, 1, 0, 1, 1, 2, 2, 1, 1, 3, 2, 1, 0, 2, 3, 3, 3, 1, 1, 2, 1, 2, 0, 1, 1, 4, 2, 2, 3, 2, 3, 1, 0, 2, 4, 2, 2, 3, 2, 3, 1, 2, 0],
  parents := [0, 5, 6, 4, 5, 0, 1, 6, 6, 5, 1, 6, 4, 5, 1, 1, 6, 6, 5, 6, 2, 2, 3, 4, 2, 6, 6, 5, 6, 3, 3, 3, 4, 2, 6, 6, 5, 5, 3, 4, 4, 4, 4, 6, 6, 5, 5, 6, 4, 5, 5, 1, 6, 6, 5, 6, 6, 2, 6, 1, 6, 6, 6, 5, 6, 6, 2, 6, 1, 7, 7, 6, 5, 6, 6, 2, 6, 1, 8, 6, 8],
  demands := [(0, 2), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0075_valid : lpqSparseCertificateCheck lpqK7Order9Cert0075 = true := by
  decide +kernel

theorem lpqK7Order9Cert0075_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0075 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0075_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0075.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0075 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0075 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0075 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0075 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0075 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0075 lpqK7Order9Cert0075_semantic_valid) s

theorem lpqK7Order9Cert0075_real_primal_bound (x : Fin lpqK7Order9Cert0075.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0075 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0075 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0075 lpqK7Order9Cert0075_valid x h

def lpqK7Order9Cert0076 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 275,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 5, 3, 2, 1, 6, 6, 4, 4, 5, 0, 2, 3, 4, 1, 1, 1, 1, 3, 2, 0, 1, 2, 3, 3, 1, 1, 2, 3, 1, 0, 1, 4, 4, 2, 2, 1, 4, 2, 1, 0, 5, 5, 3, 3, 6, 1, 3, 4, 5, 0, 2, 2, 2, 6, 1, 3, 4, 5, 2, 0, 2, 2, 4, 1, 1, 2, 3, 2, 2, 0, 2, 4, 1, 1, 2, 3, 2, 2, 2, 0],
  parents := [0, 7, 3, 4, 0, 1, 1, 2, 2, 4, 1, 7, 2, 3, 1, 1, 1, 1, 4, 7, 2, 2, 3, 1, 1, 2, 2, 4, 7, 3, 3, 3, 1, 1, 2, 2, 4, 7, 3, 4, 4, 1, 1, 2, 2, 4, 5, 7, 2, 3, 5, 1, 1, 1, 4, 6, 7, 2, 3, 1, 6, 1, 1, 4, 7, 7, 2, 3, 1, 1, 7, 1, 4, 8, 8, 2, 3, 1, 1, 1, 8],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (3, 5), (3, 6)],
  weights := [49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(243, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0076_valid : lpqSparseCertificateCheck lpqK7Order9Cert0076 = true := by
  decide +kernel

theorem lpqK7Order9Cert0076_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0076 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0076_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0076.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0076 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0076 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0076 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0076 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0076 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0076 lpqK7Order9Cert0076_semantic_valid) s

theorem lpqK7Order9Cert0076_real_primal_bound (x : Fin lpqK7Order9Cert0076.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0076 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0076 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0076 lpqK7Order9Cert0076_valid x h

def lpqK7Order9Cert0077 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 276,
  edges := [(0, 2), (1, 4), (1, 7), (1, 8), (2, 4), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 3, 2, 4, 4, 4, 4, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 1, 3, 3, 3, 3, 3, 2, 2, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 2, 2, 2, 2, 4, 3, 3, 1, 2, 0, 2, 2, 2, 4, 3, 3, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 2, 2, 2, 0, 2, 4, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 0, 4, 2, 3, 3, 1, 1, 2, 1, 4, 4, 1, 3, 3, 1, 1, 2, 4, 2, 4, 2, 3, 3, 1, 1, 2, 4, 4, 3, 3, 3, 3, 3, 3, 2, 4, 4, 4, 4, 3, 3, 1, 1, 2, 4, 4, 5, 3, 5, 3, 3, 3, 2, 4, 4, 6, 3, 3, 6, 3, 3, 2, 7, 4, 7, 1, 3, 3, 7, 1, 2, 8, 4, 8, 1, 3, 3, 1, 8],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(253, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0077_valid : lpqSparseCertificateCheck lpqK7Order9Cert0077 = true := by
  decide +kernel

theorem lpqK7Order9Cert0077_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0077 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0077_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0077.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0077 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0077 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0077 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0077 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0077 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0077 lpqK7Order9Cert0077_semantic_valid) s

theorem lpqK7Order9Cert0077_real_primal_bound (x : Fin lpqK7Order9Cert0077.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0077 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0077 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0077 lpqK7Order9Cert0077_valid x h

def lpqK7Order9Cert0078 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 277,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 2, 3, 3, 1, 1, 3, 0, 1, 2, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 3, 3, 3, 3, 1, 2, 1, 0, 3, 4, 4, 2, 2, 2, 1, 2, 3, 0, 1, 1, 1, 1, 3, 2, 3, 4, 1, 0, 2, 2, 2, 3, 2, 3, 4, 1, 2, 0, 2, 2, 1, 2, 3, 2, 1, 2, 2, 0, 2, 1, 2, 3, 2, 1, 2, 2, 2, 0],
  parents := [0, 2, 3, 0, 7, 4, 4, 0, 0, 3, 1, 1, 2, 1, 4, 4, 4, 4, 3, 2, 2, 2, 1, 4, 4, 4, 4, 3, 2, 3, 3, 7, 4, 4, 0, 0, 7, 4, 1, 2, 4, 4, 4, 4, 4, 7, 4, 1, 2, 5, 5, 4, 4, 4, 7, 4, 1, 2, 6, 4, 6, 4, 4, 7, 4, 3, 0, 7, 4, 4, 7, 0, 8, 4, 3, 0, 8, 4, 4, 0, 8],
  demands := [(3, 5), (3, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0078_valid : lpqSparseCertificateCheck lpqK7Order9Cert0078 = true := by
  decide +kernel

theorem lpqK7Order9Cert0078_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0078 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0078_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0078.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0078 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0078 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0078 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0078 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0078 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0078 lpqK7Order9Cert0078_semantic_valid) s

theorem lpqK7Order9Cert0078_real_primal_bound (x : Fin lpqK7Order9Cert0078.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0078 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0078 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0078 lpqK7Order9Cert0078_valid x h

def lpqK7Order9Cert0079 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 278,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 2, 3, 3, 1, 1, 3, 0, 1, 2, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 3, 3, 3, 3, 1, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 1, 3, 2, 3, 2, 1, 0, 2, 2, 2, 3, 2, 3, 2, 1, 2, 0, 2, 2, 1, 2, 3, 2, 1, 2, 2, 0, 2, 1, 2, 3, 2, 1, 2, 2, 2, 0],
  parents := [0, 2, 3, 0, 3, 4, 4, 0, 0, 3, 1, 1, 2, 1, 4, 4, 4, 4, 3, 2, 2, 2, 1, 4, 4, 4, 4, 3, 2, 3, 3, 3, 4, 4, 0, 0, 3, 4, 1, 4, 4, 4, 4, 4, 4, 3, 4, 1, 4, 5, 5, 4, 4, 4, 3, 4, 1, 4, 6, 4, 6, 4, 4, 7, 4, 3, 0, 7, 4, 4, 7, 0, 8, 4, 3, 0, 8, 4, 4, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0079_valid : lpqSparseCertificateCheck lpqK7Order9Cert0079 = true := by
  decide +kernel

theorem lpqK7Order9Cert0079_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0079 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0079_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0079.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0079 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0079 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0079 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0079 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0079 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0079 lpqK7Order9Cert0079_semantic_valid) s

theorem lpqK7Order9Cert0079_real_primal_bound (x : Fin lpqK7Order9Cert0079.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0079 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0079 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0079 lpqK7Order9Cert0079_valid x h

def lpqK7Order9Cert0080 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 281,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 4, 4, 3, 3, 2, 0, 3, 2, 1, 4, 4, 1, 1, 3, 3, 0, 1, 2, 1, 1, 4, 4, 2, 2, 1, 0, 1, 2, 2, 3, 3, 1, 1, 2, 1, 0, 3, 3, 2, 2, 4, 4, 1, 2, 3, 0, 2, 5, 5, 4, 4, 1, 2, 3, 2, 0, 5, 5, 3, 1, 4, 3, 2, 5, 5, 0, 2, 3, 1, 4, 3, 2, 5, 5, 2, 0],
  parents := [0, 4, 3, 4, 0, 2, 2, 1, 1, 4, 1, 3, 4, 1, 2, 2, 1, 1, 4, 4, 2, 2, 3, 2, 2, 1, 1, 4, 4, 3, 3, 3, 2, 2, 1, 1, 4, 4, 3, 4, 4, 2, 2, 1, 1, 4, 4, 5, 2, 3, 5, 2, 1, 1, 4, 4, 6, 2, 3, 2, 6, 1, 1, 4, 7, 3, 4, 1, 2, 2, 7, 1, 4, 8, 3, 4, 1, 2, 2, 1, 8],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0080_valid : lpqSparseCertificateCheck lpqK7Order9Cert0080 = true := by
  decide +kernel

theorem lpqK7Order9Cert0080_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0080 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0080_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0080.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0080 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0080 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0080 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0080 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0080 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0080 lpqK7Order9Cert0080_semantic_valid) s

theorem lpqK7Order9Cert0080_real_primal_bound (x : Fin lpqK7Order9Cert0080.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0080 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0080 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0080 lpqK7Order9Cert0080_valid x h

def lpqK7Order9Cert0081 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 288,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 1, 1, 3, 3, 1, 1, 3, 3, 1, 0, 2, 4, 4, 2, 2, 3, 3, 1, 2, 0, 4, 4, 2, 2, 3, 1, 3, 4, 4, 0, 2, 2, 2, 3, 1, 3, 4, 4, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 2, 2, 1, 1, 0, 0, 7, 1, 7, 2, 2, 1, 1, 1, 1, 7, 7, 2, 2, 2, 1, 1, 2, 2, 7, 7, 3, 3, 2, 1, 1, 2, 2, 7, 7, 4, 2, 4, 1, 1, 2, 2, 7, 5, 7, 2, 2, 5, 1, 1, 1, 7, 6, 7, 2, 2, 1, 6, 1, 1, 7, 7, 7, 2, 2, 1, 1, 7, 0, 8, 8, 8, 2, 2, 1, 1, 0, 8],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0081_valid : lpqSparseCertificateCheck lpqK7Order9Cert0081 = true := by
  decide +kernel

theorem lpqK7Order9Cert0081_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0081 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0081_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0081.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0081 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0081 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0081 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0081 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0081 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0081 lpqK7Order9Cert0081_semantic_valid) s

theorem lpqK7Order9Cert0081_real_primal_bound (x : Fin lpqK7Order9Cert0081.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0081 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0081 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0081 lpqK7Order9Cert0081_valid x h

def lpqK7Order9Cert0082 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 289,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 3, 3, 1, 1, 3, 0, 2, 3, 1, 4, 4, 2, 2, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 1, 1, 2, 1, 1, 2, 0, 3, 3, 1, 1, 3, 4, 2, 1, 3, 0, 2, 2, 2, 3, 4, 2, 1, 3, 2, 0, 2, 2, 1, 2, 2, 1, 1, 2, 2, 0, 2, 1, 2, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 4, 3, 7, 7, 3, 3, 0, 0, 7, 1, 4, 2, 1, 3, 3, 4, 4, 7, 4, 2, 2, 2, 3, 3, 3, 3, 7, 4, 3, 3, 2, 3, 3, 3, 3, 7, 4, 4, 2, 4, 3, 3, 4, 4, 7, 4, 3, 5, 2, 5, 3, 3, 3, 7, 4, 3, 6, 2, 3, 6, 3, 3, 7, 4, 3, 7, 7, 3, 3, 7, 0, 8, 4, 3, 8, 8, 3, 3, 0, 8],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0082_valid : lpqSparseCertificateCheck lpqK7Order9Cert0082 = true := by
  decide +kernel

theorem lpqK7Order9Cert0082_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0082 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0082_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0082.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0082 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0082 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0082 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0082 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0082 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0082 lpqK7Order9Cert0082_semantic_valid) s

theorem lpqK7Order9Cert0082_real_primal_bound (x : Fin lpqK7Order9Cert0082.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0082 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0082 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0082 lpqK7Order9Cert0082_valid x h

def lpqK7Order9Cert0083 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 290,
  edges := [(0, 1), (0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 1, 3, 3, 3, 3, 1, 0, 3, 1, 2, 4, 4, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 1, 3, 3, 1, 1, 1, 2, 1, 1, 0, 2, 2, 2, 2, 3, 4, 1, 3, 2, 0, 2, 2, 2, 3, 4, 1, 3, 2, 2, 0, 2, 2, 3, 2, 1, 1, 2, 2, 2, 0, 2, 3, 2, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 0, 4, 1, 0, 2, 2, 3, 3, 1, 1, 4, 1, 0, 2, 2, 3, 3, 4, 0, 2, 4, 2, 2, 2, 2, 2, 1, 3, 4, 3, 3, 2, 2, 3, 3, 4, 0, 4, 4, 4, 2, 2, 2, 2, 4, 0, 5, 4, 2, 5, 2, 2, 2, 4, 0, 6, 4, 2, 2, 6, 2, 2, 4, 3, 7, 7, 2, 2, 2, 7, 2, 4, 3, 8, 8, 2, 2, 2, 2, 8],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0083_valid : lpqSparseCertificateCheck lpqK7Order9Cert0083 = true := by
  decide +kernel

theorem lpqK7Order9Cert0083_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0083 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0083_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0083.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0083 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0083 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0083 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0083 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0083 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0083 lpqK7Order9Cert0083_semantic_valid) s

theorem lpqK7Order9Cert0083_real_primal_bound (x : Fin lpqK7Order9Cert0083.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0083 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0083 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0083 lpqK7Order9Cert0083_valid x h

def lpqK7Order9Cert0084 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 291,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 1, 1, 1, 1, 1, 1, 3, 3, 1, 0, 2, 2, 2, 2, 2, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 2, 2, 1, 1, 0, 0, 7, 1, 5, 2, 2, 1, 1, 1, 1, 7, 5, 2, 2, 2, 2, 2, 2, 2, 7, 5, 3, 3, 2, 2, 2, 2, 2, 7, 5, 4, 2, 4, 2, 2, 2, 2, 7, 5, 5, 2, 2, 5, 1, 1, 1, 7, 6, 6, 2, 2, 1, 6, 1, 1, 7, 7, 7, 2, 2, 1, 1, 7, 0, 8, 8, 8, 2, 2, 1, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0084_valid : lpqSparseCertificateCheck lpqK7Order9Cert0084 = true := by
  decide +kernel

theorem lpqK7Order9Cert0084_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0084 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0084_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0084.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0084 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0084 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0084 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0084 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0084 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0084 lpqK7Order9Cert0084_semantic_valid) s

theorem lpqK7Order9Cert0084_real_primal_bound (x : Fin lpqK7Order9Cert0084.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0084 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0084 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0084 lpqK7Order9Cert0084_valid x h

def lpqK7Order9Cert0085 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 300,
  edges := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 6)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 2, 3, 1, 4, 4, 4, 0, 2, 5, 4, 1, 3, 6, 6, 2, 2, 0, 3, 2, 1, 1, 4, 4, 3, 5, 3, 0, 1, 4, 2, 1, 1, 2, 4, 2, 1, 0, 3, 1, 2, 2, 3, 1, 1, 4, 3, 0, 2, 5, 5, 1, 3, 1, 2, 1, 2, 0, 3, 3, 4, 6, 4, 1, 2, 5, 3, 0, 2, 4, 6, 4, 1, 2, 5, 3, 2, 0],
  parents := [0, 5, 6, 4, 6, 2, 0, 3, 3, 6, 1, 5, 4, 6, 1, 2, 3, 3, 6, 5, 2, 4, 6, 2, 2, 3, 3, 6, 5, 6, 3, 3, 2, 4, 3, 3, 6, 5, 6, 4, 4, 2, 4, 3, 3, 6, 5, 5, 4, 6, 5, 2, 3, 3, 6, 5, 6, 4, 6, 2, 6, 3, 3, 6, 5, 6, 7, 3, 2, 4, 7, 3, 6, 5, 6, 8, 3, 2, 4, 3, 8],
  demands := [(0, 1), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 7), (2, 8), (3, 5)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (19, ((1 : ℚ) / (2 : ℚ))), (204, ((49 : ℚ) / (2 : ℚ))), (255, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0085_valid : lpqSparseCertificateCheck lpqK7Order9Cert0085 = true := by
  decide +kernel

theorem lpqK7Order9Cert0085_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0085 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0085_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0085.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0085 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0085 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0085 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0085 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0085 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0085 lpqK7Order9Cert0085_semantic_valid) s

theorem lpqK7Order9Cert0085_real_primal_bound (x : Fin lpqK7Order9Cert0085.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0085 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0085 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0085 lpqK7Order9Cert0085_valid x h

def lpqK7Order9Cert0086 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 301,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 5), (2, 6), (3, 4), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 5, 5, 1, 1, 3, 0, 3, 2, 1, 4, 4, 2, 2, 4, 3, 0, 1, 2, 1, 1, 3, 3, 3, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 3, 3, 1, 1, 5, 4, 1, 2, 3, 0, 2, 4, 4, 5, 4, 1, 2, 3, 2, 0, 4, 4, 1, 2, 3, 2, 1, 4, 4, 0, 2, 1, 2, 3, 2, 1, 4, 4, 2, 0],
  parents := [0, 4, 3, 4, 7, 2, 2, 0, 0, 7, 1, 3, 4, 1, 2, 2, 4, 4, 7, 4, 2, 2, 3, 2, 2, 4, 4, 7, 4, 3, 3, 3, 2, 2, 4, 4, 7, 4, 3, 4, 4, 2, 2, 4, 4, 7, 4, 5, 2, 3, 5, 2, 4, 4, 7, 4, 6, 2, 3, 2, 6, 4, 4, 7, 4, 3, 4, 7, 2, 2, 7, 0, 8, 4, 3, 4, 8, 2, 2, 0, 8],
  demands := [(0, 2), (1, 5), (1, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0086_valid : lpqSparseCertificateCheck lpqK7Order9Cert0086 = true := by
  decide +kernel

theorem lpqK7Order9Cert0086_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0086 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0086_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0086.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0086 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0086 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0086 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0086 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0086 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0086 lpqK7Order9Cert0086_semantic_valid) s

theorem lpqK7Order9Cert0086_real_primal_bound (x : Fin lpqK7Order9Cert0086.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0086 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0086 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0086 lpqK7Order9Cert0086_valid x h

def lpqK7Order9Cert0087 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 303,
  edges := [(0, 6), (1, 5), (2, 4), (3, 5), (3, 6), (4, 7), (4, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 3, 3, 1, 2, 2, 4, 0, 6, 2, 5, 1, 3, 4, 4, 4, 6, 0, 4, 1, 5, 3, 2, 2, 2, 2, 4, 0, 3, 1, 1, 2, 2, 3, 5, 1, 3, 0, 4, 2, 1, 1, 3, 1, 5, 1, 4, 0, 2, 3, 3, 1, 3, 3, 1, 2, 2, 0, 1, 1, 2, 4, 2, 2, 1, 3, 1, 0, 2, 2, 4, 2, 2, 1, 3, 1, 2, 0],
  parents := [0, 5, 4, 6, 7, 3, 0, 6, 6, 6, 1, 4, 5, 7, 1, 3, 6, 6, 6, 5, 2, 6, 2, 3, 7, 4, 4, 6, 5, 4, 3, 7, 3, 3, 6, 6, 6, 5, 4, 6, 4, 3, 7, 4, 4, 6, 5, 4, 5, 7, 5, 3, 6, 6, 6, 5, 4, 6, 7, 3, 6, 6, 6, 6, 5, 4, 6, 7, 3, 7, 7, 4, 6, 5, 4, 6, 8, 3, 8, 4, 8],
  demands := [(0, 1), (0, 2), (1, 2), (1, 7), (1, 8), (2, 3), (4, 5)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (21, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0087_valid : lpqSparseCertificateCheck lpqK7Order9Cert0087 = true := by
  decide +kernel

theorem lpqK7Order9Cert0087_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0087 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0087_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0087.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0087 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0087 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0087 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0087 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0087 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0087 lpqK7Order9Cert0087_semantic_valid) s

theorem lpqK7Order9Cert0087_real_primal_bound (x : Fin lpqK7Order9Cert0087.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0087 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0087 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0087 lpqK7Order9Cert0087_valid x h

def lpqK7Order9Cert0088 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 304,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 5, 4, 2, 3, 3, 1, 1, 3, 0, 4, 3, 1, 2, 2, 2, 2, 5, 4, 0, 1, 3, 2, 2, 4, 4, 4, 3, 1, 0, 2, 1, 1, 3, 3, 2, 1, 3, 2, 0, 1, 1, 1, 1, 3, 2, 2, 1, 1, 0, 2, 2, 2, 3, 2, 2, 1, 1, 2, 0, 2, 2, 1, 2, 4, 3, 1, 2, 2, 0, 2, 1, 2, 4, 3, 1, 2, 2, 2, 0],
  parents := [0, 4, 3, 5, 7, 4, 4, 0, 0, 7, 1, 3, 5, 1, 4, 4, 4, 4, 7, 4, 2, 2, 5, 3, 3, 4, 4, 7, 4, 3, 3, 5, 3, 3, 4, 4, 7, 4, 3, 5, 4, 4, 4, 4, 4, 7, 4, 3, 5, 5, 5, 3, 4, 4, 7, 4, 3, 6, 6, 3, 6, 4, 4, 7, 4, 3, 5, 7, 4, 4, 7, 0, 8, 4, 3, 5, 8, 4, 4, 0, 8],
  demands := [(0, 3), (1, 2), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0088_valid : lpqSparseCertificateCheck lpqK7Order9Cert0088 = true := by
  decide +kernel

theorem lpqK7Order9Cert0088_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0088 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0088_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0088.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0088 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0088 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0088 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0088 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0088 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0088 lpqK7Order9Cert0088_semantic_valid) s

theorem lpqK7Order9Cert0088_real_primal_bound (x : Fin lpqK7Order9Cert0088.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0088 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0088 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0088 lpqK7Order9Cert0088_valid x h

def lpqK7Order9Cert0089 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 306,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 4), (3, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 5, 3, 4, 2, 1, 1, 1, 3, 0, 4, 2, 3, 1, 2, 2, 2, 5, 4, 0, 2, 1, 3, 4, 4, 4, 3, 2, 2, 0, 1, 1, 2, 2, 2, 4, 3, 1, 1, 0, 2, 3, 3, 3, 2, 1, 3, 1, 2, 0, 1, 1, 1, 1, 2, 4, 2, 3, 1, 0, 2, 2, 1, 2, 4, 2, 3, 1, 2, 0, 2, 1, 2, 4, 2, 3, 1, 2, 2, 0],
  parents := [0, 5, 4, 5, 3, 6, 0, 0, 0, 6, 1, 4, 5, 3, 1, 5, 5, 5, 6, 5, 2, 4, 2, 3, 5, 5, 5, 6, 5, 4, 3, 3, 3, 5, 5, 5, 6, 5, 4, 4, 4, 3, 5, 5, 5, 6, 5, 4, 5, 3, 5, 5, 5, 5, 6, 5, 4, 5, 3, 6, 6, 0, 0, 7, 5, 4, 5, 3, 7, 0, 7, 0, 8, 5, 4, 5, 3, 8, 0, 0, 8],
  demands := [(0, 4), (1, 2), (2, 6), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0089_valid : lpqSparseCertificateCheck lpqK7Order9Cert0089 = true := by
  decide +kernel

theorem lpqK7Order9Cert0089_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0089 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0089_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0089.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0089 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0089 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0089 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0089 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0089 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0089 lpqK7Order9Cert0089_semantic_valid) s

theorem lpqK7Order9Cert0089_real_primal_bound (x : Fin lpqK7Order9Cert0089.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0089 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0089 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0089 lpqK7Order9Cert0089_valid x h

def lpqK7Order9Cert0090 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 307,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 3, 1, 1, 1, 4, 0, 3, 2, 1, 1, 3, 3, 3, 3, 3, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 3, 1, 2, 1, 0, 2, 2, 2, 2, 3, 1, 2, 1, 2, 0, 2, 2, 2, 1, 3, 2, 1, 2, 2, 0, 2, 2, 1, 3, 2, 1, 2, 2, 2, 0, 2, 1, 3, 2, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 3, 6, 3, 3, 0, 0, 0, 6, 1, 3, 4, 1, 1, 3, 3, 3, 6, 4, 2, 2, 3, 3, 3, 3, 3, 6, 4, 3, 3, 3, 3, 3, 3, 3, 6, 4, 3, 4, 4, 1, 3, 3, 3, 6, 5, 3, 5, 1, 5, 3, 3, 3, 6, 4, 3, 6, 3, 3, 6, 0, 0, 7, 4, 3, 7, 3, 3, 0, 7, 0, 8, 4, 3, 8, 3, 3, 0, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0090_valid : lpqSparseCertificateCheck lpqK7Order9Cert0090 = true := by
  decide +kernel

theorem lpqK7Order9Cert0090_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0090 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0090_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0090.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0090 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0090 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0090 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0090 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0090 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0090 lpqK7Order9Cert0090_semantic_valid) s

theorem lpqK7Order9Cert0090_real_primal_bound (x : Fin lpqK7Order9Cert0090.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0090 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0090 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0090 lpqK7Order9Cert0090_valid x h

def lpqK7Order9Cert0091 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 309,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 3, 3, 2, 2, 4, 0, 4, 1, 3, 5, 5, 2, 2, 2, 4, 0, 3, 1, 1, 1, 2, 2, 3, 1, 3, 0, 2, 4, 4, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 3, 5, 1, 4, 2, 0, 2, 3, 3, 3, 5, 1, 4, 2, 2, 0, 3, 3, 2, 2, 2, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0],
  parents := [0, 3, 4, 7, 0, 2, 2, 4, 4, 4, 1, 4, 1, 7, 2, 2, 3, 3, 4, 3, 2, 7, 2, 2, 2, 4, 4, 4, 3, 4, 3, 7, 2, 2, 3, 3, 4, 3, 4, 7, 4, 2, 2, 4, 4, 4, 3, 5, 7, 2, 5, 2, 4, 4, 4, 3, 6, 7, 2, 2, 6, 4, 4, 4, 3, 4, 7, 7, 2, 2, 7, 3, 4, 3, 4, 8, 8, 2, 2, 3, 8],
  demands := [(0, 1), (1, 2), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0091_valid : lpqSparseCertificateCheck lpqK7Order9Cert0091 = true := by
  decide +kernel

theorem lpqK7Order9Cert0091_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0091 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0091_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0091.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0091 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0091 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0091 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0091 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0091 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0091 lpqK7Order9Cert0091_semantic_valid) s

theorem lpqK7Order9Cert0091_real_primal_bound (x : Fin lpqK7Order9Cert0091.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0091 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0091 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0091 lpqK7Order9Cert0091_valid x h

def lpqK7Order9Cert0092 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 310,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 4, 4, 1, 1, 1, 3, 0, 2, 1, 3, 3, 2, 2, 2, 3, 2, 0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 4, 3, 1, 2, 0, 2, 3, 3, 3, 4, 3, 1, 2, 2, 0, 3, 3, 3, 1, 2, 2, 1, 3, 3, 0, 2, 2, 1, 2, 2, 1, 3, 3, 2, 0, 2, 1, 2, 2, 1, 3, 3, 2, 2, 0],
  parents := [0, 3, 3, 6, 2, 2, 0, 0, 0, 6, 1, 3, 1, 2, 2, 3, 3, 3, 6, 3, 2, 2, 2, 2, 3, 3, 3, 6, 3, 3, 3, 2, 2, 3, 3, 3, 6, 3, 4, 2, 4, 2, 3, 3, 3, 6, 3, 5, 2, 2, 5, 3, 3, 3, 6, 3, 3, 6, 2, 2, 6, 0, 0, 7, 3, 3, 7, 2, 2, 0, 7, 0, 8, 3, 3, 8, 2, 2, 0, 0, 8],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0092_valid : lpqSparseCertificateCheck lpqK7Order9Cert0092 = true := by
  decide +kernel

theorem lpqK7Order9Cert0092_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0092 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0092_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0092.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0092 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0092 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0092 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0092 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0092 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0092 lpqK7Order9Cert0092_semantic_valid) s

theorem lpqK7Order9Cert0092_real_primal_bound (x : Fin lpqK7Order9Cert0092.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0092 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0092 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0092 lpqK7Order9Cert0092_valid x h

def lpqK7Order9Cert0093 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 311,
  edges := [(0, 4), (0, 5), (1, 3), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 1, 1, 4, 4, 4, 3, 0, 2, 1, 2, 2, 3, 3, 3, 3, 2, 0, 1, 2, 2, 1, 1, 1, 2, 1, 1, 0, 1, 1, 2, 2, 2, 1, 2, 2, 1, 0, 2, 3, 3, 3, 1, 2, 2, 1, 2, 0, 3, 3, 3, 4, 3, 1, 2, 3, 3, 0, 2, 2, 4, 3, 1, 2, 3, 3, 2, 0, 2, 4, 3, 1, 2, 3, 3, 2, 2, 0],
  parents := [0, 3, 3, 4, 0, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 2, 2, 4, 3, 2, 2, 3, 3, 2, 2, 2, 4, 3, 3, 3, 3, 3, 2, 2, 2, 4, 3, 3, 4, 4, 0, 2, 2, 2, 5, 3, 3, 5, 0, 5, 2, 2, 2, 4, 3, 6, 2, 3, 3, 6, 2, 2, 4, 3, 7, 2, 3, 3, 2, 7, 2, 4, 3, 8, 2, 3, 3, 2, 2, 8],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(226, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0093_valid : lpqSparseCertificateCheck lpqK7Order9Cert0093 = true := by
  decide +kernel

theorem lpqK7Order9Cert0093_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0093 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0093_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0093.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0093 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0093 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0093 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0093 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0093 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0093 lpqK7Order9Cert0093_semantic_valid) s

theorem lpqK7Order9Cert0093_real_primal_bound (x : Fin lpqK7Order9Cert0093.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0093 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0093 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0093 lpqK7Order9Cert0093_valid x h

def lpqK7Order9Cert0094 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 316,
  edges := [(0, 6), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 3, 1, 4, 4, 2, 0, 2, 3, 2, 1, 1, 2, 2, 2, 2, 0, 1, 2, 3, 1, 4, 4, 3, 3, 1, 0, 1, 2, 2, 3, 3, 2, 2, 2, 1, 0, 1, 1, 2, 2, 3, 1, 3, 2, 1, 0, 2, 1, 1, 1, 1, 1, 2, 1, 2, 0, 3, 3, 4, 2, 4, 3, 2, 1, 3, 0, 2, 4, 2, 4, 3, 2, 1, 3, 2, 0],
  parents := [0, 6, 6, 2, 6, 1, 0, 5, 5, 6, 1, 6, 4, 5, 1, 1, 5, 5, 6, 6, 2, 2, 3, 4, 2, 5, 5, 6, 6, 3, 3, 3, 4, 2, 5, 5, 6, 5, 3, 4, 4, 4, 4, 5, 5, 6, 5, 6, 4, 5, 5, 1, 5, 5, 6, 6, 6, 2, 6, 1, 6, 5, 5, 6, 5, 6, 4, 5, 7, 1, 7, 5, 6, 5, 6, 4, 5, 8, 1, 5, 8],
  demands := [(0, 7), (0, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(192, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0094_valid : lpqSparseCertificateCheck lpqK7Order9Cert0094 = true := by
  decide +kernel

theorem lpqK7Order9Cert0094_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0094 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0094_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0094.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0094 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0094 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0094 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0094 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0094 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0094 lpqK7Order9Cert0094_semantic_valid) s

theorem lpqK7Order9Cert0094_real_primal_bound (x : Fin lpqK7Order9Cert0094.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0094 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0094 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0094 lpqK7Order9Cert0094_valid x h

def lpqK7Order9Cert0095 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 317,
  edges := [(0, 6), (1, 5), (2, 3), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 2, 3, 1, 2, 2, 4, 0, 4, 3, 2, 1, 3, 2, 2, 4, 4, 0, 1, 2, 3, 3, 4, 4, 3, 3, 1, 0, 1, 2, 2, 3, 3, 2, 2, 2, 1, 0, 1, 1, 2, 2, 3, 1, 3, 2, 1, 0, 2, 1, 1, 1, 3, 3, 2, 1, 2, 0, 1, 1, 2, 2, 4, 3, 2, 1, 1, 0, 2, 2, 2, 4, 3, 2, 1, 1, 2, 0],
  parents := [0, 5, 3, 4, 6, 4, 0, 6, 6, 6, 1, 3, 4, 5, 1, 4, 5, 5, 6, 5, 2, 2, 3, 4, 4, 5, 5, 6, 5, 3, 3, 3, 4, 4, 5, 5, 6, 5, 3, 4, 4, 4, 4, 5, 5, 6, 5, 3, 4, 5, 5, 4, 5, 5, 6, 5, 3, 4, 6, 4, 6, 6, 6, 6, 5, 3, 4, 5, 7, 7, 7, 5, 6, 5, 3, 4, 5, 8, 8, 5, 8],
  demands := [(0, 1), (0, 2), (1, 2), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0095_valid : lpqSparseCertificateCheck lpqK7Order9Cert0095 = true := by
  decide +kernel

theorem lpqK7Order9Cert0095_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0095 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0095_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0095.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0095 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0095 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0095 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0095 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0095 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0095 lpqK7Order9Cert0095_semantic_valid) s

theorem lpqK7Order9Cert0095_real_primal_bound (x : Fin lpqK7Order9Cert0095.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0095 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0095 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0095 lpqK7Order9Cert0095_valid x h

end Erdos23
