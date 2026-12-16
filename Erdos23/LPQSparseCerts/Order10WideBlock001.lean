module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0048 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 241,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 0, 8, 1, 8, 8, 9, 9, 9, 0, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0048_valid : lpqSparseCertificateCheck lpqOrder10Cert0048 = true := by
  decide +kernel

theorem lpqOrder10Cert0048_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0048 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0048_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0048.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0048 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0048 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0048 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0048 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0048 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0048 lpqOrder10Cert0048_semantic_valid) s

theorem lpqOrder10Cert0048_real_primal_bound (x : Fin lpqOrder10Cert0048.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0048 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0048 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0048 lpqOrder10Cert0048_valid x h

def lpqOrder10Cert0049 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 248,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 5, 5, 5, 3, 1, 4, 2, 2, 0, 2, 5, 5, 5, 3, 1, 4, 2, 2, 2, 0, 5, 5, 5, 3, 1, 4, 3, 5, 5, 5, 0, 2, 2, 2, 4, 1, 3, 5, 5, 5, 2, 0, 2, 2, 4, 1, 3, 5, 5, 5, 2, 2, 0, 2, 4, 1, 1, 3, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 4, 2, 0, 3, 2, 4, 4, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 7, 8, 1, 8, 8, 9, 9, 9, 0, 1, 7, 8, 8, 2, 8, 9, 9, 9, 0, 2, 7, 8, 8, 8, 3, 9, 9, 9, 0, 3, 7, 7, 8, 8, 8, 4, 9, 9, 9, 0, 4, 7, 8, 8, 8, 9, 5, 9, 9, 0, 5, 7, 8, 8, 8, 9, 9, 6, 9, 0, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 0, 8, 7, 7, 8, 8, 8, 9, 9, 9, 9, 0, 9],
  demands := [(1, 9), (2, 9), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(135, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0049_valid : lpqSparseCertificateCheck lpqOrder10Cert0049 = true := by
  decide +kernel

theorem lpqOrder10Cert0049_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0049 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0049_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0049.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0049 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0049 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0049 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0049 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0049 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0049 lpqOrder10Cert0049_semantic_valid) s

theorem lpqOrder10Cert0049_real_primal_bound (x : Fin lpqOrder10Cert0049.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0049 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0049 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0049 lpqOrder10Cert0049_valid x h

def lpqOrder10Cert0050 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 252,
  edges := [(0, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 7, 8, 1, 8, 8, 9, 9, 9, 0, 1, 8, 8, 8, 2, 8, 9, 9, 9, 0, 2, 8, 8, 8, 8, 3, 9, 9, 9, 0, 3, 8, 7, 8, 8, 8, 4, 9, 9, 9, 9, 4, 7, 8, 8, 8, 9, 5, 9, 9, 9, 5, 7, 8, 8, 8, 9, 9, 6, 9, 9, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 0, 8, 8, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0050_valid : lpqSparseCertificateCheck lpqOrder10Cert0050 = true := by
  decide +kernel

theorem lpqOrder10Cert0050_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0050 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0050_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0050.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0050 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0050 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0050 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0050 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0050 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0050 lpqOrder10Cert0050_semantic_valid) s

theorem lpqOrder10Cert0050_real_primal_bound (x : Fin lpqOrder10Cert0050.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0050 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0050 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0050 lpqOrder10Cert0050_valid x h

def lpqOrder10Cert0051 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 261,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 4, 4, 4, 3, 1, 3, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 4, 2, 4, 4, 0, 2, 2, 5, 3, 1, 4, 2, 4, 4, 2, 0, 2, 5, 3, 1, 4, 2, 4, 4, 2, 2, 0, 5, 3, 1, 1, 3, 3, 3, 5, 5, 5, 0, 2, 4, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 3, 1, 3, 3, 1, 1, 1, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 9, 0, 0, 1, 8, 1, 8, 8, 9, 9, 9, 0, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 1, 8, 8, 8, 3, 9, 9, 9, 0, 3, 1, 8, 9, 8, 8, 4, 9, 9, 0, 1, 4, 8, 9, 8, 8, 9, 5, 9, 0, 1, 5, 8, 9, 8, 8, 9, 9, 6, 0, 1, 6, 7, 8, 8, 8, 9, 9, 9, 7, 0, 1, 8, 8, 8, 8, 9, 9, 9, 0, 8, 1, 8, 9, 8, 8, 9, 9, 9, 0, 1, 9],
  demands := [(0, 4), (0, 5), (0, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0051_valid : lpqSparseCertificateCheck lpqOrder10Cert0051 = true := by
  decide +kernel

theorem lpqOrder10Cert0051_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0051 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0051_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0051.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0051 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0051 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0051 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0051 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0051 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0051 lpqOrder10Cert0051_semantic_valid) s

theorem lpqOrder10Cert0051_real_primal_bound (x : Fin lpqOrder10Cert0051.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0051 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0051 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0051 lpqOrder10Cert0051_valid x h

def lpqOrder10Cert0052 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 263,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 4, 2, 2, 0, 2, 4, 4, 5, 1, 3, 4, 2, 2, 2, 0, 4, 4, 5, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 3, 3, 5, 5, 3, 3, 0, 4, 2, 3, 1, 1, 1, 1, 3, 3, 4, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 9, 9, 0, 1, 0, 9, 1, 8, 8, 8, 9, 9, 0, 1, 1, 9, 8, 2, 8, 8, 9, 9, 0, 2, 2, 9, 8, 8, 3, 8, 9, 9, 0, 3, 1, 9, 8, 8, 8, 4, 9, 9, 0, 4, 1, 9, 9, 9, 8, 8, 5, 9, 0, 1, 5, 9, 9, 9, 8, 8, 9, 6, 0, 1, 6, 7, 9, 9, 8, 8, 9, 9, 7, 1, 0, 9, 8, 8, 8, 8, 9, 9, 0, 8, 1, 9, 9, 9, 8, 8, 9, 9, 0, 1, 9],
  demands := [(0, 3), (0, 4), (3, 5), (3, 6), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0052_valid : lpqSparseCertificateCheck lpqOrder10Cert0052 = true := by
  decide +kernel

theorem lpqOrder10Cert0052_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0052 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0052_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0052.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0052 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0052 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0052 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0052 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0052 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0052 lpqOrder10Cert0052_semantic_valid) s

theorem lpqOrder10Cert0052_real_primal_bound (x : Fin lpqOrder10Cert0052.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0052 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0052 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0052 lpqOrder10Cert0052_valid x h

def lpqOrder10Cert0053 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 265,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 4, 2, 2, 2, 0, 4, 4, 5, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 3, 3, 3, 5, 3, 3, 0, 4, 2, 3, 1, 1, 1, 1, 3, 3, 4, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 9, 8, 9, 9, 0, 1, 0, 9, 1, 8, 8, 8, 9, 9, 0, 1, 1, 9, 8, 2, 8, 8, 9, 9, 0, 2, 2, 9, 8, 8, 3, 8, 9, 9, 0, 3, 3, 9, 8, 8, 8, 4, 9, 9, 0, 4, 1, 9, 9, 9, 9, 8, 5, 9, 0, 1, 5, 9, 9, 9, 9, 8, 9, 6, 0, 1, 6, 7, 9, 9, 9, 8, 9, 9, 7, 1, 0, 9, 8, 8, 8, 8, 9, 9, 0, 8, 1, 9, 9, 9, 9, 8, 9, 9, 0, 1, 9],
  demands := [(0, 4), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0053_valid : lpqSparseCertificateCheck lpqOrder10Cert0053 = true := by
  decide +kernel

theorem lpqOrder10Cert0053_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0053 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0053_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0053.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0053 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0053 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0053 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0053 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0053 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0053 lpqOrder10Cert0053_semantic_valid) s

theorem lpqOrder10Cert0053_real_primal_bound (x : Fin lpqOrder10Cert0053.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0053 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0053 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0053 lpqOrder10Cert0053_valid x h

def lpqOrder10Cert0054 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 267,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 4, 2, 3, 1, 1, 1, 1, 3, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9, 1, 8, 8, 8, 9, 9, 0, 1, 1, 9, 8, 2, 8, 8, 9, 9, 0, 2, 2, 9, 8, 8, 3, 8, 9, 9, 0, 3, 3, 9, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 1, 5, 9, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 9, 9, 9, 9, 9, 9, 7, 1, 0, 9, 8, 8, 8, 8, 9, 9, 0, 8, 1, 9, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0054_valid : lpqSparseCertificateCheck lpqOrder10Cert0054 = true := by
  decide +kernel

theorem lpqOrder10Cert0054_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0054 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0054_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0054.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0054 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0054 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0054 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0054 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0054 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0054 lpqOrder10Cert0054_semantic_valid) s

theorem lpqOrder10Cert0054_real_primal_bound (x : Fin lpqOrder10Cert0054.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0054 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0054 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0054 lpqOrder10Cert0054_valid x h

def lpqOrder10Cert0055 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 271,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 4, 4, 3, 1, 3, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 0, 0, 0, 8, 1, 8, 8, 8, 9, 9, 0, 1, 1, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 0, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 8, 8, 5, 9, 0, 0, 5, 9, 9, 9, 8, 8, 9, 6, 0, 0, 6, 7, 8, 8, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 8, 8, 9, 9, 0, 0, 9],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0055_valid : lpqSparseCertificateCheck lpqOrder10Cert0055 = true := by
  decide +kernel

theorem lpqOrder10Cert0055_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0055 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0055_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0055.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0055 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0055 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0055 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0055 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0055 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0055 lpqOrder10Cert0055_semantic_valid) s

theorem lpqOrder10Cert0055_real_primal_bound (x : Fin lpqOrder10Cert0055.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0055 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0055 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0055 lpqOrder10Cert0055_valid x h

def lpqOrder10Cert0056 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 272,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 0, 0, 0, 8, 1, 8, 8, 8, 9, 9, 0, 1, 1, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 9, 8, 5, 9, 0, 0, 5, 9, 9, 9, 9, 8, 9, 6, 0, 0, 6, 7, 8, 8, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0056_valid : lpqSparseCertificateCheck lpqOrder10Cert0056 = true := by
  decide +kernel

theorem lpqOrder10Cert0056_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0056 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0056_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0056.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0056 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0056 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0056 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0056 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0056 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0056 lpqOrder10Cert0056_semantic_valid) s

theorem lpqOrder10Cert0056_real_primal_bound (x : Fin lpqOrder10Cert0056.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0056 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0056 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0056 lpqOrder10Cert0056_valid x h

def lpqOrder10Cert0057 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 273,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 2, 2, 2, 2, 0, 2, 5, 3, 1, 4, 2, 2, 2, 2, 2, 0, 5, 3, 1, 1, 3, 3, 3, 3, 5, 5, 0, 2, 4, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 0, 0, 1, 8, 1, 8, 8, 8, 9, 9, 0, 1, 1, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 8, 9, 9, 9, 9, 5, 9, 0, 1, 5, 8, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 8, 8, 8, 8, 9, 9, 7, 0, 1, 8, 8, 8, 8, 8, 9, 9, 0, 8, 1, 8, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(0, 5), (0, 6), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0057_valid : lpqSparseCertificateCheck lpqOrder10Cert0057 = true := by
  decide +kernel

theorem lpqOrder10Cert0057_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0057 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0057_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0057.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0057 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0057 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0057 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0057 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0057 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0057 lpqOrder10Cert0057_semantic_valid) s

theorem lpqOrder10Cert0057_real_primal_bound (x : Fin lpqOrder10Cert0057.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0057 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0057 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0057 lpqOrder10Cert0057_valid x h

def lpqOrder10Cert0058 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 274,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 0, 0, 0, 8, 1, 8, 8, 8, 9, 9, 0, 1, 1, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 8, 8, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0058_valid : lpqSparseCertificateCheck lpqOrder10Cert0058 = true := by
  decide +kernel

theorem lpqOrder10Cert0058_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0058 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0058_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0058.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0058 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0058 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0058 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0058 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0058 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0058 lpqOrder10Cert0058_semantic_valid) s

theorem lpqOrder10Cert0058_real_primal_bound (x : Fin lpqOrder10Cert0058.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0058 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0058 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0058 lpqOrder10Cert0058_valid x h

def lpqOrder10Cert0059 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 284,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 4, 2, 2, 2, 4, 0, 2, 5, 3, 1, 4, 2, 2, 2, 4, 2, 0, 5, 3, 1, 1, 3, 3, 3, 3, 5, 5, 0, 2, 4, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 3, 1, 1, 1, 3, 1, 1, 4, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 9, 0, 0, 1, 8, 1, 8, 8, 8, 9, 9, 0, 1, 1, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 1, 8, 9, 9, 9, 8, 5, 9, 0, 1, 5, 8, 9, 9, 9, 8, 9, 6, 0, 1, 6, 7, 8, 8, 8, 8, 9, 9, 7, 0, 1, 8, 8, 8, 8, 8, 9, 9, 0, 8, 1, 8, 9, 9, 9, 8, 9, 9, 0, 1, 9],
  demands := [(0, 5), (0, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(439, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0059_valid : lpqSparseCertificateCheck lpqOrder10Cert0059 = true := by
  decide +kernel

theorem lpqOrder10Cert0059_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0059 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0059_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0059.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0059 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0059 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0059 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0059 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0059 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0059 lpqOrder10Cert0059_semantic_valid) s

theorem lpqOrder10Cert0059_real_primal_bound (x : Fin lpqOrder10Cert0059.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0059 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0059 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0059 lpqOrder10Cert0059_valid x h

def lpqOrder10Cert0060 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 286,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 2, 2, 2, 2, 0, 4, 5, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 3, 3, 3, 3, 5, 3, 0, 4, 2, 3, 1, 1, 1, 1, 1, 3, 4, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 8, 9, 0, 1, 0, 9, 1, 8, 8, 8, 8, 9, 0, 1, 1, 9, 8, 2, 8, 8, 8, 9, 0, 2, 2, 9, 8, 8, 3, 8, 8, 9, 0, 3, 3, 9, 8, 8, 8, 4, 8, 9, 0, 4, 4, 9, 8, 8, 8, 8, 5, 9, 0, 5, 1, 9, 9, 9, 9, 9, 8, 6, 0, 1, 6, 7, 9, 9, 9, 9, 8, 9, 7, 1, 0, 9, 8, 8, 8, 8, 8, 9, 0, 8, 1, 9, 9, 9, 9, 9, 8, 9, 0, 1, 9],
  demands := [(0, 5), (5, 6), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0060_valid : lpqSparseCertificateCheck lpqOrder10Cert0060 = true := by
  decide +kernel

theorem lpqOrder10Cert0060_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0060 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0060_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0060.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0060 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0060 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0060 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0060 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0060 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0060 lpqOrder10Cert0060_semantic_valid) s

theorem lpqOrder10Cert0060_real_primal_bound (x : Fin lpqOrder10Cert0060.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0060 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0060 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0060 lpqOrder10Cert0060_valid x h

def lpqOrder10Cert0061 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 288,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 4, 2, 3, 1, 1, 1, 1, 1, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9, 1, 8, 8, 8, 8, 9, 0, 1, 1, 9, 8, 2, 8, 8, 8, 9, 0, 2, 2, 9, 8, 8, 3, 8, 8, 9, 0, 3, 3, 9, 8, 8, 8, 4, 8, 9, 0, 4, 4, 9, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 9, 9, 9, 9, 9, 9, 7, 1, 0, 9, 8, 8, 8, 8, 8, 9, 0, 8, 1, 9, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0061_valid : lpqSparseCertificateCheck lpqOrder10Cert0061 = true := by
  decide +kernel

theorem lpqOrder10Cert0061_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0061 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0061_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0061.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0061 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0061 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0061 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0061 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0061 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0061 lpqOrder10Cert0061_semantic_valid) s

theorem lpqOrder10Cert0061_real_primal_bound (x : Fin lpqOrder10Cert0061.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0061 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0061 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0061 lpqOrder10Cert0061_valid x h

def lpqOrder10Cert0062 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 290,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 9, 0, 0, 0, 8, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 8, 2, 8, 8, 8, 9, 0, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 8, 8, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0062_valid : lpqSparseCertificateCheck lpqOrder10Cert0062 = true := by
  decide +kernel

theorem lpqOrder10Cert0062_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0062 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0062_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0062.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0062 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0062 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0062 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0062 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0062 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0062 lpqOrder10Cert0062_semantic_valid) s

theorem lpqOrder10Cert0062_real_primal_bound (x : Fin lpqOrder10Cert0062.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0062 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0062 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0062 lpqOrder10Cert0062_valid x h

def lpqOrder10Cert0063 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 291,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 9, 0, 0, 0, 8, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 8, 2, 8, 8, 8, 9, 0, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 8, 8, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0063_valid : lpqSparseCertificateCheck lpqOrder10Cert0063 = true := by
  decide +kernel

theorem lpqOrder10Cert0063_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0063 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0063_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0063.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0063 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0063 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0063 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0063 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0063 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0063 lpqOrder10Cert0063_semantic_valid) s

theorem lpqOrder10Cert0063_real_primal_bound (x : Fin lpqOrder10Cert0063.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0063 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0063 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0063 lpqOrder10Cert0063_valid x h

def lpqOrder10Cert0064 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 295,
  edges := [(0, 7), (0, 8), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 4, 2, 2, 2, 2, 2, 0, 5, 3, 1, 1, 3, 3, 3, 3, 3, 5, 0, 2, 4, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 9, 0, 0, 1, 8, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 8, 2, 8, 8, 8, 9, 0, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 8, 9, 9, 9, 9, 9, 6, 0, 1, 6, 7, 8, 8, 8, 8, 8, 9, 7, 0, 1, 8, 8, 8, 8, 8, 8, 9, 0, 8, 1, 8, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(0, 6), (7, 9)],
  weights := [25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0064_valid : lpqSparseCertificateCheck lpqOrder10Cert0064 = true := by
  decide +kernel

theorem lpqOrder10Cert0064_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0064 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0064_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0064.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0064 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0064 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0064 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0064 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0064 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0064 lpqOrder10Cert0064_semantic_valid) s

theorem lpqOrder10Cert0064_real_primal_bound (x : Fin lpqOrder10Cert0064.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0064 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0064 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0064 lpqOrder10Cert0064_valid x h

def lpqOrder10Cert0065 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 297,
  edges := [(0, 7), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 3, 3, 3, 3, 3, 3, 0, 4, 2, 3, 1, 1, 1, 1, 1, 1, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9, 1, 8, 8, 8, 8, 8, 0, 1, 1, 9, 8, 2, 8, 8, 8, 8, 0, 2, 2, 9, 8, 8, 3, 8, 8, 8, 0, 3, 3, 9, 8, 8, 8, 4, 8, 8, 0, 4, 4, 9, 8, 8, 8, 8, 5, 8, 0, 5, 5, 9, 8, 8, 8, 8, 8, 6, 0, 6, 6, 7, 9, 9, 9, 9, 9, 9, 7, 1, 0, 9, 8, 8, 8, 8, 8, 8, 0, 8, 1, 9, 9, 9, 9, 9, 9, 9, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0065_valid : lpqSparseCertificateCheck lpqOrder10Cert0065 = true := by
  decide +kernel

theorem lpqOrder10Cert0065_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0065 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0065_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0065.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0065 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0065 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0065 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0065 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0065 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0065 lpqOrder10Cert0065_semantic_valid) s

theorem lpqOrder10Cert0065_real_primal_bound (x : Fin lpqOrder10Cert0065.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0065 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0065 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0065 lpqOrder10Cert0065_valid x h

def lpqOrder10Cert0066 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 298,
  edges := [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 3, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 8, 2, 8, 8, 8, 8, 0, 2, 2, 8, 8, 8, 3, 8, 8, 8, 0, 3, 3, 8, 8, 8, 8, 4, 8, 8, 0, 4, 4, 8, 8, 8, 8, 8, 5, 8, 0, 5, 5, 8, 8, 8, 8, 8, 8, 6, 0, 6, 6, 7, 8, 8, 8, 8, 8, 8, 7, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0066_valid : lpqSparseCertificateCheck lpqOrder10Cert0066 = true := by
  decide +kernel

theorem lpqOrder10Cert0066_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0066 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0066_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0066.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0066 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0066 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0066 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0066 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0066 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0066 lpqOrder10Cert0066_semantic_valid) s

theorem lpqOrder10Cert0066_real_primal_bound (x : Fin lpqOrder10Cert0066.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0066 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0066 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0066 lpqOrder10Cert0066_valid x h

def lpqOrder10Cert0067 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 309,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 1, 3, 2, 4, 0, 2, 2, 2, 2, 3, 3, 1, 2, 4, 2, 0, 2, 2, 2, 3, 3, 1, 2, 4, 2, 2, 0, 2, 2, 3, 3, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 3, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 0, 0, 7, 1, 9, 9, 9, 9, 9, 1, 1, 0, 9, 7, 2, 9, 9, 9, 9, 0, 0, 2, 9, 7, 9, 3, 9, 9, 9, 0, 0, 3, 9, 7, 9, 9, 4, 9, 9, 0, 0, 4, 9, 7, 9, 9, 9, 5, 9, 0, 0, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 9, 9, 9, 9, 9, 7, 0, 0, 8, 8, 9, 9, 9, 9, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(318, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0067_valid : lpqSparseCertificateCheck lpqOrder10Cert0067 = true := by
  decide +kernel

theorem lpqOrder10Cert0067_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0067 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0067_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0067.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0067 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0067 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0067 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0067 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0067 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0067 lpqOrder10Cert0067_semantic_valid) s

theorem lpqOrder10Cert0067_real_primal_bound (x : Fin lpqOrder10Cert0067.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0067 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0067 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0067 lpqOrder10Cert0067_valid x h

def lpqOrder10Cert0068 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 310,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 0, 0, 7, 1, 9, 9, 9, 9, 9, 1, 1, 1, 9, 9, 2, 9, 9, 9, 9, 0, 0, 2, 9, 9, 9, 3, 9, 9, 9, 0, 0, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 9, 9, 9, 9, 9, 7, 0, 0, 8, 8, 9, 9, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0068_valid : lpqSparseCertificateCheck lpqOrder10Cert0068 = true := by
  decide +kernel

theorem lpqOrder10Cert0068_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0068 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0068_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0068.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0068 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0068 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0068 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0068 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0068 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0068 lpqOrder10Cert0068_semantic_valid) s

theorem lpqOrder10Cert0068_real_primal_bound (x : Fin lpqOrder10Cert0068.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0068 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0068 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0068 lpqOrder10Cert0068_valid x h

def lpqOrder10Cert0069 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 326,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 4, 3, 1, 3, 2, 4, 2, 0, 2, 2, 4, 3, 1, 3, 2, 4, 2, 2, 0, 2, 4, 3, 1, 3, 2, 4, 2, 2, 2, 0, 4, 3, 1, 3, 2, 4, 4, 4, 4, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 0, 2, 1, 3, 3, 3, 3, 3, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 8, 8, 8, 8, 9, 1, 0, 0, 8, 7, 2, 8, 8, 8, 9, 0, 2, 0, 8, 7, 8, 3, 8, 8, 9, 0, 3, 0, 8, 7, 8, 8, 4, 8, 9, 0, 4, 0, 8, 7, 8, 8, 8, 5, 9, 0, 5, 0, 9, 7, 8, 8, 8, 8, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 7, 8, 8, 8, 8, 9, 0, 8, 0, 9, 7, 8, 8, 8, 8, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (158, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0069_valid : lpqSparseCertificateCheck lpqOrder10Cert0069 = true := by
  decide +kernel

theorem lpqOrder10Cert0069_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0069 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0069_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0069.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0069 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0069 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0069 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0069 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0069 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0069 lpqOrder10Cert0069_semantic_valid) s

theorem lpqOrder10Cert0069_real_primal_bound (x : Fin lpqOrder10Cert0069.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0069 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0069 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0069 lpqOrder10Cert0069_valid x h

def lpqOrder10Cert0070 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 327,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 4, 4, 4, 4, 2, 1, 3, 1, 2, 4, 0, 2, 2, 2, 6, 3, 1, 5, 2, 4, 2, 0, 2, 2, 6, 3, 1, 5, 2, 4, 2, 2, 0, 2, 6, 3, 1, 5, 2, 4, 2, 2, 2, 0, 6, 3, 1, 5, 4, 2, 6, 6, 6, 6, 0, 3, 5, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 5, 2, 0, 4, 3, 1, 5, 5, 5, 5, 1, 2, 4, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 1, 7, 1, 8, 8, 8, 8, 9, 1, 0, 1, 8, 7, 2, 8, 8, 8, 9, 0, 2, 1, 8, 7, 8, 3, 8, 8, 9, 0, 3, 1, 8, 7, 8, 8, 4, 8, 9, 0, 4, 1, 8, 7, 8, 8, 8, 5, 9, 0, 5, 1, 7, 9, 8, 8, 8, 8, 6, 1, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 1, 8, 7, 8, 8, 8, 8, 9, 0, 8, 1, 7, 9, 8, 8, 8, 8, 9, 1, 0, 9],
  demands := [(0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 49, 25],
  dualCuts := [(289, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0070_valid : lpqSparseCertificateCheck lpqOrder10Cert0070 = true := by
  decide +kernel

theorem lpqOrder10Cert0070_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0070 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0070_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0070.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0070 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0070 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0070 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0070 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0070 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0070 lpqOrder10Cert0070_semantic_valid) s

theorem lpqOrder10Cert0070_real_primal_bound (x : Fin lpqOrder10Cert0070.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0070 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0070 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0070 lpqOrder10Cert0070_valid x h

def lpqOrder10Cert0071 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 328,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 4, 3, 1, 3, 2, 2, 2, 0, 2, 2, 4, 3, 1, 3, 2, 2, 2, 2, 0, 2, 4, 3, 1, 3, 2, 2, 2, 2, 2, 0, 4, 3, 1, 3, 2, 4, 4, 4, 4, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 3, 3, 3, 3, 3, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 0, 0, 7, 1, 8, 8, 8, 8, 9, 1, 1, 0, 8, 8, 2, 8, 8, 8, 9, 0, 2, 0, 8, 8, 8, 3, 8, 8, 9, 0, 3, 0, 8, 8, 8, 8, 4, 8, 9, 0, 4, 0, 8, 8, 8, 8, 8, 5, 9, 0, 5, 0, 9, 7, 8, 8, 8, 8, 6, 0, 0, 6, 7, 7, 8, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 7, 8, 8, 8, 8, 9, 0, 0, 9],
  demands := [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0071_valid : lpqSparseCertificateCheck lpqOrder10Cert0071 = true := by
  decide +kernel

theorem lpqOrder10Cert0071_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0071 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0071_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0071.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0071 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0071 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0071 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0071 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0071 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0071 lpqOrder10Cert0071_semantic_valid) s

theorem lpqOrder10Cert0071_real_primal_bound (x : Fin lpqOrder10Cert0071.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0071 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0071 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0071 lpqOrder10Cert0071_valid x h

def lpqOrder10Cert0072 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 329,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 4, 4, 4, 4, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 3, 2, 4, 2, 2, 0, 2, 2, 3, 1, 3, 2, 4, 2, 2, 2, 0, 2, 3, 1, 3, 2, 4, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 1, 1, 2, 0, 2, 3, 1, 1, 3, 3, 3, 3, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 8, 0, 0, 1, 7, 1, 9, 8, 8, 8, 8, 1, 0, 1, 8, 9, 2, 8, 8, 8, 8, 0, 2, 2, 8, 7, 8, 3, 8, 8, 8, 0, 3, 2, 8, 7, 8, 8, 4, 8, 8, 0, 4, 2, 8, 7, 8, 8, 8, 5, 8, 0, 5, 2, 8, 7, 8, 8, 8, 8, 6, 0, 6, 2, 7, 7, 8, 8, 8, 8, 8, 7, 0, 1, 8, 7, 8, 8, 8, 8, 8, 0, 8, 2, 7, 9, 9, 8, 8, 8, 8, 1, 2, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0072_valid : lpqSparseCertificateCheck lpqOrder10Cert0072 = true := by
  decide +kernel

theorem lpqOrder10Cert0072_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0072 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0072_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0072.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0072 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0072 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0072 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0072 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0072 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0072 lpqOrder10Cert0072_semantic_valid) s

theorem lpqOrder10Cert0072_real_primal_bound (x : Fin lpqOrder10Cert0072.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0072 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0072 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0072 lpqOrder10Cert0072_valid x h

def lpqOrder10Cert0073 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 330,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 3, 2, 2, 2, 2, 2, 0, 2, 3, 1, 3, 2, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 3, 1, 3, 3, 3, 3, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 8, 0, 0, 0, 7, 1, 8, 8, 8, 8, 8, 1, 1, 0, 8, 8, 2, 8, 8, 8, 8, 0, 2, 2, 8, 8, 8, 3, 8, 8, 8, 0, 3, 0, 8, 8, 8, 8, 4, 8, 8, 0, 4, 0, 8, 8, 8, 8, 8, 5, 8, 0, 5, 0, 8, 8, 8, 8, 8, 8, 6, 0, 6, 0, 7, 7, 8, 8, 8, 8, 8, 7, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 8, 0, 9, 7, 9, 8, 8, 8, 8, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0073_valid : lpqSparseCertificateCheck lpqOrder10Cert0073 = true := by
  decide +kernel

theorem lpqOrder10Cert0073_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0073 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0073_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0073.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0073 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0073 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0073 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0073 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0073 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0073 lpqOrder10Cert0073_semantic_valid) s

theorem lpqOrder10Cert0073_real_primal_bound (x : Fin lpqOrder10Cert0073.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0073 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0073 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0073 lpqOrder10Cert0073_valid x h

def lpqOrder10Cert0074 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 335,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9), (8, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 2, 1, 2, 1, 2, 0, 5, 5, 5, 5, 4, 1, 4, 3, 3, 5, 0, 2, 2, 2, 3, 4, 1, 2, 3, 5, 2, 0, 2, 2, 3, 4, 1, 2, 3, 5, 2, 2, 0, 2, 3, 4, 1, 2, 3, 5, 2, 2, 2, 0, 3, 4, 1, 2, 2, 4, 3, 3, 3, 3, 0, 3, 2, 1, 1, 1, 4, 4, 4, 4, 3, 0, 3, 2, 2, 4, 1, 1, 1, 1, 2, 3, 0, 1, 1, 3, 2, 2, 2, 2, 1, 2, 1, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 9, 0, 7, 1, 8, 8, 8, 8, 9, 1, 9, 0, 9, 7, 2, 8, 8, 8, 9, 0, 2, 8, 9, 7, 8, 3, 8, 8, 9, 0, 3, 8, 9, 7, 8, 8, 4, 8, 9, 0, 4, 8, 9, 7, 8, 8, 8, 5, 9, 0, 5, 8, 9, 7, 8, 8, 8, 8, 6, 0, 9, 6, 7, 7, 8, 8, 8, 8, 9, 7, 9, 0, 9, 7, 8, 8, 8, 8, 9, 0, 8, 8, 9, 7, 8, 8, 8, 8, 9, 0, 9, 9],
  demands := [(1, 6), (1, 8), (2, 7), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0074_valid : lpqSparseCertificateCheck lpqOrder10Cert0074 = true := by
  decide +kernel

theorem lpqOrder10Cert0074_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0074 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0074_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0074.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0074 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0074 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0074 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0074 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0074 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0074 lpqOrder10Cert0074_semantic_valid) s

theorem lpqOrder10Cert0074_real_primal_bound (x : Fin lpqOrder10Cert0074.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0074 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0074 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0074 lpqOrder10Cert0074_valid x h

def lpqOrder10Cert0075 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 340,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (3, 8), (4, 8), (5, 8), (6, 9), (7, 8), (8, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 2, 1, 2, 1, 2, 0, 3, 3, 3, 3, 4, 1, 2, 3, 3, 3, 0, 2, 2, 2, 3, 2, 1, 2, 3, 3, 2, 0, 2, 2, 3, 2, 1, 2, 3, 3, 2, 2, 0, 2, 3, 2, 1, 2, 3, 3, 2, 2, 2, 0, 3, 2, 1, 2, 2, 4, 3, 3, 3, 3, 0, 3, 2, 1, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 3, 2, 2, 2, 2, 1, 2, 1, 0],
  parents := [0, 7, 8, 8, 8, 8, 9, 0, 7, 0, 7, 1, 8, 8, 8, 8, 9, 1, 7, 0, 7, 7, 2, 8, 8, 8, 9, 8, 2, 8, 7, 7, 8, 3, 8, 8, 9, 8, 3, 8, 7, 7, 8, 8, 4, 8, 9, 8, 4, 8, 7, 7, 8, 8, 8, 5, 9, 8, 5, 8, 9, 7, 8, 8, 8, 8, 6, 0, 9, 6, 7, 7, 8, 8, 8, 8, 9, 7, 7, 0, 7, 7, 8, 8, 8, 8, 9, 8, 8, 8, 9, 7, 8, 8, 8, 8, 9, 0, 9, 9],
  demands := [(1, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0075_valid : lpqSparseCertificateCheck lpqOrder10Cert0075 = true := by
  decide +kernel

theorem lpqOrder10Cert0075_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0075 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0075_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0075.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0075 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0075 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0075 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0075 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0075 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0075 lpqOrder10Cert0075_semantic_valid) s

theorem lpqOrder10Cert0075_real_primal_bound (x : Fin lpqOrder10Cert0075.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0075 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0075 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0075 lpqOrder10Cert0075_valid x h

def lpqOrder10Cert0076 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 353,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 4, 4, 1, 1, 3, 2, 2, 0, 4, 4, 4, 4, 3, 1, 3, 2, 4, 4, 0, 2, 2, 2, 3, 3, 1, 2, 4, 4, 2, 0, 2, 2, 3, 3, 1, 2, 4, 4, 2, 2, 0, 2, 3, 3, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 9, 9, 9, 9, 0, 0, 0, 7, 1, 8, 9, 9, 9, 9, 1, 1, 0, 8, 8, 2, 9, 9, 9, 9, 0, 2, 0, 9, 7, 8, 3, 9, 9, 9, 0, 0, 3, 9, 7, 8, 9, 4, 9, 9, 0, 0, 4, 9, 7, 8, 9, 9, 5, 9, 0, 0, 5, 9, 7, 8, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 7, 8, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0076_valid : lpqSparseCertificateCheck lpqOrder10Cert0076 = true := by
  decide +kernel

theorem lpqOrder10Cert0076_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0076 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0076_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0076.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0076 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0076 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0076 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0076 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0076 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0076 lpqOrder10Cert0076_semantic_valid) s

theorem lpqOrder10Cert0076_real_primal_bound (x : Fin lpqOrder10Cert0076.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0076 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0076 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0076 lpqOrder10Cert0076_valid x h

def lpqOrder10Cert0077 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 354,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 3, 1, 3, 2, 2, 4, 0, 2, 2, 2, 3, 3, 1, 2, 2, 4, 2, 0, 2, 2, 3, 3, 1, 2, 2, 4, 2, 2, 0, 2, 3, 3, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 9, 9, 9, 9, 0, 0, 0, 7, 1, 8, 9, 9, 9, 9, 1, 1, 1, 8, 8, 2, 9, 9, 9, 9, 0, 2, 0, 9, 9, 8, 3, 9, 9, 9, 0, 0, 3, 9, 9, 8, 9, 4, 9, 9, 0, 0, 4, 9, 9, 8, 9, 9, 5, 9, 0, 0, 5, 9, 9, 8, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 9, 8, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0077_valid : lpqSparseCertificateCheck lpqOrder10Cert0077 = true := by
  decide +kernel

theorem lpqOrder10Cert0077_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0077 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0077_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0077.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0077 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0077 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0077 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0077 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0077 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0077 lpqOrder10Cert0077_semantic_valid) s

theorem lpqOrder10Cert0077_real_primal_bound (x : Fin lpqOrder10Cert0077.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0077 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0077 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0077 lpqOrder10Cert0077_valid x h

def lpqOrder10Cert0078 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 355,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 4, 1, 1, 3, 2, 0, 2, 4, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 4, 4, 2, 0, 2, 2, 2, 5, 3, 1, 4, 4, 2, 2, 0, 2, 2, 5, 3, 1, 4, 4, 2, 2, 2, 0, 2, 5, 3, 1, 4, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 5, 5, 5, 5, 0, 2, 4, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 9, 9, 9, 9, 0, 0, 2, 7, 1, 8, 9, 9, 9, 9, 1, 1, 2, 8, 8, 2, 9, 9, 9, 9, 0, 2, 2, 8, 8, 9, 3, 9, 9, 9, 0, 2, 3, 8, 8, 9, 9, 4, 9, 9, 0, 2, 4, 8, 8, 9, 9, 9, 5, 9, 0, 2, 5, 8, 8, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 8, 9, 9, 9, 9, 7, 0, 2, 8, 8, 8, 9, 9, 9, 9, 0, 8, 2, 8, 8, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0078_valid : lpqSparseCertificateCheck lpqOrder10Cert0078 = true := by
  decide +kernel

theorem lpqOrder10Cert0078_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0078 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0078_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0078.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0078 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0078 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0078 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0078 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0078 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0078 lpqOrder10Cert0078_semantic_valid) s

theorem lpqOrder10Cert0078_real_primal_bound (x : Fin lpqOrder10Cert0078.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0078 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0078 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0078 lpqOrder10Cert0078_valid x h

def lpqOrder10Cert0079 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 356,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 3, 1, 2, 4, 2, 2, 0, 2, 2, 3, 3, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 9, 9, 9, 9, 0, 0, 0, 7, 1, 8, 9, 9, 9, 9, 1, 1, 0, 8, 8, 2, 9, 9, 9, 9, 0, 2, 2, 9, 7, 9, 3, 9, 9, 9, 0, 0, 3, 9, 7, 9, 9, 4, 9, 9, 0, 0, 4, 9, 7, 9, 9, 9, 5, 9, 0, 0, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(318, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0079_valid : lpqSparseCertificateCheck lpqOrder10Cert0079 = true := by
  decide +kernel

theorem lpqOrder10Cert0079_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0079 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0079_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0079.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0079 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0079 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0079 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0079 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0079 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0079 lpqOrder10Cert0079_semantic_valid) s

theorem lpqOrder10Cert0079_real_primal_bound (x : Fin lpqOrder10Cert0079.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0079 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0079 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0079 lpqOrder10Cert0079_valid x h

def lpqOrder10Cert0080 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 357,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 9, 9, 9, 9, 0, 0, 0, 7, 1, 8, 9, 9, 9, 9, 1, 1, 1, 8, 8, 2, 9, 9, 9, 9, 0, 2, 2, 9, 9, 9, 3, 9, 9, 9, 0, 0, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 9, 9, 9, 9, 7, 0, 0, 8, 8, 8, 9, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0080_valid : lpqSparseCertificateCheck lpqOrder10Cert0080 = true := by
  decide +kernel

theorem lpqOrder10Cert0080_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0080 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0080_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0080.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0080 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0080 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0080 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0080 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0080 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0080 lpqOrder10Cert0080_semantic_valid) s

theorem lpqOrder10Cert0080_real_primal_bound (x : Fin lpqOrder10Cert0080.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0080 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0080 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0080 lpqOrder10Cert0080_valid x h

def lpqOrder10Cert0081 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 363,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 5, 5, 5, 5, 3, 1, 4, 3, 3, 5, 0, 2, 2, 2, 2, 4, 1, 3, 3, 5, 2, 0, 2, 2, 2, 4, 1, 3, 3, 5, 2, 2, 0, 2, 2, 4, 1, 3, 3, 5, 2, 2, 2, 0, 2, 4, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 4, 4, 4, 4, 2, 0, 3, 2, 2, 4, 1, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 8, 9, 9, 9, 9, 0, 0, 7, 7, 1, 8, 9, 9, 9, 9, 1, 1, 7, 8, 8, 2, 9, 9, 9, 9, 0, 2, 7, 7, 7, 8, 3, 9, 9, 9, 9, 0, 3, 7, 7, 8, 9, 4, 9, 9, 9, 0, 4, 7, 7, 8, 9, 9, 5, 9, 9, 0, 5, 7, 7, 8, 9, 9, 9, 6, 9, 0, 6, 7, 7, 8, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 0, 8, 7, 7, 7, 8, 9, 9, 9, 9, 9, 0, 9],
  demands := [(2, 9), (3, 8), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0081_valid : lpqSparseCertificateCheck lpqOrder10Cert0081 = true := by
  decide +kernel

theorem lpqOrder10Cert0081_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0081 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0081_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0081.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0081 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0081 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0081 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0081 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0081 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0081 lpqOrder10Cert0081_semantic_valid) s

theorem lpqOrder10Cert0081_real_primal_bound (x : Fin lpqOrder10Cert0081.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0081 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0081 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0081 lpqOrder10Cert0081_valid x h

def lpqOrder10Cert0082 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 365,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 4, 2, 1, 3, 3, 3, 2, 0, 2, 2, 4, 2, 1, 3, 3, 3, 2, 2, 0, 2, 4, 2, 1, 3, 3, 3, 2, 2, 2, 0, 4, 2, 1, 1, 1, 3, 4, 4, 4, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 3, 1, 0],
  parents := [0, 7, 8, 9, 9, 9, 9, 0, 0, 8, 7, 1, 8, 9, 9, 9, 9, 1, 1, 8, 8, 8, 2, 9, 9, 9, 9, 0, 2, 8, 8, 8, 8, 3, 9, 9, 9, 0, 9, 3, 8, 8, 8, 9, 4, 9, 9, 0, 9, 4, 8, 8, 8, 9, 9, 5, 9, 0, 9, 5, 8, 8, 8, 9, 9, 9, 6, 0, 9, 6, 7, 7, 8, 9, 9, 9, 9, 7, 0, 8, 8, 8, 8, 9, 9, 9, 9, 0, 8, 8, 8, 8, 8, 9, 9, 9, 9, 0, 9, 9],
  demands := [(3, 7), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0082_valid : lpqSparseCertificateCheck lpqOrder10Cert0082 = true := by
  decide +kernel

theorem lpqOrder10Cert0082_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0082 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0082_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0082.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0082 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0082 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0082 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0082 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0082 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0082 lpqOrder10Cert0082_semantic_valid) s

theorem lpqOrder10Cert0082_real_primal_bound (x : Fin lpqOrder10Cert0082.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0082 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0082 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0082 lpqOrder10Cert0082_valid x h

def lpqOrder10Cert0083 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 367,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 2, 2, 1, 3, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 3, 2, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 9, 9, 9, 9, 0, 0, 7, 7, 1, 8, 9, 9, 9, 9, 1, 1, 7, 8, 8, 2, 9, 9, 9, 9, 0, 2, 8, 7, 7, 8, 3, 9, 9, 9, 9, 9, 3, 7, 7, 8, 9, 4, 9, 9, 9, 9, 4, 7, 7, 8, 9, 9, 5, 9, 9, 9, 5, 7, 7, 8, 9, 9, 9, 6, 9, 9, 6, 7, 7, 8, 9, 9, 9, 9, 7, 0, 7, 8, 8, 8, 9, 9, 9, 9, 0, 8, 8, 7, 7, 8, 9, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0083_valid : lpqSparseCertificateCheck lpqOrder10Cert0083 = true := by
  decide +kernel

theorem lpqOrder10Cert0083_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0083 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0083_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0083.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0083 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0083 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0083 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0083 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0083 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0083 lpqOrder10Cert0083_semantic_valid) s

theorem lpqOrder10Cert0083_real_primal_bound (x : Fin lpqOrder10Cert0083.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0083 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0083 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0083 lpqOrder10Cert0083_valid x h

def lpqOrder10Cert0084 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 384,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 2, 1, 3, 1, 2, 0, 4, 6, 4, 4, 4, 1, 5, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 4, 6, 2, 0, 4, 4, 4, 5, 1, 3, 2, 4, 2, 4, 0, 2, 2, 3, 3, 1, 2, 4, 2, 4, 2, 0, 2, 3, 3, 1, 2, 4, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 3, 5, 1, 1, 3, 3, 3, 4, 0, 2, 1, 3, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 8, 9, 9, 9, 0, 2, 0, 7, 1, 9, 8, 9, 9, 9, 1, 2, 0, 9, 7, 2, 8, 9, 9, 9, 0, 2, 2, 9, 7, 8, 3, 9, 9, 9, 0, 3, 2, 9, 7, 9, 8, 4, 9, 9, 0, 2, 4, 9, 7, 9, 8, 9, 5, 9, 0, 2, 5, 9, 7, 9, 8, 9, 9, 6, 0, 2, 6, 7, 7, 9, 8, 9, 9, 9, 7, 2, 0, 9, 7, 8, 8, 9, 9, 9, 0, 8, 2, 9, 7, 9, 8, 9, 9, 9, 0, 2, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((49 : ℚ) / (2 : ℚ))), (69, ((1 : ℚ) / (2 : ℚ))), (132, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0084_valid : lpqSparseCertificateCheck lpqOrder10Cert0084 = true := by
  decide +kernel

theorem lpqOrder10Cert0084_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0084 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0084_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0084.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0084 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0084 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0084 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0084 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0084 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0084 lpqOrder10Cert0084_semantic_valid) s

theorem lpqOrder10Cert0084_real_primal_bound (x : Fin lpqOrder10Cert0084.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0084 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0084 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0084 lpqOrder10Cert0084_valid x h

def lpqOrder10Cert0085 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 385,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 2, 1, 3, 1, 2, 0, 2, 4, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 4, 4, 2, 0, 4, 4, 4, 5, 1, 3, 2, 2, 2, 4, 0, 2, 2, 3, 3, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 3, 3, 1, 1, 3, 3, 3, 4, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 8, 9, 9, 9, 0, 2, 0, 7, 1, 9, 8, 9, 9, 9, 1, 2, 1, 9, 9, 2, 8, 9, 9, 9, 0, 2, 2, 9, 9, 8, 3, 9, 9, 9, 0, 3, 2, 9, 9, 9, 8, 4, 9, 9, 0, 2, 4, 9, 9, 9, 8, 9, 5, 9, 0, 2, 5, 9, 9, 9, 8, 9, 9, 6, 0, 2, 6, 7, 7, 9, 8, 9, 9, 9, 7, 2, 0, 9, 9, 8, 8, 9, 9, 9, 0, 8, 2, 9, 9, 9, 8, 9, 9, 9, 0, 2, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (3, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0085_valid : lpqSparseCertificateCheck lpqOrder10Cert0085 = true := by
  decide +kernel

theorem lpqOrder10Cert0085_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0085 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0085_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0085.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0085 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0085 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0085 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0085 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0085 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0085 lpqOrder10Cert0085_semantic_valid) s

theorem lpqOrder10Cert0085_real_primal_bound (x : Fin lpqOrder10Cert0085.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0085 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0085 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0085 lpqOrder10Cert0085_valid x h

def lpqOrder10Cert0086 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 386,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 3, 3, 1, 1, 3, 3, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 0, 7, 1, 9, 9, 9, 9, 9, 1, 2, 1, 9, 9, 2, 8, 9, 9, 9, 0, 2, 2, 9, 9, 8, 3, 9, 9, 9, 0, 3, 3, 9, 9, 9, 9, 4, 9, 9, 0, 2, 4, 9, 9, 9, 9, 9, 5, 9, 0, 2, 5, 9, 9, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 0, 9, 9, 8, 8, 9, 9, 9, 0, 8, 2, 9, 9, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0086_valid : lpqSparseCertificateCheck lpqOrder10Cert0086 = true := by
  decide +kernel

theorem lpqOrder10Cert0086_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0086 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0086_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0086.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0086 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0086 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0086 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0086 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0086 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0086 lpqOrder10Cert0086_semantic_valid) s

theorem lpqOrder10Cert0086_real_primal_bound (x : Fin lpqOrder10Cert0086.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0086 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0086 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0086 lpqOrder10Cert0086_valid x h

def lpqOrder10Cert0087 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 394,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 3, 3, 3, 1, 4, 2, 2, 0, 3, 5, 3, 3, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 5, 5, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 3, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 1, 4, 4, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 9, 8, 9, 9, 9, 0, 2, 7, 7, 1, 9, 8, 9, 9, 9, 1, 2, 7, 7, 7, 2, 8, 9, 9, 9, 9, 2, 2, 7, 7, 8, 3, 9, 9, 9, 9, 3, 2, 7, 7, 9, 8, 4, 9, 9, 9, 2, 4, 7, 7, 9, 8, 9, 5, 9, 9, 2, 5, 7, 7, 9, 8, 9, 9, 6, 9, 2, 6, 7, 7, 9, 8, 9, 9, 9, 7, 2, 7, 7, 7, 8, 8, 9, 9, 9, 9, 8, 2, 7, 7, 9, 8, 9, 9, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8), (3, 4), (3, 5), (3, 6), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0087_valid : lpqSparseCertificateCheck lpqOrder10Cert0087 = true := by
  decide +kernel

theorem lpqOrder10Cert0087_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0087 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0087_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0087.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0087 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0087 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0087 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0087 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0087 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0087 lpqOrder10Cert0087_semantic_valid) s

theorem lpqOrder10Cert0087_real_primal_bound (x : Fin lpqOrder10Cert0087.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0087 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0087 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0087 lpqOrder10Cert0087_valid x h

def lpqOrder10Cert0088 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 395,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 4, 2, 2, 0, 3, 3, 3, 3, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 4, 4, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 7, 7, 1, 9, 9, 9, 9, 9, 1, 2, 7, 7, 7, 2, 8, 9, 9, 9, 9, 2, 2, 7, 7, 8, 3, 9, 9, 9, 9, 3, 3, 7, 7, 9, 9, 4, 9, 9, 9, 2, 4, 7, 7, 9, 9, 9, 5, 9, 9, 2, 5, 7, 7, 9, 9, 9, 9, 6, 9, 2, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 7, 7, 7, 8, 8, 9, 9, 9, 9, 8, 2, 7, 7, 9, 9, 9, 9, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0088_valid : lpqSparseCertificateCheck lpqOrder10Cert0088 = true := by
  decide +kernel

theorem lpqOrder10Cert0088_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0088 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0088_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0088.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0088 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0088 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0088 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0088 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0088 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0088 lpqOrder10Cert0088_semantic_valid) s

theorem lpqOrder10Cert0088_real_primal_bound (x : Fin lpqOrder10Cert0088.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0088 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0088 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0088 lpqOrder10Cert0088_valid x h

def lpqOrder10Cert0089 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 398,
  edges := [(0, 7), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 3, 1, 3, 2, 2, 0, 4, 4, 3, 3, 3, 1, 3, 2, 4, 4, 0, 2, 3, 3, 3, 3, 1, 2, 4, 4, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 9, 7, 7, 1, 8, 8, 9, 9, 9, 1, 9, 7, 7, 7, 2, 8, 9, 9, 9, 9, 2, 8, 7, 7, 8, 3, 9, 9, 9, 9, 3, 8, 7, 7, 8, 8, 4, 9, 9, 9, 9, 4, 7, 7, 8, 8, 9, 5, 9, 9, 9, 5, 7, 7, 8, 8, 9, 9, 6, 9, 9, 6, 7, 7, 8, 8, 9, 9, 9, 7, 9, 7, 7, 7, 8, 8, 9, 9, 9, 9, 8, 8, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0089_valid : lpqSparseCertificateCheck lpqOrder10Cert0089 = true := by
  decide +kernel

theorem lpqOrder10Cert0089_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0089 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0089_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0089.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0089 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0089 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0089 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0089 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0089 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0089 lpqOrder10Cert0089_semantic_valid) s

theorem lpqOrder10Cert0089_real_primal_bound (x : Fin lpqOrder10Cert0089.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0089 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0089 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0089 lpqOrder10Cert0089_valid x h

def lpqOrder10Cert0090 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 415,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 4, 4, 4, 3, 1, 3, 2, 4, 2, 0, 4, 4, 4, 3, 1, 3, 2, 4, 4, 4, 0, 2, 2, 3, 3, 1, 2, 4, 4, 4, 2, 0, 2, 3, 3, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 0, 0, 8, 7, 2, 8, 9, 9, 9, 0, 2, 0, 8, 7, 8, 3, 9, 9, 9, 0, 3, 0, 9, 7, 8, 8, 4, 9, 9, 0, 0, 4, 9, 7, 8, 8, 9, 5, 9, 0, 0, 5, 9, 7, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 7, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 8, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (134, ((25 : ℚ) / (2 : ℚ))), (312, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0090_valid : lpqSparseCertificateCheck lpqOrder10Cert0090 = true := by
  decide +kernel

theorem lpqOrder10Cert0090_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0090 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0090_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0090.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0090 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0090 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0090 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0090 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0090 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0090 lpqOrder10Cert0090_semantic_valid) s

theorem lpqOrder10Cert0090_real_primal_bound (x : Fin lpqOrder10Cert0090.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0090 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0090 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0090 lpqOrder10Cert0090_valid x h

def lpqOrder10Cert0091 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 416,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 4, 4, 2, 2, 2, 1, 3, 1, 2, 4, 0, 2, 6, 6, 6, 3, 1, 5, 2, 4, 2, 0, 6, 6, 6, 3, 1, 5, 4, 2, 6, 6, 0, 2, 2, 3, 5, 1, 4, 2, 6, 6, 2, 0, 2, 3, 5, 1, 4, 2, 6, 6, 2, 2, 0, 3, 5, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 5, 5, 5, 2, 0, 4, 3, 1, 5, 5, 1, 1, 1, 2, 4, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 1, 7, 1, 8, 8, 9, 9, 9, 1, 0, 1, 8, 7, 2, 8, 9, 9, 9, 0, 2, 1, 8, 7, 8, 3, 9, 9, 9, 0, 3, 1, 7, 9, 8, 8, 4, 9, 9, 1, 0, 4, 7, 9, 8, 8, 9, 5, 9, 1, 0, 5, 7, 9, 8, 8, 9, 9, 6, 1, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 1, 8, 7, 8, 8, 9, 9, 9, 0, 8, 1, 7, 9, 8, 8, 9, 9, 9, 1, 0, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 49, 49, 49, 25],
  dualCuts := [(313, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0091_valid : lpqSparseCertificateCheck lpqOrder10Cert0091 = true := by
  decide +kernel

theorem lpqOrder10Cert0091_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0091 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0091_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0091.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0091 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0091 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0091 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0091 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0091 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0091 lpqOrder10Cert0091_semantic_valid) s

theorem lpqOrder10Cert0091_real_primal_bound (x : Fin lpqOrder10Cert0091.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0091 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0091 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0091 lpqOrder10Cert0091_valid x h

def lpqOrder10Cert0092 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 417,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 2, 2, 2, 1, 3, 1, 2, 4, 0, 2, 4, 4, 4, 3, 1, 3, 2, 4, 2, 0, 4, 4, 4, 3, 1, 3, 2, 2, 4, 4, 0, 2, 2, 3, 3, 1, 2, 2, 4, 4, 2, 0, 2, 3, 3, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 0, 1, 8, 7, 2, 8, 9, 9, 9, 0, 2, 0, 8, 7, 8, 3, 9, 9, 9, 0, 3, 0, 9, 9, 8, 8, 4, 9, 9, 0, 0, 4, 9, 9, 8, 8, 9, 5, 9, 0, 0, 5, 9, 9, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 7, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 8, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0092_valid : lpqSparseCertificateCheck lpqOrder10Cert0092 = true := by
  decide +kernel

theorem lpqOrder10Cert0092_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0092 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0092_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0092.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0092 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0092 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0092 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0092 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0092 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0092 lpqOrder10Cert0092_semantic_valid) s

theorem lpqOrder10Cert0092_real_primal_bound (x : Fin lpqOrder10Cert0092.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0092 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0092 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0092 lpqOrder10Cert0092_valid x h

def lpqOrder10Cert0093 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 418,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 4, 4, 6, 6, 6, 1, 3, 5, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 4, 4, 4, 3, 1, 3, 4, 6, 2, 4, 0, 2, 2, 5, 3, 1, 4, 6, 2, 4, 2, 0, 2, 5, 3, 1, 4, 6, 2, 4, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 3, 5, 1, 3, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 2, 7, 1, 8, 8, 9, 9, 9, 1, 0, 2, 8, 7, 2, 8, 9, 9, 9, 0, 2, 2, 8, 7, 8, 3, 9, 9, 9, 0, 3, 2, 8, 7, 9, 8, 4, 9, 9, 0, 2, 4, 8, 7, 9, 8, 9, 5, 9, 0, 2, 5, 8, 7, 9, 8, 9, 9, 6, 0, 2, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 2, 8, 7, 8, 8, 9, 9, 9, 0, 8, 2, 8, 7, 9, 8, 9, 9, 9, 0, 2, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 25, 25, 25, 25],
  dualCuts := [(4, ((1 : ℚ) / (2 : ℚ))), (314, ((49 : ℚ) / (2 : ℚ))), (446, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0093_valid : lpqSparseCertificateCheck lpqOrder10Cert0093 = true := by
  decide +kernel

theorem lpqOrder10Cert0093_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0093 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0093_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0093.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0093 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0093 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0093 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0093 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0093 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0093 lpqOrder10Cert0093_semantic_valid) s

theorem lpqOrder10Cert0093_real_primal_bound (x : Fin lpqOrder10Cert0093.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0093 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0093 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0093 lpqOrder10Cert0093_valid x h

def lpqOrder10Cert0094 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 419,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 4, 4, 4, 3, 1, 3, 2, 4, 2, 4, 0, 2, 2, 3, 3, 1, 2, 4, 2, 4, 2, 0, 2, 3, 3, 1, 2, 4, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 0, 0, 8, 7, 2, 8, 9, 9, 9, 0, 2, 2, 8, 7, 8, 3, 9, 9, 9, 0, 3, 0, 9, 7, 9, 8, 4, 9, 9, 0, 0, 4, 9, 7, 9, 8, 9, 5, 9, 0, 0, 5, 9, 7, 9, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 7, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 9, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ))), (5, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0094_valid : lpqSparseCertificateCheck lpqOrder10Cert0094 = true := by
  decide +kernel

theorem lpqOrder10Cert0094_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0094 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0094_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0094.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0094 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0094 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0094 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0094 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0094 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0094 lpqOrder10Cert0094_semantic_valid) s

theorem lpqOrder10Cert0094_real_primal_bound (x : Fin lpqOrder10Cert0094.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0094 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0094 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0094 lpqOrder10Cert0094_valid x h

def lpqOrder10Cert0095 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 420,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 4, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 4, 4, 4, 3, 1, 3, 4, 2, 2, 4, 0, 2, 2, 3, 3, 1, 4, 2, 2, 4, 2, 0, 2, 3, 3, 1, 4, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 3, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 1, 7, 1, 9, 8, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 9, 9, 9, 0, 2, 2, 8, 7, 8, 3, 9, 9, 9, 0, 3, 2, 7, 9, 9, 8, 4, 9, 9, 1, 2, 4, 7, 9, 9, 8, 9, 5, 9, 1, 2, 5, 7, 9, 9, 8, 9, 9, 6, 1, 2, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 1, 8, 7, 8, 8, 9, 9, 9, 0, 8, 2, 7, 9, 9, 8, 9, 9, 9, 1, 2, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 3), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(313, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0095_valid : lpqSparseCertificateCheck lpqOrder10Cert0095 = true := by
  decide +kernel

theorem lpqOrder10Cert0095_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0095 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0095_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0095.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0095 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0095 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0095 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0095 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0095 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0095 lpqOrder10Cert0095_semantic_valid) s

theorem lpqOrder10Cert0095_real_primal_bound (x : Fin lpqOrder10Cert0095.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0095 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0095 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0095 lpqOrder10Cert0095_valid x h

end Erdos23
