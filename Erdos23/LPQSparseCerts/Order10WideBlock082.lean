module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3936 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11380,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 9, 9, 0, 2, 1, 1, 2, 7, 7, 9, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 6, 7, 8, 0, 1, 7, 0, 1, 8, 8, 6, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3936_valid : lpqSparseCertificateCheck lpqOrder10Cert3936 = true := by
  decide +kernel

theorem lpqOrder10Cert3936_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3936 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3936_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3936.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3936 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3936 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3936 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3936 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3936 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3936 lpqOrder10Cert3936_semantic_valid) s

theorem lpqOrder10Cert3936_real_primal_bound (x : Fin lpqOrder10Cert3936.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3936 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3936 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3936 lpqOrder10Cert3936_valid x h

def lpqOrder10Cert3937 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11381,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 0, 5, 1, 9, 7, 7, 1, 0, 1, 1, 1, 6, 9, 2, 9, 9, 0, 2, 1, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 9, 7, 9, 7, 4, 1, 0, 4, 1, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 0, 6, 5, 6, 8, 9, 0, 6, 1, 0, 0, 5, 7, 9, 7, 7, 1, 0, 7, 1, 1, 8, 8, 6, 8, 9, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3937_valid : lpqSparseCertificateCheck lpqOrder10Cert3937 = true := by
  decide +kernel

theorem lpqOrder10Cert3937_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3937 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3937_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3937.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3937 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3937 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3937 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3937 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3937 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3937 lpqOrder10Cert3937_semantic_valid) s

theorem lpqOrder10Cert3937_real_primal_bound (x : Fin lpqOrder10Cert3937.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3937 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3937 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3937 lpqOrder10Cert3937_valid x h

def lpqOrder10Cert3938 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11382,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3938_valid : lpqSparseCertificateCheck lpqOrder10Cert3938 = true := by
  decide +kernel

theorem lpqOrder10Cert3938_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3938 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3938_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3938.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3938 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3938 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3938 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3938 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3938 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3938 lpqOrder10Cert3938_semantic_valid) s

theorem lpqOrder10Cert3938_real_primal_bound (x : Fin lpqOrder10Cert3938.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3938 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3938 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3938 lpqOrder10Cert3938_valid x h

def lpqOrder10Cert3939 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11408,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3939_valid : lpqSparseCertificateCheck lpqOrder10Cert3939 = true := by
  decide +kernel

theorem lpqOrder10Cert3939_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3939 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3939_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3939.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3939 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3939 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3939 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3939 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3939 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3939 lpqOrder10Cert3939_semantic_valid) s

theorem lpqOrder10Cert3939_real_primal_bound (x : Fin lpqOrder10Cert3939.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3939 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3939 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3939 lpqOrder10Cert3939_valid x h

def lpqOrder10Cert3940 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11411,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 5, 6, 7, 7, 0, 6, 0, 2, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 9, 5, 9, 9, 7, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3940_valid : lpqSparseCertificateCheck lpqOrder10Cert3940 = true := by
  decide +kernel

theorem lpqOrder10Cert3940_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3940 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3940_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3940.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3940 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3940 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3940 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3940 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3940 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3940 lpqOrder10Cert3940_semantic_valid) s

theorem lpqOrder10Cert3940_real_primal_bound (x : Fin lpqOrder10Cert3940.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3940 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3940 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3940 lpqOrder10Cert3940_valid x h

def lpqOrder10Cert3941 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11461,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3941_valid : lpqSparseCertificateCheck lpqOrder10Cert3941 = true := by
  decide +kernel

theorem lpqOrder10Cert3941_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3941 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3941_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3941.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3941 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3941 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3941 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3941 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3941 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3941 lpqOrder10Cert3941_semantic_valid) s

theorem lpqOrder10Cert3941_real_primal_bound (x : Fin lpqOrder10Cert3941.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3941 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3941 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3941 lpqOrder10Cert3941_valid x h

def lpqOrder10Cert3942 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11462,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3942_valid : lpqSparseCertificateCheck lpqOrder10Cert3942 = true := by
  decide +kernel

theorem lpqOrder10Cert3942_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3942 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3942_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3942.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3942 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3942 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3942 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3942 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3942 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3942 lpqOrder10Cert3942_semantic_valid) s

theorem lpqOrder10Cert3942_real_primal_bound (x : Fin lpqOrder10Cert3942.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3942 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3942 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3942 lpqOrder10Cert3942_valid x h

def lpqOrder10Cert3943 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11559,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 0, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3943_valid : lpqSparseCertificateCheck lpqOrder10Cert3943 = true := by
  decide +kernel

theorem lpqOrder10Cert3943_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3943 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3943_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3943.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3943 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3943 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3943 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3943 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3943 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3943 lpqOrder10Cert3943_semantic_valid) s

theorem lpqOrder10Cert3943_real_primal_bound (x : Fin lpqOrder10Cert3943.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3943 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3943 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3943 lpqOrder10Cert3943_valid x h

def lpqOrder10Cert3944 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11561,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 1, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 5, 7, 7, 3, 8, 1, 2, 3, 3, 1, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 1, 1, 6, 5, 6, 7, 8, 0, 6, 2, 2, 2, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 7, 9, 1, 2, 1, 1, 9],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3944_valid : lpqSparseCertificateCheck lpqOrder10Cert3944 = true := by
  decide +kernel

theorem lpqOrder10Cert3944_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3944 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3944_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3944.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3944 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3944 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3944 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3944 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3944 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3944 lpqOrder10Cert3944_semantic_valid) s

theorem lpqOrder10Cert3944_real_primal_bound (x : Fin lpqOrder10Cert3944.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3944 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3944 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3944 lpqOrder10Cert3944_valid x h

def lpqOrder10Cert3945 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11562,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 2, 2, 1, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 7, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3945_valid : lpqSparseCertificateCheck lpqOrder10Cert3945 = true := by
  decide +kernel

theorem lpqOrder10Cert3945_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3945 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3945_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3945.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3945 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3945 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3945 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3945 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3945 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3945 lpqOrder10Cert3945_semantic_valid) s

theorem lpqOrder10Cert3945_real_primal_bound (x : Fin lpqOrder10Cert3945.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3945 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3945 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3945 lpqOrder10Cert3945_valid x h

def lpqOrder10Cert3946 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11563,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 8, 7, 7, 3, 8, 1, 2, 3, 3, 1, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 5, 9, 9, 7, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3946_valid : lpqSparseCertificateCheck lpqOrder10Cert3946 = true := by
  decide +kernel

theorem lpqOrder10Cert3946_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3946 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3946_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3946.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3946 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3946 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3946 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3946 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3946 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3946 lpqOrder10Cert3946_semantic_valid) s

theorem lpqOrder10Cert3946_real_primal_bound (x : Fin lpqOrder10Cert3946.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3946 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3946 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3946 lpqOrder10Cert3946_valid x h

def lpqOrder10Cert3947 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11564,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 0, 9, 9, 6, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3947_valid : lpqSparseCertificateCheck lpqOrder10Cert3947 = true := by
  decide +kernel

theorem lpqOrder10Cert3947_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3947 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3947_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3947.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3947 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3947 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3947 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3947 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3947 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3947 lpqOrder10Cert3947_semantic_valid) s

theorem lpqOrder10Cert3947_real_primal_bound (x : Fin lpqOrder10Cert3947.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3947 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3947 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3947 lpqOrder10Cert3947_valid x h

def lpqOrder10Cert3948 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11591,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 7, 9, 1, 0, 1, 0, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 6, 6, 7, 4, 9, 0, 4, 3, 0, 9, 6, 6, 9, 7, 5, 0, 0, 3, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 7, 9, 1, 3, 8, 3, 9, 6, 6, 9, 7, 9, 0, 0, 3, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3948_valid : lpqSparseCertificateCheck lpqOrder10Cert3948 = true := by
  decide +kernel

theorem lpqOrder10Cert3948_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3948 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3948_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3948.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3948 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3948 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3948 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3948 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3948 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3948 lpqOrder10Cert3948_semantic_valid) s

theorem lpqOrder10Cert3948_real_primal_bound (x : Fin lpqOrder10Cert3948.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3948 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3948 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3948 lpqOrder10Cert3948_valid x h

def lpqOrder10Cert3949 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11592,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 4, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 0, 0, 0, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 8, 6, 7, 4, 8, 0, 0, 4, 4, 8, 8, 6, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3949_valid : lpqSparseCertificateCheck lpqOrder10Cert3949 = true := by
  decide +kernel

theorem lpqOrder10Cert3949_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3949 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3949_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3949.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3949 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3949 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3949 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3949 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3949 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3949 lpqOrder10Cert3949_semantic_valid) s

theorem lpqOrder10Cert3949_real_primal_bound (x : Fin lpqOrder10Cert3949.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3949 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3949 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3949 lpqOrder10Cert3949_valid x h

def lpqOrder10Cert3950 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11601,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 3, 1, 0, 5, 1, 8, 8, 8, 1, 0, 3, 1, 0, 6, 8, 2, 8, 8, 0, 2, 3, 2, 0, 9, 8, 8, 3, 7, 1, 2, 3, 3, 3, 9, 8, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 3, 1, 0, 6, 5, 6, 9, 9, 0, 6, 3, 2, 0, 9, 8, 8, 7, 7, 1, 2, 7, 3, 3, 5, 8, 8, 8, 8, 1, 2, 3, 8, 3, 9, 5, 6, 9, 9, 0, 0, 3, 3, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3950_valid : lpqSparseCertificateCheck lpqOrder10Cert3950 = true := by
  decide +kernel

theorem lpqOrder10Cert3950_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3950 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3950_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3950.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3950 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3950 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3950 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3950 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3950 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3950 lpqOrder10Cert3950_semantic_valid) s

theorem lpqOrder10Cert3950_real_primal_bound (x : Fin lpqOrder10Cert3950.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3950 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3950 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3950 lpqOrder10Cert3950_valid x h

def lpqOrder10Cert3951 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11603,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 1, 3, 3, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 3, 0, 0, 5, 1, 8, 8, 9, 1, 0, 3, 1, 0, 6, 8, 2, 8, 9, 0, 2, 3, 2, 0, 8, 8, 8, 3, 7, 0, 0, 3, 3, 3, 9, 8, 8, 7, 4, 0, 0, 4, 3, 4, 5, 5, 6, 8, 9, 5, 0, 3, 0, 0, 6, 5, 6, 8, 9, 0, 6, 3, 0, 0, 8, 8, 8, 7, 7, 0, 0, 7, 3, 3, 8, 8, 8, 8, 9, 0, 0, 3, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 4), (2, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3951_valid : lpqSparseCertificateCheck lpqOrder10Cert3951 = true := by
  decide +kernel

theorem lpqOrder10Cert3951_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3951 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3951_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3951.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3951 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3951 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3951 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3951 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3951 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3951 lpqOrder10Cert3951_semantic_valid) s

theorem lpqOrder10Cert3951_real_primal_bound (x : Fin lpqOrder10Cert3951.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3951 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3951 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3951 lpqOrder10Cert3951_valid x h

def lpqOrder10Cert3952 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11604,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 0, 1, 1, 0, 1, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 7, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 6, 7, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 7, 5, 1, 1, 0, 1, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 7, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3952_valid : lpqSparseCertificateCheck lpqOrder10Cert3952 = true := by
  decide +kernel

theorem lpqOrder10Cert3952_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3952 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3952_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3952.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3952 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3952 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3952 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3952 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3952 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3952 lpqOrder10Cert3952_semantic_valid) s

theorem lpqOrder10Cert3952_real_primal_bound (x : Fin lpqOrder10Cert3952.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3952 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3952 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3952 lpqOrder10Cert3952_valid x h

def lpqOrder10Cert3953 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11605,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 0, 0, 5, 1, 8, 8, 8, 1, 0, 3, 1, 0, 6, 8, 2, 8, 8, 0, 2, 3, 2, 0, 8, 8, 8, 3, 7, 0, 0, 3, 3, 3, 8, 8, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 3, 0, 0, 6, 5, 6, 8, 8, 0, 6, 3, 0, 0, 8, 8, 8, 7, 7, 0, 0, 7, 3, 3, 8, 8, 8, 8, 8, 0, 0, 3, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3953_valid : lpqSparseCertificateCheck lpqOrder10Cert3953 = true := by
  decide +kernel

theorem lpqOrder10Cert3953_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3953 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3953_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3953.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3953 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3953 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3953 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3953 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3953 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3953 lpqOrder10Cert3953_semantic_valid) s

theorem lpqOrder10Cert3953_real_primal_bound (x : Fin lpqOrder10Cert3953.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3953 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3953 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3953 lpqOrder10Cert3953_valid x h

def lpqOrder10Cert3954 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11606,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 4, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 0, 0, 0, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 8, 6, 7, 4, 8, 0, 0, 4, 4, 8, 8, 6, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 7, 8, 8, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3954_valid : lpqSparseCertificateCheck lpqOrder10Cert3954 = true := by
  decide +kernel

theorem lpqOrder10Cert3954_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3954 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3954_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3954.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3954 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3954 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3954 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3954 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3954 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3954 lpqOrder10Cert3954_semantic_valid) s

theorem lpqOrder10Cert3954_real_primal_bound (x : Fin lpqOrder10Cert3954.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3954 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3954 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3954 lpqOrder10Cert3954_valid x h

def lpqOrder10Cert3955 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11611,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 3, 3, 0, 9, 8, 8, 8, 4, 1, 2, 2, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 5, 7, 7, 9, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 4, 9, 5, 6, 6, 9, 0, 0, 0, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3955_valid : lpqSparseCertificateCheck lpqOrder10Cert3955 = true := by
  decide +kernel

theorem lpqOrder10Cert3955_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3955 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3955_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3955.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3955 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3955 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3955 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3955 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3955 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3955 lpqOrder10Cert3955_semantic_valid) s

theorem lpqOrder10Cert3955_real_primal_bound (x : Fin lpqOrder10Cert3955.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3955 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3955 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3955 lpqOrder10Cert3955_valid x h

def lpqOrder10Cert3956 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11612,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 5, 6, 6, 8, 0, 6, 0, 0, 0, 7, 5, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 6, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3956_valid : lpqSparseCertificateCheck lpqOrder10Cert3956 = true := by
  decide +kernel

theorem lpqOrder10Cert3956_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3956 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3956_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3956.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3956 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3956 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3956 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3956 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3956 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3956 lpqOrder10Cert3956_semantic_valid) s

theorem lpqOrder10Cert3956_real_primal_bound (x : Fin lpqOrder10Cert3956.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3956 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3956 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3956 lpqOrder10Cert3956_valid x h

def lpqOrder10Cert3957 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11613,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 4, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 1, 6, 6, 2, 7, 7, 8, 2, 0, 0, 0, 7, 8, 6, 3, 7, 8, 0, 3, 3, 3, 7, 6, 6, 7, 4, 8, 0, 4, 0, 0, 8, 8, 6, 8, 7, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (10, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3957_valid : lpqSparseCertificateCheck lpqOrder10Cert3957 = true := by
  decide +kernel

theorem lpqOrder10Cert3957_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3957 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3957_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3957.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3957 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3957 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3957 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3957 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3957 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3957 lpqOrder10Cert3957_semantic_valid) s

theorem lpqOrder10Cert3957_real_primal_bound (x : Fin lpqOrder10Cert3957.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3957 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3957 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3957 lpqOrder10Cert3957_valid x h

def lpqOrder10Cert3958 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11617,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 2, 1, 3, 3, 1, 3, 2, 4, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 0, 0, 5, 1, 6, 8, 8, 1, 0, 3, 1, 0, 6, 5, 2, 9, 9, 0, 2, 3, 0, 2, 8, 8, 9, 3, 7, 0, 0, 3, 3, 3, 8, 8, 9, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 3, 0, 0, 6, 5, 6, 8, 8, 0, 6, 3, 0, 0, 8, 8, 9, 7, 7, 0, 0, 7, 3, 3, 8, 8, 6, 8, 8, 0, 0, 3, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 2), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3958_valid : lpqSparseCertificateCheck lpqOrder10Cert3958 = true := by
  decide +kernel

theorem lpqOrder10Cert3958_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3958 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3958_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3958.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3958 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3958 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3958 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3958 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3958 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3958 lpqOrder10Cert3958_semantic_valid) s

theorem lpqOrder10Cert3958_real_primal_bound (x : Fin lpqOrder10Cert3958.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3958 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3958 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3958 lpqOrder10Cert3958_valid x h

def lpqOrder10Cert3959 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11618,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 9, 9, 0, 2, 1, 1, 2, 8, 7, 9, 3, 7, 0, 1, 3, 3, 3, 8, 7, 9, 7, 4, 0, 1, 4, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3959_valid : lpqSparseCertificateCheck lpqOrder10Cert3959 = true := by
  decide +kernel

theorem lpqOrder10Cert3959_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3959 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3959_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3959.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3959 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3959 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3959 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3959 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3959 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3959 lpqOrder10Cert3959_semantic_valid) s

theorem lpqOrder10Cert3959_real_primal_bound (x : Fin lpqOrder10Cert3959.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3959 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3959 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3959 lpqOrder10Cert3959_valid x h

def lpqOrder10Cert3960 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11619,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 8, 1, 2, 0, 1, 0, 7, 8, 2, 6, 7, 0, 2, 2, 2, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 2, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 2, 2, 7, 5, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 9, 8, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3960_valid : lpqSparseCertificateCheck lpqOrder10Cert3960 = true := by
  decide +kernel

theorem lpqOrder10Cert3960_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3960 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3960_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3960.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3960 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3960 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3960 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3960 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3960 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3960 lpqOrder10Cert3960_semantic_valid) s

theorem lpqOrder10Cert3960_real_primal_bound (x : Fin lpqOrder10Cert3960.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3960 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3960 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3960 lpqOrder10Cert3960_valid x h

def lpqOrder10Cert3961 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11620,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 4, 3, 1, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 7, 7, 9, 2, 0, 0, 0, 7, 7, 6, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 4, 0, 9, 9, 6, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3961_valid : lpqSparseCertificateCheck lpqOrder10Cert3961 = true := by
  decide +kernel

theorem lpqOrder10Cert3961_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3961 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3961_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3961.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3961 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3961 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3961 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3961 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3961 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3961 lpqOrder10Cert3961_semantic_valid) s

theorem lpqOrder10Cert3961_real_primal_bound (x : Fin lpqOrder10Cert3961.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3961 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3961 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3961 lpqOrder10Cert3961_valid x h

def lpqOrder10Cert3962 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11639,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 1, 3, 1, 3, 2, 2, 2, 4, 0, 4, 3, 1, 3, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 2, 6, 6, 6, 3, 7, 9, 3, 0, 3, 0, 7, 7, 7, 6, 4, 9, 0, 4, 0, 0, 9, 9, 9, 6, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 9, 9, 6, 7, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3962_valid : lpqSparseCertificateCheck lpqOrder10Cert3962 = true := by
  decide +kernel

theorem lpqOrder10Cert3962_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3962 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3962_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3962.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3962 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3962 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3962 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3962 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3962 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3962 lpqOrder10Cert3962_semantic_valid) s

theorem lpqOrder10Cert3962_real_primal_bound (x : Fin lpqOrder10Cert3962.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3962 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3962 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3962 lpqOrder10Cert3962_valid x h

def lpqOrder10Cert3963 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11641,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 0, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3963_valid : lpqSparseCertificateCheck lpqOrder10Cert3963 = true := by
  decide +kernel

theorem lpqOrder10Cert3963_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3963 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3963_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3963.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3963 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3963 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3963 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3963 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3963 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3963 lpqOrder10Cert3963_semantic_valid) s

theorem lpqOrder10Cert3963_real_primal_bound (x : Fin lpqOrder10Cert3963.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3963 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3963 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3963 lpqOrder10Cert3963_valid x h

def lpqOrder10Cert3964 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11656,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 1, 2, 0, 9, 7, 8, 3, 7, 1, 2, 3, 3, 3, 9, 7, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 1, 0, 6, 5, 6, 9, 9, 0, 6, 1, 2, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 9, 0, 0, 3, 3, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3964_valid : lpqSparseCertificateCheck lpqOrder10Cert3964 = true := by
  decide +kernel

theorem lpqOrder10Cert3964_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3964 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3964_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3964.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3964 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3964 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3964 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3964 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3964 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3964 lpqOrder10Cert3964_semantic_valid) s

theorem lpqOrder10Cert3964_real_primal_bound (x : Fin lpqOrder10Cert3964.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3964 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3964 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3964 lpqOrder10Cert3964_valid x h

def lpqOrder10Cert3965 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11657,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 6, 8, 0, 1, 1, 0, 1, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 1, 8, 6, 6, 3, 9, 0, 3, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 6, 8, 5, 1, 1, 0, 1, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 6, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3965_valid : lpqSparseCertificateCheck lpqOrder10Cert3965 = true := by
  decide +kernel

theorem lpqOrder10Cert3965_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3965 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3965_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3965.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3965 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3965 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3965 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3965 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3965 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3965 lpqOrder10Cert3965_semantic_valid) s

theorem lpqOrder10Cert3965_real_primal_bound (x : Fin lpqOrder10Cert3965.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3965 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3965 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3965 lpqOrder10Cert3965_valid x h

def lpqOrder10Cert3966 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11658,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 7, 1, 0, 1, 0, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 0, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 3, 3, 8, 5, 8, 8, 8, 0, 0, 3, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3966_valid : lpqSparseCertificateCheck lpqOrder10Cert3966 = true := by
  decide +kernel

theorem lpqOrder10Cert3966_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3966 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3966_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3966.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3966 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3966 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3966 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3966 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3966 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3966 lpqOrder10Cert3966_semantic_valid) s

theorem lpqOrder10Cert3966_real_primal_bound (x : Fin lpqOrder10Cert3966.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3966 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3966 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3966 lpqOrder10Cert3966_valid x h

def lpqOrder10Cert3967 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11659,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 9, 0, 2, 1, 2, 0, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 9, 7, 8, 7, 4, 1, 0, 4, 1, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 0, 6, 5, 6, 8, 9, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(2, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3967_valid : lpqSparseCertificateCheck lpqOrder10Cert3967 = true := by
  decide +kernel

theorem lpqOrder10Cert3967_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3967 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3967_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3967.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3967 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3967 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3967 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3967 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3967 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3967 lpqOrder10Cert3967_semantic_valid) s

theorem lpqOrder10Cert3967_real_primal_bound (x : Fin lpqOrder10Cert3967.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3967 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3967 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3967 lpqOrder10Cert3967_valid x h

def lpqOrder10Cert3968 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11660,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 1, 2, 0, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3968_valid : lpqSparseCertificateCheck lpqOrder10Cert3968 = true := by
  decide +kernel

theorem lpqOrder10Cert3968_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3968 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3968_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3968.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3968 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3968 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3968 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3968 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3968 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3968 lpqOrder10Cert3968_semantic_valid) s

theorem lpqOrder10Cert3968_real_primal_bound (x : Fin lpqOrder10Cert3968.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3968 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3968 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3968 lpqOrder10Cert3968_valid x h

def lpqOrder10Cert3969 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11661,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 9, 9, 2, 0, 0, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 8, 9, 7, 4, 8, 0, 0, 4, 4, 8, 8, 9, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3969_valid : lpqSparseCertificateCheck lpqOrder10Cert3969 = true := by
  decide +kernel

theorem lpqOrder10Cert3969_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3969 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3969_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3969.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3969 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3969 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3969 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3969 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3969 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3969 lpqOrder10Cert3969_semantic_valid) s

theorem lpqOrder10Cert3969_real_primal_bound (x : Fin lpqOrder10Cert3969.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3969 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3969 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3969 lpqOrder10Cert3969_valid x h

def lpqOrder10Cert3970 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11671,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 0, 3, 4, 0, 0, 9, 1, 6, 6, 7, 0, 1, 1, 3, 1, 9, 6, 2, 6, 7, 0, 2, 2, 3, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 1, 8, 7, 7, 8, 4, 0, 1, 4, 4, 1, 5, 9, 9, 8, 8, 5, 3, 4, 0, 0, 9, 6, 6, 6, 7, 0, 6, 1, 3, 1, 9, 7, 7, 6, 7, 0, 1, 7, 4, 1, 8, 9, 9, 8, 8, 0, 3, 4, 8, 0, 9, 9, 9, 8, 8, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3970_valid : lpqSparseCertificateCheck lpqOrder10Cert3970 = true := by
  decide +kernel

theorem lpqOrder10Cert3970_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3970 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3970_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3970.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3970 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3970 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3970 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3970 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3970 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3970 lpqOrder10Cert3970_semantic_valid) s

theorem lpqOrder10Cert3970_real_primal_bound (x : Fin lpqOrder10Cert3970.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3970 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3970 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3970 lpqOrder10Cert3970_valid x h

def lpqOrder10Cert3971 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11672,
  edges := [(0, 4), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 6), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 2, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 3, 3, 0],
  parents := [0, 7, 7, 8, 0, 9, 9, 0, 0, 4, 7, 1, 7, 8, 9, 1, 9, 1, 1, 5, 7, 7, 2, 6, 9, 9, 2, 2, 3, 6, 8, 8, 6, 3, 9, 9, 3, 2, 3, 6, 4, 7, 7, 8, 4, 9, 9, 0, 0, 4, 7, 5, 7, 8, 9, 5, 9, 1, 1, 5, 7, 7, 6, 6, 9, 9, 6, 2, 3, 6, 7, 7, 7, 8, 0, 1, 2, 7, 0, 4, 8, 8, 7, 8, 0, 1, 3, 0, 8, 4, 4, 5, 6, 6, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3971_valid : lpqSparseCertificateCheck lpqOrder10Cert3971 = true := by
  decide +kernel

theorem lpqOrder10Cert3971_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3971 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3971_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3971.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3971 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3971 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3971 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3971 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3971 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3971 lpqOrder10Cert3971_semantic_valid) s

theorem lpqOrder10Cert3971_real_primal_bound (x : Fin lpqOrder10Cert3971.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3971 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3971 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3971 lpqOrder10Cert3971_valid x h

def lpqOrder10Cert3972 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11673,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 9, 7, 7, 3, 8, 1, 2, 3, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 1, 0, 6, 5, 6, 9, 9, 0, 6, 2, 2, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 9, 0, 0, 3, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3972_valid : lpqSparseCertificateCheck lpqOrder10Cert3972 = true := by
  decide +kernel

theorem lpqOrder10Cert3972_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3972 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3972_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3972.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3972 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3972 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3972 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3972 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3972 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3972 lpqOrder10Cert3972_semantic_valid) s

theorem lpqOrder10Cert3972_real_primal_bound (x : Fin lpqOrder10Cert3972.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3972 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3972 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3972 lpqOrder10Cert3972_valid x h

def lpqOrder10Cert3973 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11674,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 0, 0, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 6, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3973_valid : lpqSparseCertificateCheck lpqOrder10Cert3973 = true := by
  decide +kernel

theorem lpqOrder10Cert3973_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3973 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3973_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3973.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3973 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3973 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3973 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3973 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3973 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3973 lpqOrder10Cert3973_semantic_valid) s

theorem lpqOrder10Cert3973_real_primal_bound (x : Fin lpqOrder10Cert3973.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3973 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3973 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3973 lpqOrder10Cert3973_valid x h

def lpqOrder10Cert3974 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11675,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 9, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 1, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 7, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 6, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3974_valid : lpqSparseCertificateCheck lpqOrder10Cert3974 = true := by
  decide +kernel

theorem lpqOrder10Cert3974_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3974 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3974_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3974.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3974 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3974 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3974 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3974 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3974 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3974 lpqOrder10Cert3974_semantic_valid) s

theorem lpqOrder10Cert3974_real_primal_bound (x : Fin lpqOrder10Cert3974.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3974 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3974 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3974 lpqOrder10Cert3974_valid x h

def lpqOrder10Cert3975 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11676,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 9, 7, 7, 3, 9, 1, 2, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3975_valid : lpqSparseCertificateCheck lpqOrder10Cert3975 = true := by
  decide +kernel

theorem lpqOrder10Cert3975_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3975 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3975_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3975.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3975 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3975 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3975 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3975 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3975 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3975 lpqOrder10Cert3975_semantic_valid) s

theorem lpqOrder10Cert3975_real_primal_bound (x : Fin lpqOrder10Cert3975.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3975 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3975 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3975 lpqOrder10Cert3975_valid x h

def lpqOrder10Cert3976 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11677,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3976_valid : lpqSparseCertificateCheck lpqOrder10Cert3976 = true := by
  decide +kernel

theorem lpqOrder10Cert3976_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3976 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3976_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3976.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3976 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3976 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3976 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3976 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3976 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3976 lpqOrder10Cert3976_semantic_valid) s

theorem lpqOrder10Cert3976_real_primal_bound (x : Fin lpqOrder10Cert3976.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3976 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3976 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3976 lpqOrder10Cert3976_valid x h

def lpqOrder10Cert3977 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11679,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3977_valid : lpqSparseCertificateCheck lpqOrder10Cert3977 = true := by
  decide +kernel

theorem lpqOrder10Cert3977_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3977 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3977_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3977.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3977 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3977 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3977 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3977 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3977 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3977 lpqOrder10Cert3977_semantic_valid) s

theorem lpqOrder10Cert3977_real_primal_bound (x : Fin lpqOrder10Cert3977.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3977 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3977 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3977 lpqOrder10Cert3977_valid x h

def lpqOrder10Cert3978 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11682,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 1, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 0, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 9, 7, 7, 3, 7, 1, 2, 3, 3, 3, 9, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 1, 0, 6, 5, 6, 9, 9, 0, 6, 2, 2, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 9, 0, 0, 3, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3978_valid : lpqSparseCertificateCheck lpqOrder10Cert3978 = true := by
  decide +kernel

theorem lpqOrder10Cert3978_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3978 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3978_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3978.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3978 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3978 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3978 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3978 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3978 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3978 lpqOrder10Cert3978_semantic_valid) s

theorem lpqOrder10Cert3978_real_primal_bound (x : Fin lpqOrder10Cert3978.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3978 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3978 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3978 lpqOrder10Cert3978_valid x h

def lpqOrder10Cert3979 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11683,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 5, 6, 7, 7, 0, 6, 0, 2, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 9, 0, 0, 0, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3979_valid : lpqSparseCertificateCheck lpqOrder10Cert3979 = true := by
  decide +kernel

theorem lpqOrder10Cert3979_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3979 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3979_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3979.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3979 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3979 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3979 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3979 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3979 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3979 lpqOrder10Cert3979_semantic_valid) s

theorem lpqOrder10Cert3979_real_primal_bound (x : Fin lpqOrder10Cert3979.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3979 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3979 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3979 lpqOrder10Cert3979_valid x h

def lpqOrder10Cert3980 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11684,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 9, 5, 0, 0, 1, 0, 6, 5, 6, 7, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 9, 0, 0, 0, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3980_valid : lpqSparseCertificateCheck lpqOrder10Cert3980 = true := by
  decide +kernel

theorem lpqOrder10Cert3980_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3980 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3980_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3980.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3980 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3980 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3980 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3980 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3980 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3980 lpqOrder10Cert3980_semantic_valid) s

theorem lpqOrder10Cert3980_real_primal_bound (x : Fin lpqOrder10Cert3980.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3980 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3980 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3980 lpqOrder10Cert3980_valid x h

def lpqOrder10Cert3981 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11685,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 0, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 8, 7, 7, 3, 7, 1, 2, 3, 3, 3, 8, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 3, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3981_valid : lpqSparseCertificateCheck lpqOrder10Cert3981 = true := by
  decide +kernel

theorem lpqOrder10Cert3981_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3981 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3981_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3981.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3981 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3981 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3981 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3981 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3981 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3981 lpqOrder10Cert3981_semantic_valid) s

theorem lpqOrder10Cert3981_real_primal_bound (x : Fin lpqOrder10Cert3981.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3981 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3981 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3981 lpqOrder10Cert3981_valid x h

def lpqOrder10Cert3982 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11686,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3982_valid : lpqSparseCertificateCheck lpqOrder10Cert3982 = true := by
  decide +kernel

theorem lpqOrder10Cert3982_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3982 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3982_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3982.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3982 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3982 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3982 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3982 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3982 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3982 lpqOrder10Cert3982_semantic_valid) s

theorem lpqOrder10Cert3982_real_primal_bound (x : Fin lpqOrder10Cert3982.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3982 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3982 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3982 lpqOrder10Cert3982_valid x h

def lpqOrder10Cert3983 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11687,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 5, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3983_valid : lpqSparseCertificateCheck lpqOrder10Cert3983 = true := by
  decide +kernel

theorem lpqOrder10Cert3983_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3983 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3983_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3983.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3983 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3983 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3983 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3983 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3983 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3983 lpqOrder10Cert3983_semantic_valid) s

theorem lpqOrder10Cert3983_real_primal_bound (x : Fin lpqOrder10Cert3983.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3983 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3983 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3983 lpqOrder10Cert3983_valid x h

end Erdos23
