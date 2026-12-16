module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3888 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11159,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 9, 6, 2, 9, 9, 0, 2, 1, 1, 2, 7, 7, 9, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 9, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 9, 7, 8, 0, 1, 7, 0, 0, 8, 8, 9, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3888_valid : lpqSparseCertificateCheck lpqOrder10Cert3888 = true := by
  decide +kernel

theorem lpqOrder10Cert3888_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3888 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3888_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3888.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3888 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3888 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3888 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3888 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3888 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3888 lpqOrder10Cert3888_semantic_valid) s

theorem lpqOrder10Cert3888_real_primal_bound (x : Fin lpqOrder10Cert3888.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3888 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3888 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3888 lpqOrder10Cert3888_valid x h

def lpqOrder10Cert3889 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11160,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 7, 7, 9, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3889_valid : lpqSparseCertificateCheck lpqOrder10Cert3889 = true := by
  decide +kernel

theorem lpqOrder10Cert3889_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3889 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3889_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3889.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3889 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3889 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3889 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3889 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3889 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3889 lpqOrder10Cert3889_semantic_valid) s

theorem lpqOrder10Cert3889_real_primal_bound (x : Fin lpqOrder10Cert3889.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3889 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3889 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3889 lpqOrder10Cert3889_valid x h

def lpqOrder10Cert3890 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11162,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 0, 6, 6, 2, 9, 8, 0, 2, 0, 2, 2, 7, 7, 9, 3, 9, 0, 0, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 7, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3890_valid : lpqSparseCertificateCheck lpqOrder10Cert3890 = true := by
  decide +kernel

theorem lpqOrder10Cert3890_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3890 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3890_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3890.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3890 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3890 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3890 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3890 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3890 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3890 lpqOrder10Cert3890_semantic_valid) s

theorem lpqOrder10Cert3890_real_primal_bound (x : Fin lpqOrder10Cert3890.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3890 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3890 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3890 lpqOrder10Cert3890_valid x h

def lpqOrder10Cert3891 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11165,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 5, 6, 7, 7, 0, 6, 0, 2, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 9, 7, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3891_valid : lpqSparseCertificateCheck lpqOrder10Cert3891 = true := by
  decide +kernel

theorem lpqOrder10Cert3891_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3891 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3891_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3891.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3891 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3891 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3891 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3891 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3891 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3891 lpqOrder10Cert3891_semantic_valid) s

theorem lpqOrder10Cert3891_real_primal_bound (x : Fin lpqOrder10Cert3891.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3891 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3891 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3891 lpqOrder10Cert3891_valid x h

def lpqOrder10Cert3892 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11166,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 9, 5, 0, 0, 1, 0, 6, 5, 6, 7, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 7, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3892_valid : lpqSparseCertificateCheck lpqOrder10Cert3892 = true := by
  decide +kernel

theorem lpqOrder10Cert3892_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3892 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3892_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3892.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3892 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3892 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3892 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3892 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3892 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3892 lpqOrder10Cert3892_semantic_valid) s

theorem lpqOrder10Cert3892_real_primal_bound (x : Fin lpqOrder10Cert3892.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3892 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3892 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3892 lpqOrder10Cert3892_valid x h

def lpqOrder10Cert3893 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11167,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 9, 8, 0, 2, 0, 2, 2, 7, 7, 9, 3, 9, 0, 0, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 6, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 7, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3893_valid : lpqSparseCertificateCheck lpqOrder10Cert3893 = true := by
  decide +kernel

theorem lpqOrder10Cert3893_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3893 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3893_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3893.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3893 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3893 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3893 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3893 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3893 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3893 lpqOrder10Cert3893_semantic_valid) s

theorem lpqOrder10Cert3893_real_primal_bound (x : Fin lpqOrder10Cert3893.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3893 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3893 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3893 lpqOrder10Cert3893_valid x h

def lpqOrder10Cert3894 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11168,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 8, 7, 7, 3, 7, 1, 2, 3, 3, 3, 8, 7, 7, 7, 4, 1, 2, 4, 4, 1, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 6, 9, 8, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3894_valid : lpqSparseCertificateCheck lpqOrder10Cert3894 = true := by
  decide +kernel

theorem lpqOrder10Cert3894_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3894 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3894_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3894.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3894 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3894 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3894 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3894 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3894 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3894 lpqOrder10Cert3894_semantic_valid) s

theorem lpqOrder10Cert3894_real_primal_bound (x : Fin lpqOrder10Cert3894.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3894 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3894 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3894 lpqOrder10Cert3894_valid x h

def lpqOrder10Cert3895 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11169,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 4, 4, 6, 1, 5, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 2, 3, 1, 3, 1, 4, 4, 6, 2, 2, 0, 5, 1, 3, 3, 1, 1, 1, 3, 3, 5, 0, 4, 2, 2, 3, 3, 5, 1, 1, 1, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 9, 7, 0, 3, 0, 0, 6, 1, 6, 8, 9, 7, 1, 3, 1, 0, 6, 6, 2, 8, 9, 7, 2, 3, 0, 0, 8, 8, 6, 3, 7, 7, 0, 3, 3, 3, 9, 8, 6, 7, 4, 7, 0, 4, 3, 4, 8, 8, 6, 7, 7, 5, 0, 5, 3, 3, 6, 6, 6, 8, 9, 7, 6, 3, 0, 0, 8, 8, 6, 7, 7, 7, 0, 7, 3, 3, 8, 8, 6, 8, 9, 7, 0, 3, 8, 0, 9, 6, 6, 9, 9, 7, 0, 3, 0, 9],
  demands := [(0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3895_valid : lpqSparseCertificateCheck lpqOrder10Cert3895 = true := by
  decide +kernel

theorem lpqOrder10Cert3895_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3895 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3895_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3895.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3895 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3895 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3895 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3895 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3895 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3895 lpqOrder10Cert3895_semantic_valid) s

theorem lpqOrder10Cert3895_real_primal_bound (x : Fin lpqOrder10Cert3895.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3895 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3895 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3895 lpqOrder10Cert3895_valid x h

def lpqOrder10Cert3896 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11179,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 3, 1, 2, 0, 4, 4, 2, 1, 5, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 4, 4, 2, 0, 2, 5, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 5, 3, 0, 4, 2, 4, 2, 3, 5, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 8, 7, 0, 2, 0, 4, 0, 5, 1, 9, 8, 7, 1, 2, 1, 4, 0, 9, 7, 2, 6, 8, 0, 2, 4, 2, 2, 9, 7, 6, 3, 8, 0, 3, 4, 3, 2, 7, 7, 8, 8, 4, 0, 2, 4, 4, 0, 5, 5, 9, 8, 7, 5, 2, 0, 4, 0, 9, 7, 6, 6, 8, 0, 6, 4, 2, 2, 7, 7, 9, 8, 7, 0, 2, 7, 4, 0, 9, 7, 8, 8, 8, 0, 2, 4, 8, 2, 9, 5, 9, 6, 7, 0, 2, 0, 2, 9],
  demands := [(0, 3), (1, 2), (1, 3), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(166, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3896_valid : lpqSparseCertificateCheck lpqOrder10Cert3896 = true := by
  decide +kernel

theorem lpqOrder10Cert3896_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3896 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3896_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3896.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3896 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3896 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3896 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3896 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3896 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3896 lpqOrder10Cert3896_semantic_valid) s

theorem lpqOrder10Cert3896_real_primal_bound (x : Fin lpqOrder10Cert3896.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3896 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3896 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3896 lpqOrder10Cert3896_valid x h

def lpqOrder10Cert3897 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11181,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 4, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 5, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 7, 7, 0, 1, 0, 3, 0, 9, 1, 6, 8, 9, 0, 1, 3, 1, 1, 9, 6, 2, 8, 9, 0, 2, 3, 2, 1, 7, 8, 8, 3, 7, 0, 1, 3, 3, 0, 7, 9, 8, 7, 4, 0, 1, 4, 3, 4, 5, 9, 8, 7, 7, 5, 1, 0, 3, 0, 9, 6, 6, 8, 9, 0, 6, 3, 1, 1, 7, 9, 8, 7, 7, 0, 1, 7, 3, 0, 9, 8, 8, 8, 9, 0, 1, 3, 8, 1, 9, 9, 6, 7, 9, 0, 1, 0, 1, 9],
  demands := [(0, 2), (2, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3897_valid : lpqSparseCertificateCheck lpqOrder10Cert3897 = true := by
  decide +kernel

theorem lpqOrder10Cert3897_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3897 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3897_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3897.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3897 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3897 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3897 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3897 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3897 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3897 lpqOrder10Cert3897_semantic_valid) s

theorem lpqOrder10Cert3897_real_primal_bound (x : Fin lpqOrder10Cert3897.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3897 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3897 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3897 lpqOrder10Cert3897_valid x h

def lpqOrder10Cert3898 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11182,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 4, 2, 2, 1, 3, 1, 3, 1, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 6, 7, 9, 1, 0, 1, 0, 1, 6, 5, 2, 8, 8, 0, 2, 3, 2, 3, 8, 7, 8, 3, 8, 1, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 1, 5, 7, 8, 7, 9, 1, 0, 7, 3, 1, 8, 5, 8, 8, 8, 0, 0, 3, 8, 3, 5, 9, 8, 9, 9, 1, 0, 1, 3, 9],
  demands := [(1, 2), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3898_valid : lpqSparseCertificateCheck lpqOrder10Cert3898 = true := by
  decide +kernel

theorem lpqOrder10Cert3898_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3898 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3898_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3898.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3898 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3898 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3898 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3898 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3898 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3898 lpqOrder10Cert3898_semantic_valid) s

theorem lpqOrder10Cert3898_real_primal_bound (x : Fin lpqOrder10Cert3898.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3898 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3898 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3898 lpqOrder10Cert3898_valid x h

def lpqOrder10Cert3899 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11184,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 4, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 8, 1, 0, 1, 0, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 0, 8, 5, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 3, 0, 8, 5, 8, 8, 8, 0, 0, 3, 8, 0, 9, 5, 9, 8, 9, 0, 0, 1, 0, 9],
  demands := [(1, 2), (1, 4), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3899_valid : lpqSparseCertificateCheck lpqOrder10Cert3899 = true := by
  decide +kernel

theorem lpqOrder10Cert3899_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3899 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3899_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3899.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3899 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3899 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3899 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3899 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3899 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3899 lpqOrder10Cert3899_semantic_valid) s

theorem lpqOrder10Cert3899_real_primal_bound (x : Fin lpqOrder10Cert3899.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3899 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3899 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3899 lpqOrder10Cert3899_valid x h

def lpqOrder10Cert3900 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11185,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 3, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 5, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 0, 1, 5, 1, 8, 7, 8, 1, 0, 1, 1, 1, 6, 8, 2, 7, 8, 0, 2, 1, 2, 1, 5, 7, 8, 3, 9, 1, 0, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 0, 1, 6, 5, 6, 7, 8, 0, 6, 1, 0, 1, 5, 7, 8, 7, 8, 1, 0, 7, 1, 1, 8, 8, 8, 7, 8, 0, 0, 1, 8, 1, 5, 9, 8, 9, 9, 1, 0, 1, 1, 9],
  demands := [(0, 3), (2, 3), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(324, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3900_valid : lpqSparseCertificateCheck lpqOrder10Cert3900 = true := by
  decide +kernel

theorem lpqOrder10Cert3900_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3900 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3900_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3900.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3900 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3900 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3900 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3900 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3900 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3900 lpqOrder10Cert3900_semantic_valid) s

theorem lpqOrder10Cert3900_real_primal_bound (x : Fin lpqOrder10Cert3900.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3900 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3900 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3900 lpqOrder10Cert3900_valid x h

def lpqOrder10Cert3901 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11186,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 1, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 1, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 1, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 6, 7, 8, 0, 1, 7, 1, 1, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 7, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3901_valid : lpqSparseCertificateCheck lpqOrder10Cert3901 = true := by
  decide +kernel

theorem lpqOrder10Cert3901_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3901 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3901_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3901.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3901 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3901 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3901 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3901 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3901 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3901 lpqOrder10Cert3901_semantic_valid) s

theorem lpqOrder10Cert3901_real_primal_bound (x : Fin lpqOrder10Cert3901.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3901 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3901 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3901 lpqOrder10Cert3901_valid x h

def lpqOrder10Cert3902 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11187,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 2, 5, 1, 3, 3, 1, 2, 2, 4, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 9, 0, 2, 1, 1, 2, 7, 7, 6, 3, 8, 0, 1, 3, 3, 1, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 6, 7, 8, 0, 1, 7, 0, 1, 8, 8, 6, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (2, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3902_valid : lpqSparseCertificateCheck lpqOrder10Cert3902 = true := by
  decide +kernel

theorem lpqOrder10Cert3902_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3902 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3902_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3902.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3902 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3902 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3902 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3902 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3902 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3902 lpqOrder10Cert3902_semantic_valid) s

theorem lpqOrder10Cert3902_real_primal_bound (x : Fin lpqOrder10Cert3902.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3902 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3902 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3902 lpqOrder10Cert3902_valid x h

def lpqOrder10Cert3903 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11188,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 8, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 1, 0, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 8, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3903_valid : lpqSparseCertificateCheck lpqOrder10Cert3903 = true := by
  decide +kernel

theorem lpqOrder10Cert3903_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3903 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3903_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3903.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3903 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3903 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3903 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3903 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3903 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3903 lpqOrder10Cert3903_semantic_valid) s

theorem lpqOrder10Cert3903_real_primal_bound (x : Fin lpqOrder10Cert3903.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3903 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3903 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3903 lpqOrder10Cert3903_valid x h

def lpqOrder10Cert3904 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11189,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 4, 1, 3, 1, 3, 2, 2, 4, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 0, 2, 0, 7, 7, 6, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3904_valid : lpqSparseCertificateCheck lpqOrder10Cert3904 = true := by
  decide +kernel

theorem lpqOrder10Cert3904_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3904 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3904_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3904.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3904 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3904 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3904 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3904 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3904 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3904 lpqOrder10Cert3904_semantic_valid) s

theorem lpqOrder10Cert3904_real_primal_bound (x : Fin lpqOrder10Cert3904.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3904 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3904 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3904 lpqOrder10Cert3904_valid x h

def lpqOrder10Cert3905 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11190,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 7, 1, 0, 1, 1, 0, 6, 8, 2, 6, 8, 0, 2, 0, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 0, 7, 7, 8, 8, 4, 0, 0, 4, 4, 0, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 7, 6, 6, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 9, 5, 9, 6, 7, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3905_valid : lpqSparseCertificateCheck lpqOrder10Cert3905 = true := by
  decide +kernel

theorem lpqOrder10Cert3905_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3905 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3905_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3905.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3905 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3905 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3905 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3905 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3905 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3905 lpqOrder10Cert3905_semantic_valid) s

theorem lpqOrder10Cert3905_real_primal_bound (x : Fin lpqOrder10Cert3905.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3905 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3905 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3905 lpqOrder10Cert3905_valid x h

def lpqOrder10Cert3906 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11191,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 7, 1, 0, 1, 1, 0, 6, 8, 2, 6, 8, 0, 2, 0, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 0, 7, 7, 8, 8, 4, 0, 0, 4, 4, 0, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 6, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 6, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3906_valid : lpqSparseCertificateCheck lpqOrder10Cert3906 = true := by
  decide +kernel

theorem lpqOrder10Cert3906_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3906 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3906_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3906.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3906 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3906 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3906 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3906 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3906 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3906 lpqOrder10Cert3906_semantic_valid) s

theorem lpqOrder10Cert3906_real_primal_bound (x : Fin lpqOrder10Cert3906.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3906 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3906 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3906 lpqOrder10Cert3906_valid x h

def lpqOrder10Cert3907 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11232,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 9, 8, 9, 2, 0, 2, 2, 7, 7, 9, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3907_valid : lpqSparseCertificateCheck lpqOrder10Cert3907 = true := by
  decide +kernel

theorem lpqOrder10Cert3907_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3907 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3907_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3907.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3907 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3907 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3907 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3907 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3907 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3907 lpqOrder10Cert3907_semantic_valid) s

theorem lpqOrder10Cert3907_real_primal_bound (x : Fin lpqOrder10Cert3907.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3907 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3907 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3907 lpqOrder10Cert3907_valid x h

def lpqOrder10Cert3908 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11235,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 9, 0, 2, 2, 0, 2, 8, 7, 7, 3, 8, 1, 2, 3, 3, 2, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 2, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3908_valid : lpqSparseCertificateCheck lpqOrder10Cert3908 = true := by
  decide +kernel

theorem lpqOrder10Cert3908_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3908 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3908_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3908.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3908 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3908 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3908 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3908 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3908 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3908 lpqOrder10Cert3908_semantic_valid) s

theorem lpqOrder10Cert3908_real_primal_bound (x : Fin lpqOrder10Cert3908.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3908 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3908 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3908 lpqOrder10Cert3908_valid x h

def lpqOrder10Cert3909 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11236,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 8, 1, 0, 1, 1, 0, 6, 8, 2, 9, 8, 0, 2, 1, 2, 2, 9, 7, 9, 3, 9, 1, 0, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 1, 3, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3909_valid : lpqSparseCertificateCheck lpqOrder10Cert3909 = true := by
  decide +kernel

theorem lpqOrder10Cert3909_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3909 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3909_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3909.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3909 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3909 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3909 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3909 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3909 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3909 lpqOrder10Cert3909_semantic_valid) s

theorem lpqOrder10Cert3909_real_primal_bound (x : Fin lpqOrder10Cert3909.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3909 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3909 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3909 lpqOrder10Cert3909_valid x h

def lpqOrder10Cert3910 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11237,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 2, 1, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 9, 8, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3910_valid : lpqSparseCertificateCheck lpqOrder10Cert3910 = true := by
  decide +kernel

theorem lpqOrder10Cert3910_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3910 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3910_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3910.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3910 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3910 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3910 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3910 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3910 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3910 lpqOrder10Cert3910_semantic_valid) s

theorem lpqOrder10Cert3910_real_primal_bound (x : Fin lpqOrder10Cert3910.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3910 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3910 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3910 lpqOrder10Cert3910_valid x h

def lpqOrder10Cert3911 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11238,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 7, 7, 9, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 7, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3911_valid : lpqSparseCertificateCheck lpqOrder10Cert3911 = true := by
  decide +kernel

theorem lpqOrder10Cert3911_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3911 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3911_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3911.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3911 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3911 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3911 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3911 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3911 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3911 lpqOrder10Cert3911_semantic_valid) s

theorem lpqOrder10Cert3911_real_primal_bound (x : Fin lpqOrder10Cert3911.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3911 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3911 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3911 lpqOrder10Cert3911_valid x h

def lpqOrder10Cert3912 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11239,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 8, 7, 7, 3, 8, 1, 2, 3, 3, 1, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 6, 8, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3912_valid : lpqSparseCertificateCheck lpqOrder10Cert3912 = true := by
  decide +kernel

theorem lpqOrder10Cert3912_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3912 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3912_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3912.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3912 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3912 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3912 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3912 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3912 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3912 lpqOrder10Cert3912_semantic_valid) s

theorem lpqOrder10Cert3912_real_primal_bound (x : Fin lpqOrder10Cert3912.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3912 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3912 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3912 lpqOrder10Cert3912_valid x h

def lpqOrder10Cert3913 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11240,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 5, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3913_valid : lpqSparseCertificateCheck lpqOrder10Cert3913 = true := by
  decide +kernel

theorem lpqOrder10Cert3913_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3913 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3913_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3913.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3913 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3913 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3913 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3913 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3913 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3913 lpqOrder10Cert3913_semantic_valid) s

theorem lpqOrder10Cert3913_real_primal_bound (x : Fin lpqOrder10Cert3913.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3913 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3913 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3913 lpqOrder10Cert3913_valid x h

def lpqOrder10Cert3914 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11285,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 7, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 8, 8, 3, 7, 9, 0, 3, 3, 0, 7, 6, 6, 7, 4, 9, 0, 4, 3, 0, 9, 9, 6, 7, 7, 5, 0, 0, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 7, 9, 1, 3, 8, 1, 9, 9, 6, 7, 7, 9, 0, 0, 1, 9],
  demands := [(1, 4), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (24, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3914_valid : lpqSparseCertificateCheck lpqOrder10Cert3914 = true := by
  decide +kernel

theorem lpqOrder10Cert3914_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3914 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3914_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3914.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3914 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3914 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3914 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3914 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3914 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3914 lpqOrder10Cert3914_semantic_valid) s

theorem lpqOrder10Cert3914_real_primal_bound (x : Fin lpqOrder10Cert3914.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3914 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3914 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3914 lpqOrder10Cert3914_valid x h

def lpqOrder10Cert3915 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11292,
  edges := [(0, 5), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 1, 1, 5, 1, 9, 8, 8, 1, 3, 0, 1, 1, 7, 9, 2, 6, 7, 0, 2, 2, 3, 2, 7, 8, 6, 3, 8, 1, 3, 2, 3, 2, 7, 8, 7, 8, 4, 0, 2, 4, 4, 2, 5, 5, 7, 8, 7, 5, 2, 0, 1, 1, 7, 9, 6, 6, 7, 0, 6, 2, 3, 2, 7, 5, 7, 6, 7, 0, 2, 7, 4, 2, 5, 8, 9, 8, 8, 1, 3, 4, 8, 1, 5, 9, 9, 8, 8, 1, 2, 2, 1, 9],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3915_valid : lpqSparseCertificateCheck lpqOrder10Cert3915 = true := by
  decide +kernel

theorem lpqOrder10Cert3915_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3915 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3915_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3915.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3915 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3915 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3915 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3915 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3915 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3915 lpqOrder10Cert3915_semantic_valid) s

theorem lpqOrder10Cert3915_real_primal_bound (x : Fin lpqOrder10Cert3915.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3915 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3915 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3915 lpqOrder10Cert3915_valid x h

def lpqOrder10Cert3916 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11295,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 2, 3, 0, 0, 9, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 7, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 0, 1, 3, 3, 1, 9, 7, 6, 7, 4, 0, 1, 4, 3, 4, 5, 9, 8, 8, 9, 5, 2, 3, 0, 0, 9, 6, 6, 7, 7, 0, 6, 1, 2, 1, 9, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 9, 8, 8, 9, 0, 2, 3, 8, 0, 9, 9, 8, 8, 9, 0, 1, 1, 0, 9],
  demands := [(2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3916_valid : lpqSparseCertificateCheck lpqOrder10Cert3916 = true := by
  decide +kernel

theorem lpqOrder10Cert3916_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3916 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3916_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3916.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3916 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3916 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3916 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3916 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3916 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3916 lpqOrder10Cert3916_semantic_valid) s

theorem lpqOrder10Cert3916_real_primal_bound (x : Fin lpqOrder10Cert3916.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3916 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3916 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3916 lpqOrder10Cert3916_valid x h

def lpqOrder10Cert3917 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11296,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 9, 7, 9, 1, 0, 1, 0, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 1, 8, 9, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 2, 5, 7, 9, 7, 9, 1, 0, 7, 3, 1, 8, 5, 8, 8, 8, 0, 0, 3, 8, 2, 5, 9, 9, 7, 9, 1, 2, 1, 2, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3917_valid : lpqSparseCertificateCheck lpqOrder10Cert3917 = true := by
  decide +kernel

theorem lpqOrder10Cert3917_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3917 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3917_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3917.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3917 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3917 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3917 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3917 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3917 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3917 lpqOrder10Cert3917_semantic_valid) s

theorem lpqOrder10Cert3917_real_primal_bound (x : Fin lpqOrder10Cert3917.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3917 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3917 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3917 lpqOrder10Cert3917_valid x h

def lpqOrder10Cert3918 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11298,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 8, 1, 0, 1, 0, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 0, 8, 7, 8, 3, 8, 1, 0, 3, 3, 3, 8, 5, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 3, 3, 8, 5, 8, 8, 8, 0, 0, 3, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 2), (1, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(81, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3918_valid : lpqSparseCertificateCheck lpqOrder10Cert3918 = true := by
  decide +kernel

theorem lpqOrder10Cert3918_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3918 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3918_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3918.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3918 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3918 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3918 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3918 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3918 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3918 lpqOrder10Cert3918_semantic_valid) s

theorem lpqOrder10Cert3918_real_primal_bound (x : Fin lpqOrder10Cert3918.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3918 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3918 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3918 lpqOrder10Cert3918_valid x h

def lpqOrder10Cert3919 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11299,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 8, 1, 0, 1, 1, 0, 6, 8, 2, 9, 8, 0, 2, 1, 2, 0, 9, 7, 8, 3, 9, 1, 0, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 1, 3, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [(2, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3919_valid : lpqSparseCertificateCheck lpqOrder10Cert3919 = true := by
  decide +kernel

theorem lpqOrder10Cert3919_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3919 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3919_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3919.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3919 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3919 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3919 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3919 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3919 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3919 lpqOrder10Cert3919_semantic_valid) s

theorem lpqOrder10Cert3919_real_primal_bound (x : Fin lpqOrder10Cert3919.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3919 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3919 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3919 lpqOrder10Cert3919_valid x h

def lpqOrder10Cert3920 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11300,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 2, 1, 8, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3920_valid : lpqSparseCertificateCheck lpqOrder10Cert3920 = true := by
  decide +kernel

theorem lpqOrder10Cert3920_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3920 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3920_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3920.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3920 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3920 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3920 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3920 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3920 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3920 lpqOrder10Cert3920_semantic_valid) s

theorem lpqOrder10Cert3920_real_primal_bound (x : Fin lpqOrder10Cert3920.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3920 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3920 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3920 lpqOrder10Cert3920_valid x h

def lpqOrder10Cert3921 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11301,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 7, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(2, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3921_valid : lpqSparseCertificateCheck lpqOrder10Cert3921 = true := by
  decide +kernel

theorem lpqOrder10Cert3921_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3921 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3921_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3921.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3921 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3921 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3921 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3921 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3921 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3921 lpqOrder10Cert3921_semantic_valid) s

theorem lpqOrder10Cert3921_real_primal_bound (x : Fin lpqOrder10Cert3921.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3921 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3921 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3921 lpqOrder10Cert3921_valid x h

def lpqOrder10Cert3922 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11302,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 8, 7, 8, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 1, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 2, 5, 7, 8, 7, 8, 1, 0, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 5, 9, 9, 7, 9, 1, 2, 1, 1, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3922_valid : lpqSparseCertificateCheck lpqOrder10Cert3922 = true := by
  decide +kernel

theorem lpqOrder10Cert3922_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3922 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3922_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3922.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3922 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3922 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3922 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3922 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3922 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3922 lpqOrder10Cert3922_semantic_valid) s

theorem lpqOrder10Cert3922_real_primal_bound (x : Fin lpqOrder10Cert3922.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3922 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3922 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3922 lpqOrder10Cert3922_valid x h

def lpqOrder10Cert3923 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11303,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 4, 1, 3, 1, 3, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 0, 2, 0, 7, 7, 6, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 9, 6, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3923_valid : lpqSparseCertificateCheck lpqOrder10Cert3923 = true := by
  decide +kernel

theorem lpqOrder10Cert3923_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3923 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3923_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3923.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3923 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3923 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3923 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3923 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3923 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3923 lpqOrder10Cert3923_semantic_valid) s

theorem lpqOrder10Cert3923_real_primal_bound (x : Fin lpqOrder10Cert3923.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3923 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3923 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3923 lpqOrder10Cert3923_valid x h

def lpqOrder10Cert3924 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11315,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 3, 1, 0, 5, 1, 8, 8, 8, 1, 0, 3, 1, 1, 6, 8, 2, 8, 8, 0, 2, 3, 2, 0, 9, 8, 8, 3, 7, 1, 2, 3, 3, 3, 9, 8, 8, 7, 4, 1, 2, 4, 4, 3, 5, 5, 6, 9, 8, 5, 0, 3, 1, 0, 6, 5, 6, 9, 8, 0, 6, 3, 2, 0, 9, 8, 8, 7, 7, 1, 2, 7, 3, 3, 5, 8, 8, 8, 8, 1, 2, 3, 8, 1, 9, 9, 6, 9, 8, 0, 0, 3, 1, 9],
  demands := [(0, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3924_valid : lpqSparseCertificateCheck lpqOrder10Cert3924 = true := by
  decide +kernel

theorem lpqOrder10Cert3924_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3924 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3924_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3924.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3924 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3924 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3924 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3924 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3924 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3924 lpqOrder10Cert3924_semantic_valid) s

theorem lpqOrder10Cert3924_real_primal_bound (x : Fin lpqOrder10Cert3924.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3924 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3924 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3924 lpqOrder10Cert3924_valid x h

def lpqOrder10Cert3925 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11316,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 2, 1, 3, 3, 1, 3, 2, 4, 0, 2, 4, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 0, 0, 5, 1, 6, 8, 8, 1, 0, 3, 1, 0, 6, 5, 2, 9, 8, 0, 2, 3, 0, 2, 8, 8, 9, 3, 7, 0, 0, 3, 3, 3, 8, 8, 9, 7, 4, 0, 0, 4, 4, 3, 5, 5, 6, 8, 8, 5, 0, 3, 0, 0, 6, 5, 6, 8, 8, 0, 6, 3, 0, 0, 8, 8, 9, 7, 7, 0, 0, 7, 3, 3, 8, 8, 6, 8, 8, 0, 0, 3, 8, 0, 9, 5, 9, 9, 8, 0, 0, 3, 0, 9],
  demands := [(1, 2), (2, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(205, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3925_valid : lpqSparseCertificateCheck lpqOrder10Cert3925 = true := by
  decide +kernel

theorem lpqOrder10Cert3925_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3925 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3925_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3925.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3925 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3925 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3925 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3925 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3925 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3925 lpqOrder10Cert3925_semantic_valid) s

theorem lpqOrder10Cert3925_real_primal_bound (x : Fin lpqOrder10Cert3925.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3925 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3925 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3925 lpqOrder10Cert3925_valid x h

def lpqOrder10Cert3926 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11318,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 4, 5, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 1, 1, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 6, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3926_valid : lpqSparseCertificateCheck lpqOrder10Cert3926 = true := by
  decide +kernel

theorem lpqOrder10Cert3926_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3926 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3926_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3926.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3926 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3926 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3926 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3926 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3926 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3926 lpqOrder10Cert3926_semantic_valid) s

theorem lpqOrder10Cert3926_real_primal_bound (x : Fin lpqOrder10Cert3926.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3926 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3926 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3926 lpqOrder10Cert3926_valid x h

def lpqOrder10Cert3927 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11319,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 1, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 1, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 6, 7, 8, 0, 1, 7, 1, 1, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3927_valid : lpqSparseCertificateCheck lpqOrder10Cert3927 = true := by
  decide +kernel

theorem lpqOrder10Cert3927_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3927 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3927_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3927.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3927 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3927 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3927 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3927 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3927 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3927 lpqOrder10Cert3927_semantic_valid) s

theorem lpqOrder10Cert3927_real_primal_bound (x : Fin lpqOrder10Cert3927.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3927 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3927 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3927 lpqOrder10Cert3927_valid x h

def lpqOrder10Cert3928 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11320,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 0, 0, 5, 1, 8, 8, 8, 1, 0, 3, 1, 1, 6, 8, 2, 8, 8, 0, 2, 3, 2, 0, 8, 8, 8, 3, 7, 0, 0, 3, 3, 3, 8, 8, 8, 7, 4, 0, 0, 4, 4, 3, 5, 5, 6, 8, 8, 5, 0, 3, 0, 0, 6, 5, 6, 8, 8, 0, 6, 3, 0, 0, 8, 8, 8, 7, 7, 0, 0, 7, 3, 3, 8, 8, 8, 8, 8, 0, 0, 3, 8, 0, 9, 9, 6, 9, 8, 0, 0, 3, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3928_valid : lpqSparseCertificateCheck lpqOrder10Cert3928 = true := by
  decide +kernel

theorem lpqOrder10Cert3928_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3928 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3928_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3928.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3928 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3928 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3928 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3928 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3928 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3928 lpqOrder10Cert3928_semantic_valid) s

theorem lpqOrder10Cert3928_real_primal_bound (x : Fin lpqOrder10Cert3928.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3928 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3928 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3928 lpqOrder10Cert3928_valid x h

def lpqOrder10Cert3929 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11321,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 4, 1, 3, 1, 3, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 0, 2, 0, 7, 7, 6, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 9, 9, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3929_valid : lpqSparseCertificateCheck lpqOrder10Cert3929 = true := by
  decide +kernel

theorem lpqOrder10Cert3929_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3929 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3929_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3929.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3929 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3929 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3929 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3929 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3929 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3929 lpqOrder10Cert3929_semantic_valid) s

theorem lpqOrder10Cert3929_real_primal_bound (x : Fin lpqOrder10Cert3929.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3929 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3929 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3929 lpqOrder10Cert3929_valid x h

def lpqOrder10Cert3930 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11324,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 0, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 7, 7, 6, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 4, 9, 5, 6, 6, 9, 0, 0, 0, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3930_valid : lpqSparseCertificateCheck lpqOrder10Cert3930 = true := by
  decide +kernel

theorem lpqOrder10Cert3930_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3930 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3930_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3930.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3930 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3930 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3930 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3930 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3930 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3930 lpqOrder10Cert3930_semantic_valid) s

theorem lpqOrder10Cert3930_real_primal_bound (x : Fin lpqOrder10Cert3930.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3930 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3930 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3930 lpqOrder10Cert3930_valid x h

def lpqOrder10Cert3931 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11325,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 5, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 6, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 6, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3931_valid : lpqSparseCertificateCheck lpqOrder10Cert3931 = true := by
  decide +kernel

theorem lpqOrder10Cert3931_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3931 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3931_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3931.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3931 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3931 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3931 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3931 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3931 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3931 lpqOrder10Cert3931_semantic_valid) s

theorem lpqOrder10Cert3931_real_primal_bound (x : Fin lpqOrder10Cert3931.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3931 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3931 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3931 lpqOrder10Cert3931_valid x h

def lpqOrder10Cert3932 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11371,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 0, 2, 2, 7, 7, 6, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3932_valid : lpqSparseCertificateCheck lpqOrder10Cert3932 = true := by
  decide +kernel

theorem lpqOrder10Cert3932_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3932 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3932_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3932.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3932 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3932 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3932 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3932 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3932 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3932 lpqOrder10Cert3932_semantic_valid) s

theorem lpqOrder10Cert3932_real_primal_bound (x : Fin lpqOrder10Cert3932.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3932 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3932 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3932 lpqOrder10Cert3932_valid x h

def lpqOrder10Cert3933 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11377,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 0, 5, 1, 6, 7, 7, 1, 0, 1, 1, 0, 6, 5, 2, 9, 9, 0, 2, 3, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 9, 7, 9, 7, 4, 1, 0, 4, 1, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 0, 6, 5, 6, 8, 9, 0, 6, 1, 0, 0, 5, 7, 9, 7, 7, 1, 0, 7, 1, 3, 8, 8, 6, 8, 9, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3933_valid : lpqSparseCertificateCheck lpqOrder10Cert3933 = true := by
  decide +kernel

theorem lpqOrder10Cert3933_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3933 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3933_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3933.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3933 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3933 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3933 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3933 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3933 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3933 lpqOrder10Cert3933_semantic_valid) s

theorem lpqOrder10Cert3933_real_primal_bound (x : Fin lpqOrder10Cert3933.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3933 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3933 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3933 lpqOrder10Cert3933_valid x h

def lpqOrder10Cert3934 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11378,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 0, 1, 5, 1, 8, 7, 8, 1, 0, 1, 1, 1, 6, 8, 2, 9, 8, 0, 2, 1, 2, 2, 5, 7, 9, 3, 9, 1, 2, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 0, 1, 6, 5, 6, 9, 8, 0, 6, 1, 0, 2, 5, 7, 8, 7, 8, 1, 0, 7, 1, 1, 8, 8, 8, 7, 8, 0, 0, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3934_valid : lpqSparseCertificateCheck lpqOrder10Cert3934 = true := by
  decide +kernel

theorem lpqOrder10Cert3934_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3934 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3934_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3934.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3934 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3934 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3934 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3934 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3934 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3934 lpqOrder10Cert3934_semantic_valid) s

theorem lpqOrder10Cert3934_real_primal_bound (x : Fin lpqOrder10Cert3934.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3934 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3934 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3934 lpqOrder10Cert3934_valid x h

def lpqOrder10Cert3935 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11379,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 9, 0, 2, 2, 1, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3935_valid : lpqSparseCertificateCheck lpqOrder10Cert3935 = true := by
  decide +kernel

theorem lpqOrder10Cert3935_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3935 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3935_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3935.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3935 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3935 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3935 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3935 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3935 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3935 lpqOrder10Cert3935_semantic_valid) s

theorem lpqOrder10Cert3935_real_primal_bound (x : Fin lpqOrder10Cert3935.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3935 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3935 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3935 lpqOrder10Cert3935_valid x h

end Erdos23
