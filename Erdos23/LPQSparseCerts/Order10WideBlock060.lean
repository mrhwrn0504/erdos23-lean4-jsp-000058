module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2880 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8086,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (7, 8), (8, 9)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 4, 1, 2, 1, 3, 0, 2, 3, 3, 2, 1, 2, 1, 2, 3, 2, 0, 3, 3, 2, 1, 2, 1, 2, 2, 3, 3, 0, 2, 3, 4, 1, 2, 1, 2, 3, 3, 2, 0, 3, 4, 1, 2, 1, 1, 2, 2, 3, 3, 0, 3, 2, 1, 2, 4, 1, 1, 4, 4, 3, 0, 3, 2, 3, 1, 2, 2, 1, 1, 2, 3, 0, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 0, 1, 1, 2, 2, 1, 1, 2, 3, 2, 1, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 5, 0, 5, 1, 6, 7, 7, 8, 1, 8, 1, 8, 5, 6, 2, 7, 7, 8, 2, 8, 2, 8, 7, 8, 8, 3, 7, 0, 1, 3, 7, 3, 7, 8, 8, 7, 4, 0, 1, 4, 7, 4, 5, 8, 8, 7, 7, 5, 1, 0, 5, 0, 5, 6, 6, 7, 7, 8, 6, 8, 1, 8, 7, 8, 8, 7, 7, 0, 1, 7, 7, 0, 5, 8, 8, 7, 7, 8, 1, 8, 8, 8, 9, 8, 8, 9, 9, 0, 1, 0, 9, 9],
  demands := [(0, 6), (3, 6), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2880_valid : lpqSparseCertificateCheck lpqOrder10Cert2880 = true := by
  decide +kernel

theorem lpqOrder10Cert2880_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2880 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2880_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2880.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2880 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2880 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2880 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2880 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2880 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2880 lpqOrder10Cert2880_semantic_valid) s

theorem lpqOrder10Cert2880_real_primal_bound (x : Fin lpqOrder10Cert2880.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2880 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2880 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2880 lpqOrder10Cert2880_valid x h

def lpqOrder10Cert2881 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8087,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 2, 2, 1, 3, 1, 1, 2, 4, 0, 2, 4, 4, 3, 1, 3, 3, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 4, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 1, 1, 7, 6, 2, 7, 8, 8, 0, 2, 0, 0, 7, 6, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 7, 7, 4, 8, 0, 0, 4, 4, 8, 8, 7, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2881_valid : lpqSparseCertificateCheck lpqOrder10Cert2881 = true := by
  decide +kernel

theorem lpqOrder10Cert2881_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2881 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2881_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2881.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2881 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2881 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2881 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2881 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2881 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2881 lpqOrder10Cert2881_semantic_valid) s

theorem lpqOrder10Cert2881_real_primal_bound (x : Fin lpqOrder10Cert2881.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2881 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2881 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2881 lpqOrder10Cert2881_valid x h

def lpqOrder10Cert2882 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8088,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 7, 7, 0, 1, 0, 0, 0, 8, 1, 6, 8, 8, 0, 1, 0, 1, 1, 9, 6, 2, 9, 9, 0, 2, 0, 1, 2, 7, 8, 9, 3, 7, 0, 1, 3, 3, 3, 7, 8, 9, 7, 4, 0, 1, 4, 4, 4, 5, 8, 9, 7, 7, 5, 1, 0, 0, 0, 8, 6, 6, 8, 8, 0, 6, 0, 1, 1, 7, 8, 9, 7, 7, 0, 1, 7, 0, 0, 8, 8, 9, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2882_valid : lpqSparseCertificateCheck lpqOrder10Cert2882 = true := by
  decide +kernel

theorem lpqOrder10Cert2882_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2882 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2882_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2882.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2882 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2882 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2882 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2882 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2882 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2882 lpqOrder10Cert2882_semantic_valid) s

theorem lpqOrder10Cert2882_real_primal_bound (x : Fin lpqOrder10Cert2882.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2882 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2882 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2882 lpqOrder10Cert2882_valid x h

def lpqOrder10Cert2883 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8091,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 0, 3, 8, 1, 6, 8, 9, 0, 1, 0, 1, 1, 8, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 9, 9, 7, 4, 0, 1, 4, 0, 4, 5, 8, 8, 7, 7, 5, 1, 0, 0, 3, 8, 6, 6, 8, 9, 0, 6, 0, 1, 1, 7, 8, 8, 7, 7, 0, 1, 7, 0, 3, 8, 8, 8, 8, 7, 0, 1, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 3, 1, 9],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2883_valid : lpqSparseCertificateCheck lpqOrder10Cert2883 = true := by
  decide +kernel

theorem lpqOrder10Cert2883_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2883 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2883_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2883.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2883 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2883 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2883 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2883 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2883 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2883 lpqOrder10Cert2883_semantic_valid) s

theorem lpqOrder10Cert2883_real_primal_bound (x : Fin lpqOrder10Cert2883.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2883 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2883 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2883 lpqOrder10Cert2883_valid x h

def lpqOrder10Cert2884 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8092,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 9, 7, 7, 0, 1, 0, 0, 3, 8, 1, 6, 8, 8, 0, 1, 0, 1, 1, 8, 6, 2, 9, 9, 0, 2, 3, 1, 2, 7, 8, 9, 3, 7, 0, 1, 3, 3, 3, 7, 8, 9, 7, 4, 0, 1, 4, 4, 4, 5, 8, 9, 7, 7, 5, 1, 0, 0, 3, 8, 6, 6, 8, 8, 0, 6, 0, 1, 1, 7, 8, 9, 7, 7, 0, 1, 7, 0, 3, 8, 8, 6, 8, 8, 0, 1, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 2), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2884_valid : lpqSparseCertificateCheck lpqOrder10Cert2884 = true := by
  decide +kernel

theorem lpqOrder10Cert2884_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2884 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2884_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2884.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2884 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2884 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2884 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2884 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2884 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2884 lpqOrder10Cert2884_semantic_valid) s

theorem lpqOrder10Cert2884_real_primal_bound (x : Fin lpqOrder10Cert2884.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2884 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2884 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2884 lpqOrder10Cert2884_valid x h

def lpqOrder10Cert2885 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8093,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 5, 3, 3, 0, 6, 2, 4, 4, 5, 1, 1, 3, 3, 6, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 3, 3, 7, 1, 6, 8, 8, 0, 1, 3, 1, 1, 7, 6, 2, 8, 8, 0, 2, 3, 2, 2, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 7, 7, 5, 1, 0, 3, 3, 7, 6, 6, 8, 8, 0, 6, 3, 1, 1, 7, 8, 8, 7, 7, 0, 1, 7, 3, 3, 7, 8, 8, 8, 8, 0, 1, 3, 8, 1, 7, 9, 9, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2885_valid : lpqSparseCertificateCheck lpqOrder10Cert2885 = true := by
  decide +kernel

theorem lpqOrder10Cert2885_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2885 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2885_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2885.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2885 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2885 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2885 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2885 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2885 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2885 lpqOrder10Cert2885_semantic_valid) s

theorem lpqOrder10Cert2885_real_primal_bound (x : Fin lpqOrder10Cert2885.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2885 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2885 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2885 lpqOrder10Cert2885_valid x h

def lpqOrder10Cert2886 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8094,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 7, 0, 1, 0, 3, 0, 9, 1, 6, 8, 8, 0, 1, 3, 1, 1, 9, 6, 2, 8, 8, 0, 2, 3, 2, 2, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 9, 9, 7, 7, 5, 1, 0, 3, 0, 9, 6, 6, 8, 8, 0, 6, 3, 1, 1, 7, 9, 9, 7, 7, 0, 1, 7, 3, 0, 9, 8, 8, 8, 8, 0, 1, 3, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2886_valid : lpqSparseCertificateCheck lpqOrder10Cert2886 = true := by
  decide +kernel

theorem lpqOrder10Cert2886_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2886 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2886_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2886.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2886 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2886 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2886 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2886 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2886 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2886 lpqOrder10Cert2886_semantic_valid) s

theorem lpqOrder10Cert2886_real_primal_bound (x : Fin lpqOrder10Cert2886.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2886 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2886 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2886 lpqOrder10Cert2886_valid x h

def lpqOrder10Cert2887 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8100,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 0, 0, 8, 1, 6, 8, 8, 0, 1, 0, 1, 1, 8, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 7, 7, 5, 1, 0, 0, 0, 8, 6, 6, 8, 8, 0, 6, 0, 1, 1, 7, 8, 8, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2887_valid : lpqSparseCertificateCheck lpqOrder10Cert2887 = true := by
  decide +kernel

theorem lpqOrder10Cert2887_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2887 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2887_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2887.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2887 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2887 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2887 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2887 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2887 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2887 lpqOrder10Cert2887_semantic_valid) s

theorem lpqOrder10Cert2887_real_primal_bound (x : Fin lpqOrder10Cert2887.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2887 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2887 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2887 lpqOrder10Cert2887_valid x h

def lpqOrder10Cert2888 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8106,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (5, 7)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 1, 2, 2, 0, 4, 6, 6, 1, 5, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 4, 4, 6, 2, 0, 2, 5, 1, 5, 3, 4, 4, 6, 2, 2, 0, 5, 1, 5, 3, 1, 1, 1, 3, 5, 5, 0, 4, 2, 2, 3, 3, 5, 1, 1, 1, 4, 0, 4, 2, 1, 1, 1, 3, 5, 5, 2, 4, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 7, 7, 0, 3, 0, 0, 6, 1, 6, 9, 7, 7, 1, 3, 1, 1, 6, 6, 2, 9, 7, 7, 2, 3, 2, 0, 9, 9, 6, 3, 7, 7, 0, 3, 0, 3, 9, 9, 6, 7, 4, 7, 0, 4, 0, 3, 9, 9, 6, 7, 7, 5, 0, 5, 0, 3, 6, 6, 6, 9, 7, 7, 6, 3, 0, 0, 9, 9, 6, 7, 7, 7, 0, 7, 0, 3, 8, 8, 8, 9, 7, 7, 0, 3, 8, 0, 9, 9, 6, 9, 7, 7, 0, 3, 0, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(92, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2888_valid : lpqSparseCertificateCheck lpqOrder10Cert2888 = true := by
  decide +kernel

theorem lpqOrder10Cert2888_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2888 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2888_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2888.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2888 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2888 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2888 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2888 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2888 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2888 lpqOrder10Cert2888_semantic_valid) s

theorem lpqOrder10Cert2888_real_primal_bound (x : Fin lpqOrder10Cert2888.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2888 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2888 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2888 lpqOrder10Cert2888_valid x h

def lpqOrder10Cert2889 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8110,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 9, 0, 0, 2, 0, 1, 6, 1, 8, 9, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 0, 2, 2, 3, 8, 9, 7, 3, 7, 0, 1, 3, 2, 3, 8, 9, 7, 7, 4, 0, 1, 4, 2, 4, 5, 6, 8, 9, 9, 5, 0, 2, 0, 1, 6, 6, 8, 9, 9, 0, 6, 2, 0, 1, 8, 8, 7, 7, 7, 0, 0, 7, 2, 3, 8, 8, 8, 9, 9, 0, 0, 2, 8, 1, 6, 9, 8, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 3), (0, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2889_valid : lpqSparseCertificateCheck lpqOrder10Cert2889 = true := by
  decide +kernel

theorem lpqOrder10Cert2889_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2889 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2889_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2889.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2889 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2889 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2889 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2889 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2889 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2889 lpqOrder10Cert2889_semantic_valid) s

theorem lpqOrder10Cert2889_real_primal_bound (x : Fin lpqOrder10Cert2889.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2889 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2889 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2889 lpqOrder10Cert2889_valid x h

def lpqOrder10Cert2890 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8111,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 4, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 1, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 3, 4, 2, 2, 1, 1, 3, 1, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 7, 7, 9, 9, 0, 1, 0, 3, 5, 7, 1, 6, 8, 8, 0, 1, 1, 6, 3, 7, 6, 2, 8, 8, 0, 2, 2, 6, 3, 5, 6, 6, 3, 8, 9, 8, 1, 3, 3, 5, 6, 6, 8, 4, 9, 8, 1, 4, 4, 5, 7, 7, 9, 9, 5, 1, 0, 3, 5, 7, 6, 6, 8, 8, 0, 6, 1, 6, 3, 7, 7, 7, 9, 9, 0, 1, 7, 6, 5, 5, 6, 6, 8, 8, 9, 8, 1, 8, 3, 5, 6, 6, 9, 9, 9, 8, 0, 3, 9],
  demands := [(0, 8), (1, 9), (2, 9), (3, 7), (4, 7), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2890_valid : lpqSparseCertificateCheck lpqOrder10Cert2890 = true := by
  decide +kernel

theorem lpqOrder10Cert2890_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2890 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2890_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2890.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2890 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2890 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2890 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2890 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2890 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2890 lpqOrder10Cert2890_semantic_valid) s

theorem lpqOrder10Cert2890_real_primal_bound (x : Fin lpqOrder10Cert2890.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2890 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2890 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2890 lpqOrder10Cert2890_valid x h

def lpqOrder10Cert2891 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8112,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 3, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 6, 8, 8, 8, 1, 1, 6, 3, 7, 6, 2, 8, 8, 8, 2, 2, 6, 3, 5, 6, 6, 3, 8, 8, 8, 0, 3, 3, 5, 6, 6, 8, 4, 8, 8, 0, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 6, 8, 8, 8, 6, 1, 6, 3, 7, 7, 7, 8, 8, 0, 1, 7, 5, 5, 5, 6, 6, 8, 8, 8, 8, 0, 8, 3, 5, 6, 6, 9, 9, 9, 8, 0, 3, 9],
  demands := [(1, 9), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2891_valid : lpqSparseCertificateCheck lpqOrder10Cert2891 = true := by
  decide +kernel

theorem lpqOrder10Cert2891_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2891 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2891_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2891.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2891 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2891 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2891 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2891 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2891 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2891 lpqOrder10Cert2891_semantic_valid) s

theorem lpqOrder10Cert2891_real_primal_bound (x : Fin lpqOrder10Cert2891.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2891 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2891 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2891 lpqOrder10Cert2891_valid x h

def lpqOrder10Cert2892 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8115,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 3, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 9, 8, 8, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 2, 0, 0, 8, 9, 6, 3, 8, 8, 0, 0, 3, 3, 8, 6, 6, 8, 4, 8, 0, 0, 4, 0, 8, 6, 6, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2892_valid : lpqSparseCertificateCheck lpqOrder10Cert2892 = true := by
  decide +kernel

theorem lpqOrder10Cert2892_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2892 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2892_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2892.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2892 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2892 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2892 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2892 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2892 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2892 lpqOrder10Cert2892_semantic_valid) s

theorem lpqOrder10Cert2892_real_primal_bound (x : Fin lpqOrder10Cert2892.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2892 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2892 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2892 lpqOrder10Cert2892_valid x h

def lpqOrder10Cert2893 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8116,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (8, 9)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 4, 1, 2, 1, 3, 0, 2, 3, 3, 2, 1, 4, 1, 2, 3, 2, 0, 3, 3, 2, 1, 4, 1, 2, 2, 3, 3, 0, 2, 3, 4, 1, 2, 1, 2, 3, 3, 2, 0, 3, 4, 1, 2, 1, 1, 2, 2, 3, 3, 0, 3, 2, 1, 2, 4, 1, 1, 4, 4, 3, 0, 5, 2, 3, 1, 4, 4, 1, 1, 2, 5, 0, 3, 2, 2, 1, 1, 2, 2, 1, 2, 3, 0, 1, 1, 2, 2, 1, 1, 2, 3, 2, 1, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 5, 0, 5, 1, 6, 9, 9, 8, 1, 0, 1, 8, 5, 6, 2, 9, 9, 8, 2, 0, 2, 8, 7, 8, 8, 3, 7, 0, 1, 3, 9, 3, 7, 8, 8, 7, 4, 0, 1, 4, 9, 4, 5, 8, 8, 7, 7, 5, 1, 0, 5, 0, 5, 6, 6, 9, 9, 8, 6, 0, 1, 8, 7, 8, 8, 7, 7, 0, 1, 7, 5, 0, 5, 8, 8, 9, 9, 8, 1, 0, 8, 8, 9, 8, 8, 9, 9, 0, 1, 0, 9, 9],
  demands := [(0, 6), (1, 7), (2, 7), (3, 6), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2893_valid : lpqSparseCertificateCheck lpqOrder10Cert2893 = true := by
  decide +kernel

theorem lpqOrder10Cert2893_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2893 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2893_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2893.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2893 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2893 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2893 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2893 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2893 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2893 lpqOrder10Cert2893_semantic_valid) s

theorem lpqOrder10Cert2893_real_primal_bound (x : Fin lpqOrder10Cert2893.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2893 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2893 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2893 lpqOrder10Cert2893_valid x h

def lpqOrder10Cert2894 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8117,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 1, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 0, 2, 2, 1, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 1, 1, 6, 6, 7, 8, 8, 0, 6, 0, 1, 1, 7, 7, 7, 8, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 7, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2894_valid : lpqSparseCertificateCheck lpqOrder10Cert2894 = true := by
  decide +kernel

theorem lpqOrder10Cert2894_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2894 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2894_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2894.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2894 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2894 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2894 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2894 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2894 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2894 lpqOrder10Cert2894_semantic_valid) s

theorem lpqOrder10Cert2894_real_primal_bound (x : Fin lpqOrder10Cert2894.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2894 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2894 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2894 lpqOrder10Cert2894_valid x h

def lpqOrder10Cert2895 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8118,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 4, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 3, 4, 2, 2, 1, 1, 3, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 7, 7, 9, 9, 0, 9, 0, 3, 5, 7, 1, 6, 8, 8, 9, 1, 1, 6, 6, 7, 6, 2, 8, 8, 9, 2, 2, 6, 6, 5, 6, 6, 3, 8, 9, 8, 1, 3, 3, 5, 6, 6, 8, 4, 9, 8, 1, 4, 4, 5, 7, 7, 9, 9, 5, 9, 0, 3, 5, 7, 6, 6, 8, 8, 9, 6, 1, 6, 6, 7, 7, 7, 9, 9, 0, 1, 7, 6, 5, 5, 6, 6, 8, 8, 9, 8, 1, 8, 3, 5, 6, 6, 9, 9, 9, 9, 0, 3, 9],
  demands := [(0, 8), (3, 7), (4, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2895_valid : lpqSparseCertificateCheck lpqOrder10Cert2895 = true := by
  decide +kernel

theorem lpqOrder10Cert2895_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2895 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2895_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2895.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2895 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2895 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2895 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2895 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2895 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2895 lpqOrder10Cert2895_semantic_valid) s

theorem lpqOrder10Cert2895_real_primal_bound (x : Fin lpqOrder10Cert2895.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2895 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2895 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2895 lpqOrder10Cert2895_valid x h

def lpqOrder10Cert2896 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8119,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 6, 8, 8, 8, 1, 1, 6, 3, 7, 6, 2, 8, 8, 8, 2, 2, 6, 3, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 6, 8, 8, 8, 6, 1, 6, 3, 7, 7, 7, 8, 8, 0, 1, 7, 7, 5, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 5, 6, 6, 9, 9, 9, 8, 8, 3, 9],
  demands := [(1, 9), (2, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2896_valid : lpqSparseCertificateCheck lpqOrder10Cert2896 = true := by
  decide +kernel

theorem lpqOrder10Cert2896_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2896 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2896_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2896.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2896 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2896 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2896 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2896 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2896 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2896 lpqOrder10Cert2896_semantic_valid) s

theorem lpqOrder10Cert2896_real_primal_bound (x : Fin lpqOrder10Cert2896.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2896 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2896 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2896 lpqOrder10Cert2896_valid x h

def lpqOrder10Cert2897 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8173,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 0, 0, 0, 6, 1, 6, 8, 9, 9, 1, 1, 1, 1, 6, 6, 2, 8, 9, 9, 2, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 6, 8, 4, 9, 0, 0, 0, 4, 9, 9, 6, 8, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 6, 8, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2897_valid : lpqSparseCertificateCheck lpqOrder10Cert2897 = true := by
  decide +kernel

theorem lpqOrder10Cert2897_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2897 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2897_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2897.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2897 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2897 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2897 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2897 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2897 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2897 lpqOrder10Cert2897_semantic_valid) s

theorem lpqOrder10Cert2897_real_primal_bound (x : Fin lpqOrder10Cert2897.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2897 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2897 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2897 lpqOrder10Cert2897_valid x h

def lpqOrder10Cert2898 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8174,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 6, 8, 8, 8, 1, 1, 6, 7, 7, 6, 2, 8, 8, 8, 2, 2, 6, 7, 5, 6, 6, 3, 8, 8, 8, 9, 3, 3, 5, 6, 6, 8, 4, 8, 8, 9, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 6, 8, 8, 8, 6, 1, 6, 7, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 6, 8, 8, 8, 8, 9, 8, 3, 5, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2898_valid : lpqSparseCertificateCheck lpqOrder10Cert2898 = true := by
  decide +kernel

theorem lpqOrder10Cert2898_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2898 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2898_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2898.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2898 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2898 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2898 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2898 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2898 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2898 lpqOrder10Cert2898_semantic_valid) s

theorem lpqOrder10Cert2898_real_primal_bound (x : Fin lpqOrder10Cert2898.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2898 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2898 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2898 lpqOrder10Cert2898_valid x h

def lpqOrder10Cert2899 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8182,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 6, 8, 8, 8, 1, 1, 6, 7, 7, 6, 2, 8, 8, 8, 2, 2, 6, 7, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 6, 8, 8, 8, 6, 1, 6, 7, 7, 7, 7, 8, 8, 0, 1, 7, 7, 7, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 5, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2899_valid : lpqSparseCertificateCheck lpqOrder10Cert2899 = true := by
  decide +kernel

theorem lpqOrder10Cert2899_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2899 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2899_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2899.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2899 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2899 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2899 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2899 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2899 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2899 lpqOrder10Cert2899_semantic_valid) s

theorem lpqOrder10Cert2899_real_primal_bound (x : Fin lpqOrder10Cert2899.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2899 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2899 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2899 lpqOrder10Cert2899_valid x h

def lpqOrder10Cert2900 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8183,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 1, 6, 1, 7, 7, 9, 0, 1, 1, 1, 1, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 3, 1, 6, 9, 9, 7, 4, 0, 1, 1, 1, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 1, 6, 6, 8, 8, 9, 0, 6, 1, 0, 1, 6, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 1, 6, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (3, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2900_valid : lpqSparseCertificateCheck lpqOrder10Cert2900 = true := by
  decide +kernel

theorem lpqOrder10Cert2900_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2900 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2900_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2900.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2900 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2900 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2900 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2900 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2900 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2900 lpqOrder10Cert2900_semantic_valid) s

theorem lpqOrder10Cert2900_real_primal_bound (x : Fin lpqOrder10Cert2900.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2900 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2900 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2900 lpqOrder10Cert2900_valid x h

def lpqOrder10Cert2901 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8184,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 6, 8, 8, 0, 1, 1, 1, 2, 7, 6, 2, 9, 9, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 6, 8, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 7, 6, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2901_valid : lpqSparseCertificateCheck lpqOrder10Cert2901 = true := by
  decide +kernel

theorem lpqOrder10Cert2901_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2901 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2901_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2901.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2901 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2901 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2901 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2901 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2901 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2901 lpqOrder10Cert2901_semantic_valid) s

theorem lpqOrder10Cert2901_real_primal_bound (x : Fin lpqOrder10Cert2901.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2901 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2901 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2901 lpqOrder10Cert2901_valid x h

def lpqOrder10Cert2902 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8185,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 2, 1, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2902_valid : lpqSparseCertificateCheck lpqOrder10Cert2902 = true := by
  decide +kernel

theorem lpqOrder10Cert2902_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2902 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2902_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2902.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2902 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2902 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2902 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2902 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2902 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2902 lpqOrder10Cert2902_semantic_valid) s

theorem lpqOrder10Cert2902_real_primal_bound (x : Fin lpqOrder10Cert2902.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2902 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2902 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2902 lpqOrder10Cert2902_valid x h

def lpqOrder10Cert2903 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8193,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 6, 9, 7, 4, 9, 0, 0, 0, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 6, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2903_valid : lpqSparseCertificateCheck lpqOrder10Cert2903 = true := by
  decide +kernel

theorem lpqOrder10Cert2903_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2903 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2903_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2903.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2903 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2903 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2903 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2903 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2903 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2903 lpqOrder10Cert2903_semantic_valid) s

theorem lpqOrder10Cert2903_real_primal_bound (x : Fin lpqOrder10Cert2903.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2903 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2903 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2903 lpqOrder10Cert2903_valid x h

def lpqOrder10Cert2904 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8194,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 1, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 1, 7, 7, 8, 3, 9, 0, 1, 3, 3, 3, 7, 9, 6, 9, 4, 0, 1, 1, 1, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 1, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 8, 7, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2904_valid : lpqSparseCertificateCheck lpqOrder10Cert2904 = true := by
  decide +kernel

theorem lpqOrder10Cert2904_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2904 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2904_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2904.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2904 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2904 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2904 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2904 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2904 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2904 lpqOrder10Cert2904_semantic_valid) s

theorem lpqOrder10Cert2904_real_primal_bound (x : Fin lpqOrder10Cert2904.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2904 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2904 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2904 lpqOrder10Cert2904_valid x h

def lpqOrder10Cert2905 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8195,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 1, 3, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 1, 1, 1, 7, 7, 6, 3, 8, 0, 1, 3, 3, 3, 8, 8, 6, 8, 4, 0, 1, 0, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 6, 7, 8, 0, 1, 7, 0, 1, 8, 8, 6, 8, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2905_valid : lpqSparseCertificateCheck lpqOrder10Cert2905 = true := by
  decide +kernel

theorem lpqOrder10Cert2905_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2905 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2905_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2905.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2905 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2905 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2905 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2905 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2905 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2905 lpqOrder10Cert2905_semantic_valid) s

theorem lpqOrder10Cert2905_real_primal_bound (x : Fin lpqOrder10Cert2905.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2905 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2905 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2905 lpqOrder10Cert2905_valid x h

def lpqOrder10Cert2906 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8196,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 2, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 9, 0, 6, 1, 2, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 7, 8, 8, 8, 0, 2, 0, 8, 3, 7, 9, 6, 9, 9, 0, 1, 1, 3, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2906_valid : lpqSparseCertificateCheck lpqOrder10Cert2906 = true := by
  decide +kernel

theorem lpqOrder10Cert2906_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2906 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2906_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2906.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2906 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2906 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2906 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2906 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2906 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2906 lpqOrder10Cert2906_semantic_valid) s

theorem lpqOrder10Cert2906_real_primal_bound (x : Fin lpqOrder10Cert2906.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2906 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2906 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2906 lpqOrder10Cert2906_valid x h

def lpqOrder10Cert2907 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8197,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2907_valid : lpqSparseCertificateCheck lpqOrder10Cert2907 = true := by
  decide +kernel

theorem lpqOrder10Cert2907_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2907 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2907_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2907.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2907 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2907 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2907 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2907 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2907 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2907 lpqOrder10Cert2907_semantic_valid) s

theorem lpqOrder10Cert2907_real_primal_bound (x : Fin lpqOrder10Cert2907.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2907 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2907 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2907 lpqOrder10Cert2907_valid x h

def lpqOrder10Cert2908 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8205,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2908_valid : lpqSparseCertificateCheck lpqOrder10Cert2908 = true := by
  decide +kernel

theorem lpqOrder10Cert2908_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2908 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2908_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2908.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2908 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2908 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2908 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2908 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2908 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2908 lpqOrder10Cert2908_semantic_valid) s

theorem lpqOrder10Cert2908_real_primal_bound (x : Fin lpqOrder10Cert2908.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2908 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2908 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2908 lpqOrder10Cert2908_valid x h

def lpqOrder10Cert2909 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8206,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (4, 9), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 1, 3, 1, 2, 1, 2, 0, 2, 3, 2, 3, 1, 1, 2, 1, 2, 2, 0, 3, 4, 3, 1, 1, 2, 3, 3, 3, 3, 0, 5, 2, 2, 4, 1, 4, 2, 2, 4, 5, 0, 3, 3, 3, 4, 1, 1, 3, 3, 2, 3, 0, 2, 2, 1, 2, 3, 1, 1, 2, 3, 2, 0, 2, 1, 2, 1, 1, 1, 4, 3, 2, 2, 0, 3, 2, 2, 2, 2, 1, 4, 1, 1, 3, 0, 3, 1, 1, 3, 4, 1, 2, 2, 2, 3, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 0, 7, 1, 6, 8, 9, 8, 1, 1, 6, 1, 7, 6, 2, 8, 9, 8, 2, 2, 6, 1, 5, 6, 6, 3, 9, 8, 8, 0, 3, 0, 9, 9, 7, 8, 4, 0, 1, 0, 5, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 0, 7, 6, 6, 8, 9, 8, 6, 1, 6, 1, 7, 7, 7, 8, 9, 0, 1, 7, 5, 0, 5, 6, 6, 8, 9, 8, 8, 0, 8, 0, 9, 9, 7, 8, 9, 0, 1, 0, 5, 9],
  demands := [(2, 4), (3, 7), (3, 9), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2909_valid : lpqSparseCertificateCheck lpqOrder10Cert2909 = true := by
  decide +kernel

theorem lpqOrder10Cert2909_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2909 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2909_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2909.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2909 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2909 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2909 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2909 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2909 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2909 lpqOrder10Cert2909_semantic_valid) s

theorem lpqOrder10Cert2909_real_primal_bound (x : Fin lpqOrder10Cert2909.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2909 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2909 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2909 lpqOrder10Cert2909_valid x h

def lpqOrder10Cert2910 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8207,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 5, 3, 1, 3, 3, 1, 3, 3, 3, 5, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 7, 0, 2, 3, 0, 0, 9, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 7, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 9, 7, 6, 7, 4, 0, 1, 4, 3, 1, 5, 9, 8, 8, 7, 5, 2, 3, 0, 0, 9, 6, 6, 7, 7, 0, 6, 1, 2, 1, 9, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 9, 8, 8, 7, 0, 2, 3, 8, 0, 9, 9, 8, 9, 7, 0, 1, 1, 0, 9],
  demands := [(0, 4), (2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2910_valid : lpqSparseCertificateCheck lpqOrder10Cert2910 = true := by
  decide +kernel

theorem lpqOrder10Cert2910_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2910 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2910_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2910.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2910 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2910 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2910 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2910 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2910 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2910 lpqOrder10Cert2910_semantic_valid) s

theorem lpqOrder10Cert2910_real_primal_bound (x : Fin lpqOrder10Cert2910.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2910 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2910 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2910 lpqOrder10Cert2910_valid x h

def lpqOrder10Cert2911 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8208,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 5, 3, 1, 3, 3, 1, 5, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 2, 3, 0, 2, 8, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 7, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 6, 7, 4, 0, 1, 4, 3, 1, 5, 6, 8, 8, 7, 5, 2, 3, 0, 2, 8, 6, 6, 7, 7, 0, 6, 1, 2, 1, 8, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 6, 8, 8, 7, 0, 2, 3, 8, 2, 8, 9, 9, 9, 7, 0, 1, 1, 2, 9],
  demands := [(0, 1), (0, 4), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2911_valid : lpqSparseCertificateCheck lpqOrder10Cert2911 = true := by
  decide +kernel

theorem lpqOrder10Cert2911_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2911 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2911_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2911.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2911 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2911 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2911 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2911 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2911 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2911 lpqOrder10Cert2911_semantic_valid) s

theorem lpqOrder10Cert2911_real_primal_bound (x : Fin lpqOrder10Cert2911.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2911 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2911 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2911 lpqOrder10Cert2911_valid x h

def lpqOrder10Cert2912 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8209,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 3, 7, 1, 6, 7, 9, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 9, 0, 1, 3, 3, 3, 8, 6, 9, 9, 4, 0, 2, 3, 2, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 3, 7, 6, 6, 7, 9, 0, 6, 1, 1, 2, 7, 7, 8, 7, 9, 0, 1, 7, 0, 3, 8, 8, 8, 8, 9, 0, 1, 0, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2912_valid : lpqSparseCertificateCheck lpqOrder10Cert2912 = true := by
  decide +kernel

theorem lpqOrder10Cert2912_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2912 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2912_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2912.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2912 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2912 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2912 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2912 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2912 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2912 lpqOrder10Cert2912_semantic_valid) s

theorem lpqOrder10Cert2912_real_primal_bound (x : Fin lpqOrder10Cert2912.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2912 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2912 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2912 lpqOrder10Cert2912_valid x h

def lpqOrder10Cert2913 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8210,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 5, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 2, 8, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 1, 8, 7, 9, 7, 4, 0, 1, 4, 3, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 2, 8, 6, 6, 7, 7, 0, 6, 1, 2, 1, 8, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 6, 8, 8, 9, 0, 2, 3, 8, 2, 8, 9, 9, 7, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2913_valid : lpqSparseCertificateCheck lpqOrder10Cert2913 = true := by
  decide +kernel

theorem lpqOrder10Cert2913_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2913 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2913_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2913.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2913 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2913 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2913 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2913 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2913 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2913 lpqOrder10Cert2913_semantic_valid) s

theorem lpqOrder10Cert2913_real_primal_bound (x : Fin lpqOrder10Cert2913.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2913 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2913 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2913 lpqOrder10Cert2913_valid x h

def lpqOrder10Cert2914 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8211,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 7, 7, 9, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 8, 7, 8, 0, 1, 7, 0, 3, 8, 8, 8, 7, 8, 0, 1, 0, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2914_valid : lpqSparseCertificateCheck lpqOrder10Cert2914 = true := by
  decide +kernel

theorem lpqOrder10Cert2914_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2914 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2914_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2914.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2914 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2914 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2914 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2914 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2914 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2914 lpqOrder10Cert2914_semantic_valid) s

theorem lpqOrder10Cert2914_real_primal_bound (x : Fin lpqOrder10Cert2914.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2914 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2914 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2914 lpqOrder10Cert2914_valid x h

def lpqOrder10Cert2915 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8212,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 3, 7, 1, 6, 7, 8, 0, 1, 1, 2, 2, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 7, 8, 8, 4, 0, 2, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 3, 7, 6, 6, 7, 8, 0, 6, 1, 2, 2, 7, 7, 8, 7, 8, 0, 1, 7, 0, 3, 8, 7, 8, 8, 8, 0, 2, 0, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2915_valid : lpqSparseCertificateCheck lpqOrder10Cert2915 = true := by
  decide +kernel

theorem lpqOrder10Cert2915_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2915 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2915_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2915.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2915 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2915 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2915 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2915 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2915 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2915 lpqOrder10Cert2915_semantic_valid) s

theorem lpqOrder10Cert2915_real_primal_bound (x : Fin lpqOrder10Cert2915.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2915 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2915 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2915 lpqOrder10Cert2915_valid x h

def lpqOrder10Cert2916 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8213,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 0, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 7, 6, 2, 9, 9, 0, 2, 1, 1, 2, 7, 7, 9, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 0, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 6, 7, 8, 0, 1, 7, 0, 3, 8, 8, 6, 8, 8, 0, 1, 0, 8, 3, 7, 6, 9, 9, 9, 0, 2, 3, 3, 9],
  demands := [(0, 2), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2916_valid : lpqSparseCertificateCheck lpqOrder10Cert2916 = true := by
  decide +kernel

theorem lpqOrder10Cert2916_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2916 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2916_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2916.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2916 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2916 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2916 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2916 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2916 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2916 lpqOrder10Cert2916_semantic_valid) s

theorem lpqOrder10Cert2916_real_primal_bound (x : Fin lpqOrder10Cert2916.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2916 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2916 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2916 lpqOrder10Cert2916_valid x h

def lpqOrder10Cert2917 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8214,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 1, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 7, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 1, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 6, 7, 8, 0, 1, 7, 1, 3, 7, 8, 8, 8, 8, 0, 1, 1, 8, 2, 7, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2917_valid : lpqSparseCertificateCheck lpqOrder10Cert2917 = true := by
  decide +kernel

theorem lpqOrder10Cert2917_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2917 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2917_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2917.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2917 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2917 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2917 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2917 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2917 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2917 lpqOrder10Cert2917_semantic_valid) s

theorem lpqOrder10Cert2917_real_primal_bound (x : Fin lpqOrder10Cert2917.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2917 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2917 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2917 lpqOrder10Cert2917_valid x h

def lpqOrder10Cert2918 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8215,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 8, 7, 8, 0, 1, 7, 0, 3, 8, 8, 8, 8, 8, 0, 1, 0, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2918_valid : lpqSparseCertificateCheck lpqOrder10Cert2918 = true := by
  decide +kernel

theorem lpqOrder10Cert2918_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2918 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2918_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2918.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2918 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2918 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2918 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2918 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2918 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2918 lpqOrder10Cert2918_semantic_valid) s

theorem lpqOrder10Cert2918_real_primal_bound (x : Fin lpqOrder10Cert2918.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2918 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2918 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2918 lpqOrder10Cert2918_valid x h

def lpqOrder10Cert2919 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8229,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 5), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2919_valid : lpqSparseCertificateCheck lpqOrder10Cert2919 = true := by
  decide +kernel

theorem lpqOrder10Cert2919_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2919 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2919_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2919.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2919 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2919 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2919 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2919 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2919 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2919 lpqOrder10Cert2919_semantic_valid) s

theorem lpqOrder10Cert2919_real_primal_bound (x : Fin lpqOrder10Cert2919.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2919 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2919 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2919 lpqOrder10Cert2919_valid x h

def lpqOrder10Cert2920 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8230,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 7, 9, 0, 2, 2, 1, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 7, 8, 0, 6, 1, 1, 2, 8, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 6, 8, 8, 0, 1, 1, 8, 3, 8, 6, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2920_valid : lpqSparseCertificateCheck lpqOrder10Cert2920 = true := by
  decide +kernel

theorem lpqOrder10Cert2920_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2920 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2920_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2920.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2920 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2920 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2920 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2920 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2920 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2920 lpqOrder10Cert2920_semantic_valid) s

theorem lpqOrder10Cert2920_real_primal_bound (x : Fin lpqOrder10Cert2920.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2920 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2920 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2920 lpqOrder10Cert2920_valid x h

def lpqOrder10Cert2921 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8232,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 2, 1, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2921_valid : lpqSparseCertificateCheck lpqOrder10Cert2921 = true := by
  decide +kernel

theorem lpqOrder10Cert2921_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2921 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2921_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2921.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2921 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2921 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2921 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2921 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2921 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2921 lpqOrder10Cert2921_semantic_valid) s

theorem lpqOrder10Cert2921_real_primal_bound (x : Fin lpqOrder10Cert2921.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2921 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2921 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2921 lpqOrder10Cert2921_valid x h

def lpqOrder10Cert2922 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8235,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 0, 0, 0, 7, 6, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2922_valid : lpqSparseCertificateCheck lpqOrder10Cert2922 = true := by
  decide +kernel

theorem lpqOrder10Cert2922_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2922 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2922_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2922.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2922 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2922 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2922 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2922 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2922 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2922 lpqOrder10Cert2922_semantic_valid) s

theorem lpqOrder10Cert2922_real_primal_bound (x : Fin lpqOrder10Cert2922.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2922 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2922 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2922 lpqOrder10Cert2922_valid x h

def lpqOrder10Cert2923 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8236,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 2, 2, 1, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2923_valid : lpqSparseCertificateCheck lpqOrder10Cert2923 = true := by
  decide +kernel

theorem lpqOrder10Cert2923_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2923 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2923_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2923.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2923 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2923 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2923 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2923 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2923 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2923 lpqOrder10Cert2923_semantic_valid) s

theorem lpqOrder10Cert2923_real_primal_bound (x : Fin lpqOrder10Cert2923.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2923 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2923 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2923 lpqOrder10Cert2923_valid x h

def lpqOrder10Cert2924 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8240,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 0, 3, 8, 1, 6, 8, 9, 0, 1, 0, 1, 1, 8, 6, 2, 8, 9, 0, 2, 0, 2, 1, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 9, 8, 7, 4, 0, 1, 4, 0, 4, 5, 8, 8, 7, 7, 5, 1, 0, 0, 3, 8, 6, 6, 8, 9, 0, 6, 0, 1, 1, 7, 8, 8, 7, 7, 0, 1, 7, 0, 3, 8, 8, 8, 8, 7, 0, 1, 0, 8, 1, 8, 9, 6, 9, 9, 0, 1, 3, 1, 9],
  demands := [(2, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(423, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2924_valid : lpqSparseCertificateCheck lpqOrder10Cert2924 = true := by
  decide +kernel

theorem lpqOrder10Cert2924_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2924 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2924_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2924.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2924 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2924 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2924 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2924 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2924 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2924 lpqOrder10Cert2924_semantic_valid) s

theorem lpqOrder10Cert2924_real_primal_bound (x : Fin lpqOrder10Cert2924.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2924 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2924 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2924 lpqOrder10Cert2924_valid x h

def lpqOrder10Cert2925 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8241,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 6, 2, 2, 1, 5, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 6, 2, 0, 4, 4, 7, 1, 3, 5, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 5, 7, 3, 3, 0, 6, 4, 2, 4, 5, 1, 1, 3, 3, 6, 0, 2, 4, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 5, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 8, 8, 0, 1, 3, 0, 3, 8, 1, 6, 7, 7, 0, 1, 1, 3, 1, 8, 6, 2, 7, 7, 0, 2, 1, 3, 1, 8, 7, 6, 3, 7, 0, 1, 3, 3, 3, 8, 7, 6, 7, 4, 0, 1, 4, 4, 4, 5, 7, 6, 8, 8, 5, 1, 3, 0, 3, 8, 6, 6, 7, 7, 0, 6, 1, 3, 1, 8, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 7, 6, 8, 8, 0, 1, 3, 8, 3, 8, 9, 6, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 1), (0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 8)],
  weights := [25, 49, 25, 25, 49, 25, 25, 25],
  dualCuts := [(34, ((49 : ℚ) / (2 : ℚ))), (461, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2925_valid : lpqSparseCertificateCheck lpqOrder10Cert2925 = true := by
  decide +kernel

theorem lpqOrder10Cert2925_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2925 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2925_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2925.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2925 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2925 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2925 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2925 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2925 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2925 lpqOrder10Cert2925_semantic_valid) s

theorem lpqOrder10Cert2925_real_primal_bound (x : Fin lpqOrder10Cert2925.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2925 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2925 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2925 lpqOrder10Cert2925_valid x h

def lpqOrder10Cert2926 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8242,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 4, 4, 5, 1, 5, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 5, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 7, 7, 0, 1, 0, 0, 3, 8, 1, 6, 8, 8, 0, 1, 0, 1, 1, 8, 6, 2, 8, 8, 0, 2, 0, 1, 1, 7, 8, 6, 3, 7, 0, 1, 3, 3, 3, 7, 8, 6, 7, 4, 0, 1, 4, 4, 4, 5, 8, 6, 7, 7, 5, 1, 0, 0, 3, 8, 6, 6, 8, 8, 0, 6, 0, 1, 1, 7, 8, 6, 7, 7, 0, 1, 7, 0, 3, 8, 8, 6, 8, 8, 0, 1, 0, 8, 1, 8, 9, 6, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2926_valid : lpqSparseCertificateCheck lpqOrder10Cert2926 = true := by
  decide +kernel

theorem lpqOrder10Cert2926_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2926 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2926_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2926.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2926 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2926 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2926 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2926 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2926 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2926 lpqOrder10Cert2926_semantic_valid) s

theorem lpqOrder10Cert2926_real_primal_bound (x : Fin lpqOrder10Cert2926.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2926 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2926 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2926 lpqOrder10Cert2926_valid x h

def lpqOrder10Cert2927 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8243,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 9, 7, 7, 0, 1, 0, 0, 3, 8, 1, 6, 8, 8, 0, 1, 0, 1, 2, 8, 6, 2, 9, 9, 0, 2, 3, 1, 2, 7, 8, 9, 3, 7, 0, 1, 3, 3, 3, 7, 8, 9, 7, 4, 0, 1, 4, 4, 4, 5, 8, 9, 7, 7, 5, 1, 0, 0, 3, 8, 6, 6, 8, 8, 0, 6, 0, 1, 2, 7, 8, 9, 7, 7, 0, 1, 7, 0, 3, 8, 8, 6, 8, 8, 0, 1, 0, 8, 3, 7, 6, 9, 9, 9, 0, 2, 3, 3, 9],
  demands := [(0, 2), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2927_valid : lpqSparseCertificateCheck lpqOrder10Cert2927 = true := by
  decide +kernel

theorem lpqOrder10Cert2927_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2927 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2927_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2927.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2927 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2927 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2927 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2927 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2927 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2927 lpqOrder10Cert2927_semantic_valid) s

theorem lpqOrder10Cert2927_real_primal_bound (x : Fin lpqOrder10Cert2927.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2927 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2927 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2927 lpqOrder10Cert2927_valid x h

end Erdos23
