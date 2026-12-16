module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3840 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10936,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 8, 7, 8, 3, 8, 0, 1, 3, 3, 1, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 8, 8, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3840_valid : lpqSparseCertificateCheck lpqOrder10Cert3840 = true := by
  decide +kernel

theorem lpqOrder10Cert3840_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3840 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3840_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3840.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3840 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3840 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3840 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3840 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3840 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3840 lpqOrder10Cert3840_semantic_valid) s

theorem lpqOrder10Cert3840_real_primal_bound (x : Fin lpqOrder10Cert3840.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3840 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3840 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3840 lpqOrder10Cert3840_valid x h

def lpqOrder10Cert3841 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10937,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 0, 0, 0, 7, 6, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3841_valid : lpqSparseCertificateCheck lpqOrder10Cert3841 = true := by
  decide +kernel

theorem lpqOrder10Cert3841_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3841 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3841_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3841.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3841 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3841 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3841 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3841 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3841 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3841 lpqOrder10Cert3841_semantic_valid) s

theorem lpqOrder10Cert3841_real_primal_bound (x : Fin lpqOrder10Cert3841.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3841 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3841 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3841 lpqOrder10Cert3841_valid x h

def lpqOrder10Cert3842 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10943,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 2, 3, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 0, 1, 3, 3, 1, 8, 9, 8, 8, 4, 0, 2, 3, 4, 4, 5, 6, 8, 8, 8, 5, 2, 3, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 6, 8, 8, 8, 0, 2, 3, 8, 2, 8, 9, 9, 7, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3842_valid : lpqSparseCertificateCheck lpqOrder10Cert3842 = true := by
  decide +kernel

theorem lpqOrder10Cert3842_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3842 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3842_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3842.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3842 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3842 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3842 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3842 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3842 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3842 lpqOrder10Cert3842_semantic_valid) s

theorem lpqOrder10Cert3842_real_primal_bound (x : Fin lpqOrder10Cert3842.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3842 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3842 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3842 lpqOrder10Cert3842_valid x h

def lpqOrder10Cert3843 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10944,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 1, 4, 2, 4, 0, 4, 5, 3, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 2, 8, 7, 6, 3, 8, 0, 1, 3, 1, 1, 8, 8, 8, 7, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 1, 1, 8, 1, 8, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (2, 3), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(20, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3843_valid : lpqSparseCertificateCheck lpqOrder10Cert3843 = true := by
  decide +kernel

theorem lpqOrder10Cert3843_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3843 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3843_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3843.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3843 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3843 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3843 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3843 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3843 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3843 lpqOrder10Cert3843_semantic_valid) s

theorem lpqOrder10Cert3843_real_primal_bound (x : Fin lpqOrder10Cert3843.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3843 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3843 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3843 lpqOrder10Cert3843_valid x h

def lpqOrder10Cert3844 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10946,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 0, 1, 3, 3, 1, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 1, 8, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3844_valid : lpqSparseCertificateCheck lpqOrder10Cert3844 = true := by
  decide +kernel

theorem lpqOrder10Cert3844_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3844 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3844_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3844.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3844 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3844 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3844 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3844 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3844 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3844 lpqOrder10Cert3844_semantic_valid) s

theorem lpqOrder10Cert3844_real_primal_bound (x : Fin lpqOrder10Cert3844.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3844 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3844 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3844 lpqOrder10Cert3844_valid x h

def lpqOrder10Cert3845 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10947,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 2, 0, 6, 8, 8, 7, 4, 9, 1, 2, 4, 2, 9, 6, 9, 7, 8, 5, 0, 0, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 9, 1, 2, 8, 2, 9, 6, 9, 7, 8, 9, 0, 0, 2, 9],
  demands := [(0, 4), (1, 3), (1, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (137, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3845_valid : lpqSparseCertificateCheck lpqOrder10Cert3845 = true := by
  decide +kernel

theorem lpqOrder10Cert3845_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3845 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3845_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3845.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3845 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3845 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3845 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3845 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3845 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3845 lpqOrder10Cert3845_semantic_valid) s

theorem lpqOrder10Cert3845_real_primal_bound (x : Fin lpqOrder10Cert3845.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3845 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3845 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3845 lpqOrder10Cert3845_valid x h

def lpqOrder10Cert3846 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10948,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 4, 4, 6, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 4, 6, 2, 2, 0, 4, 5, 1, 3, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 9, 0, 2, 0, 0, 6, 1, 8, 8, 7, 9, 1, 2, 0, 0, 8, 6, 2, 7, 7, 9, 0, 2, 2, 2, 8, 6, 7, 3, 7, 9, 0, 3, 3, 2, 8, 6, 7, 7, 4, 9, 0, 4, 2, 2, 9, 6, 9, 8, 7, 5, 0, 2, 0, 5, 6, 6, 8, 8, 7, 9, 6, 2, 0, 0, 8, 6, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 7, 9, 0, 2, 8, 0, 9, 6, 9, 8, 7, 9, 0, 2, 0, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(8, ((1 : ℚ) / (2 : ℚ))), (16, ((1 : ℚ) / (2 : ℚ))), (24, ((1 : ℚ) / (2 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (206, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3846_valid : lpqSparseCertificateCheck lpqOrder10Cert3846 = true := by
  decide +kernel

theorem lpqOrder10Cert3846_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3846 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3846_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3846.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3846 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3846 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3846 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3846 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3846 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3846 lpqOrder10Cert3846_semantic_valid) s

theorem lpqOrder10Cert3846_real_primal_bound (x : Fin lpqOrder10Cert3846.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3846 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3846 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3846 lpqOrder10Cert3846_valid x h

def lpqOrder10Cert3847 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10949,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 4, 4, 6, 6, 1, 5, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 4, 6, 2, 2, 0, 4, 5, 1, 3, 3, 4, 6, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 3, 2, 2, 0, 2, 3, 5, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 9, 0, 2, 0, 2, 6, 1, 8, 8, 7, 9, 1, 2, 0, 2, 8, 6, 2, 7, 7, 9, 0, 2, 2, 2, 8, 6, 7, 3, 7, 9, 0, 3, 3, 3, 8, 6, 7, 7, 4, 9, 0, 4, 2, 2, 8, 6, 9, 9, 7, 5, 0, 2, 2, 5, 6, 6, 8, 8, 7, 9, 6, 2, 0, 2, 8, 6, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 7, 9, 0, 2, 8, 2, 8, 6, 9, 9, 7, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (478, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3847_valid : lpqSparseCertificateCheck lpqOrder10Cert3847 = true := by
  decide +kernel

theorem lpqOrder10Cert3847_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3847 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3847_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3847.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3847 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3847 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3847 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3847 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3847 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3847 lpqOrder10Cert3847_semantic_valid) s

theorem lpqOrder10Cert3847_real_primal_bound (x : Fin lpqOrder10Cert3847.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3847 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3847 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3847 lpqOrder10Cert3847_valid x h

def lpqOrder10Cert3848 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10950,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (3, 7), (4, 9), (5, 8), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 2, 1, 2, 0, 4, 2, 4, 1, 3, 1, 2, 3, 2, 4, 0, 4, 4, 3, 1, 3, 2, 3, 4, 2, 4, 0, 4, 3, 3, 1, 2, 3, 2, 4, 4, 4, 0, 3, 3, 3, 2, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 2, 1, 3, 1, 3, 3, 2, 0, 2, 1, 2, 3, 1, 3, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 3, 3, 3, 1, 2, 2, 2, 1, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 5, 0, 5, 1, 6, 7, 9, 1, 0, 1, 5, 0, 6, 5, 2, 7, 9, 0, 2, 8, 6, 0, 5, 7, 6, 3, 9, 1, 8, 3, 7, 8, 9, 5, 6, 7, 4, 0, 0, 8, 9, 4, 5, 5, 6, 7, 9, 5, 0, 1, 5, 0, 6, 5, 6, 7, 9, 0, 6, 8, 6, 0, 5, 7, 6, 7, 9, 1, 8, 7, 7, 8, 5, 5, 6, 7, 9, 8, 8, 8, 8, 8, 9, 5, 6, 7, 9, 0, 0, 8, 9, 9],
  demands := [(0, 3), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (69, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3848_valid : lpqSparseCertificateCheck lpqOrder10Cert3848 = true := by
  decide +kernel

theorem lpqOrder10Cert3848_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3848 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3848_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3848.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3848 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3848 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3848 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3848 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3848 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3848 lpqOrder10Cert3848_semantic_valid) s

theorem lpqOrder10Cert3848_real_primal_bound (x : Fin lpqOrder10Cert3848.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3848 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3848 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3848 lpqOrder10Cert3848_valid x h

def lpqOrder10Cert3849 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10960,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 4, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 2, 0, 5, 1, 6, 7, 9, 1, 0, 1, 3, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 0, 5, 7, 8, 3, 8, 1, 2, 3, 3, 4, 9, 7, 8, 8, 4, 0, 2, 3, 4, 4, 5, 5, 6, 7, 9, 5, 0, 1, 2, 0, 6, 5, 6, 8, 9, 0, 6, 1, 2, 0, 5, 7, 8, 7, 8, 1, 0, 7, 3, 0, 6, 7, 8, 8, 8, 0, 2, 3, 8, 4, 9, 5, 6, 8, 9, 0, 0, 1, 4, 9],
  demands := [(0, 3), (1, 2), (1, 4), (5, 8), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3849_valid : lpqSparseCertificateCheck lpqOrder10Cert3849 = true := by
  decide +kernel

theorem lpqOrder10Cert3849_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3849 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3849_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3849.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3849 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3849 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3849 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3849 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3849 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3849 lpqOrder10Cert3849_semantic_valid) s

theorem lpqOrder10Cert3849_real_primal_bound (x : Fin lpqOrder10Cert3849.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3849 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3849 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3849 lpqOrder10Cert3849_valid x h

def lpqOrder10Cert3850 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10966,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 1, 3, 5, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 5, 3, 0, 4, 6, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 6, 2, 0, 4, 2, 1, 3, 1, 3, 1, 2, 2, 4, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 2, 1, 0, 4, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 1, 8, 7, 6, 3, 9, 0, 1, 3, 4, 3, 8, 9, 8, 9, 4, 0, 2, 1, 4, 4, 5, 6, 8, 9, 8, 5, 2, 1, 0, 4, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 2, 1, 8, 6, 8, 9, 8, 0, 2, 1, 8, 4, 8, 9, 6, 9, 9, 0, 1, 1, 4, 9],
  demands := [(0, 1), (0, 3), (2, 3), (5, 6), (5, 7), (5, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(357, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3850_valid : lpqSparseCertificateCheck lpqOrder10Cert3850 = true := by
  decide +kernel

theorem lpqOrder10Cert3850_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3850 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3850_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3850.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3850 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3850 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3850 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3850 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3850 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3850 lpqOrder10Cert3850_semantic_valid) s

theorem lpqOrder10Cert3850_real_primal_bound (x : Fin lpqOrder10Cert3850.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3850 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3850 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3850 lpqOrder10Cert3850_valid x h

def lpqOrder10Cert3851 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10968,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 5, 1, 3, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 5, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 6, 7, 9, 0, 1, 1, 4, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 9, 6, 2, 8, 8, 0, 2, 1, 2, 1, 9, 7, 8, 3, 8, 0, 1, 3, 3, 1, 9, 9, 8, 8, 4, 0, 2, 3, 4, 4, 5, 9, 6, 7, 9, 5, 1, 1, 4, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 9, 6, 8, 8, 8, 0, 2, 3, 8, 4, 9, 9, 6, 7, 9, 0, 1, 1, 4, 9],
  demands := [(0, 2), (0, 3), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3851_valid : lpqSparseCertificateCheck lpqOrder10Cert3851 = true := by
  decide +kernel

theorem lpqOrder10Cert3851_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3851 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3851_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3851.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3851 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3851 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3851 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3851 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3851 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3851 lpqOrder10Cert3851_semantic_valid) s

theorem lpqOrder10Cert3851_real_primal_bound (x : Fin lpqOrder10Cert3851.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3851 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3851 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3851 lpqOrder10Cert3851_valid x h

def lpqOrder10Cert3852 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10969,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 4, 2, 2, 1, 3, 1, 3, 1, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 6, 7, 9, 1, 0, 1, 0, 1, 6, 5, 2, 8, 8, 0, 2, 3, 2, 4, 8, 7, 8, 3, 8, 1, 0, 3, 3, 1, 8, 9, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 1, 5, 7, 8, 7, 9, 1, 0, 7, 3, 1, 8, 5, 8, 8, 8, 0, 0, 3, 8, 4, 5, 9, 8, 7, 9, 1, 0, 1, 4, 9],
  demands := [(1, 2), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3852_valid : lpqSparseCertificateCheck lpqOrder10Cert3852 = true := by
  decide +kernel

theorem lpqOrder10Cert3852_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3852 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3852_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3852.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3852 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3852 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3852 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3852 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3852 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3852 lpqOrder10Cert3852_semantic_valid) s

theorem lpqOrder10Cert3852_real_primal_bound (x : Fin lpqOrder10Cert3852.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3852 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3852 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3852 lpqOrder10Cert3852_valid x h

def lpqOrder10Cert3853 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10971,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 4, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 8, 1, 0, 1, 0, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 0, 8, 7, 8, 3, 8, 1, 0, 3, 3, 0, 8, 5, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 3, 0, 8, 5, 8, 8, 8, 0, 0, 3, 8, 0, 9, 5, 6, 8, 9, 0, 0, 1, 0, 9],
  demands := [(1, 2), (1, 4), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3853_valid : lpqSparseCertificateCheck lpqOrder10Cert3853 = true := by
  decide +kernel

theorem lpqOrder10Cert3853_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3853 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3853_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3853.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3853 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3853 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3853 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3853 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3853 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3853 lpqOrder10Cert3853_semantic_valid) s

theorem lpqOrder10Cert3853_real_primal_bound (x : Fin lpqOrder10Cert3853.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3853 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3853 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3853 lpqOrder10Cert3853_valid x h

def lpqOrder10Cert3854 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10972,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 1, 8, 7, 6, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (2, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3854_valid : lpqSparseCertificateCheck lpqOrder10Cert3854 = true := by
  decide +kernel

theorem lpqOrder10Cert3854_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3854 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3854_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3854.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3854 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3854 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3854 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3854 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3854 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3854 lpqOrder10Cert3854_semantic_valid) s

theorem lpqOrder10Cert3854_real_primal_bound (x : Fin lpqOrder10Cert3854.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3854 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3854 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3854 lpqOrder10Cert3854_valid x h

def lpqOrder10Cert3855 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10973,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 5, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 6, 7, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 8, 0, 1, 1, 1, 1, 9, 6, 2, 8, 8, 0, 2, 1, 2, 1, 9, 7, 8, 3, 8, 0, 1, 3, 3, 1, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 9, 6, 7, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 8, 0, 6, 1, 1, 1, 9, 7, 6, 7, 8, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 6, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3855_valid : lpqSparseCertificateCheck lpqOrder10Cert3855 = true := by
  decide +kernel

theorem lpqOrder10Cert3855_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3855 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3855_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3855.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3855 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3855 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3855 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3855 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3855 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3855 lpqOrder10Cert3855_semantic_valid) s

theorem lpqOrder10Cert3855_real_primal_bound (x : Fin lpqOrder10Cert3855.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3855 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3855 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3855 lpqOrder10Cert3855_valid x h

def lpqOrder10Cert3856 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10974,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 8, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 1, 2, 0, 8, 7, 8, 3, 8, 1, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 1, 0, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 6, 8, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3856_valid : lpqSparseCertificateCheck lpqOrder10Cert3856 = true := by
  decide +kernel

theorem lpqOrder10Cert3856_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3856 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3856_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3856.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3856 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3856 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3856 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3856 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3856 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3856 lpqOrder10Cert3856_semantic_valid) s

theorem lpqOrder10Cert3856_real_primal_bound (x : Fin lpqOrder10Cert3856.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3856 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3856 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3856 lpqOrder10Cert3856_valid x h

def lpqOrder10Cert3857 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10977,
  edges := [(0, 4), (0, 7), (1, 5), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 0, 8, 8, 0, 4, 4, 7, 1, 7, 8, 8, 1, 8, 1, 5, 7, 7, 7, 2, 8, 8, 8, 2, 2, 6, 7, 4, 5, 6, 3, 8, 8, 8, 9, 3, 3, 4, 7, 7, 8, 4, 8, 8, 0, 4, 4, 7, 5, 7, 8, 8, 5, 8, 1, 5, 7, 7, 7, 6, 8, 8, 8, 6, 2, 6, 7, 7, 7, 7, 9, 0, 1, 2, 7, 4, 7, 4, 5, 6, 8, 8, 8, 8, 9, 8, 3, 4, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3857_valid : lpqSparseCertificateCheck lpqOrder10Cert3857 = true := by
  decide +kernel

theorem lpqOrder10Cert3857_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3857 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3857_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3857.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3857 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3857 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3857 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3857 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3857 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3857 lpqOrder10Cert3857_semantic_valid) s

theorem lpqOrder10Cert3857_real_primal_bound (x : Fin lpqOrder10Cert3857.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3857 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3857 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3857 lpqOrder10Cert3857_valid x h

def lpqOrder10Cert3858 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10978,
  edges := [(0, 4), (0, 7), (1, 5), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 0, 8, 8, 0, 4, 4, 7, 1, 7, 8, 8, 1, 8, 1, 5, 7, 7, 7, 2, 8, 8, 8, 2, 2, 6, 7, 4, 5, 6, 3, 8, 8, 8, 8, 3, 3, 4, 7, 7, 8, 4, 8, 8, 0, 4, 4, 7, 5, 7, 8, 8, 5, 8, 1, 5, 7, 7, 7, 6, 8, 8, 8, 6, 2, 6, 7, 7, 7, 7, 8, 0, 1, 2, 7, 7, 7, 4, 5, 6, 8, 8, 8, 8, 8, 8, 3, 4, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3858_valid : lpqSparseCertificateCheck lpqOrder10Cert3858 = true := by
  decide +kernel

theorem lpqOrder10Cert3858_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3858 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3858_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3858.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3858 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3858 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3858 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3858 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3858 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3858 lpqOrder10Cert3858_semantic_valid) s

theorem lpqOrder10Cert3858_real_primal_bound (x : Fin lpqOrder10Cert3858.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3858 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3858 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3858 lpqOrder10Cert3858_valid x h

def lpqOrder10Cert3859 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11001,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(1, 3), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3859_valid : lpqSparseCertificateCheck lpqOrder10Cert3859 = true := by
  decide +kernel

theorem lpqOrder10Cert3859_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3859 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3859_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3859.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3859 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3859 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3859 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3859 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3859 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3859 lpqOrder10Cert3859_semantic_valid) s

theorem lpqOrder10Cert3859_real_primal_bound (x : Fin lpqOrder10Cert3859.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3859 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3859 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3859 lpqOrder10Cert3859_valid x h

def lpqOrder10Cert3860 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11008,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 8, 0, 1, 3, 3, 0, 8, 9, 8, 8, 4, 0, 2, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 2, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 8, 7, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3860_valid : lpqSparseCertificateCheck lpqOrder10Cert3860 = true := by
  decide +kernel

theorem lpqOrder10Cert3860_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3860 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3860_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3860.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3860 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3860 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3860 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3860 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3860 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3860 lpqOrder10Cert3860_semantic_valid) s

theorem lpqOrder10Cert3860_real_primal_bound (x : Fin lpqOrder10Cert3860.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3860 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3860 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3860 lpqOrder10Cert3860_valid x h

def lpqOrder10Cert3861 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11010,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 1, 8, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 3, 8, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 1, 8, 6, 6, 7, 9, 0, 6, 1, 1, 1, 8, 7, 6, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3861_valid : lpqSparseCertificateCheck lpqOrder10Cert3861 = true := by
  decide +kernel

theorem lpqOrder10Cert3861_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3861 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3861_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3861.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3861 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3861 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3861 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3861 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3861 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3861 lpqOrder10Cert3861_semantic_valid) s

theorem lpqOrder10Cert3861_real_primal_bound (x : Fin lpqOrder10Cert3861.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3861 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3861 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3861 lpqOrder10Cert3861_valid x h

def lpqOrder10Cert3862 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11011,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 1, 9, 9, 9, 8, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 1, 1, 8, 7, 6, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 9, 8, 9, 0, 1, 1, 0, 9],
  demands := [(3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3862_valid : lpqSparseCertificateCheck lpqOrder10Cert3862 = true := by
  decide +kernel

theorem lpqOrder10Cert3862_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3862 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3862_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3862.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3862 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3862 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3862 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3862 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3862 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3862 lpqOrder10Cert3862_semantic_valid) s

theorem lpqOrder10Cert3862_real_primal_bound (x : Fin lpqOrder10Cert3862.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3862 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3862 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3862 lpqOrder10Cert3862_valid x h

def lpqOrder10Cert3863 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11012,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 8, 0, 1, 3, 3, 0, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 8, 7, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3863_valid : lpqSparseCertificateCheck lpqOrder10Cert3863 = true := by
  decide +kernel

theorem lpqOrder10Cert3863_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3863 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3863_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3863.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3863 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3863 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3863 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3863 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3863 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3863 lpqOrder10Cert3863_semantic_valid) s

theorem lpqOrder10Cert3863_real_primal_bound (x : Fin lpqOrder10Cert3863.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3863 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3863 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3863 lpqOrder10Cert3863_valid x h

def lpqOrder10Cert3864 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11013,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 4, 2, 4, 2, 4, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 1, 6, 6, 2, 7, 7, 8, 2, 0, 1, 0, 7, 8, 6, 3, 7, 8, 0, 3, 3, 3, 7, 6, 6, 7, 4, 8, 0, 4, 3, 0, 6, 8, 6, 8, 7, 5, 1, 3, 5, 1, 6, 6, 6, 7, 7, 8, 6, 0, 1, 0, 7, 6, 6, 7, 7, 8, 0, 7, 3, 0, 6, 8, 6, 8, 7, 8, 1, 3, 8, 1, 9, 9, 6, 9, 7, 8, 0, 0, 1, 9],
  demands := [(0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3864_valid : lpqSparseCertificateCheck lpqOrder10Cert3864 = true := by
  decide +kernel

theorem lpqOrder10Cert3864_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3864 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3864_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3864.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3864 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3864 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3864 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3864 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3864 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3864 lpqOrder10Cert3864_semantic_valid) s

theorem lpqOrder10Cert3864_real_primal_bound (x : Fin lpqOrder10Cert3864.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3864 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3864 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3864 lpqOrder10Cert3864_valid x h

def lpqOrder10Cert3865 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11020,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 8, 7, 9, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3865_valid : lpqSparseCertificateCheck lpqOrder10Cert3865 = true := by
  decide +kernel

theorem lpqOrder10Cert3865_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3865 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3865_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3865.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3865 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3865 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3865 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3865 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3865 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3865 lpqOrder10Cert3865_semantic_valid) s

theorem lpqOrder10Cert3865_real_primal_bound (x : Fin lpqOrder10Cert3865.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3865 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3865 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3865 lpqOrder10Cert3865_valid x h

def lpqOrder10Cert3866 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11021,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 1, 9, 7, 6, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 9, 8, 9, 9, 0, 1, 1, 0, 9],
  demands := [(2, 3), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3866_valid : lpqSparseCertificateCheck lpqOrder10Cert3866 = true := by
  decide +kernel

theorem lpqOrder10Cert3866_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3866 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3866_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3866.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3866 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3866 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3866 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3866 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3866 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3866 lpqOrder10Cert3866_semantic_valid) s

theorem lpqOrder10Cert3866_real_primal_bound (x : Fin lpqOrder10Cert3866.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3866 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3866 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3866 lpqOrder10Cert3866_valid x h

def lpqOrder10Cert3867 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11022,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 9, 7, 8, 1, 0, 1, 1, 1, 6, 9, 2, 9, 9, 0, 2, 1, 0, 2, 9, 7, 9, 3, 9, 1, 0, 3, 1, 3, 8, 8, 9, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 1, 0, 0, 5, 7, 9, 7, 8, 1, 0, 7, 1, 1, 8, 8, 6, 9, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3867_valid : lpqSparseCertificateCheck lpqOrder10Cert3867 = true := by
  decide +kernel

theorem lpqOrder10Cert3867_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3867 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3867_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3867.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3867 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3867 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3867 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3867 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3867 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3867 lpqOrder10Cert3867_semantic_valid) s

theorem lpqOrder10Cert3867_real_primal_bound (x : Fin lpqOrder10Cert3867.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3867 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3867 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3867 lpqOrder10Cert3867_valid x h

def lpqOrder10Cert3868 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11023,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 0, 2, 2, 7, 7, 6, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3868_valid : lpqSparseCertificateCheck lpqOrder10Cert3868 = true := by
  decide +kernel

theorem lpqOrder10Cert3868_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3868 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3868_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3868.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3868 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3868 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3868 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3868 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3868 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3868 lpqOrder10Cert3868_semantic_valid) s

theorem lpqOrder10Cert3868_real_primal_bound (x : Fin lpqOrder10Cert3868.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3868 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3868 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3868 lpqOrder10Cert3868_valid x h

def lpqOrder10Cert3869 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11026,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 9, 5, 0, 0, 1, 0, 6, 5, 6, 7, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 4, 9, 5, 6, 7, 9, 0, 0, 0, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3869_valid : lpqSparseCertificateCheck lpqOrder10Cert3869 = true := by
  decide +kernel

theorem lpqOrder10Cert3869_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3869 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3869_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3869.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3869 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3869 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3869 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3869 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3869 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3869 lpqOrder10Cert3869_semantic_valid) s

theorem lpqOrder10Cert3869_real_primal_bound (x : Fin lpqOrder10Cert3869.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3869 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3869 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3869 lpqOrder10Cert3869_valid x h

def lpqOrder10Cert3870 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11067,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 4, 2, 0, 6, 3, 1, 3, 5, 4, 2, 2, 4, 6, 0, 3, 5, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 5, 2, 0, 2, 4, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 5, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 1, 6, 1, 6, 8, 7, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 1, 7, 6, 6, 7, 4, 9, 0, 4, 3, 1, 6, 9, 9, 8, 7, 5, 1, 0, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 1, 7, 6, 6, 7, 7, 9, 0, 7, 3, 1, 6, 8, 8, 8, 7, 9, 1, 3, 8, 1, 6, 9, 9, 8, 7, 9, 1, 0, 1, 9],
  demands := [(0, 5), (1, 4), (2, 4), (3, 5), (4, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(435, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3870_valid : lpqSparseCertificateCheck lpqOrder10Cert3870 = true := by
  decide +kernel

theorem lpqOrder10Cert3870_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3870 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3870_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3870.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3870 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3870 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3870 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3870 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3870 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3870 lpqOrder10Cert3870_semantic_valid) s

theorem lpqOrder10Cert3870_real_primal_bound (x : Fin lpqOrder10Cert3870.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3870 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3870 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3870 lpqOrder10Cert3870_valid x h

def lpqOrder10Cert3871 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11069,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 2, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 2, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 4, 9, 7, 9, 7, 4, 0, 1, 4, 3, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 2, 2, 8, 7, 6, 7, 7, 0, 1, 7, 3, 4, 8, 6, 8, 8, 9, 0, 2, 3, 8, 0, 9, 6, 9, 8, 9, 0, 2, 4, 0, 9],
  demands := [(0, 1), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3871_valid : lpqSparseCertificateCheck lpqOrder10Cert3871 = true := by
  decide +kernel

theorem lpqOrder10Cert3871_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3871 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3871_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3871.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3871 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3871 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3871 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3871 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3871 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3871 lpqOrder10Cert3871_semantic_valid) s

theorem lpqOrder10Cert3871_real_primal_bound (x : Fin lpqOrder10Cert3871.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3871 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3871 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3871 lpqOrder10Cert3871_valid x h

def lpqOrder10Cert3872 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11070,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 5, 7, 7, 3, 8, 1, 2, 3, 3, 4, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 9, 5, 0, 1, 1, 0, 6, 5, 6, 7, 9, 0, 6, 2, 2, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 4, 9, 5, 6, 8, 9, 0, 0, 1, 4, 9],
  demands := [(0, 3), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3872_valid : lpqSparseCertificateCheck lpqOrder10Cert3872 = true := by
  decide +kernel

theorem lpqOrder10Cert3872_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3872 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3872_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3872.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3872 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3872 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3872 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3872 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3872 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3872 lpqOrder10Cert3872_semantic_valid) s

theorem lpqOrder10Cert3872_real_primal_bound (x : Fin lpqOrder10Cert3872.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3872 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3872 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3872 lpqOrder10Cert3872_valid x h

def lpqOrder10Cert3873 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11075,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 6, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 8, 0, 1, 1, 1, 1, 9, 6, 2, 7, 8, 0, 2, 2, 2, 1, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 9, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 9, 6, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 8, 0, 6, 1, 1, 1, 9, 7, 7, 7, 8, 0, 1, 7, 1, 1, 9, 8, 8, 7, 8, 0, 1, 1, 8, 1, 9, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3873_valid : lpqSparseCertificateCheck lpqOrder10Cert3873 = true := by
  decide +kernel

theorem lpqOrder10Cert3873_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3873 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3873_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3873.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3873 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3873 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3873 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3873 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3873 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3873 lpqOrder10Cert3873_semantic_valid) s

theorem lpqOrder10Cert3873_real_primal_bound (x : Fin lpqOrder10Cert3873.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3873 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3873 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3873 lpqOrder10Cert3873_valid x h

def lpqOrder10Cert3874 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11076,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 9, 0, 1, 0, 1, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 8, 0, 1, 3, 3, 0, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 6, 7, 9, 5, 1, 0, 1, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 6, 7, 9, 0, 1, 7, 1, 0, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 6, 7, 9, 0, 1, 0, 1, 9],
  demands := [(0, 2), (5, 6), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3874_valid : lpqSparseCertificateCheck lpqOrder10Cert3874 = true := by
  decide +kernel

theorem lpqOrder10Cert3874_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3874 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3874_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3874.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3874 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3874 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3874 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3874 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3874 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3874 lpqOrder10Cert3874_semantic_valid) s

theorem lpqOrder10Cert3874_real_primal_bound (x : Fin lpqOrder10Cert3874.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3874 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3874 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3874 lpqOrder10Cert3874_valid x h

def lpqOrder10Cert3875 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11077,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 8, 1, 0, 1, 1, 0, 6, 5, 2, 9, 9, 0, 2, 3, 0, 2, 9, 7, 9, 3, 9, 1, 0, 3, 1, 3, 8, 8, 9, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 1, 0, 0, 5, 7, 9, 7, 8, 1, 0, 7, 1, 3, 8, 8, 6, 9, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3875_valid : lpqSparseCertificateCheck lpqOrder10Cert3875 = true := by
  decide +kernel

theorem lpqOrder10Cert3875_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3875 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3875_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3875.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3875 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3875 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3875 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3875 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3875 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3875 lpqOrder10Cert3875_semantic_valid) s

theorem lpqOrder10Cert3875_real_primal_bound (x : Fin lpqOrder10Cert3875.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3875 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3875 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3875 lpqOrder10Cert3875_valid x h

def lpqOrder10Cert3876 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11078,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 8, 7, 7, 3, 8, 1, 2, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 0, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 6, 8, 9, 0, 0, 1, 0, 9],
  demands := [(7, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3876_valid : lpqSparseCertificateCheck lpqOrder10Cert3876 = true := by
  decide +kernel

theorem lpqOrder10Cert3876_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3876 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3876_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3876.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3876 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3876 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3876 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3876 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3876 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3876 lpqOrder10Cert3876_semantic_valid) s

theorem lpqOrder10Cert3876_real_primal_bound (x : Fin lpqOrder10Cert3876.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3876 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3876 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3876 lpqOrder10Cert3876_valid x h

def lpqOrder10Cert3877 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11094,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 5, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3877_valid : lpqSparseCertificateCheck lpqOrder10Cert3877 = true := by
  decide +kernel

theorem lpqOrder10Cert3877_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3877 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3877_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3877.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3877 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3877 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3877 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3877 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3877 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3877 lpqOrder10Cert3877_semantic_valid) s

theorem lpqOrder10Cert3877_real_primal_bound (x : Fin lpqOrder10Cert3877.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3877 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3877 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3877 lpqOrder10Cert3877_valid x h

def lpqOrder10Cert3878 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11095,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 0, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3878_valid : lpqSparseCertificateCheck lpqOrder10Cert3878 = true := by
  decide +kernel

theorem lpqOrder10Cert3878_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3878 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3878_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3878.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3878 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3878 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3878 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3878 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3878 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3878 lpqOrder10Cert3878_semantic_valid) s

theorem lpqOrder10Cert3878_real_primal_bound (x : Fin lpqOrder10Cert3878.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3878 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3878 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3878 lpqOrder10Cert3878_valid x h

def lpqOrder10Cert3879 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11132,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 5, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 9, 6, 8, 8, 0, 3, 4, 0, 0, 9, 1, 6, 6, 7, 0, 1, 1, 3, 1, 9, 6, 2, 6, 7, 0, 2, 2, 3, 1, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 1, 5, 9, 6, 8, 8, 5, 3, 4, 0, 0, 9, 6, 6, 6, 7, 0, 6, 1, 3, 1, 9, 7, 7, 6, 7, 0, 1, 7, 4, 1, 8, 9, 6, 8, 8, 0, 3, 4, 8, 0, 9, 9, 6, 9, 8, 0, 1, 1, 0, 9],
  demands := [(0, 2), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3879_valid : lpqSparseCertificateCheck lpqOrder10Cert3879 = true := by
  decide +kernel

theorem lpqOrder10Cert3879_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3879 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3879_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3879.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3879 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3879 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3879 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3879 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3879 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3879 lpqOrder10Cert3879_semantic_valid) s

theorem lpqOrder10Cert3879_real_primal_bound (x : Fin lpqOrder10Cert3879.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3879 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3879 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3879 lpqOrder10Cert3879_valid x h

def lpqOrder10Cert3880 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11133,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 7, 0, 0, 1, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 9, 7, 8, 3, 7, 1, 2, 3, 3, 3, 5, 7, 8, 7, 4, 1, 2, 4, 4, 3, 5, 5, 6, 9, 7, 5, 0, 1, 1, 0, 6, 5, 6, 9, 8, 0, 6, 1, 2, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 9, 5, 9, 9, 8, 0, 0, 3, 2, 9],
  demands := [(0, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3880_valid : lpqSparseCertificateCheck lpqOrder10Cert3880 = true := by
  decide +kernel

theorem lpqOrder10Cert3880_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3880 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3880_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3880.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3880 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3880 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3880 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3880 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3880 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3880 lpqOrder10Cert3880_semantic_valid) s

theorem lpqOrder10Cert3880_real_primal_bound (x : Fin lpqOrder10Cert3880.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3880 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3880 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3880 lpqOrder10Cert3880_valid x h

def lpqOrder10Cert3881 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11134,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 4, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 7, 1, 0, 1, 1, 0, 6, 5, 2, 9, 8, 0, 2, 3, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 8, 7, 9, 7, 4, 1, 0, 4, 4, 3, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 9, 7, 7, 1, 0, 7, 1, 3, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 8, 0, 0, 3, 0, 9],
  demands := [(1, 2), (2, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3881_valid : lpqSparseCertificateCheck lpqOrder10Cert3881 = true := by
  decide +kernel

theorem lpqOrder10Cert3881_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3881 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3881_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3881.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3881 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3881 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3881 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3881 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3881 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3881 lpqOrder10Cert3881_semantic_valid) s

theorem lpqOrder10Cert3881_real_primal_bound (x : Fin lpqOrder10Cert3881.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3881 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3881 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3881 lpqOrder10Cert3881_valid x h

def lpqOrder10Cert3882 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11135,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 7, 0, 0, 1, 0, 1, 5, 1, 9, 7, 7, 1, 0, 1, 1, 1, 6, 9, 2, 9, 9, 0, 2, 1, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 5, 7, 9, 7, 4, 1, 2, 4, 1, 4, 5, 5, 6, 8, 7, 5, 0, 1, 0, 1, 6, 5, 6, 8, 9, 0, 6, 1, 0, 2, 5, 7, 9, 7, 7, 1, 0, 7, 1, 1, 8, 8, 6, 8, 7, 0, 0, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3882_valid : lpqSparseCertificateCheck lpqOrder10Cert3882 = true := by
  decide +kernel

theorem lpqOrder10Cert3882_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3882 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3882_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3882.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3882 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3882 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3882 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3882 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3882 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3882 lpqOrder10Cert3882_semantic_valid) s

theorem lpqOrder10Cert3882_real_primal_bound (x : Fin lpqOrder10Cert3882.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3882 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3882 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3882 lpqOrder10Cert3882_valid x h

def lpqOrder10Cert3883 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11136,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 5, 7, 7, 3, 8, 1, 2, 3, 3, 1, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 9, 5, 0, 1, 1, 0, 6, 5, 6, 7, 9, 0, 6, 2, 2, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 7, 9, 0, 0, 1, 1, 9],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3883_valid : lpqSparseCertificateCheck lpqOrder10Cert3883 = true := by
  decide +kernel

theorem lpqOrder10Cert3883_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3883 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3883_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3883.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3883 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3883 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3883 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3883 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3883 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3883 lpqOrder10Cert3883_semantic_valid) s

theorem lpqOrder10Cert3883_real_primal_bound (x : Fin lpqOrder10Cert3883.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3883 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3883 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3883 lpqOrder10Cert3883_valid x h

def lpqOrder10Cert3884 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11137,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 1, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 1, 1, 6, 6, 6, 7, 8, 0, 6, 0, 1, 1, 7, 7, 6, 7, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3884_valid : lpqSparseCertificateCheck lpqOrder10Cert3884 = true := by
  decide +kernel

theorem lpqOrder10Cert3884_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3884 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3884_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3884.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3884 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3884 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3884 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3884 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3884 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3884 lpqOrder10Cert3884_semantic_valid) s

theorem lpqOrder10Cert3884_real_primal_bound (x : Fin lpqOrder10Cert3884.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3884 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3884 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3884 lpqOrder10Cert3884_valid x h

def lpqOrder10Cert3885 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11138,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 3, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 8, 0, 0, 3, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3885_valid : lpqSparseCertificateCheck lpqOrder10Cert3885 = true := by
  decide +kernel

theorem lpqOrder10Cert3885_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3885 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3885_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3885.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3885 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3885 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3885 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3885 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3885 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3885 lpqOrder10Cert3885_semantic_valid) s

theorem lpqOrder10Cert3885_real_primal_bound (x : Fin lpqOrder10Cert3885.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3885 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3885 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3885 lpqOrder10Cert3885_valid x h

def lpqOrder10Cert3886 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11139,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 4, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 0, 2, 0, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3886_valid : lpqSparseCertificateCheck lpqOrder10Cert3886 = true := by
  decide +kernel

theorem lpqOrder10Cert3886_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3886 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3886_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3886.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3886 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3886 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3886 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3886 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3886 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3886 lpqOrder10Cert3886_semantic_valid) s

theorem lpqOrder10Cert3886_real_primal_bound (x : Fin lpqOrder10Cert3886.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3886 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3886 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3886 lpqOrder10Cert3886_valid x h

def lpqOrder10Cert3887 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11156,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 2, 6, 1, 6, 7, 8, 0, 1, 1, 1, 2, 6, 6, 2, 9, 8, 0, 2, 0, 2, 2, 7, 7, 9, 3, 9, 0, 0, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 2, 6, 6, 6, 7, 8, 0, 6, 0, 0, 2, 7, 7, 6, 7, 8, 0, 0, 7, 0, 3, 8, 8, 8, 7, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3887_valid : lpqSparseCertificateCheck lpqOrder10Cert3887 = true := by
  decide +kernel

theorem lpqOrder10Cert3887_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3887 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3887_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3887.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3887 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3887 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3887 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3887 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3887 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3887 lpqOrder10Cert3887_semantic_valid) s

theorem lpqOrder10Cert3887_real_primal_bound (x : Fin lpqOrder10Cert3887.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3887 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3887 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3887 lpqOrder10Cert3887_valid x h

end Erdos23
