module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2832 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7972,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 4, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 3, 7, 1, 6, 7, 9, 0, 1, 1, 1, 3, 7, 6, 2, 7, 9, 0, 2, 2, 2, 3, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 7, 7, 7, 9, 4, 0, 1, 3, 3, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 3, 7, 6, 6, 7, 9, 0, 6, 1, 1, 3, 7, 7, 7, 7, 9, 0, 1, 7, 0, 3, 8, 8, 8, 8, 9, 0, 1, 0, 8, 3, 7, 7, 7, 9, 9, 0, 1, 3, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2832_valid : lpqSparseCertificateCheck lpqOrder10Cert2832 = true := by
  decide +kernel

theorem lpqOrder10Cert2832_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2832 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2832_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2832.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2832 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2832 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2832 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2832 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2832 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2832 lpqOrder10Cert2832_semantic_valid) s

theorem lpqOrder10Cert2832_real_primal_bound (x : Fin lpqOrder10Cert2832.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2832 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2832 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2832 lpqOrder10Cert2832_valid x h

def lpqOrder10Cert2833 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7973,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 3, 7, 6, 2, 7, 8, 0, 2, 2, 2, 3, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 3, 7, 7, 7, 7, 8, 0, 1, 7, 0, 3, 8, 8, 8, 7, 8, 0, 1, 0, 8, 4, 7, 7, 7, 9, 9, 0, 1, 3, 4, 9],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2833_valid : lpqSparseCertificateCheck lpqOrder10Cert2833 = true := by
  decide +kernel

theorem lpqOrder10Cert2833_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2833 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2833_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2833.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2833 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2833 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2833 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2833 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2833 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2833 lpqOrder10Cert2833_semantic_valid) s

theorem lpqOrder10Cert2833_real_primal_bound (x : Fin lpqOrder10Cert2833.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2833 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2833 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2833 lpqOrder10Cert2833_valid x h

def lpqOrder10Cert2834 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7974,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 3, 0, 0, 8, 1, 6, 8, 9, 0, 1, 3, 1, 1, 8, 6, 2, 8, 9, 0, 2, 3, 2, 1, 8, 8, 8, 3, 7, 0, 1, 3, 3, 3, 9, 9, 8, 7, 4, 0, 1, 4, 3, 4, 5, 8, 8, 8, 9, 5, 1, 3, 0, 0, 8, 6, 6, 8, 9, 0, 6, 3, 1, 1, 8, 8, 8, 7, 7, 0, 1, 7, 3, 3, 8, 8, 8, 8, 9, 0, 1, 3, 8, 0, 9, 9, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(2, 4), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (34, ((25 : ℚ) / (2 : ℚ))), (72, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2834_valid : lpqSparseCertificateCheck lpqOrder10Cert2834 = true := by
  decide +kernel

theorem lpqOrder10Cert2834_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2834 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2834_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2834.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2834 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2834 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2834 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2834 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2834 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2834 lpqOrder10Cert2834_semantic_valid) s

theorem lpqOrder10Cert2834_real_primal_bound (x : Fin lpqOrder10Cert2834.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2834 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2834 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2834 lpqOrder10Cert2834_valid x h

def lpqOrder10Cert2835 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7975,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 3, 0, 1, 8, 1, 6, 8, 9, 0, 1, 3, 1, 1, 8, 6, 2, 8, 9, 0, 2, 3, 2, 2, 8, 8, 8, 3, 7, 0, 1, 3, 3, 3, 8, 9, 9, 7, 4, 0, 1, 4, 3, 4, 5, 8, 8, 8, 9, 5, 1, 3, 0, 1, 8, 6, 6, 8, 9, 0, 6, 3, 1, 1, 8, 8, 8, 7, 7, 0, 1, 7, 3, 3, 8, 8, 8, 8, 9, 0, 1, 3, 8, 1, 8, 9, 9, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2835_valid : lpqSparseCertificateCheck lpqOrder10Cert2835 = true := by
  decide +kernel

theorem lpqOrder10Cert2835_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2835 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2835_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2835.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2835 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2835 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2835 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2835 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2835 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2835 lpqOrder10Cert2835_semantic_valid) s

theorem lpqOrder10Cert2835_real_primal_bound (x : Fin lpqOrder10Cert2835.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2835 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2835 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2835 lpqOrder10Cert2835_valid x h

def lpqOrder10Cert2836 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7976,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 3, 7, 6, 2, 7, 8, 0, 2, 2, 2, 3, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 3, 7, 7, 7, 7, 8, 0, 1, 7, 0, 3, 8, 8, 8, 8, 8, 0, 1, 0, 8, 3, 7, 7, 7, 9, 9, 0, 1, 3, 3, 9],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2836_valid : lpqSparseCertificateCheck lpqOrder10Cert2836 = true := by
  decide +kernel

theorem lpqOrder10Cert2836_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2836 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2836_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2836.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2836 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2836 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2836 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2836 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2836 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2836 lpqOrder10Cert2836_semantic_valid) s

theorem lpqOrder10Cert2836_real_primal_bound (x : Fin lpqOrder10Cert2836.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2836 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2836 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2836 lpqOrder10Cert2836_valid x h

def lpqOrder10Cert2837 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7986,
  edges := [(0, 5), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 3, 1, 0, 9, 1, 6, 8, 8, 0, 1, 3, 1, 1, 9, 6, 2, 8, 8, 0, 2, 3, 2, 2, 9, 8, 8, 3, 7, 0, 1, 3, 3, 3, 9, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 9, 9, 9, 9, 5, 1, 3, 1, 0, 9, 6, 6, 8, 8, 0, 6, 3, 1, 1, 9, 8, 8, 7, 7, 0, 1, 7, 3, 3, 9, 8, 8, 8, 8, 0, 1, 3, 8, 1, 9, 9, 9, 9, 9, 0, 1, 3, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2837_valid : lpqSparseCertificateCheck lpqOrder10Cert2837 = true := by
  decide +kernel

theorem lpqOrder10Cert2837_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2837 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2837_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2837.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2837 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2837 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2837 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2837 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2837 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2837 lpqOrder10Cert2837_semantic_valid) s

theorem lpqOrder10Cert2837_real_primal_bound (x : Fin lpqOrder10Cert2837.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2837 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2837 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2837 lpqOrder10Cert2837_valid x h

def lpqOrder10Cert2838 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7988,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 3, 0, 0, 8, 1, 6, 8, 8, 0, 1, 3, 1, 1, 8, 6, 2, 8, 8, 0, 2, 3, 2, 2, 8, 8, 8, 3, 7, 0, 1, 3, 3, 3, 8, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 3, 0, 0, 8, 6, 6, 8, 8, 0, 6, 3, 1, 1, 8, 8, 8, 7, 7, 0, 1, 7, 3, 3, 8, 8, 8, 8, 8, 0, 1, 3, 8, 0, 9, 9, 9, 9, 9, 0, 1, 3, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2838_valid : lpqSparseCertificateCheck lpqOrder10Cert2838 = true := by
  decide +kernel

theorem lpqOrder10Cert2838_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2838 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2838_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2838.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2838 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2838 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2838 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2838 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2838 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2838 lpqOrder10Cert2838_semantic_valid) s

theorem lpqOrder10Cert2838_real_primal_bound (x : Fin lpqOrder10Cert2838.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2838 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2838 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2838 lpqOrder10Cert2838_valid x h

def lpqOrder10Cert2839 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7999,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 3, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 0, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2839_valid : lpqSparseCertificateCheck lpqOrder10Cert2839 = true := by
  decide +kernel

theorem lpqOrder10Cert2839_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2839 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2839_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2839.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2839 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2839 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2839 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2839 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2839 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2839 lpqOrder10Cert2839_semantic_valid) s

theorem lpqOrder10Cert2839_real_primal_bound (x : Fin lpqOrder10Cert2839.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2839 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2839 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2839 lpqOrder10Cert2839_valid x h

def lpqOrder10Cert2840 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8003,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 4, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 1, 6, 1, 7, 9, 9, 0, 1, 1, 0, 1, 8, 7, 2, 8, 9, 0, 1, 2, 2, 1, 8, 9, 8, 3, 9, 0, 0, 2, 3, 3, 6, 9, 7, 9, 4, 0, 1, 1, 3, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 1, 6, 6, 8, 8, 9, 0, 6, 1, 0, 1, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 9, 0, 0, 2, 8, 3, 6, 9, 7, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 4), (2, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2840_valid : lpqSparseCertificateCheck lpqOrder10Cert2840 = true := by
  decide +kernel

theorem lpqOrder10Cert2840_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2840 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2840_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2840.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2840 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2840 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2840 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2840 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2840 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2840 lpqOrder10Cert2840_semantic_valid) s

theorem lpqOrder10Cert2840_real_primal_bound (x : Fin lpqOrder10Cert2840.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2840 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2840 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2840 lpqOrder10Cert2840_valid x h

def lpqOrder10Cert2841 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8004,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 9, 9, 0, 1, 1, 0, 1, 8, 7, 2, 8, 8, 0, 1, 2, 2, 1, 8, 9, 8, 3, 8, 0, 0, 2, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 3, 6, 9, 7, 9, 9, 0, 1, 1, 3, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2841_valid : lpqSparseCertificateCheck lpqOrder10Cert2841 = true := by
  decide +kernel

theorem lpqOrder10Cert2841_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2841 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2841_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2841.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2841 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2841 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2841 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2841 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2841 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2841 lpqOrder10Cert2841_semantic_valid) s

theorem lpqOrder10Cert2841_real_primal_bound (x : Fin lpqOrder10Cert2841.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2841 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2841 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2841 lpqOrder10Cert2841_valid x h

def lpqOrder10Cert2842 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8006,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 3, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 6, 7, 2, 8, 8, 0, 1, 2, 1, 1, 8, 8, 7, 3, 8, 0, 0, 1, 3, 3, 8, 8, 7, 8, 4, 0, 0, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 0, 1, 6, 6, 7, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 7, 8, 8, 0, 0, 1, 8, 1, 6, 9, 7, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2842_valid : lpqSparseCertificateCheck lpqOrder10Cert2842 = true := by
  decide +kernel

theorem lpqOrder10Cert2842_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2842 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2842_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2842.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2842 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2842 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2842 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2842 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2842 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2842 lpqOrder10Cert2842_semantic_valid) s

theorem lpqOrder10Cert2842_real_primal_bound (x : Fin lpqOrder10Cert2842.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2842 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2842 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2842 lpqOrder10Cert2842_valid x h

def lpqOrder10Cert2843 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8007,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 4, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 1, 6, 1, 7, 8, 9, 0, 1, 1, 1, 1, 8, 7, 2, 8, 9, 0, 1, 2, 2, 1, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 6, 9, 7, 9, 4, 0, 1, 1, 1, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 1, 6, 6, 8, 8, 9, 0, 6, 1, 0, 1, 6, 7, 7, 8, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 1, 6, 9, 7, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (2, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2843_valid : lpqSparseCertificateCheck lpqOrder10Cert2843 = true := by
  decide +kernel

theorem lpqOrder10Cert2843_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2843 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2843_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2843.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2843 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2843 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2843 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2843 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2843 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2843 lpqOrder10Cert2843_semantic_valid) s

theorem lpqOrder10Cert2843_real_primal_bound (x : Fin lpqOrder10Cert2843.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2843 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2843 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2843 lpqOrder10Cert2843_valid x h

def lpqOrder10Cert2844 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8008,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 8, 7, 2, 8, 8, 0, 1, 2, 2, 1, 8, 8, 8, 3, 8, 0, 0, 1, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 6, 9, 7, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2844_valid : lpqSparseCertificateCheck lpqOrder10Cert2844 = true := by
  decide +kernel

theorem lpqOrder10Cert2844_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2844 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2844_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2844.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2844 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2844 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2844 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2844 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2844 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2844 lpqOrder10Cert2844_semantic_valid) s

theorem lpqOrder10Cert2844_real_primal_bound (x : Fin lpqOrder10Cert2844.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2844 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2844 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2844 lpqOrder10Cert2844_valid x h

def lpqOrder10Cert2845 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8013,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 1, 2, 4, 2, 4, 0, 2, 3, 3, 1, 3, 2, 4, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 3, 8, 6, 8, 7, 4, 8, 0, 0, 4, 0, 8, 6, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2845_valid : lpqSparseCertificateCheck lpqOrder10Cert2845 = true := by
  decide +kernel

theorem lpqOrder10Cert2845_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2845 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2845_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2845.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2845 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2845 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2845 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2845 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2845 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2845 lpqOrder10Cert2845_semantic_valid) s

theorem lpqOrder10Cert2845_real_primal_bound (x : Fin lpqOrder10Cert2845.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2845 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2845 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2845 lpqOrder10Cert2845_valid x h

def lpqOrder10Cert2846 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8014,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 4, 5, 3, 1, 5, 3, 4, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 2, 3, 5, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 4, 2, 0, 4, 2, 3, 3, 5, 1, 1, 2, 2, 4, 0, 2, 1, 1, 3, 1, 1, 4, 2, 2, 2, 0, 3, 2, 4, 2, 2, 1, 1, 3, 1, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 9, 0, 5, 6, 1, 8, 8, 9, 0, 1, 9, 0, 5, 8, 6, 2, 7, 9, 9, 0, 2, 2, 7, 8, 6, 7, 3, 9, 9, 0, 3, 3, 7, 5, 6, 7, 7, 4, 9, 0, 9, 0, 4, 5, 6, 8, 8, 9, 5, 0, 9, 0, 5, 6, 6, 8, 8, 9, 0, 6, 9, 0, 5, 8, 6, 7, 7, 9, 9, 0, 7, 2, 7, 8, 6, 8, 8, 9, 0, 0, 2, 8, 5, 5, 6, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(1, 2), (1, 3), (1, 9), (4, 6), (4, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2846_valid : lpqSparseCertificateCheck lpqOrder10Cert2846 = true := by
  decide +kernel

theorem lpqOrder10Cert2846_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2846 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2846_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2846.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2846 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2846 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2846 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2846 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2846 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2846 lpqOrder10Cert2846_semantic_valid) s

theorem lpqOrder10Cert2846_real_primal_bound (x : Fin lpqOrder10Cert2846.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2846 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2846 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2846 lpqOrder10Cert2846_valid x h

def lpqOrder10Cert2847 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8016,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 8, 8, 0, 1, 1, 1, 2, 8, 6, 2, 9, 9, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 1, 3, 3, 8, 8, 9, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 8, 8, 0, 6, 1, 1, 2, 8, 7, 7, 8, 8, 0, 1, 7, 1, 2, 8, 8, 6, 8, 8, 0, 1, 1, 8, 3, 8, 6, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2847_valid : lpqSparseCertificateCheck lpqOrder10Cert2847 = true := by
  decide +kernel

theorem lpqOrder10Cert2847_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2847 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2847_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2847.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2847 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2847 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2847 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2847 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2847 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2847 lpqOrder10Cert2847_semantic_valid) s

theorem lpqOrder10Cert2847_real_primal_bound (x : Fin lpqOrder10Cert2847.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2847 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2847 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2847 lpqOrder10Cert2847_valid x h

def lpqOrder10Cert2848 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8018,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 8, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 2, 2, 1, 8, 8, 8, 3, 8, 0, 1, 1, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 8, 8, 0, 6, 1, 1, 1, 8, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2848_valid : lpqSparseCertificateCheck lpqOrder10Cert2848 = true := by
  decide +kernel

theorem lpqOrder10Cert2848_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2848 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2848_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2848.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2848 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2848 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2848 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2848 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2848 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2848 lpqOrder10Cert2848_semantic_valid) s

theorem lpqOrder10Cert2848_real_primal_bound (x : Fin lpqOrder10Cert2848.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2848 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2848 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2848 lpqOrder10Cert2848_valid x h

def lpqOrder10Cert2849 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8022,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 7, 7, 1, 6, 8, 8, 8, 1, 1, 6, 7, 7, 6, 2, 8, 8, 8, 2, 2, 6, 7, 5, 6, 6, 3, 8, 8, 8, 9, 3, 3, 5, 6, 6, 8, 4, 8, 8, 9, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 7, 7, 6, 6, 8, 8, 8, 6, 1, 6, 7, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 6, 8, 8, 8, 8, 9, 8, 3, 7, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2849_valid : lpqSparseCertificateCheck lpqOrder10Cert2849 = true := by
  decide +kernel

theorem lpqOrder10Cert2849_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2849 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2849_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2849.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2849 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2849 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2849 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2849 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2849 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2849 lpqOrder10Cert2849_semantic_valid) s

theorem lpqOrder10Cert2849_real_primal_bound (x : Fin lpqOrder10Cert2849.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2849 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2849 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2849 lpqOrder10Cert2849_valid x h

def lpqOrder10Cert2850 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8023,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 7, 7, 1, 6, 8, 8, 8, 1, 1, 6, 7, 7, 6, 2, 8, 8, 8, 2, 2, 6, 7, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 7, 7, 6, 6, 8, 8, 8, 6, 1, 6, 7, 7, 7, 7, 8, 8, 0, 1, 7, 7, 7, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 7, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2850_valid : lpqSparseCertificateCheck lpqOrder10Cert2850 = true := by
  decide +kernel

theorem lpqOrder10Cert2850_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2850 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2850_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2850.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2850 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2850 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2850 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2850 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2850 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2850 lpqOrder10Cert2850_semantic_valid) s

theorem lpqOrder10Cert2850_real_primal_bound (x : Fin lpqOrder10Cert2850.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2850 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2850 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2850 lpqOrder10Cert2850_valid x h

def lpqOrder10Cert2851 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8024,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 3, 1, 2, 2, 2, 4, 0, 3, 3, 3, 1, 3, 1, 3, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 1, 0, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 8, 0, 1, 3, 1, 3, 8, 8, 8, 7, 4, 0, 0, 1, 4, 1, 5, 6, 8, 7, 8, 5, 0, 1, 0, 1, 6, 6, 8, 7, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 0, 1, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(0, 3), (3, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2851_valid : lpqSparseCertificateCheck lpqOrder10Cert2851 = true := by
  decide +kernel

theorem lpqOrder10Cert2851_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2851 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2851_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2851.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2851 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2851 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2851 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2851 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2851 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2851 lpqOrder10Cert2851_semantic_valid) s

theorem lpqOrder10Cert2851_real_primal_bound (x : Fin lpqOrder10Cert2851.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2851 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2851 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2851 lpqOrder10Cert2851_valid x h

def lpqOrder10Cert2852 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8025,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 4, 3, 1, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 0, 7, 6, 2, 8, 8, 0, 2, 2, 1, 0, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 3), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2852_valid : lpqSparseCertificateCheck lpqOrder10Cert2852 = true := by
  decide +kernel

theorem lpqOrder10Cert2852_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2852 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2852_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2852.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2852 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2852 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2852 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2852 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2852 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2852 lpqOrder10Cert2852_semantic_valid) s

theorem lpqOrder10Cert2852_real_primal_bound (x : Fin lpqOrder10Cert2852.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2852 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2852 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2852 lpqOrder10Cert2852_valid x h

def lpqOrder10Cert2853 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8026,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 0, 1, 0, 1, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 0, 7, 6, 2, 8, 8, 0, 2, 2, 2, 0, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 7, 9, 9, 5, 1, 0, 1, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 0, 7, 7, 7, 9, 9, 0, 1, 7, 1, 0, 7, 8, 8, 8, 8, 0, 1, 1, 8, 3, 9, 7, 7, 9, 9, 0, 1, 0, 3, 9],
  demands := [(5, 6), (5, 8), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2853_valid : lpqSparseCertificateCheck lpqOrder10Cert2853 = true := by
  decide +kernel

theorem lpqOrder10Cert2853_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2853 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2853_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2853.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2853 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2853 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2853 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2853 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2853 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2853 lpqOrder10Cert2853_semantic_valid) s

theorem lpqOrder10Cert2853_real_primal_bound (x : Fin lpqOrder10Cert2853.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2853 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2853 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2853 lpqOrder10Cert2853_valid x h

def lpqOrder10Cert2854 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8027,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 0, 7, 6, 2, 8, 8, 0, 2, 2, 2, 0, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2854_valid : lpqSparseCertificateCheck lpqOrder10Cert2854 = true := by
  decide +kernel

theorem lpqOrder10Cert2854_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2854 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2854_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2854.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2854 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2854 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2854 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2854 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2854 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2854 lpqOrder10Cert2854_semantic_valid) s

theorem lpqOrder10Cert2854_real_primal_bound (x : Fin lpqOrder10Cert2854.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2854 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2854 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2854 lpqOrder10Cert2854_valid x h

def lpqOrder10Cert2855 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8034,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 9, 9, 0, 2, 2, 0, 7, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 7, 7, 4, 9, 0, 0, 0, 4, 9, 9, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 6, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2855_valid : lpqSparseCertificateCheck lpqOrder10Cert2855 = true := by
  decide +kernel

theorem lpqOrder10Cert2855_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2855 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2855_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2855.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2855 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2855 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2855 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2855 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2855 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2855 lpqOrder10Cert2855_semantic_valid) s

theorem lpqOrder10Cert2855_real_primal_bound (x : Fin lpqOrder10Cert2855.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2855 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2855 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2855 lpqOrder10Cert2855_valid x h

def lpqOrder10Cert2856 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8035,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 0, 8, 6, 2, 8, 9, 0, 2, 1, 2, 0, 7, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 7, 8, 9, 4, 0, 1, 0, 0, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 0, 7, 7, 8, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 7, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2856_valid : lpqSparseCertificateCheck lpqOrder10Cert2856 = true := by
  decide +kernel

theorem lpqOrder10Cert2856_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2856 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2856_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2856.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2856 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2856 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2856 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2856 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2856 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2856 lpqOrder10Cert2856_semantic_valid) s

theorem lpqOrder10Cert2856_real_primal_bound (x : Fin lpqOrder10Cert2856.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2856 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2856 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2856 lpqOrder10Cert2856_valid x h

def lpqOrder10Cert2857 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8036,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 0, 8, 6, 2, 7, 8, 0, 2, 1, 2, 0, 7, 7, 8, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 0, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 7, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 3), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2857_valid : lpqSparseCertificateCheck lpqOrder10Cert2857 = true := by
  decide +kernel

theorem lpqOrder10Cert2857_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2857 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2857_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2857.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2857 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2857 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2857 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2857 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2857 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2857 lpqOrder10Cert2857_semantic_valid) s

theorem lpqOrder10Cert2857_real_primal_bound (x : Fin lpqOrder10Cert2857.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2857 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2857 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2857 lpqOrder10Cert2857_valid x h

def lpqOrder10Cert2858 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8037,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 4, 4, 5, 1, 3, 3, 5, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 5, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 0, 7, 6, 2, 7, 8, 0, 2, 1, 1, 0, 7, 7, 6, 3, 8, 0, 1, 3, 3, 3, 8, 8, 6, 8, 4, 0, 1, 0, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 0, 7, 7, 6, 7, 8, 0, 1, 7, 0, 0, 8, 8, 6, 8, 8, 0, 1, 0, 8, 0, 9, 7, 6, 9, 9, 0, 1, 0, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2858_valid : lpqSparseCertificateCheck lpqOrder10Cert2858 = true := by
  decide +kernel

theorem lpqOrder10Cert2858_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2858 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2858_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2858.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2858 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2858 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2858 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2858 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2858 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2858 lpqOrder10Cert2858_semantic_valid) s

theorem lpqOrder10Cert2858_real_primal_bound (x : Fin lpqOrder10Cert2858.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2858 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2858 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2858 lpqOrder10Cert2858_valid x h

def lpqOrder10Cert2859 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8038,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 2, 0, 8, 6, 2, 8, 8, 0, 2, 1, 2, 0, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 7, 8, 8, 4, 0, 2, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 2, 0, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 2, 0, 8, 0, 9, 7, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2859_valid : lpqSparseCertificateCheck lpqOrder10Cert2859 = true := by
  decide +kernel

theorem lpqOrder10Cert2859_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2859 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2859_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2859.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2859 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2859 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2859 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2859 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2859 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2859 lpqOrder10Cert2859_semantic_valid) s

theorem lpqOrder10Cert2859_real_primal_bound (x : Fin lpqOrder10Cert2859.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2859 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2859 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2859 lpqOrder10Cert2859_valid x h

def lpqOrder10Cert2860 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8039,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 6, 7, 9, 0, 1, 0, 1, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 0, 7, 6, 2, 8, 8, 0, 2, 1, 2, 3, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 6, 7, 9, 5, 1, 0, 1, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 0, 7, 7, 6, 7, 9, 0, 1, 7, 1, 0, 7, 8, 8, 8, 8, 0, 1, 1, 8, 3, 9, 7, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 2), (5, 6), (5, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2860_valid : lpqSparseCertificateCheck lpqOrder10Cert2860 = true := by
  decide +kernel

theorem lpqOrder10Cert2860_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2860 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2860_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2860.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2860 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2860 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2860 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2860 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2860 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2860 lpqOrder10Cert2860_semantic_valid) s

theorem lpqOrder10Cert2860_real_primal_bound (x : Fin lpqOrder10Cert2860.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2860 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2860 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2860 lpqOrder10Cert2860_valid x h

def lpqOrder10Cert2861 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8040,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 0, 8, 6, 2, 8, 8, 0, 2, 1, 2, 0, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 0, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2861_valid : lpqSparseCertificateCheck lpqOrder10Cert2861 = true := by
  decide +kernel

theorem lpqOrder10Cert2861_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2861 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2861_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2861.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2861 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2861 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2861 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2861 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2861 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2861 lpqOrder10Cert2861_semantic_valid) s

theorem lpqOrder10Cert2861_real_primal_bound (x : Fin lpqOrder10Cert2861.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2861 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2861 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2861 lpqOrder10Cert2861_valid x h

def lpqOrder10Cert2862 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8050,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 9, 9, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2862_valid : lpqSparseCertificateCheck lpqOrder10Cert2862 = true := by
  decide +kernel

theorem lpqOrder10Cert2862_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2862 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2862_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2862.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2862 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2862 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2862 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2862 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2862 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2862 lpqOrder10Cert2862_semantic_valid) s

theorem lpqOrder10Cert2862_real_primal_bound (x : Fin lpqOrder10Cert2862.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2862 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2862 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2862 lpqOrder10Cert2862_valid x h

def lpqOrder10Cert2863 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8051,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 1, 3, 1, 2, 1, 2, 0, 2, 2, 3, 3, 1, 1, 2, 1, 4, 2, 0, 4, 3, 3, 1, 3, 2, 3, 2, 2, 4, 0, 5, 3, 3, 1, 4, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 4, 1, 3, 3, 3, 2, 0, 2, 2, 1, 2, 3, 1, 1, 3, 2, 2, 0, 2, 1, 2, 1, 1, 3, 1, 4, 2, 2, 0, 3, 2, 2, 2, 2, 4, 1, 1, 1, 3, 0, 3, 1, 1, 3, 1, 4, 2, 2, 2, 3, 0],
  parents := [0, 7, 6, 7, 8, 0, 8, 0, 5, 0, 7, 1, 6, 7, 8, 8, 1, 1, 6, 1, 7, 6, 2, 7, 8, 8, 2, 1, 6, 1, 7, 7, 6, 3, 8, 0, 1, 3, 5, 3, 5, 6, 6, 7, 4, 8, 8, 0, 4, 0, 5, 7, 6, 7, 8, 5, 8, 0, 5, 0, 7, 6, 6, 7, 8, 8, 6, 1, 6, 1, 7, 7, 6, 7, 8, 0, 1, 7, 5, 0, 5, 6, 6, 7, 8, 8, 8, 0, 8, 0, 9, 9, 6, 9, 8, 0, 1, 0, 5, 9],
  demands := [(0, 2), (2, 3), (3, 8), (4, 7), (4, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(170, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2863_valid : lpqSparseCertificateCheck lpqOrder10Cert2863 = true := by
  decide +kernel

theorem lpqOrder10Cert2863_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2863 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2863_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2863.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2863 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2863 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2863 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2863 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2863 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2863 lpqOrder10Cert2863_semantic_valid) s

theorem lpqOrder10Cert2863_real_primal_bound (x : Fin lpqOrder10Cert2863.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2863 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2863 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2863 lpqOrder10Cert2863_valid x h

def lpqOrder10Cert2864 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8052,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 1, 4, 2, 0, 2, 4, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 5, 1, 3, 3, 1, 3, 5, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 5, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 7, 7, 0, 1, 0, 3, 0, 9, 1, 6, 8, 7, 0, 1, 3, 1, 1, 9, 6, 2, 8, 7, 0, 2, 3, 2, 1, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 9, 8, 7, 4, 0, 1, 4, 3, 0, 5, 9, 8, 7, 7, 5, 1, 0, 3, 0, 9, 6, 6, 8, 7, 0, 6, 3, 1, 1, 7, 9, 8, 7, 7, 0, 1, 7, 3, 0, 9, 8, 8, 8, 7, 0, 1, 3, 8, 1, 9, 9, 6, 9, 7, 0, 1, 0, 1, 9],
  demands := [(0, 2), (1, 4), (2, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2864_valid : lpqSparseCertificateCheck lpqOrder10Cert2864 = true := by
  decide +kernel

theorem lpqOrder10Cert2864_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2864 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2864_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2864.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2864 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2864 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2864 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2864 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2864 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2864 lpqOrder10Cert2864_semantic_valid) s

theorem lpqOrder10Cert2864_real_primal_bound (x : Fin lpqOrder10Cert2864.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2864 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2864 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2864 lpqOrder10Cert2864_valid x h

def lpqOrder10Cert2865 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8053,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 4, 4, 6, 3, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 4, 6, 2, 2, 0, 5, 5, 1, 1, 3, 1, 3, 3, 3, 5, 0, 2, 4, 4, 2, 1, 1, 3, 3, 5, 2, 0, 4, 4, 2, 3, 5, 1, 1, 1, 4, 4, 0, 2, 2, 3, 5, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 7, 0, 0, 2, 2, 0, 6, 1, 9, 9, 7, 0, 1, 2, 2, 0, 9, 6, 2, 7, 7, 0, 0, 2, 2, 2, 9, 6, 7, 3, 7, 0, 0, 3, 3, 3, 9, 6, 7, 7, 4, 0, 0, 4, 4, 2, 5, 6, 9, 9, 7, 5, 0, 2, 2, 0, 6, 6, 9, 9, 7, 0, 6, 2, 2, 0, 9, 6, 7, 7, 7, 0, 0, 7, 2, 2, 9, 6, 8, 8, 8, 0, 0, 2, 8, 2, 9, 6, 9, 9, 7, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2865_valid : lpqSparseCertificateCheck lpqOrder10Cert2865 = true := by
  decide +kernel

theorem lpqOrder10Cert2865_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2865 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2865_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2865.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2865 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2865 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2865 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2865 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2865 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2865 lpqOrder10Cert2865_semantic_valid) s

theorem lpqOrder10Cert2865_real_primal_bound (x : Fin lpqOrder10Cert2865.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2865 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2865 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2865 lpqOrder10Cert2865_valid x h

def lpqOrder10Cert2866 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8054,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 1, 3, 8, 6, 2, 7, 9, 0, 2, 2, 2, 3, 8, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 8, 8, 9, 4, 0, 1, 3, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 1, 3, 8, 7, 7, 7, 9, 0, 1, 7, 1, 3, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 8, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(1, 4), (2, 4), (5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(231, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2866_valid : lpqSparseCertificateCheck lpqOrder10Cert2866 = true := by
  decide +kernel

theorem lpqOrder10Cert2866_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2866 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2866_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2866.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2866 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2866 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2866 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2866 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2866 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2866 lpqOrder10Cert2866_semantic_valid) s

theorem lpqOrder10Cert2866_real_primal_bound (x : Fin lpqOrder10Cert2866.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2866 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2866 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2866 lpqOrder10Cert2866_valid x h

def lpqOrder10Cert2867 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8055,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 3, 3, 1, 4, 0, 2, 2, 2, 5, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 5, 3, 3, 0, 6, 4, 4, 2, 5, 1, 1, 3, 3, 6, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 0, 1, 3, 4, 0, 9, 1, 6, 7, 8, 0, 1, 1, 1, 3, 9, 6, 2, 7, 8, 0, 2, 2, 2, 3, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 9, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 7, 7, 9, 9, 5, 1, 3, 4, 0, 9, 6, 6, 7, 8, 0, 6, 1, 1, 3, 9, 7, 7, 7, 8, 0, 1, 7, 1, 3, 9, 8, 8, 7, 8, 0, 1, 1, 8, 4, 9, 7, 7, 9, 9, 0, 1, 3, 4, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 8), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(227, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2867_valid : lpqSparseCertificateCheck lpqOrder10Cert2867 = true := by
  decide +kernel

theorem lpqOrder10Cert2867_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2867 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2867_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2867.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2867 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2867 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2867 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2867 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2867 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2867 lpqOrder10Cert2867_semantic_valid) s

theorem lpqOrder10Cert2867_real_primal_bound (x : Fin lpqOrder10Cert2867.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2867 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2867 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2867 lpqOrder10Cert2867_valid x h

def lpqOrder10Cert2868 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8056,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 7, 8, 0, 2, 2, 2, 3, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 3, 8, 7, 7, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 8, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2868_valid : lpqSparseCertificateCheck lpqOrder10Cert2868 = true := by
  decide +kernel

theorem lpqOrder10Cert2868_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2868 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2868_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2868.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2868 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2868 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2868 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2868 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2868 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2868 lpqOrder10Cert2868_semantic_valid) s

theorem lpqOrder10Cert2868_real_primal_bound (x : Fin lpqOrder10Cert2868.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2868 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2868 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2868 lpqOrder10Cert2868_valid x h

def lpqOrder10Cert2869 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8057,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 4, 5, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 7, 8, 0, 2, 2, 1, 3, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 6, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 3, 8, 7, 7, 7, 8, 0, 1, 7, 1, 3, 8, 8, 6, 8, 8, 0, 1, 1, 8, 0, 9, 8, 7, 9, 9, 0, 1, 3, 0, 9],
  demands := [(0, 2), (2, 4), (5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2869_valid : lpqSparseCertificateCheck lpqOrder10Cert2869 = true := by
  decide +kernel

theorem lpqOrder10Cert2869_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2869 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2869_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2869.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2869 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2869 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2869 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2869 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2869 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2869 lpqOrder10Cert2869_semantic_valid) s

theorem lpqOrder10Cert2869_real_primal_bound (x : Fin lpqOrder10Cert2869.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2869 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2869 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2869 lpqOrder10Cert2869_valid x h

def lpqOrder10Cert2870 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8058,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 3, 3, 1, 4, 0, 2, 2, 2, 5, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 5, 3, 3, 0, 6, 4, 4, 2, 5, 1, 1, 3, 3, 6, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 0, 1, 3, 3, 0, 9, 1, 6, 7, 8, 0, 1, 1, 1, 3, 9, 6, 2, 7, 8, 0, 2, 2, 2, 3, 9, 7, 7, 3, 8, 0, 1, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 7, 9, 9, 5, 1, 3, 3, 0, 9, 6, 6, 7, 8, 0, 6, 1, 1, 3, 9, 7, 7, 7, 8, 0, 1, 7, 1, 3, 9, 8, 8, 8, 8, 0, 1, 1, 8, 3, 9, 7, 7, 9, 9, 0, 1, 3, 3, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 8), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(231, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2870_valid : lpqSparseCertificateCheck lpqOrder10Cert2870 = true := by
  decide +kernel

theorem lpqOrder10Cert2870_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2870 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2870_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2870.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2870 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2870 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2870 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2870 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2870 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2870 lpqOrder10Cert2870_semantic_valid) s

theorem lpqOrder10Cert2870_real_primal_bound (x : Fin lpqOrder10Cert2870.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2870 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2870 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2870 lpqOrder10Cert2870_valid x h

def lpqOrder10Cert2871 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8059,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 7, 8, 0, 2, 2, 2, 3, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 3, 8, 7, 7, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 8, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2871_valid : lpqSparseCertificateCheck lpqOrder10Cert2871 = true := by
  decide +kernel

theorem lpqOrder10Cert2871_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2871 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2871_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2871.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2871 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2871 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2871 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2871 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2871 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2871 lpqOrder10Cert2871_semantic_valid) s

theorem lpqOrder10Cert2871_real_primal_bound (x : Fin lpqOrder10Cert2871.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2871 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2871 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2871 lpqOrder10Cert2871_valid x h

def lpqOrder10Cert2872 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8072,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 9, 9, 1, 0, 0, 1, 7, 6, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 8, 9, 0, 3, 3, 0, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2872_valid : lpqSparseCertificateCheck lpqOrder10Cert2872 = true := by
  decide +kernel

theorem lpqOrder10Cert2872_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2872 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2872_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2872.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2872 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2872 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2872 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2872 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2872 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2872 lpqOrder10Cert2872_semantic_valid) s

theorem lpqOrder10Cert2872_real_primal_bound (x : Fin lpqOrder10Cert2872.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2872 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2872 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2872 lpqOrder10Cert2872_valid x h

def lpqOrder10Cert2873 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8073,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 0, 7, 6, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 0, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2873_valid : lpqSparseCertificateCheck lpqOrder10Cert2873 = true := by
  decide +kernel

theorem lpqOrder10Cert2873_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2873 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2873_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2873.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2873 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2873 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2873 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2873 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2873 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2873 lpqOrder10Cert2873_semantic_valid) s

theorem lpqOrder10Cert2873_real_primal_bound (x : Fin lpqOrder10Cert2873.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2873 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2873 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2873 lpqOrder10Cert2873_valid x h

def lpqOrder10Cert2874 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8076,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 5, 4, 0, 4, 2, 4, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 0, 0, 8, 1, 6, 8, 7, 0, 1, 0, 1, 0, 8, 6, 2, 8, 7, 0, 2, 0, 2, 0, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 0, 4, 5, 8, 8, 7, 7, 5, 1, 0, 0, 0, 8, 6, 6, 8, 7, 0, 6, 0, 1, 0, 7, 8, 8, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 8, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (2, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2874_valid : lpqSparseCertificateCheck lpqOrder10Cert2874 = true := by
  decide +kernel

theorem lpqOrder10Cert2874_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2874 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2874_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2874.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2874 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2874 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2874 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2874 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2874 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2874 lpqOrder10Cert2874_semantic_valid) s

theorem lpqOrder10Cert2874_real_primal_bound (x : Fin lpqOrder10Cert2874.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2874 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2874 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2874 lpqOrder10Cert2874_valid x h

def lpqOrder10Cert2875 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8077,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 3, 1, 3, 5, 5, 5, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 1, 1, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 6, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 8, 0, 1, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 1, 5, 6, 7, 7, 8, 5, 0, 1, 1, 1, 6, 6, 7, 7, 8, 0, 6, 1, 1, 1, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2875_valid : lpqSparseCertificateCheck lpqOrder10Cert2875 = true := by
  decide +kernel

theorem lpqOrder10Cert2875_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2875 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2875_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2875.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2875 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2875 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2875 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2875 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2875 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2875 lpqOrder10Cert2875_semantic_valid) s

theorem lpqOrder10Cert2875_real_primal_bound (x : Fin lpqOrder10Cert2875.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2875 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2875 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2875 lpqOrder10Cert2875_valid x h

def lpqOrder10Cert2876 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8078,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 5, 3, 3, 0, 6, 2, 4, 2, 5, 1, 1, 3, 3, 6, 0, 4, 2, 4, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 3, 0, 7, 1, 6, 8, 8, 0, 1, 3, 1, 3, 7, 6, 2, 8, 8, 0, 2, 3, 2, 3, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 7, 7, 5, 1, 0, 3, 0, 7, 6, 6, 8, 8, 0, 6, 3, 1, 3, 7, 8, 8, 7, 7, 0, 1, 7, 3, 0, 7, 8, 8, 8, 8, 0, 1, 3, 8, 3, 9, 8, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2876_valid : lpqSparseCertificateCheck lpqOrder10Cert2876 = true := by
  decide +kernel

theorem lpqOrder10Cert2876_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2876 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2876_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2876.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2876 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2876 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2876 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2876 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2876 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2876 lpqOrder10Cert2876_semantic_valid) s

theorem lpqOrder10Cert2876_real_primal_bound (x : Fin lpqOrder10Cert2876.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2876 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2876 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2876 lpqOrder10Cert2876_valid x h

def lpqOrder10Cert2877 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8079,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 4, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 0, 0, 8, 1, 6, 8, 8, 0, 1, 0, 1, 0, 8, 6, 2, 8, 8, 0, 2, 0, 2, 0, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 7, 7, 5, 1, 0, 0, 0, 8, 6, 6, 8, 8, 0, 6, 0, 1, 0, 7, 8, 8, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 8, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2877_valid : lpqSparseCertificateCheck lpqOrder10Cert2877 = true := by
  decide +kernel

theorem lpqOrder10Cert2877_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2877 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2877_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2877.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2877 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2877 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2877 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2877 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2877 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2877 lpqOrder10Cert2877_semantic_valid) s

theorem lpqOrder10Cert2877_real_primal_bound (x : Fin lpqOrder10Cert2877.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2877 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2877 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2877 lpqOrder10Cert2877_valid x h

def lpqOrder10Cert2878 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8084,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 1, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 8, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 2, 1, 1, 8, 8, 6, 3, 8, 0, 1, 1, 3, 3, 8, 8, 6, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 8, 8, 0, 6, 1, 1, 1, 8, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 0, 9, 9, 6, 9, 9, 0, 1, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(98, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2878_valid : lpqSparseCertificateCheck lpqOrder10Cert2878 = true := by
  decide +kernel

theorem lpqOrder10Cert2878_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2878 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2878_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2878.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2878 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2878 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2878 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2878 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2878 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2878 lpqOrder10Cert2878_semantic_valid) s

theorem lpqOrder10Cert2878_real_primal_bound (x : Fin lpqOrder10Cert2878.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2878 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2878 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2878 lpqOrder10Cert2878_valid x h

def lpqOrder10Cert2879 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8085,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 1, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 6, 7, 2, 8, 8, 0, 1, 2, 2, 2, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 1, 1, 6, 6, 7, 8, 8, 0, 6, 1, 1, 1, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2879_valid : lpqSparseCertificateCheck lpqOrder10Cert2879 = true := by
  decide +kernel

theorem lpqOrder10Cert2879_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2879 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2879_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2879.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2879 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2879 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2879 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2879 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2879 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2879 lpqOrder10Cert2879_semantic_valid) s

theorem lpqOrder10Cert2879_real_primal_bound (x : Fin lpqOrder10Cert2879.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2879 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2879 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2879 lpqOrder10Cert2879_valid x h

end Erdos23
