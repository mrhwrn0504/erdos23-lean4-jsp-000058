module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2208 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5270,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 1, 5, 1, 3, 2, 4, 0, 2, 2, 7, 5, 1, 3, 1, 6, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 4, 2, 2, 0, 7, 5, 3, 3, 1, 6, 3, 7, 5, 7, 0, 2, 8, 4, 6, 1, 1, 5, 3, 5, 2, 0, 6, 2, 4, 1, 5, 1, 3, 3, 8, 6, 0, 4, 2, 7, 1, 3, 1, 3, 4, 2, 4, 0, 2, 3, 3, 1, 1, 1, 6, 4, 2, 2, 0, 5, 2, 6, 4, 6, 1, 1, 7, 3, 5, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 2, 5, 7, 1, 8, 8, 9, 0, 1, 2, 1, 5, 7, 8, 2, 8, 9, 0, 1, 2, 2, 5, 7, 8, 8, 3, 9, 0, 1, 2, 3, 5, 5, 8, 7, 8, 4, 9, 1, 0, 2, 4, 5, 8, 7, 8, 9, 5, 1, 0, 2, 5, 7, 6, 8, 8, 9, 0, 6, 2, 1, 5, 7, 8, 7, 8, 9, 0, 1, 7, 2, 5, 7, 8, 8, 8, 9, 0, 1, 2, 8, 5, 5, 8, 7, 8, 9, 9, 1, 0, 2, 9],
  demands := [(0, 1), (0, 3), (1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 81, 25, 49, 49, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (167, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2208_valid : lpqSparseCertificateCheck lpqOrder10Cert2208 = true := by
  decide +kernel

theorem lpqOrder10Cert2208_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2208 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2208_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2208.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2208 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2208 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2208 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2208 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2208 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2208 lpqOrder10Cert2208_semantic_valid) s

theorem lpqOrder10Cert2208_real_primal_bound (x : Fin lpqOrder10Cert2208.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2208 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2208 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2208 lpqOrder10Cert2208_valid x h

def lpqOrder10Cert2209 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5271,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 1, 5, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 1, 5, 1, 3, 3, 4, 4, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 9, 5, 7, 1, 8, 8, 9, 9, 1, 2, 1, 8, 7, 8, 2, 8, 9, 0, 1, 2, 2, 8, 7, 8, 8, 3, 9, 9, 1, 2, 3, 8, 5, 8, 8, 8, 4, 9, 1, 0, 9, 4, 5, 8, 7, 8, 9, 5, 1, 0, 9, 5, 7, 6, 8, 8, 9, 9, 6, 2, 1, 8, 7, 8, 7, 8, 9, 0, 1, 7, 2, 5, 7, 8, 8, 8, 9, 9, 1, 2, 8, 8, 5, 8, 8, 8, 9, 9, 1, 0, 9, 9],
  demands := [(0, 1), (0, 3), (4, 6), (4, 7), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (231, ((25 : ℚ) / (2 : ℚ))), (429, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2209_valid : lpqSparseCertificateCheck lpqOrder10Cert2209 = true := by
  decide +kernel

theorem lpqOrder10Cert2209_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2209 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2209_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2209.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2209 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2209 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2209 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2209 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2209 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2209 lpqOrder10Cert2209_semantic_valid) s

theorem lpqOrder10Cert2209_real_primal_bound (x : Fin lpqOrder10Cert2209.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2209 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2209 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2209 lpqOrder10Cert2209_valid x h

def lpqOrder10Cert2210 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5273,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 5, 3, 1, 3, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 5, 5, 5, 0, 2, 6, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 1, 3, 1, 3, 3, 6, 4, 0, 4, 2, 5, 1, 3, 1, 3, 4, 2, 4, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 4, 4, 4, 1, 1, 5, 3, 3, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 5, 8, 1, 8, 8, 9, 0, 1, 0, 1, 5, 7, 8, 2, 8, 9, 0, 1, 2, 2, 5, 8, 8, 8, 3, 9, 0, 1, 0, 3, 5, 5, 8, 7, 8, 4, 9, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 5, 8, 6, 8, 8, 9, 0, 6, 0, 1, 5, 7, 8, 7, 8, 9, 0, 1, 7, 0, 5, 8, 8, 8, 8, 9, 0, 1, 0, 8, 5, 5, 8, 7, 8, 9, 9, 1, 0, 0, 9],
  demands := [(1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 6), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2210_valid : lpqSparseCertificateCheck lpqOrder10Cert2210 = true := by
  decide +kernel

theorem lpqOrder10Cert2210_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2210 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2210_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2210.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2210 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2210 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2210 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2210 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2210 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2210 lpqOrder10Cert2210_semantic_valid) s

theorem lpqOrder10Cert2210_real_primal_bound (x : Fin lpqOrder10Cert2210.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2210 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2210 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2210 lpqOrder10Cert2210_valid x h

def lpqOrder10Cert2211 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5274,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 1, 3, 1, 3, 3, 4, 4, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 5, 8, 1, 8, 8, 9, 0, 1, 0, 1, 8, 7, 8, 2, 8, 9, 0, 1, 2, 2, 8, 8, 8, 8, 3, 9, 0, 1, 0, 3, 8, 5, 8, 8, 8, 4, 9, 1, 0, 9, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 5, 8, 6, 8, 8, 9, 0, 6, 0, 1, 8, 7, 8, 7, 8, 9, 0, 1, 7, 0, 5, 8, 8, 8, 8, 9, 0, 1, 0, 8, 8, 5, 8, 8, 8, 9, 9, 1, 0, 9, 9],
  demands := [(4, 6), (4, 7), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2211_valid : lpqSparseCertificateCheck lpqOrder10Cert2211 = true := by
  decide +kernel

theorem lpqOrder10Cert2211_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2211 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2211_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2211.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2211 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2211 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2211 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2211 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2211 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2211 lpqOrder10Cert2211_semantic_valid) s

theorem lpqOrder10Cert2211_real_primal_bound (x : Fin lpqOrder10Cert2211.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2211 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2211 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2211 lpqOrder10Cert2211_valid x h

def lpqOrder10Cert2212 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5289,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 4, 4, 3, 5, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 5, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 7, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 0, 0, 8, 8, 7, 3, 9, 0, 1, 0, 3, 3, 9, 9, 7, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 7, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 7, 8, 9, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2212_valid : lpqSparseCertificateCheck lpqOrder10Cert2212 = true := by
  decide +kernel

theorem lpqOrder10Cert2212_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2212 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2212_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2212.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2212 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2212 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2212 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2212 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2212 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2212 lpqOrder10Cert2212_semantic_valid) s

theorem lpqOrder10Cert2212_real_primal_bound (x : Fin lpqOrder10Cert2212.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2212 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2212 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2212 lpqOrder10Cert2212_valid x h

def lpqOrder10Cert2213 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5290,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 2, 2, 3, 1, 3, 3, 1, 2, 4, 0, 2, 4, 3, 5, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 5, 3, 3, 4, 0, 4, 4, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 9, 0, 1, 0, 0, 0, 9, 1, 7, 9, 9, 0, 1, 0, 0, 1, 7, 9, 2, 8, 9, 0, 1, 2, 2, 0, 8, 9, 8, 3, 9, 0, 1, 0, 3, 3, 9, 9, 7, 9, 4, 0, 1, 0, 0, 4, 5, 9, 7, 8, 9, 5, 1, 0, 0, 0, 9, 6, 7, 9, 9, 0, 6, 0, 0, 1, 7, 9, 7, 8, 9, 0, 1, 7, 0, 0, 8, 9, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 2), (2, 4), (5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(41, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2213_valid : lpqSparseCertificateCheck lpqOrder10Cert2213 = true := by
  decide +kernel

theorem lpqOrder10Cert2213_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2213 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2213_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2213.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2213 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2213 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2213 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2213 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2213 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2213 lpqOrder10Cert2213_semantic_valid) s

theorem lpqOrder10Cert2213_real_primal_bound (x : Fin lpqOrder10Cert2213.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2213 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2213 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2213 lpqOrder10Cert2213_valid x h

def lpqOrder10Cert2214 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5292,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 1, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 5, 3, 3, 5, 0, 6, 2, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 9, 0, 1, 0, 0, 2, 7, 1, 9, 9, 9, 0, 1, 2, 2, 1, 7, 9, 2, 8, 9, 0, 1, 2, 2, 2, 8, 9, 8, 3, 9, 0, 1, 0, 3, 3, 7, 9, 9, 9, 4, 0, 1, 2, 2, 4, 5, 9, 7, 8, 9, 5, 1, 0, 0, 2, 7, 6, 9, 9, 9, 0, 6, 2, 2, 1, 7, 9, 7, 8, 9, 0, 1, 7, 0, 2, 8, 9, 8, 8, 9, 0, 1, 0, 8, 2, 7, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 4), (5, 6), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(297, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2214_valid : lpqSparseCertificateCheck lpqOrder10Cert2214 = true := by
  decide +kernel

theorem lpqOrder10Cert2214_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2214 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2214_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2214.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2214 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2214 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2214 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2214 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2214 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2214 lpqOrder10Cert2214_semantic_valid) s

theorem lpqOrder10Cert2214_real_primal_bound (x : Fin lpqOrder10Cert2214.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2214 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2214 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2214 lpqOrder10Cert2214_valid x h

def lpqOrder10Cert2215 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5293,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 9, 0, 1, 0, 0, 0, 9, 1, 9, 9, 9, 0, 1, 0, 0, 1, 7, 9, 2, 8, 9, 0, 1, 2, 2, 2, 8, 9, 8, 3, 9, 0, 1, 0, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 9, 7, 8, 9, 5, 1, 0, 0, 0, 9, 6, 9, 9, 9, 0, 6, 0, 0, 1, 7, 9, 7, 8, 9, 0, 1, 7, 0, 0, 8, 9, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2215_valid : lpqSparseCertificateCheck lpqOrder10Cert2215 = true := by
  decide +kernel

theorem lpqOrder10Cert2215_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2215 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2215_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2215.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2215 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2215 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2215 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2215 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2215 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2215 lpqOrder10Cert2215_semantic_valid) s

theorem lpqOrder10Cert2215_real_primal_bound (x : Fin lpqOrder10Cert2215.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2215 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2215 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2215 lpqOrder10Cert2215_valid x h

def lpqOrder10Cert2216 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5302,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 4, 2, 3, 3, 1, 3, 1, 2, 2, 4, 0, 4, 3, 3, 3, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 2, 8, 1, 9, 8, 9, 0, 1, 0, 1, 1, 7, 9, 2, 8, 9, 0, 1, 2, 0, 2, 8, 8, 7, 3, 9, 0, 1, 0, 3, 1, 8, 9, 9, 8, 4, 0, 1, 2, 1, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 2, 8, 6, 9, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 7, 8, 9, 0, 1, 0, 8, 1, 8, 9, 9, 8, 9, 0, 1, 2, 1, 9],
  demands := [(0, 4), (2, 3), (3, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(299, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2216_valid : lpqSparseCertificateCheck lpqOrder10Cert2216 = true := by
  decide +kernel

theorem lpqOrder10Cert2216_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2216 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2216_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2216.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2216 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2216 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2216 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2216 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2216 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2216 lpqOrder10Cert2216_semantic_valid) s

theorem lpqOrder10Cert2216_real_primal_bound (x : Fin lpqOrder10Cert2216.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2216 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2216 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2216 lpqOrder10Cert2216_valid x h

def lpqOrder10Cert2217 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5303,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 5, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 9, 0, 1, 0, 2, 0, 9, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 9, 8, 8, 3, 9, 0, 1, 2, 3, 1, 9, 9, 9, 8, 4, 0, 1, 0, 1, 4, 5, 9, 7, 8, 9, 5, 1, 0, 2, 0, 9, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 9, 7, 8, 9, 0, 1, 7, 2, 0, 9, 8, 8, 8, 9, 0, 1, 2, 8, 1, 9, 9, 9, 8, 9, 0, 1, 0, 1, 9],
  demands := [(0, 3), (3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(165, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2217_valid : lpqSparseCertificateCheck lpqOrder10Cert2217 = true := by
  decide +kernel

theorem lpqOrder10Cert2217_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2217 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2217_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2217.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2217 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2217 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2217 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2217 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2217 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2217 lpqOrder10Cert2217_semantic_valid) s

theorem lpqOrder10Cert2217_real_primal_bound (x : Fin lpqOrder10Cert2217.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2217 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2217 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2217 lpqOrder10Cert2217_valid x h

def lpqOrder10Cert2218 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5304,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 0, 1, 0, 2, 0, 9, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 0, 9, 8, 8, 3, 9, 0, 1, 2, 3, 3, 9, 9, 7, 9, 4, 0, 1, 0, 1, 4, 5, 9, 7, 9, 9, 5, 1, 0, 2, 0, 9, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 9, 7, 9, 9, 0, 1, 7, 2, 0, 9, 8, 8, 8, 9, 0, 1, 2, 8, 1, 9, 9, 7, 9, 9, 0, 1, 0, 1, 9],
  demands := [(2, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2218_valid : lpqSparseCertificateCheck lpqOrder10Cert2218 = true := by
  decide +kernel

theorem lpqOrder10Cert2218_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2218 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2218_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2218.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2218 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2218 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2218 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2218 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2218 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2218 lpqOrder10Cert2218_semantic_valid) s

theorem lpqOrder10Cert2218_real_primal_bound (x : Fin lpqOrder10Cert2218.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2218 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2218 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2218 lpqOrder10Cert2218_valid x h

def lpqOrder10Cert2219 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5305,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 3, 3, 5, 6, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 2, 0, 7, 1, 8, 8, 9, 0, 1, 2, 1, 2, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 9, 8, 8, 3, 9, 0, 1, 2, 3, 3, 9, 8, 9, 9, 4, 0, 1, 0, 2, 4, 5, 8, 7, 9, 9, 5, 1, 0, 2, 0, 7, 6, 8, 8, 9, 0, 6, 2, 1, 2, 7, 8, 7, 9, 9, 0, 1, 7, 2, 0, 7, 8, 8, 8, 9, 0, 1, 2, 8, 2, 9, 8, 9, 9, 9, 0, 1, 0, 2, 9],
  demands := [(0, 1), (1, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (161, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2219_valid : lpqSparseCertificateCheck lpqOrder10Cert2219 = true := by
  decide +kernel

theorem lpqOrder10Cert2219_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2219 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2219_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2219.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2219 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2219 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2219 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2219 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2219 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2219 lpqOrder10Cert2219_semantic_valid) s

theorem lpqOrder10Cert2219_real_primal_bound (x : Fin lpqOrder10Cert2219.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2219 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2219 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2219 lpqOrder10Cert2219_valid x h

def lpqOrder10Cert2220 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5306,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 4, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 5, 3, 5, 5, 0, 6, 2, 4, 4, 5, 1, 3, 3, 3, 6, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 2, 2, 7, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 7, 8, 8, 3, 9, 0, 1, 2, 3, 3, 7, 9, 9, 9, 4, 0, 1, 2, 1, 4, 5, 8, 7, 8, 9, 5, 1, 0, 2, 2, 7, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 2, 2, 7, 8, 8, 8, 9, 0, 1, 2, 8, 1, 7, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2220_valid : lpqSparseCertificateCheck lpqOrder10Cert2220 = true := by
  decide +kernel

theorem lpqOrder10Cert2220_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2220 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2220_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2220.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2220 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2220 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2220 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2220 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2220 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2220 lpqOrder10Cert2220_semantic_valid) s

theorem lpqOrder10Cert2220_real_primal_bound (x : Fin lpqOrder10Cert2220.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2220 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2220 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2220 lpqOrder10Cert2220_valid x h

def lpqOrder10Cert2221 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5307,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 0, 1, 0, 2, 0, 9, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 9, 8, 8, 3, 9, 0, 1, 2, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 1, 4, 5, 9, 7, 9, 9, 5, 1, 0, 2, 0, 9, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 9, 7, 9, 9, 0, 1, 7, 2, 0, 9, 8, 8, 8, 9, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2221_valid : lpqSparseCertificateCheck lpqOrder10Cert2221 = true := by
  decide +kernel

theorem lpqOrder10Cert2221_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2221 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2221_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2221.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2221 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2221 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2221 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2221 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2221 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2221 lpqOrder10Cert2221_semantic_valid) s

theorem lpqOrder10Cert2221_real_primal_bound (x : Fin lpqOrder10Cert2221.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2221 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2221 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2221 lpqOrder10Cert2221_valid x h

def lpqOrder10Cert2222 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5323,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 3, 1, 3, 3, 2, 2, 0, 4, 2, 1, 1, 3, 1, 3, 4, 2, 4, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 8, 9, 0, 9, 0, 2, 5, 5, 1, 8, 8, 9, 9, 1, 2, 1, 6, 7, 8, 2, 8, 9, 0, 1, 2, 2, 5, 7, 8, 8, 3, 9, 9, 1, 2, 3, 6, 5, 6, 7, 8, 4, 9, 9, 0, 1, 4, 5, 6, 7, 8, 9, 5, 9, 0, 2, 5, 5, 6, 8, 8, 9, 9, 6, 2, 1, 6, 7, 8, 7, 8, 9, 0, 9, 7, 2, 5, 7, 8, 8, 8, 9, 9, 1, 2, 8, 6, 5, 6, 7, 8, 9, 9, 9, 0, 1, 9],
  demands := [(0, 1), (0, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2222_valid : lpqSparseCertificateCheck lpqOrder10Cert2222 = true := by
  decide +kernel

theorem lpqOrder10Cert2222_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2222 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2222_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2222.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2222 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2222 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2222 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2222 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2222 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2222 lpqOrder10Cert2222_semantic_valid) s

theorem lpqOrder10Cert2222_real_primal_bound (x : Fin lpqOrder10Cert2222.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2222 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2222 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2222 lpqOrder10Cert2222_valid x h

def lpqOrder10Cert2223 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5339,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 8, 9, 0, 9, 0, 2, 5, 5, 1, 8, 8, 9, 9, 1, 9, 1, 6, 7, 8, 2, 8, 9, 0, 9, 2, 2, 7, 7, 8, 8, 3, 9, 9, 1, 2, 3, 6, 5, 6, 7, 8, 4, 9, 9, 9, 1, 4, 5, 6, 7, 8, 9, 5, 9, 0, 2, 5, 5, 6, 8, 8, 9, 9, 6, 9, 1, 6, 7, 8, 7, 8, 9, 0, 9, 7, 2, 7, 7, 8, 8, 8, 9, 9, 1, 2, 8, 6, 5, 6, 7, 8, 9, 9, 9, 9, 1, 9],
  demands := [(0, 1), (0, 3), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(133, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2223_valid : lpqSparseCertificateCheck lpqOrder10Cert2223 = true := by
  decide +kernel

theorem lpqOrder10Cert2223_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2223 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2223_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2223.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2223 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2223 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2223 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2223 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2223 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2223 lpqOrder10Cert2223_semantic_valid) s

theorem lpqOrder10Cert2223_real_primal_bound (x : Fin lpqOrder10Cert2223.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2223 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2223 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2223 lpqOrder10Cert2223_valid x h

def lpqOrder10Cert2224 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5341,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 4, 2, 1, 1, 3, 1, 3, 4, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 7, 8, 9, 0, 9, 0, 9, 5, 5, 1, 8, 8, 9, 9, 1, 2, 1, 6, 7, 8, 2, 8, 9, 0, 1, 2, 2, 8, 7, 8, 8, 3, 9, 9, 1, 2, 3, 8, 5, 6, 8, 8, 4, 9, 9, 0, 9, 4, 5, 6, 7, 8, 9, 5, 9, 0, 9, 5, 5, 6, 8, 8, 9, 9, 6, 2, 1, 6, 7, 8, 7, 8, 9, 0, 9, 7, 2, 5, 7, 8, 8, 8, 9, 9, 1, 2, 8, 8, 5, 6, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(0, 1), (0, 3), (4, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2224_valid : lpqSparseCertificateCheck lpqOrder10Cert2224 = true := by
  decide +kernel

theorem lpqOrder10Cert2224_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2224 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2224_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2224.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2224 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2224 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2224 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2224 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2224 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2224 lpqOrder10Cert2224_semantic_valid) s

theorem lpqOrder10Cert2224_real_primal_bound (x : Fin lpqOrder10Cert2224.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2224 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2224 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2224 lpqOrder10Cert2224_valid x h

def lpqOrder10Cert2225 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5343,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 8, 9, 0, 9, 0, 9, 5, 5, 1, 8, 8, 9, 9, 1, 9, 1, 6, 7, 8, 2, 8, 9, 0, 9, 2, 2, 7, 7, 8, 8, 3, 9, 9, 1, 2, 3, 8, 5, 6, 7, 8, 4, 9, 9, 9, 9, 4, 5, 6, 7, 8, 9, 5, 9, 0, 9, 5, 5, 6, 8, 8, 9, 9, 6, 9, 1, 6, 7, 8, 7, 8, 9, 0, 9, 7, 2, 7, 7, 8, 8, 8, 9, 9, 1, 2, 8, 8, 5, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2225_valid : lpqSparseCertificateCheck lpqOrder10Cert2225 = true := by
  decide +kernel

theorem lpqOrder10Cert2225_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2225 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2225_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2225.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2225 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2225 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2225 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2225 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2225 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2225 lpqOrder10Cert2225_semantic_valid) s

theorem lpqOrder10Cert2225_real_primal_bound (x : Fin lpqOrder10Cert2225.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2225 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2225 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2225 lpqOrder10Cert2225_valid x h

def lpqOrder10Cert2226 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5344,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2226_valid : lpqSparseCertificateCheck lpqOrder10Cert2226 = true := by
  decide +kernel

theorem lpqOrder10Cert2226_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2226 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2226_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2226.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2226 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2226 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2226 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2226 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2226 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2226 lpqOrder10Cert2226_semantic_valid) s

theorem lpqOrder10Cert2226_real_primal_bound (x : Fin lpqOrder10Cert2226.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2226 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2226 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2226 lpqOrder10Cert2226_valid x h

def lpqOrder10Cert2227 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5356,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 7, 8, 9, 0, 9, 0, 0, 5, 8, 1, 8, 8, 9, 9, 1, 9, 1, 6, 7, 8, 2, 8, 9, 0, 9, 2, 2, 7, 8, 8, 8, 3, 9, 0, 1, 0, 3, 5, 5, 6, 7, 8, 4, 9, 9, 9, 0, 4, 5, 8, 7, 8, 9, 5, 9, 0, 0, 5, 8, 6, 8, 8, 9, 9, 6, 9, 1, 6, 7, 8, 7, 8, 9, 0, 9, 7, 0, 7, 8, 8, 8, 8, 9, 0, 1, 0, 8, 5, 5, 6, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2227_valid : lpqSparseCertificateCheck lpqOrder10Cert2227 = true := by
  decide +kernel

theorem lpqOrder10Cert2227_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2227 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2227_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2227.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2227 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2227 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2227 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2227 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2227 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2227 lpqOrder10Cert2227_semantic_valid) s

theorem lpqOrder10Cert2227_real_primal_bound (x : Fin lpqOrder10Cert2227.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2227 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2227 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2227 lpqOrder10Cert2227_valid x h

def lpqOrder10Cert2228 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5358,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 7, 8, 9, 0, 9, 0, 0, 5, 8, 1, 8, 8, 9, 9, 1, 9, 1, 6, 7, 8, 2, 8, 9, 0, 9, 2, 2, 7, 8, 8, 8, 3, 9, 0, 1, 0, 3, 8, 5, 6, 7, 8, 4, 9, 9, 9, 9, 4, 5, 8, 7, 8, 9, 5, 9, 0, 0, 5, 8, 6, 8, 8, 9, 9, 6, 9, 1, 6, 7, 8, 7, 8, 9, 0, 9, 7, 0, 7, 8, 8, 8, 8, 9, 0, 1, 0, 8, 8, 5, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2228_valid : lpqSparseCertificateCheck lpqOrder10Cert2228 = true := by
  decide +kernel

theorem lpqOrder10Cert2228_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2228 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2228_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2228.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2228 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2228 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2228 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2228 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2228 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2228 lpqOrder10Cert2228_semantic_valid) s

theorem lpqOrder10Cert2228_real_primal_bound (x : Fin lpqOrder10Cert2228.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2228 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2228 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2228 lpqOrder10Cert2228_valid x h

def lpqOrder10Cert2229 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5362,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 4, 6, 3, 5, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 4, 4, 6, 2, 0, 5, 5, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 5, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 3, 5, 2, 4, 0, 2, 4, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 5, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 3, 8, 1, 7, 8, 9, 0, 1, 0, 1, 3, 7, 8, 2, 8, 9, 0, 1, 2, 0, 3, 8, 8, 7, 3, 9, 0, 1, 0, 3, 3, 8, 8, 7, 9, 4, 0, 1, 0, 3, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 3, 8, 6, 7, 8, 9, 0, 6, 0, 1, 3, 7, 8, 7, 8, 9, 0, 1, 7, 0, 3, 8, 8, 7, 8, 9, 0, 1, 0, 8, 3, 8, 8, 7, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 4), (1, 2), (1, 4), (2, 3), (2, 4), (5, 6), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((1 : ℚ) / (2 : ℚ))), (264, ((24 : ℚ) / (1 : ℚ))), (268, ((1 : ℚ) / (2 : ℚ))), (429, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2229_valid : lpqSparseCertificateCheck lpqOrder10Cert2229 = true := by
  decide +kernel

theorem lpqOrder10Cert2229_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2229 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2229_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2229.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2229 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2229 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2229 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2229 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2229 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2229 lpqOrder10Cert2229_semantic_valid) s

theorem lpqOrder10Cert2229_real_primal_bound (x : Fin lpqOrder10Cert2229.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2229 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2229 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2229 lpqOrder10Cert2229_valid x h

def lpqOrder10Cert2230 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5364,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 6, 1, 5, 1, 3, 5, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 4, 4, 2, 0, 7, 5, 5, 3, 1, 1, 5, 3, 5, 7, 0, 6, 2, 4, 6, 5, 1, 3, 3, 5, 6, 0, 4, 2, 4, 1, 3, 1, 3, 5, 2, 4, 0, 2, 4, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 4, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 2, 3, 7, 1, 8, 8, 9, 0, 1, 2, 1, 3, 7, 8, 2, 8, 9, 0, 1, 2, 2, 3, 7, 8, 8, 3, 9, 0, 1, 2, 3, 3, 7, 8, 8, 9, 4, 0, 1, 2, 3, 4, 5, 8, 7, 8, 9, 5, 1, 0, 2, 3, 7, 6, 8, 8, 9, 0, 6, 2, 1, 3, 7, 8, 7, 8, 9, 0, 1, 7, 2, 3, 7, 8, 8, 8, 9, 0, 1, 2, 8, 3, 7, 8, 8, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 1), (0, 3), (0, 4), (1, 4), (2, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (429, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2230_valid : lpqSparseCertificateCheck lpqOrder10Cert2230 = true := by
  decide +kernel

theorem lpqOrder10Cert2230_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2230 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2230_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2230.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2230 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2230 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2230 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2230 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2230 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2230 lpqOrder10Cert2230_semantic_valid) s

theorem lpqOrder10Cert2230_real_primal_bound (x : Fin lpqOrder10Cert2230.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2230 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2230 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2230 lpqOrder10Cert2230_valid x h

def lpqOrder10Cert2231 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5365,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0, 5, 5, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 3, 5, 2, 4, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 3, 8, 1, 8, 8, 9, 0, 1, 0, 1, 3, 7, 8, 2, 8, 9, 0, 1, 2, 2, 3, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 8, 8, 8, 9, 4, 0, 1, 0, 3, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 3, 8, 6, 8, 8, 9, 0, 6, 0, 1, 3, 7, 8, 7, 8, 9, 0, 1, 7, 0, 3, 8, 8, 8, 8, 9, 0, 1, 0, 8, 3, 8, 8, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (296, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2231_valid : lpqSparseCertificateCheck lpqOrder10Cert2231 = true := by
  decide +kernel

theorem lpqOrder10Cert2231_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2231 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2231_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2231.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2231 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2231 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2231 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2231 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2231 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2231 lpqOrder10Cert2231_semantic_valid) s

theorem lpqOrder10Cert2231_real_primal_bound (x : Fin lpqOrder10Cert2231.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2231 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2231 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2231 lpqOrder10Cert2231_valid x h

def lpqOrder10Cert2232 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5369,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 4, 4, 3, 5, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 5, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 4, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 5, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 3, 8, 1, 7, 8, 8, 0, 1, 0, 1, 3, 7, 8, 2, 8, 8, 0, 1, 2, 0, 3, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 3, 8, 6, 7, 8, 8, 0, 6, 0, 1, 3, 7, 8, 7, 8, 8, 0, 1, 7, 0, 3, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 8, 8, 7, 9, 9, 0, 1, 0, 3, 9],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2232_valid : lpqSparseCertificateCheck lpqOrder10Cert2232 = true := by
  decide +kernel

theorem lpqOrder10Cert2232_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2232 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2232_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2232.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2232 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2232 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2232 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2232 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2232 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2232 lpqOrder10Cert2232_semantic_valid) s

theorem lpqOrder10Cert2232_real_primal_bound (x : Fin lpqOrder10Cert2232.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2232 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2232 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2232 lpqOrder10Cert2232_valid x h

def lpqOrder10Cert2233 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5372,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 4, 1, 5, 1, 3, 5, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 5, 3, 5, 5, 0, 6, 2, 4, 6, 5, 1, 3, 3, 3, 6, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 4, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 4, 4, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 2, 3, 7, 1, 8, 8, 8, 0, 1, 2, 1, 3, 7, 8, 2, 8, 8, 0, 1, 2, 2, 3, 7, 8, 8, 3, 8, 0, 1, 2, 3, 3, 7, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 2, 3, 7, 6, 8, 8, 8, 0, 6, 2, 1, 3, 7, 8, 7, 8, 8, 0, 1, 7, 2, 3, 7, 8, 8, 8, 8, 0, 1, 2, 8, 3, 7, 8, 8, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(429, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2233_valid : lpqSparseCertificateCheck lpqOrder10Cert2233 = true := by
  decide +kernel

theorem lpqOrder10Cert2233_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2233 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2233_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2233.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2233 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2233 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2233 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2233 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2233 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2233 lpqOrder10Cert2233_semantic_valid) s

theorem lpqOrder10Cert2233_real_primal_bound (x : Fin lpqOrder10Cert2233.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2233 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2233 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2233 lpqOrder10Cert2233_valid x h

def lpqOrder10Cert2234 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5373,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 3, 8, 1, 8, 8, 8, 0, 1, 0, 1, 3, 7, 8, 2, 8, 8, 0, 1, 2, 2, 3, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 3, 8, 6, 8, 8, 8, 0, 6, 0, 1, 3, 7, 8, 7, 8, 8, 0, 1, 7, 0, 3, 8, 8, 8, 8, 8, 0, 1, 0, 8, 3, 8, 8, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(5, 6), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (256, ((25 : ℚ) / (2 : ℚ))), (429, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2234_valid : lpqSparseCertificateCheck lpqOrder10Cert2234 = true := by
  decide +kernel

theorem lpqOrder10Cert2234_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2234 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2234_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2234.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2234 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2234 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2234 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2234 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2234 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2234 lpqOrder10Cert2234_semantic_valid) s

theorem lpqOrder10Cert2234_real_primal_bound (x : Fin lpqOrder10Cert2234.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2234 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2234 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2234 lpqOrder10Cert2234_valid x h

def lpqOrder10Cert2235 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5380,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 4, 2, 4, 4, 0, 2, 5, 3, 3, 1, 4, 2, 4, 4, 2, 0, 5, 3, 3, 1, 1, 3, 5, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 1, 1, 8, 8, 7, 3, 9, 9, 0, 1, 3, 1, 8, 9, 7, 8, 4, 9, 0, 1, 1, 4, 8, 9, 7, 8, 9, 5, 0, 1, 1, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 7, 8, 9, 9, 0, 1, 8, 1, 8, 9, 7, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (347, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2235_valid : lpqSparseCertificateCheck lpqOrder10Cert2235 = true := by
  decide +kernel

theorem lpqOrder10Cert2235_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2235 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2235_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2235.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2235 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2235 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2235 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2235 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2235 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2235 lpqOrder10Cert2235_semantic_valid) s

theorem lpqOrder10Cert2235_real_primal_bound (x : Fin lpqOrder10Cert2235.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2235 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2235 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2235 lpqOrder10Cert2235_valid x h

def lpqOrder10Cert2236 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5382,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 6, 6, 6, 3, 1, 5, 5, 4, 2, 6, 0, 2, 4, 3, 5, 1, 3, 4, 2, 6, 2, 0, 4, 3, 5, 1, 3, 4, 2, 6, 4, 4, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 5, 5, 5, 2, 0, 4, 4, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 3, 1, 5, 3, 3, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 1, 1, 6, 8, 7, 3, 8, 9, 1, 0, 3, 1, 6, 8, 7, 8, 4, 9, 1, 0, 4, 1, 6, 9, 7, 8, 8, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 8, 8, 9, 0, 7, 1, 1, 6, 8, 7, 8, 8, 9, 1, 0, 8, 1, 6, 9, 7, 8, 8, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (413, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2236_valid : lpqSparseCertificateCheck lpqOrder10Cert2236 = true := by
  decide +kernel

theorem lpqOrder10Cert2236_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2236 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2236_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2236.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2236 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2236 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2236 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2236 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2236 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2236 lpqOrder10Cert2236_semantic_valid) s

theorem lpqOrder10Cert2236_real_primal_bound (x : Fin lpqOrder10Cert2236.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2236 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2236 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2236 lpqOrder10Cert2236_valid x h

def lpqOrder10Cert2237 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5383,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 4, 4, 4, 2, 1, 3, 3, 3, 2, 0, 4, 4, 4, 2, 1, 1, 3, 3, 4, 4, 0, 4, 2, 2, 3, 3, 1, 3, 4, 4, 4, 0, 4, 2, 3, 1, 3, 1, 4, 4, 2, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 3, 3, 3, 1, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 0, 8, 8, 1, 8, 9, 9, 0, 1, 0, 1, 8, 7, 8, 2, 9, 9, 0, 1, 2, 2, 8, 8, 8, 8, 3, 9, 0, 1, 0, 9, 3, 8, 8, 8, 9, 4, 0, 1, 0, 9, 4, 5, 8, 7, 9, 9, 5, 1, 0, 0, 8, 8, 6, 8, 9, 9, 0, 6, 0, 1, 8, 7, 8, 7, 9, 9, 0, 1, 7, 0, 8, 8, 8, 8, 9, 9, 0, 1, 0, 8, 8, 8, 8, 8, 9, 9, 0, 1, 0, 9, 9],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2237_valid : lpqSparseCertificateCheck lpqOrder10Cert2237 = true := by
  decide +kernel

theorem lpqOrder10Cert2237_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2237 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2237_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2237.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2237 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2237 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2237 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2237 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2237 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2237 lpqOrder10Cert2237_semantic_valid) s

theorem lpqOrder10Cert2237_real_primal_bound (x : Fin lpqOrder10Cert2237.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2237 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2237 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2237 lpqOrder10Cert2237_valid x h

def lpqOrder10Cert2238 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5386,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 7), (4, 8), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 5, 5, 2, 4, 1, 4, 1, 3, 3, 5, 0, 2, 5, 3, 4, 1, 4, 2, 3, 5, 2, 0, 5, 3, 4, 1, 4, 2, 2, 2, 5, 5, 0, 4, 3, 4, 1, 3, 2, 4, 3, 3, 4, 0, 3, 2, 3, 1, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 4, 1, 1, 4, 2, 3, 0, 3, 1, 1, 1, 4, 4, 1, 3, 2, 3, 0, 2, 1, 3, 2, 2, 3, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 9, 0, 0, 6, 1, 7, 7, 8, 9, 1, 9, 1, 0, 9, 6, 2, 7, 8, 9, 0, 2, 0, 7, 9, 6, 7, 3, 8, 9, 0, 3, 0, 7, 8, 8, 7, 7, 4, 9, 0, 9, 4, 0, 9, 6, 7, 7, 8, 5, 0, 9, 0, 5, 6, 6, 7, 7, 8, 9, 6, 9, 0, 0, 9, 6, 7, 7, 8, 9, 0, 7, 0, 7, 8, 8, 7, 7, 8, 9, 0, 9, 8, 0, 9, 6, 7, 7, 8, 9, 0, 9, 0, 9],
  demands := [(1, 5), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8), (4, 5), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2238_valid : lpqSparseCertificateCheck lpqOrder10Cert2238 = true := by
  decide +kernel

theorem lpqOrder10Cert2238_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2238 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2238_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2238.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2238 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2238 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2238 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2238 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2238 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2238 lpqOrder10Cert2238_semantic_valid) s

theorem lpqOrder10Cert2238_real_primal_bound (x : Fin lpqOrder10Cert2238.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2238 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2238 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2238 lpqOrder10Cert2238_valid x h

def lpqOrder10Cert2239 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5387,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 4, 6, 3, 5, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 4, 2, 6, 2, 0, 5, 3, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 5, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 5, 2, 4, 0, 2, 4, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 1, 5, 1, 1, 4, 2, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 1, 8, 1, 7, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 0, 1, 8, 8, 7, 3, 9, 0, 1, 0, 3, 3, 8, 9, 7, 9, 4, 0, 1, 0, 1, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 1, 8, 6, 7, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 1, 8, 8, 7, 8, 9, 0, 1, 0, 8, 1, 8, 9, 7, 9, 9, 0, 1, 0, 1, 9],
  demands := [(0, 4), (1, 2), (2, 3), (2, 4), (5, 6), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2239_valid : lpqSparseCertificateCheck lpqOrder10Cert2239 = true := by
  decide +kernel

theorem lpqOrder10Cert2239_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2239 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2239_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2239.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2239 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2239 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2239 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2239 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2239 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2239 lpqOrder10Cert2239_semantic_valid) s

theorem lpqOrder10Cert2239_real_primal_bound (x : Fin lpqOrder10Cert2239.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2239 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2239 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2239 lpqOrder10Cert2239_valid x h

def lpqOrder10Cert2240 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5388,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 1, 1, 3, 4, 0, 4, 2, 2, 5, 1, 5, 3, 1, 2, 4, 0, 2, 4, 3, 5, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 4, 2, 0, 5, 3, 5, 3, 1, 1, 5, 3, 3, 5, 0, 6, 2, 2, 4, 5, 1, 5, 3, 3, 6, 0, 6, 4, 2, 1, 5, 1, 3, 5, 2, 6, 0, 2, 4, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 4, 2, 0],
  parents := [0, 9, 7, 8, 9, 0, 1, 0, 0, 3, 8, 1, 8, 9, 9, 0, 1, 0, 3, 1, 7, 9, 2, 8, 9, 0, 1, 2, 2, 3, 8, 9, 8, 3, 9, 0, 1, 0, 3, 3, 8, 9, 8, 9, 4, 0, 1, 0, 3, 4, 5, 9, 7, 8, 9, 5, 1, 0, 0, 3, 8, 6, 8, 9, 9, 0, 6, 0, 3, 1, 7, 9, 7, 8, 9, 0, 1, 7, 0, 3, 8, 9, 8, 8, 9, 0, 1, 0, 8, 3, 8, 9, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 1), (0, 4), (1, 2), (2, 4), (5, 6), (5, 9), (6, 7), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(297, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2240_valid : lpqSparseCertificateCheck lpqOrder10Cert2240 = true := by
  decide +kernel

theorem lpqOrder10Cert2240_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2240 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2240_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2240.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2240 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2240 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2240 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2240 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2240 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2240 lpqOrder10Cert2240_semantic_valid) s

theorem lpqOrder10Cert2240_real_primal_bound (x : Fin lpqOrder10Cert2240.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2240 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2240 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2240 lpqOrder10Cert2240_valid x h

def lpqOrder10Cert2241 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5389,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 4, 2, 0, 5, 3, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 5, 2, 4, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 1, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 1, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 8, 9, 8, 9, 4, 0, 1, 0, 1, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 1, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 8, 9, 8, 9, 9, 0, 1, 0, 1, 9],
  demands := [(0, 4), (2, 4), (5, 6), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(297, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2241_valid : lpqSparseCertificateCheck lpqOrder10Cert2241 = true := by
  decide +kernel

theorem lpqOrder10Cert2241_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2241 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2241_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2241.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2241 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2241 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2241 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2241 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2241 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2241 lpqOrder10Cert2241_semantic_valid) s

theorem lpqOrder10Cert2241_real_primal_bound (x : Fin lpqOrder10Cert2241.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2241 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2241 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2241 lpqOrder10Cert2241_valid x h

def lpqOrder10Cert2242 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5390,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 4, 4, 3, 5, 1, 5, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 5, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 4, 2, 3, 1, 5, 1, 1, 4, 2, 4, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 0, 1, 0, 1, 0, 9, 1, 7, 8, 8, 0, 1, 0, 1, 1, 7, 9, 2, 9, 9, 0, 1, 2, 1, 0, 9, 8, 7, 3, 8, 0, 1, 0, 3, 3, 9, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 9, 7, 9, 9, 5, 1, 0, 1, 0, 9, 6, 7, 8, 8, 0, 6, 0, 1, 1, 7, 9, 7, 9, 9, 0, 1, 7, 1, 0, 9, 8, 7, 8, 8, 0, 1, 0, 8, 1, 9, 9, 7, 9, 9, 0, 1, 0, 1, 9],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (5, 8), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2242_valid : lpqSparseCertificateCheck lpqOrder10Cert2242 = true := by
  decide +kernel

theorem lpqOrder10Cert2242_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2242 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2242_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2242.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2242 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2242 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2242 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2242 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2242 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2242 lpqOrder10Cert2242_semantic_valid) s

theorem lpqOrder10Cert2242_real_primal_bound (x : Fin lpqOrder10Cert2242.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2242 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2242 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2242 lpqOrder10Cert2242_valid x h

def lpqOrder10Cert2243 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5391,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 4, 2, 2, 5, 1, 5, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 5, 3, 3, 6, 0, 6, 2, 4, 1, 5, 1, 3, 3, 2, 6, 0, 4, 2, 3, 1, 3, 1, 1, 4, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 3, 0, 9, 1, 9, 8, 8, 0, 1, 0, 1, 3, 7, 8, 2, 9, 9, 0, 1, 2, 3, 2, 9, 8, 9, 3, 8, 0, 1, 0, 3, 3, 9, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 9, 9, 5, 1, 0, 3, 0, 9, 6, 9, 8, 8, 0, 6, 0, 1, 3, 7, 8, 7, 9, 9, 0, 1, 7, 3, 0, 9, 8, 9, 8, 8, 0, 1, 0, 8, 3, 9, 8, 9, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 1), (1, 2), (5, 6), (5, 8), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (161, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2243_valid : lpqSparseCertificateCheck lpqOrder10Cert2243 = true := by
  decide +kernel

theorem lpqOrder10Cert2243_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2243 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2243_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2243.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2243 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2243 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2243 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2243 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2243 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2243 lpqOrder10Cert2243_semantic_valid) s

theorem lpqOrder10Cert2243_real_primal_bound (x : Fin lpqOrder10Cert2243.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2243 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2243 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2243 lpqOrder10Cert2243_valid x h

def lpqOrder10Cert2244 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5392,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 4, 1, 5, 1, 5, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 5, 3, 5, 5, 0, 6, 2, 6, 4, 5, 1, 3, 3, 3, 6, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 4, 2, 5, 1, 3, 1, 1, 6, 2, 4, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 0, 1, 0, 1, 2, 7, 1, 9, 8, 8, 0, 1, 2, 1, 1, 7, 9, 2, 9, 9, 0, 1, 2, 1, 2, 7, 8, 9, 3, 8, 0, 1, 2, 3, 3, 7, 8, 9, 8, 4, 0, 1, 2, 4, 4, 5, 9, 7, 9, 9, 5, 1, 0, 1, 2, 7, 6, 9, 8, 8, 0, 6, 2, 1, 1, 7, 9, 7, 9, 9, 0, 1, 7, 1, 2, 7, 8, 9, 8, 8, 0, 1, 2, 8, 1, 7, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(429, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2244_valid : lpqSparseCertificateCheck lpqOrder10Cert2244 = true := by
  decide +kernel

theorem lpqOrder10Cert2244_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2244 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2244_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2244.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2244 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2244 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2244 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2244 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2244 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2244 lpqOrder10Cert2244_semantic_valid) s

theorem lpqOrder10Cert2244_real_primal_bound (x : Fin lpqOrder10Cert2244.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2244 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2244 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2244 lpqOrder10Cert2244_valid x h

def lpqOrder10Cert2245 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5393,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 4, 2, 3, 1, 3, 1, 1, 4, 2, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 0, 1, 0, 1, 0, 9, 1, 9, 8, 8, 0, 1, 0, 1, 1, 7, 9, 2, 9, 9, 0, 1, 2, 1, 2, 9, 8, 9, 3, 8, 0, 1, 0, 3, 3, 9, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 9, 7, 9, 9, 5, 1, 0, 1, 0, 9, 6, 9, 8, 8, 0, 6, 0, 1, 1, 7, 9, 7, 9, 9, 0, 1, 7, 1, 0, 9, 8, 9, 8, 8, 0, 1, 0, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2245_valid : lpqSparseCertificateCheck lpqOrder10Cert2245 = true := by
  decide +kernel

theorem lpqOrder10Cert2245_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2245 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2245_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2245.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2245 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2245 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2245 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2245 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2245 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2245 lpqOrder10Cert2245_semantic_valid) s

theorem lpqOrder10Cert2245_real_primal_bound (x : Fin lpqOrder10Cert2245.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2245 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2245 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2245 lpqOrder10Cert2245_valid x h

def lpqOrder10Cert2246 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5398,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 6, 6, 2, 3, 1, 5, 1, 4, 2, 6, 0, 2, 6, 3, 5, 1, 5, 4, 2, 6, 2, 0, 6, 3, 5, 1, 5, 2, 4, 2, 6, 6, 0, 3, 3, 5, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 5, 5, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 5, 2, 4, 0, 4, 1, 3, 1, 5, 5, 1, 2, 2, 4, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 8, 8, 9, 0, 2, 1, 2, 6, 8, 7, 3, 8, 9, 1, 0, 3, 0, 6, 8, 7, 8, 4, 9, 1, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 0, 7, 6, 7, 8, 8, 9, 0, 7, 1, 0, 6, 8, 7, 8, 8, 9, 1, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 1, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 49, 25, 25],
  dualCuts := [(141, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2246_valid : lpqSparseCertificateCheck lpqOrder10Cert2246 = true := by
  decide +kernel

theorem lpqOrder10Cert2246_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2246 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2246_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2246.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2246 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2246 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2246 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2246 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2246 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2246 lpqOrder10Cert2246_semantic_valid) s

theorem lpqOrder10Cert2246_real_primal_bound (x : Fin lpqOrder10Cert2246.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2246 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2246 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2246 lpqOrder10Cert2246_valid x h

def lpqOrder10Cert2247 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5409,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 4, 4, 2, 3, 1, 3, 1, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 8, 8, 9, 0, 2, 0, 2, 8, 8, 7, 3, 8, 9, 0, 0, 3, 0, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(141, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2247_valid : lpqSparseCertificateCheck lpqOrder10Cert2247 = true := by
  decide +kernel

theorem lpqOrder10Cert2247_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2247 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2247_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2247.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2247 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2247 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2247 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2247 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2247 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2247 lpqOrder10Cert2247_semantic_valid) s

theorem lpqOrder10Cert2247_real_primal_bound (x : Fin lpqOrder10Cert2247.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2247 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2247 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2247 lpqOrder10Cert2247_valid x h

def lpqOrder10Cert2248 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5411,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 2, 8, 1, 9, 8, 8, 0, 1, 0, 1, 1, 7, 9, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 2, 8, 6, 9, 8, 8, 0, 6, 0, 1, 1, 7, 8, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 7, 8, 8, 0, 1, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2248_valid : lpqSparseCertificateCheck lpqOrder10Cert2248 = true := by
  decide +kernel

theorem lpqOrder10Cert2248_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2248 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2248_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2248.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2248 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2248 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2248 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2248 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2248 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2248 lpqOrder10Cert2248_semantic_valid) s

theorem lpqOrder10Cert2248_real_primal_bound (x : Fin lpqOrder10Cert2248.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2248 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2248 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2248 lpqOrder10Cert2248_valid x h

def lpqOrder10Cert2249 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5412,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 0, 8, 1, 9, 8, 8, 0, 1, 0, 1, 1, 7, 9, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 0, 8, 6, 9, 8, 8, 0, 6, 0, 1, 1, 7, 8, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2249_valid : lpqSparseCertificateCheck lpqOrder10Cert2249 = true := by
  decide +kernel

theorem lpqOrder10Cert2249_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2249 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2249_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2249.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2249 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2249 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2249 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2249 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2249 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2249 lpqOrder10Cert2249_semantic_valid) s

theorem lpqOrder10Cert2249_real_primal_bound (x : Fin lpqOrder10Cert2249.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2249 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2249 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2249 lpqOrder10Cert2249_valid x h

def lpqOrder10Cert2250 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5428,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 5, 5, 4, 3, 1, 4, 3, 3, 3, 5, 0, 2, 5, 2, 4, 1, 4, 3, 3, 5, 2, 0, 5, 2, 4, 1, 4, 2, 4, 4, 5, 5, 0, 3, 3, 4, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 4, 4, 3, 2, 0, 3, 2, 2, 2, 4, 1, 1, 4, 1, 3, 0, 3, 1, 3, 3, 4, 4, 1, 2, 2, 3, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 0, 6, 1, 7, 8, 8, 9, 1, 1, 6, 0, 7, 7, 2, 8, 8, 9, 0, 2, 6, 0, 6, 6, 7, 3, 8, 9, 8, 0, 3, 0, 6, 6, 7, 8, 4, 9, 8, 0, 4, 0, 9, 6, 7, 8, 8, 5, 0, 0, 6, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 0, 7, 7, 7, 8, 8, 9, 0, 7, 6, 0, 6, 6, 7, 8, 8, 9, 8, 0, 8, 0, 9, 6, 7, 8, 8, 9, 0, 0, 6, 9],
  demands := [(1, 5), (2, 5), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (2 : ℚ))), (156, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2250_valid : lpqSparseCertificateCheck lpqOrder10Cert2250 = true := by
  decide +kernel

theorem lpqOrder10Cert2250_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2250 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2250_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2250.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2250 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2250 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2250 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2250 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2250 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2250 lpqOrder10Cert2250_semantic_valid) s

theorem lpqOrder10Cert2250_real_primal_bound (x : Fin lpqOrder10Cert2250.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2250 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2250 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2250 lpqOrder10Cert2250_valid x h

def lpqOrder10Cert2251 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5429,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 5, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 2, 8, 1, 7, 8, 9, 0, 1, 0, 1, 3, 7, 8, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 0, 3, 3, 7, 8, 9, 9, 4, 0, 1, 2, 3, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 2, 8, 6, 7, 8, 9, 0, 6, 0, 1, 3, 7, 8, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 7, 8, 9, 0, 1, 0, 8, 3, 7, 8, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 4), (1, 2), (1, 4), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (4 : ℚ))), (33, ((25 : ℚ) / (4 : ℚ))), (40, ((25 : ℚ) / (4 : ℚ))), (330, ((25 : ℚ) / (2 : ℚ))), (429, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2251_valid : lpqSparseCertificateCheck lpqOrder10Cert2251 = true := by
  decide +kernel

theorem lpqOrder10Cert2251_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2251 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2251_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2251.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2251 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2251 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2251 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2251 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2251 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2251 lpqOrder10Cert2251_semantic_valid) s

theorem lpqOrder10Cert2251_real_primal_bound (x : Fin lpqOrder10Cert2251.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2251 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2251 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2251 lpqOrder10Cert2251_valid x h

def lpqOrder10Cert2252 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5431,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 2, 8, 1, 8, 8, 9, 0, 1, 0, 1, 2, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 7, 8, 9, 9, 4, 0, 1, 2, 2, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 2, 8, 6, 8, 8, 9, 0, 6, 0, 1, 2, 7, 8, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 8, 8, 9, 0, 1, 0, 8, 2, 7, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (431, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2252_valid : lpqSparseCertificateCheck lpqOrder10Cert2252 = true := by
  decide +kernel

theorem lpqOrder10Cert2252_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2252 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2252_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2252.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2252 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2252 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2252 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2252 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2252 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2252 lpqOrder10Cert2252_semantic_valid) s

theorem lpqOrder10Cert2252_real_primal_bound (x : Fin lpqOrder10Cert2252.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2252 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2252 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2252 lpqOrder10Cert2252_valid x h

def lpqOrder10Cert2253 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5432,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 4, 4, 1, 7, 1, 5, 3, 6, 0, 4, 2, 2, 7, 1, 5, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 7, 3, 5, 5, 0, 8, 2, 6, 4, 7, 1, 5, 3, 3, 8, 0, 6, 2, 4, 1, 5, 1, 3, 3, 2, 6, 0, 4, 2, 5, 1, 3, 1, 1, 6, 2, 4, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 3, 2, 7, 1, 9, 8, 8, 0, 1, 2, 1, 3, 7, 8, 2, 9, 9, 0, 1, 2, 3, 2, 7, 8, 9, 3, 8, 0, 1, 2, 3, 3, 7, 8, 9, 8, 4, 0, 1, 2, 4, 4, 5, 8, 7, 9, 9, 5, 1, 0, 3, 2, 7, 6, 9, 8, 8, 0, 6, 2, 1, 3, 7, 8, 7, 9, 9, 0, 1, 7, 3, 2, 7, 8, 9, 8, 8, 0, 1, 2, 8, 3, 7, 8, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 1), (0, 3), (0, 4), (1, 2), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9), (7, 8)],
  weights := [49, 25, 25, 25, 81, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (429, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2253_valid : lpqSparseCertificateCheck lpqOrder10Cert2253 = true := by
  decide +kernel

theorem lpqOrder10Cert2253_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2253 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2253_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2253.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2253 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2253 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2253 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2253 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2253 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2253 lpqOrder10Cert2253_semantic_valid) s

theorem lpqOrder10Cert2253_real_primal_bound (x : Fin lpqOrder10Cert2253.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2253 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2253 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2253 lpqOrder10Cert2253_valid x h

def lpqOrder10Cert2254 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5433,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 5, 3, 3, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 2, 8, 1, 7, 8, 8, 0, 1, 0, 1, 3, 7, 8, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 2, 8, 6, 7, 8, 8, 0, 6, 0, 1, 3, 7, 8, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 7, 8, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(1, 2), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2254_valid : lpqSparseCertificateCheck lpqOrder10Cert2254 = true := by
  decide +kernel

theorem lpqOrder10Cert2254_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2254 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2254_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2254.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2254 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2254 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2254 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2254 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2254 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2254 lpqOrder10Cert2254_semantic_valid) s

theorem lpqOrder10Cert2254_real_primal_bound (x : Fin lpqOrder10Cert2254.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2254 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2254 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2254 lpqOrder10Cert2254_valid x h

def lpqOrder10Cert2255 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5435,
  edges := [(0, 5), (0, 7), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 4, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 5, 3, 5, 5, 0, 6, 2, 4, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 0, 1, 0, 2, 2, 7, 1, 9, 9, 9, 0, 1, 2, 2, 1, 7, 9, 2, 8, 8, 0, 1, 2, 2, 2, 7, 9, 8, 3, 8, 0, 1, 2, 3, 3, 7, 9, 8, 8, 4, 0, 1, 2, 4, 4, 5, 9, 7, 8, 8, 5, 1, 0, 2, 2, 7, 6, 9, 9, 9, 0, 6, 2, 2, 1, 7, 9, 7, 8, 8, 0, 1, 7, 2, 2, 7, 9, 8, 8, 8, 0, 1, 2, 8, 2, 7, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2255_valid : lpqSparseCertificateCheck lpqOrder10Cert2255 = true := by
  decide +kernel

theorem lpqOrder10Cert2255_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2255 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2255_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2255.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2255 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2255 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2255 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2255 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2255 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2255 lpqOrder10Cert2255_semantic_valid) s

theorem lpqOrder10Cert2255_real_primal_bound (x : Fin lpqOrder10Cert2255.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2255 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2255 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2255 lpqOrder10Cert2255_valid x h

end Erdos23
