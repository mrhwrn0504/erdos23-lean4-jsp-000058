module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3216 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9505,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 2, 0, 5, 1, 9, 7, 9, 1, 0, 1, 3, 1, 6, 9, 2, 8, 9, 0, 2, 3, 2, 2, 9, 7, 8, 3, 9, 1, 2, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 1, 2, 4, 5, 5, 6, 9, 9, 5, 0, 1, 2, 0, 6, 5, 6, 9, 9, 0, 6, 1, 2, 0, 5, 7, 9, 7, 9, 1, 0, 7, 3, 1, 6, 9, 8, 8, 9, 0, 2, 3, 8, 2, 9, 9, 9, 9, 9, 0, 0, 1, 2, 9],
  demands := [(5, 8), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3216_valid : lpqSparseCertificateCheck lpqOrder10Cert3216 = true := by
  decide +kernel

theorem lpqOrder10Cert3216_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3216 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3216_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3216.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3216 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3216 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3216 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3216 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3216 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3216 lpqOrder10Cert3216_semantic_valid) s

theorem lpqOrder10Cert3216_real_primal_bound (x : Fin lpqOrder10Cert3216.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3216 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3216 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3216 lpqOrder10Cert3216_valid x h

def lpqOrder10Cert3217 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9510,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 1, 5, 1, 9, 7, 9, 1, 0, 1, 0, 1, 6, 9, 2, 8, 9, 0, 2, 3, 2, 2, 8, 7, 8, 3, 9, 1, 0, 3, 3, 3, 5, 9, 9, 9, 4, 1, 2, 1, 2, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 1, 6, 5, 6, 8, 9, 0, 6, 1, 0, 2, 5, 7, 9, 7, 9, 1, 0, 7, 3, 1, 8, 5, 8, 8, 9, 0, 0, 3, 8, 2, 5, 9, 9, 9, 9, 1, 2, 1, 2, 9],
  demands := [(0, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3217_valid : lpqSparseCertificateCheck lpqOrder10Cert3217 = true := by
  decide +kernel

theorem lpqOrder10Cert3217_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3217 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3217_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3217.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3217 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3217 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3217 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3217 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3217 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3217 lpqOrder10Cert3217_semantic_valid) s

theorem lpqOrder10Cert3217_real_primal_bound (x : Fin lpqOrder10Cert3217.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3217 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3217 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3217 lpqOrder10Cert3217_valid x h

def lpqOrder10Cert3218 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9511,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 0, 6, 6, 2, 7, 8, 0, 2, 0, 2, 0, 7, 7, 6, 3, 9, 0, 0, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 7, 8, 0, 0, 0, 8, 0, 9, 6, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3218_valid : lpqSparseCertificateCheck lpqOrder10Cert3218 = true := by
  decide +kernel

theorem lpqOrder10Cert3218_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3218 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3218_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3218.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3218 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3218 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3218 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3218 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3218 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3218 lpqOrder10Cert3218_semantic_valid) s

theorem lpqOrder10Cert3218_real_primal_bound (x : Fin lpqOrder10Cert3218.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3218 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3218 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3218 lpqOrder10Cert3218_valid x h

def lpqOrder10Cert3219 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9516,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 0, 2, 0, 7, 7, 6, 3, 9, 0, 0, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 7, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3219_valid : lpqSparseCertificateCheck lpqOrder10Cert3219 = true := by
  decide +kernel

theorem lpqOrder10Cert3219_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3219 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3219_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3219.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3219 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3219 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3219 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3219 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3219 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3219 lpqOrder10Cert3219_semantic_valid) s

theorem lpqOrder10Cert3219_real_primal_bound (x : Fin lpqOrder10Cert3219.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3219 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3219 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3219 lpqOrder10Cert3219_valid x h

def lpqOrder10Cert3220 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9517,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 1, 3, 3, 4, 0, 2, 4, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 5, 3, 3, 5, 0, 6, 2, 4, 4, 5, 1, 3, 5, 3, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 2, 2, 7, 1, 8, 7, 8, 0, 1, 2, 1, 2, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 2, 3, 7, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 2, 2, 7, 6, 8, 7, 8, 0, 6, 2, 1, 2, 7, 8, 7, 7, 8, 0, 1, 7, 2, 2, 7, 8, 8, 7, 8, 0, 1, 2, 8, 2, 7, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 4), (1, 3), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (462, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3220_valid : lpqSparseCertificateCheck lpqOrder10Cert3220 = true := by
  decide +kernel

theorem lpqOrder10Cert3220_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3220 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3220_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3220.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3220 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3220 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3220 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3220 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3220 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3220 lpqOrder10Cert3220_semantic_valid) s

theorem lpqOrder10Cert3220_real_primal_bound (x : Fin lpqOrder10Cert3220.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3220 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3220 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3220 lpqOrder10Cert3220_valid x h

def lpqOrder10Cert3221 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9518,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 4, 1, 1, 5, 3, 5, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 7, 5, 1, 3, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 7, 5, 0, 2, 6, 4, 6, 1, 1, 3, 5, 3, 2, 0, 4, 2, 4, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 6, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 2, 1, 2, 6, 1, 8, 7, 8, 0, 1, 2, 1, 2, 6, 8, 2, 7, 8, 0, 1, 2, 2, 2, 6, 8, 7, 3, 9, 0, 1, 3, 2, 3, 6, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 6, 8, 7, 8, 5, 0, 2, 1, 2, 6, 6, 8, 7, 8, 0, 6, 2, 1, 2, 6, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 7, 8, 0, 1, 2, 8, 2, 6, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3221_valid : lpqSparseCertificateCheck lpqOrder10Cert3221 = true := by
  decide +kernel

theorem lpqOrder10Cert3221_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3221 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3221_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3221.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3221 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3221 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3221 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3221 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3221 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3221 lpqOrder10Cert3221_semantic_valid) s

theorem lpqOrder10Cert3221_real_primal_bound (x : Fin lpqOrder10Cert3221.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3221 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3221 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3221 lpqOrder10Cert3221_valid x h

def lpqOrder10Cert3222 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9519,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 1, 3, 5, 1, 3, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 5, 3, 0, 4, 6, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 6, 2, 0, 4, 2, 1, 3, 1, 3, 1, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 2, 1, 0, 2, 8, 1, 6, 7, 8, 0, 1, 1, 2, 2, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 8, 7, 9, 3, 9, 0, 1, 3, 2, 3, 8, 6, 8, 9, 4, 0, 2, 3, 4, 4, 5, 6, 8, 9, 8, 5, 2, 1, 0, 2, 8, 6, 6, 7, 8, 0, 6, 1, 2, 2, 8, 7, 6, 7, 9, 0, 1, 7, 2, 3, 8, 6, 8, 9, 8, 0, 2, 1, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 1), (0, 3), (1, 4), (5, 6), (5, 7), (5, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(359, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3222_valid : lpqSparseCertificateCheck lpqOrder10Cert3222 = true := by
  decide +kernel

theorem lpqOrder10Cert3222_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3222 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3222_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3222.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3222 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3222 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3222 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3222 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3222 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3222 lpqOrder10Cert3222_semantic_valid) s

theorem lpqOrder10Cert3222_real_primal_bound (x : Fin lpqOrder10Cert3222.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3222 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3222 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3222 lpqOrder10Cert3222_valid x h

def lpqOrder10Cert3223 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9520,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 4, 2, 5, 1, 3, 3, 1, 2, 2, 4, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 5, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 9, 0, 1, 3, 0, 1, 8, 1, 6, 8, 9, 0, 1, 3, 1, 1, 8, 6, 2, 8, 9, 0, 2, 4, 1, 2, 8, 8, 9, 3, 7, 0, 1, 3, 3, 4, 8, 9, 9, 7, 4, 0, 1, 4, 3, 4, 5, 8, 6, 8, 9, 5, 1, 3, 0, 1, 8, 6, 6, 8, 9, 0, 6, 3, 1, 1, 8, 8, 9, 7, 7, 0, 1, 7, 3, 4, 8, 8, 6, 8, 9, 0, 1, 3, 8, 1, 8, 9, 9, 8, 9, 0, 1, 4, 1, 9],
  demands := [(0, 2), (0, 4), (2, 3), (5, 6), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(76, ((25 : ℚ) / (2 : ℚ))), (291, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3223_valid : lpqSparseCertificateCheck lpqOrder10Cert3223 = true := by
  decide +kernel

theorem lpqOrder10Cert3223_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3223 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3223_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3223.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3223 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3223 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3223 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3223 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3223 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3223 lpqOrder10Cert3223_semantic_valid) s

theorem lpqOrder10Cert3223_real_primal_bound (x : Fin lpqOrder10Cert3223.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3223 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3223 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3223 lpqOrder10Cert3223_valid x h

def lpqOrder10Cert3224 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9521,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 4, 2, 4, 0, 5, 3, 5, 3, 1, 1, 1, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 5, 2, 4, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 2, 4, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 2, 5, 1, 8, 7, 9, 1, 0, 1, 1, 2, 6, 8, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 1, 0, 3, 3, 2, 6, 8, 9, 8, 4, 0, 2, 1, 2, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 2, 6, 5, 6, 8, 9, 0, 6, 1, 0, 2, 5, 7, 8, 7, 9, 1, 0, 7, 1, 2, 8, 8, 8, 8, 9, 0, 0, 1, 8, 2, 6, 8, 9, 8, 9, 0, 2, 1, 2, 9],
  demands := [(0, 4), (1, 4), (3, 4), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(298, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3224_valid : lpqSparseCertificateCheck lpqOrder10Cert3224 = true := by
  decide +kernel

theorem lpqOrder10Cert3224_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3224 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3224_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3224.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3224 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3224 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3224 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3224 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3224 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3224 lpqOrder10Cert3224_semantic_valid) s

theorem lpqOrder10Cert3224_real_primal_bound (x : Fin lpqOrder10Cert3224.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3224 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3224 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3224 lpqOrder10Cert3224_valid x h

def lpqOrder10Cert3225 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9522,
  edges := [(0, 4), (0, 6), (1, 5), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 1, 3, 1, 3, 5, 2, 4, 0, 4, 2, 3, 1, 5, 3, 1, 2, 2, 4, 0, 2, 3, 5, 1, 1, 3, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 4, 1, 3, 3, 5, 0, 2, 2, 4, 4, 1, 3, 1, 5, 3, 2, 0, 4, 4, 2, 1, 1, 5, 1, 3, 2, 4, 0, 2, 4, 3, 3, 3, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 4, 2, 4, 2, 0, 3, 2, 2, 4, 4, 1, 1, 3, 5, 3, 0],
  parents := [0, 5, 6, 7, 0, 9, 0, 2, 1, 4, 4, 1, 7, 8, 9, 1, 0, 3, 1, 5, 6, 8, 2, 7, 0, 9, 2, 2, 3, 4, 6, 8, 7, 3, 0, 1, 2, 3, 3, 5, 4, 5, 6, 7, 4, 9, 0, 2, 1, 4, 4, 5, 7, 8, 9, 5, 0, 3, 1, 5, 6, 5, 6, 7, 0, 9, 6, 2, 3, 4, 6, 8, 7, 7, 0, 1, 2, 7, 3, 4, 4, 8, 7, 8, 9, 1, 2, 3, 8, 5, 4, 5, 6, 8, 9, 9, 0, 2, 1, 9],
  demands := [(0, 1), (0, 3), (1, 2), (2, 9), (3, 9), (4, 7), (4, 8), (5, 6), (5, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(102, ((25 : ℚ) / (4 : ℚ))), (197, ((25 : ℚ) / (4 : ℚ))), (231, ((25 : ℚ) / (4 : ℚ))), (401, ((25 : ℚ) / (4 : ℚ))), (469, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3225_valid : lpqSparseCertificateCheck lpqOrder10Cert3225 = true := by
  decide +kernel

theorem lpqOrder10Cert3225_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3225 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3225_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3225.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3225 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3225 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3225 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3225 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3225 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3225 lpqOrder10Cert3225_semantic_valid) s

theorem lpqOrder10Cert3225_real_primal_bound (x : Fin lpqOrder10Cert3225.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3225 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3225 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3225 lpqOrder10Cert3225_valid x h

def lpqOrder10Cert3226 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9523,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 4, 2, 0, 3, 5, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 5, 2, 0, 4, 2, 4, 5, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 3, 1, 1, 5, 1, 8, 8, 9, 1, 0, 3, 1, 1, 6, 8, 2, 8, 9, 0, 2, 3, 2, 1, 5, 8, 8, 3, 7, 1, 2, 3, 3, 4, 5, 9, 8, 7, 4, 1, 2, 4, 3, 4, 5, 5, 6, 8, 9, 5, 0, 3, 1, 1, 6, 5, 6, 8, 9, 0, 6, 3, 2, 1, 5, 8, 8, 7, 7, 1, 2, 7, 3, 4, 5, 8, 8, 8, 9, 1, 2, 3, 8, 1, 5, 9, 8, 8, 9, 1, 0, 4, 1, 9],
  demands := [(0, 3), (0, 4), (2, 4), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3226_valid : lpqSparseCertificateCheck lpqOrder10Cert3226 = true := by
  decide +kernel

theorem lpqOrder10Cert3226_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3226 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3226_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3226.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3226 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3226 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3226 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3226 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3226 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3226 lpqOrder10Cert3226_semantic_valid) s

theorem lpqOrder10Cert3226_real_primal_bound (x : Fin lpqOrder10Cert3226.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3226 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3226 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3226 lpqOrder10Cert3226_valid x h

def lpqOrder10Cert3227 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9524,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 4, 1, 3, 1, 3, 5, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 4, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 3, 5, 1, 3, 1, 4, 2, 4, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 2, 2, 5, 1, 6, 7, 8, 1, 0, 1, 3, 2, 6, 5, 2, 8, 8, 0, 2, 3, 2, 2, 5, 7, 8, 3, 8, 1, 2, 3, 3, 2, 6, 7, 8, 8, 4, 0, 2, 3, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 2, 2, 6, 5, 6, 8, 8, 0, 6, 1, 2, 2, 5, 7, 8, 7, 8, 1, 0, 7, 3, 2, 6, 7, 8, 8, 8, 0, 2, 3, 8, 2, 6, 5, 9, 8, 9, 0, 2, 3, 2, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 4), (5, 8), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3227_valid : lpqSparseCertificateCheck lpqOrder10Cert3227 = true := by
  decide +kernel

theorem lpqOrder10Cert3227_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3227 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3227_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3227.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3227 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3227 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3227 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3227 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3227 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3227 lpqOrder10Cert3227_semantic_valid) s

theorem lpqOrder10Cert3227_real_primal_bound (x : Fin lpqOrder10Cert3227.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3227 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3227 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3227 lpqOrder10Cert3227_valid x h

def lpqOrder10Cert3228 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9525,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 3, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 5, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 0, 4, 5, 1, 8, 7, 8, 1, 0, 1, 1, 3, 6, 8, 2, 7, 8, 0, 2, 1, 2, 4, 5, 7, 8, 3, 9, 1, 0, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 0, 4, 6, 5, 6, 7, 8, 0, 6, 1, 0, 4, 5, 7, 8, 7, 8, 1, 0, 7, 1, 3, 8, 8, 8, 7, 8, 0, 0, 1, 8, 4, 8, 7, 8, 9, 9, 1, 0, 3, 4, 9],
  demands := [(0, 3), (2, 3), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(324, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3228_valid : lpqSparseCertificateCheck lpqOrder10Cert3228 = true := by
  decide +kernel

theorem lpqOrder10Cert3228_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3228 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3228_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3228.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3228 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3228 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3228 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3228 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3228 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3228 lpqOrder10Cert3228_semantic_valid) s

theorem lpqOrder10Cert3228_real_primal_bound (x : Fin lpqOrder10Cert3228.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3228 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3228 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3228 lpqOrder10Cert3228_valid x h

def lpqOrder10Cert3229 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9526,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 3, 5, 1, 6, 7, 8, 1, 0, 1, 0, 3, 6, 5, 2, 8, 8, 0, 2, 3, 2, 3, 8, 7, 8, 3, 8, 1, 0, 3, 3, 3, 8, 5, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 3, 6, 5, 6, 8, 8, 0, 6, 1, 0, 3, 5, 7, 8, 7, 8, 1, 0, 7, 3, 3, 8, 5, 8, 8, 8, 0, 0, 3, 8, 3, 8, 7, 8, 9, 9, 1, 0, 3, 3, 9],
  demands := [(1, 2), (1, 4), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(325, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3229_valid : lpqSparseCertificateCheck lpqOrder10Cert3229 = true := by
  decide +kernel

theorem lpqOrder10Cert3229_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3229 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3229_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3229.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3229 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3229 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3229 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3229 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3229 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3229 lpqOrder10Cert3229_semantic_valid) s

theorem lpqOrder10Cert3229_real_primal_bound (x : Fin lpqOrder10Cert3229.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3229 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3229 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3229 lpqOrder10Cert3229_valid x h

def lpqOrder10Cert3230 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9527,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 2, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 2, 5, 1, 8, 7, 8, 1, 0, 1, 1, 2, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 2, 6, 5, 6, 8, 8, 0, 6, 1, 0, 2, 5, 7, 8, 7, 8, 1, 0, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 2, 6, 8, 9, 8, 9, 0, 2, 1, 2, 9],
  demands := [(5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3230_valid : lpqSparseCertificateCheck lpqOrder10Cert3230 = true := by
  decide +kernel

theorem lpqOrder10Cert3230_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3230 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3230_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3230.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3230 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3230 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3230 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3230 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3230 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3230 lpqOrder10Cert3230_semantic_valid) s

theorem lpqOrder10Cert3230_real_primal_bound (x : Fin lpqOrder10Cert3230.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3230 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3230 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3230 lpqOrder10Cert3230_valid x h

def lpqOrder10Cert3231 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9542,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 4, 4, 6, 6, 1, 5, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 4, 6, 2, 2, 0, 2, 5, 1, 3, 1, 4, 6, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 3, 2, 2, 0, 2, 3, 5, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 9, 0, 2, 0, 2, 6, 1, 8, 8, 7, 9, 1, 2, 0, 2, 8, 6, 2, 7, 7, 9, 0, 2, 2, 2, 8, 6, 7, 3, 7, 9, 0, 3, 3, 2, 8, 6, 7, 7, 4, 9, 0, 4, 2, 4, 8, 6, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 8, 8, 7, 9, 6, 2, 0, 2, 8, 6, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 7, 9, 0, 2, 8, 2, 8, 6, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3231_valid : lpqSparseCertificateCheck lpqOrder10Cert3231 = true := by
  decide +kernel

theorem lpqOrder10Cert3231_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3231 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3231_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3231.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3231 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3231 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3231 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3231 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3231 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3231 lpqOrder10Cert3231_semantic_valid) s

theorem lpqOrder10Cert3231_real_primal_bound (x : Fin lpqOrder10Cert3231.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3231 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3231 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3231 lpqOrder10Cert3231_valid x h

def lpqOrder10Cert3232 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9545,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 2, 6, 1, 8, 7, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 2, 3, 6, 8, 8, 7, 4, 9, 1, 2, 4, 2, 7, 8, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 2, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 7, 8, 9, 1, 2, 8, 2, 7, 8, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 3), (1, 5), (3, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (276, ((25 : ℚ) / (2 : ℚ))), (478, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3232_valid : lpqSparseCertificateCheck lpqOrder10Cert3232 = true := by
  decide +kernel

theorem lpqOrder10Cert3232_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3232 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3232_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3232.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3232 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3232 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3232 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3232 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3232 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3232 lpqOrder10Cert3232_semantic_valid) s

theorem lpqOrder10Cert3232_real_primal_bound (x : Fin lpqOrder10Cert3232.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3232 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3232 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3232 lpqOrder10Cert3232_valid x h

def lpqOrder10Cert3233 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9546,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 9), (3, 7), (4, 9), (5, 8), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 2, 3, 2, 0, 4, 2, 4, 1, 3, 1, 2, 3, 2, 4, 0, 4, 2, 3, 1, 3, 2, 1, 4, 2, 4, 0, 4, 3, 3, 1, 2, 3, 4, 4, 2, 4, 0, 3, 3, 3, 2, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 2, 1, 3, 1, 3, 3, 2, 0, 2, 1, 2, 3, 1, 3, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 3, 3, 1, 3, 1, 2, 2, 2, 1, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 5, 8, 5, 1, 6, 7, 9, 1, 0, 1, 5, 8, 6, 5, 2, 7, 9, 0, 2, 8, 6, 2, 5, 7, 6, 3, 9, 1, 8, 3, 7, 8, 6, 5, 9, 7, 4, 8, 2, 8, 9, 4, 5, 5, 6, 7, 9, 5, 0, 1, 5, 8, 6, 5, 6, 7, 9, 0, 6, 8, 6, 2, 5, 7, 6, 7, 9, 1, 8, 7, 7, 8, 5, 5, 6, 7, 9, 8, 8, 8, 8, 8, 6, 5, 9, 7, 9, 8, 2, 8, 9, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3233_valid : lpqSparseCertificateCheck lpqOrder10Cert3233 = true := by
  decide +kernel

theorem lpqOrder10Cert3233_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3233 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3233_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3233.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3233 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3233 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3233 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3233 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3233 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3233 lpqOrder10Cert3233_semantic_valid) s

theorem lpqOrder10Cert3233_real_primal_bound (x : Fin lpqOrder10Cert3233.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3233 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3233 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3233 lpqOrder10Cert3233_valid x h

def lpqOrder10Cert3234 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9547,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3234_valid : lpqSparseCertificateCheck lpqOrder10Cert3234 = true := by
  decide +kernel

theorem lpqOrder10Cert3234_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3234 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3234_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3234.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3234 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3234 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3234 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3234 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3234 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3234 lpqOrder10Cert3234_semantic_valid) s

theorem lpqOrder10Cert3234_real_primal_bound (x : Fin lpqOrder10Cert3234.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3234 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3234 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3234 lpqOrder10Cert3234_valid x h

def lpqOrder10Cert3235 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9548,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 8, 1, 0, 1, 1, 1, 6, 8, 2, 9, 8, 0, 2, 1, 2, 0, 9, 7, 8, 3, 9, 1, 0, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 1, 1, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 9, 6, 9, 9, 0, 0, 1, 0, 9],
  demands := [(2, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3235_valid : lpqSparseCertificateCheck lpqOrder10Cert3235 = true := by
  decide +kernel

theorem lpqOrder10Cert3235_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3235 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3235_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3235.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3235 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3235 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3235 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3235 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3235 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3235 lpqOrder10Cert3235_semantic_valid) s

theorem lpqOrder10Cert3235_real_primal_bound (x : Fin lpqOrder10Cert3235.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3235 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3235 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3235 lpqOrder10Cert3235_valid x h

def lpqOrder10Cert3236 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9549,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 8, 1, 0, 1, 1, 1, 6, 8, 2, 9, 8, 0, 2, 1, 2, 2, 9, 7, 9, 3, 9, 1, 0, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 1, 1, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3236_valid : lpqSparseCertificateCheck lpqOrder10Cert3236 = true := by
  decide +kernel

theorem lpqOrder10Cert3236_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3236 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3236_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3236.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3236 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3236 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3236 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3236 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3236 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3236 lpqOrder10Cert3236_semantic_valid) s

theorem lpqOrder10Cert3236_real_primal_bound (x : Fin lpqOrder10Cert3236.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3236 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3236 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3236 lpqOrder10Cert3236_valid x h

def lpqOrder10Cert3237 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9551,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 8, 9, 0, 0, 2, 1, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 0, 9, 8, 2, 7, 7, 0, 1, 2, 2, 2, 9, 8, 7, 3, 7, 0, 1, 3, 3, 2, 9, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 6, 9, 8, 9, 5, 0, 2, 1, 0, 6, 6, 9, 8, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 7, 0, 1, 7, 2, 2, 6, 8, 8, 8, 7, 0, 1, 2, 8, 2, 9, 6, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3237_valid : lpqSparseCertificateCheck lpqOrder10Cert3237 = true := by
  decide +kernel

theorem lpqOrder10Cert3237_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3237 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3237_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3237.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3237 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3237 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3237 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3237 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3237 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3237 lpqOrder10Cert3237_semantic_valid) s

theorem lpqOrder10Cert3237_real_primal_bound (x : Fin lpqOrder10Cert3237.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3237 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3237 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3237 lpqOrder10Cert3237_valid x h

def lpqOrder10Cert3238 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9552,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 2, 5, 1, 1, 3, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 2, 3, 8, 6, 2, 8, 7, 0, 2, 1, 2, 0, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 9, 7, 6, 7, 4, 0, 1, 4, 3, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 2, 3, 8, 7, 6, 7, 7, 0, 1, 7, 3, 3, 8, 6, 8, 8, 9, 0, 2, 3, 8, 0, 9, 7, 8, 9, 9, 0, 2, 3, 0, 9],
  demands := [(0, 1), (2, 4), (5, 6), (5, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3238_valid : lpqSparseCertificateCheck lpqOrder10Cert3238 = true := by
  decide +kernel

theorem lpqOrder10Cert3238_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3238 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3238_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3238.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3238 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3238 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3238 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3238 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3238 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3238 lpqOrder10Cert3238_semantic_valid) s

theorem lpqOrder10Cert3238_real_primal_bound (x : Fin lpqOrder10Cert3238.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3238 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3238 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3238 lpqOrder10Cert3238_valid x h

def lpqOrder10Cert3239 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9553,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 3, 3, 3, 1, 1, 1, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 2, 5, 1, 8, 7, 9, 1, 0, 1, 1, 3, 6, 8, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 1, 0, 3, 3, 3, 6, 8, 9, 9, 4, 0, 2, 3, 2, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 2, 6, 5, 6, 8, 9, 0, 6, 1, 0, 2, 5, 7, 8, 7, 9, 1, 0, 7, 1, 3, 8, 8, 8, 8, 9, 0, 0, 1, 8, 2, 6, 8, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 4), (1, 4), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3239_valid : lpqSparseCertificateCheck lpqOrder10Cert3239 = true := by
  decide +kernel

theorem lpqOrder10Cert3239_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3239 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3239_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3239.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3239 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3239 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3239 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3239 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3239 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3239 lpqOrder10Cert3239_semantic_valid) s

theorem lpqOrder10Cert3239_real_primal_bound (x : Fin lpqOrder10Cert3239.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3239 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3239 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3239 lpqOrder10Cert3239_valid x h

def lpqOrder10Cert3240 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9554,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 3, 3, 1, 4, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 0, 2, 5, 1, 6, 7, 8, 1, 0, 1, 1, 3, 6, 5, 2, 9, 9, 0, 2, 3, 0, 2, 5, 7, 9, 3, 9, 1, 2, 3, 1, 3, 8, 8, 9, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 0, 2, 6, 5, 6, 9, 8, 0, 6, 1, 0, 2, 5, 7, 9, 7, 8, 1, 0, 7, 1, 3, 8, 8, 6, 7, 8, 0, 0, 1, 8, 4, 6, 7, 9, 9, 9, 0, 2, 3, 4, 9],
  demands := [(0, 3), (1, 2), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(461, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3240_valid : lpqSparseCertificateCheck lpqOrder10Cert3240 = true := by
  decide +kernel

theorem lpqOrder10Cert3240_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3240 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3240_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3240.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3240 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3240 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3240 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3240 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3240 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3240 lpqOrder10Cert3240_semantic_valid) s

theorem lpqOrder10Cert3240_real_primal_bound (x : Fin lpqOrder10Cert3240.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3240 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3240 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3240 lpqOrder10Cert3240_valid x h

def lpqOrder10Cert3241 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9555,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 4, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 2, 0, 5, 1, 6, 7, 9, 1, 0, 1, 3, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 2, 5, 7, 8, 3, 8, 1, 2, 3, 3, 2, 9, 7, 8, 8, 4, 0, 2, 3, 4, 4, 5, 5, 6, 7, 9, 5, 0, 1, 2, 0, 6, 5, 6, 8, 9, 0, 6, 1, 2, 0, 5, 7, 8, 7, 8, 1, 0, 7, 3, 0, 6, 7, 8, 8, 8, 0, 2, 3, 8, 2, 9, 5, 9, 8, 9, 0, 0, 1, 2, 9],
  demands := [(0, 3), (1, 2), (1, 4), (5, 8), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3241_valid : lpqSparseCertificateCheck lpqOrder10Cert3241 = true := by
  decide +kernel

theorem lpqOrder10Cert3241_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3241 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3241_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3241.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3241 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3241 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3241 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3241 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3241 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3241 lpqOrder10Cert3241_semantic_valid) s

theorem lpqOrder10Cert3241_real_primal_bound (x : Fin lpqOrder10Cert3241.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3241 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3241 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3241 lpqOrder10Cert3241_valid x h

def lpqOrder10Cert3242 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9556,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 0, 2, 5, 1, 8, 7, 8, 1, 0, 1, 1, 3, 6, 8, 2, 9, 8, 0, 2, 1, 2, 2, 5, 7, 9, 3, 9, 1, 2, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 0, 2, 6, 5, 6, 9, 8, 0, 6, 1, 0, 2, 5, 7, 8, 7, 8, 1, 0, 7, 1, 3, 8, 8, 8, 7, 8, 0, 0, 1, 8, 2, 6, 8, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 3), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3242_valid : lpqSparseCertificateCheck lpqOrder10Cert3242 = true := by
  decide +kernel

theorem lpqOrder10Cert3242_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3242 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3242_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3242.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3242 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3242 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3242 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3242 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3242 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3242 lpqOrder10Cert3242_semantic_valid) s

theorem lpqOrder10Cert3242_real_primal_bound (x : Fin lpqOrder10Cert3242.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3242 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3242 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3242 lpqOrder10Cert3242_valid x h

def lpqOrder10Cert3243 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9557,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 2, 0, 5, 1, 6, 7, 9, 1, 0, 1, 3, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 2, 9, 7, 8, 3, 8, 1, 2, 3, 3, 3, 9, 7, 8, 8, 4, 0, 2, 3, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 2, 0, 6, 5, 6, 9, 9, 0, 6, 1, 2, 0, 5, 7, 8, 7, 8, 1, 0, 7, 3, 3, 6, 7, 8, 8, 8, 0, 2, 3, 8, 2, 9, 5, 9, 9, 9, 0, 0, 3, 2, 9],
  demands := [(1, 2), (1, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(81, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3243_valid : lpqSparseCertificateCheck lpqOrder10Cert3243 = true := by
  decide +kernel

theorem lpqOrder10Cert3243_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3243 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3243_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3243.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3243 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3243 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3243 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3243 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3243 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3243 lpqOrder10Cert3243_semantic_valid) s

theorem lpqOrder10Cert3243_real_primal_bound (x : Fin lpqOrder10Cert3243.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3243 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3243 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3243 lpqOrder10Cert3243_valid x h

def lpqOrder10Cert3244 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9558,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 2, 0, 5, 1, 9, 7, 9, 1, 0, 1, 3, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 9, 7, 8, 3, 8, 1, 2, 3, 3, 3, 9, 9, 8, 8, 4, 0, 2, 3, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 2, 0, 6, 5, 6, 9, 9, 0, 6, 1, 2, 0, 5, 7, 9, 7, 9, 1, 0, 7, 3, 1, 6, 9, 8, 8, 8, 0, 2, 3, 8, 2, 9, 9, 9, 9, 9, 0, 0, 1, 2, 9],
  demands := [(5, 8), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3244_valid : lpqSparseCertificateCheck lpqOrder10Cert3244 = true := by
  decide +kernel

theorem lpqOrder10Cert3244_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3244 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3244_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3244.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3244 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3244 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3244 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3244 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3244 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3244 lpqOrder10Cert3244_semantic_valid) s

theorem lpqOrder10Cert3244_real_primal_bound (x : Fin lpqOrder10Cert3244.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3244 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3244 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3244 lpqOrder10Cert3244_valid x h

def lpqOrder10Cert3245 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9568,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 4, 2, 4, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 4, 3, 1, 3, 1, 4, 2, 4, 2, 4, 0, 3, 3, 1, 5, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 0, 4, 1, 3, 1, 3, 1, 5, 2, 2, 4, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 0, 6, 6, 2, 7, 9, 8, 2, 0, 1, 2, 7, 8, 6, 3, 7, 8, 0, 3, 3, 0, 7, 6, 9, 7, 4, 8, 0, 4, 3, 4, 6, 8, 6, 8, 7, 5, 1, 3, 5, 0, 6, 6, 6, 7, 7, 8, 6, 0, 1, 0, 7, 6, 6, 7, 7, 8, 0, 7, 3, 0, 6, 8, 6, 8, 7, 8, 1, 3, 8, 0, 9, 6, 9, 7, 9, 8, 0, 0, 1, 9],
  demands := [(0, 5), (1, 4), (2, 3), (2, 5), (4, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(149, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3245_valid : lpqSparseCertificateCheck lpqOrder10Cert3245 = true := by
  decide +kernel

theorem lpqOrder10Cert3245_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3245 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3245_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3245.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3245 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3245 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3245 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3245 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3245 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3245 lpqOrder10Cert3245_semantic_valid) s

theorem lpqOrder10Cert3245_real_primal_bound (x : Fin lpqOrder10Cert3245.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3245 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3245 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3245 lpqOrder10Cert3245_valid x h

def lpqOrder10Cert3246 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9570,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 9, 7, 9, 1, 0, 1, 0, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 2, 5, 7, 9, 7, 9, 1, 0, 7, 3, 1, 8, 5, 8, 8, 8, 0, 0, 3, 8, 2, 5, 9, 9, 9, 9, 1, 2, 1, 2, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3246_valid : lpqSparseCertificateCheck lpqOrder10Cert3246 = true := by
  decide +kernel

theorem lpqOrder10Cert3246_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3246 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3246_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3246.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3246 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3246 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3246 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3246 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3246 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3246 lpqOrder10Cert3246_semantic_valid) s

theorem lpqOrder10Cert3246_real_primal_bound (x : Fin lpqOrder10Cert3246.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3246 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3246 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3246 lpqOrder10Cert3246_valid x h

def lpqOrder10Cert3247 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9571,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 9, 7, 9, 1, 0, 1, 0, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 3, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 9, 7, 9, 1, 0, 7, 3, 1, 8, 5, 8, 8, 8, 0, 0, 3, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3247_valid : lpqSparseCertificateCheck lpqOrder10Cert3247 = true := by
  decide +kernel

theorem lpqOrder10Cert3247_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3247 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3247_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3247.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3247 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3247 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3247 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3247 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3247 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3247 lpqOrder10Cert3247_semantic_valid) s

theorem lpqOrder10Cert3247_real_primal_bound (x : Fin lpqOrder10Cert3247.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3247 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3247 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3247 lpqOrder10Cert3247_valid x h

def lpqOrder10Cert3248 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9572,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 8, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 1, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 8, 1, 0, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3248_valid : lpqSparseCertificateCheck lpqOrder10Cert3248 = true := by
  decide +kernel

theorem lpqOrder10Cert3248_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3248 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3248_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3248.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3248 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3248 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3248 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3248 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3248 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3248 lpqOrder10Cert3248_semantic_valid) s

theorem lpqOrder10Cert3248_real_primal_bound (x : Fin lpqOrder10Cert3248.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3248 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3248 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3248 lpqOrder10Cert3248_valid x h

def lpqOrder10Cert3249 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9606,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 0, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 9, 5, 0, 0, 1, 0, 6, 6, 6, 7, 9, 0, 6, 0, 1, 0, 7, 7, 6, 7, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 6, 9, 7, 9, 0, 0, 0, 2, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3249_valid : lpqSparseCertificateCheck lpqOrder10Cert3249 = true := by
  decide +kernel

theorem lpqOrder10Cert3249_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3249 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3249_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3249.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3249 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3249 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3249 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3249 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3249 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3249 lpqOrder10Cert3249_semantic_valid) s

theorem lpqOrder10Cert3249_real_primal_bound (x : Fin lpqOrder10Cert3249.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3249 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3249 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3249 lpqOrder10Cert3249_valid x h

def lpqOrder10Cert3250 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9611,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3250_valid : lpqSparseCertificateCheck lpqOrder10Cert3250 = true := by
  decide +kernel

theorem lpqOrder10Cert3250_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3250 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3250_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3250.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3250 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3250 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3250 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3250 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3250 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3250 lpqOrder10Cert3250_semantic_valid) s

theorem lpqOrder10Cert3250_real_primal_bound (x : Fin lpqOrder10Cert3250.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3250 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3250 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3250 lpqOrder10Cert3250_valid x h

def lpqOrder10Cert3251 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9612,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3251_valid : lpqSparseCertificateCheck lpqOrder10Cert3251 = true := by
  decide +kernel

theorem lpqOrder10Cert3251_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3251 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3251_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3251.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3251 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3251 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3251 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3251 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3251 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3251 lpqOrder10Cert3251_semantic_valid) s

theorem lpqOrder10Cert3251_real_primal_bound (x : Fin lpqOrder10Cert3251.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3251 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3251 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3251 lpqOrder10Cert3251_valid x h

def lpqOrder10Cert3252 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9614,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 0, 5, 1, 7, 7, 9, 1, 0, 1, 1, 1, 6, 7, 2, 7, 9, 0, 2, 2, 2, 2, 8, 7, 7, 3, 9, 1, 2, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 1, 0, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 0, 6, 5, 6, 8, 9, 0, 6, 2, 0, 0, 5, 7, 7, 7, 9, 1, 2, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3252_valid : lpqSparseCertificateCheck lpqOrder10Cert3252 = true := by
  decide +kernel

theorem lpqOrder10Cert3252_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3252 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3252_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3252.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3252 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3252 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3252 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3252 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3252 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3252 lpqOrder10Cert3252_semantic_valid) s

theorem lpqOrder10Cert3252_real_primal_bound (x : Fin lpqOrder10Cert3252.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3252 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3252 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3252 lpqOrder10Cert3252_valid x h

def lpqOrder10Cert3253 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9615,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 9, 0, 1, 1, 0, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 6, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3253_valid : lpqSparseCertificateCheck lpqOrder10Cert3253 = true := by
  decide +kernel

theorem lpqOrder10Cert3253_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3253 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3253_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3253.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3253 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3253 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3253 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3253 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3253 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3253 lpqOrder10Cert3253_semantic_valid) s

theorem lpqOrder10Cert3253_real_primal_bound (x : Fin lpqOrder10Cert3253.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3253 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3253 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3253 lpqOrder10Cert3253_valid x h

def lpqOrder10Cert3254 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9616,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 2, 2, 1, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3254_valid : lpqSparseCertificateCheck lpqOrder10Cert3254 = true := by
  decide +kernel

theorem lpqOrder10Cert3254_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3254 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3254_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3254.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3254 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3254 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3254 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3254 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3254 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3254 lpqOrder10Cert3254_semantic_valid) s

theorem lpqOrder10Cert3254_real_primal_bound (x : Fin lpqOrder10Cert3254.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3254 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3254 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3254 lpqOrder10Cert3254_valid x h

def lpqOrder10Cert3255 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9617,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 7, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3255_valid : lpqSparseCertificateCheck lpqOrder10Cert3255 = true := by
  decide +kernel

theorem lpqOrder10Cert3255_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3255 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3255_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3255.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3255 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3255 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3255 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3255 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3255 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3255 lpqOrder10Cert3255_semantic_valid) s

theorem lpqOrder10Cert3255_real_primal_bound (x : Fin lpqOrder10Cert3255.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3255 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3255 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3255 lpqOrder10Cert3255_valid x h

def lpqOrder10Cert3256 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9618,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 9, 7, 7, 3, 9, 1, 2, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 9, 6, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3256_valid : lpqSparseCertificateCheck lpqOrder10Cert3256 = true := by
  decide +kernel

theorem lpqOrder10Cert3256_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3256 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3256_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3256.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3256 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3256 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3256 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3256 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3256 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3256 lpqOrder10Cert3256_semantic_valid) s

theorem lpqOrder10Cert3256_real_primal_bound (x : Fin lpqOrder10Cert3256.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3256 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3256 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3256 lpqOrder10Cert3256_valid x h

def lpqOrder10Cert3257 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9619,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 9, 7, 7, 3, 9, 1, 2, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 9, 8, 5, 0, 1, 0, 0, 6, 5, 6, 9, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3257_valid : lpqSparseCertificateCheck lpqOrder10Cert3257 = true := by
  decide +kernel

theorem lpqOrder10Cert3257_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3257 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3257_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3257.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3257 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3257 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3257 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3257 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3257 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3257 lpqOrder10Cert3257_semantic_valid) s

theorem lpqOrder10Cert3257_real_primal_bound (x : Fin lpqOrder10Cert3257.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3257 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3257 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3257 lpqOrder10Cert3257_valid x h

def lpqOrder10Cert3258 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9620,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 8, 0, 1, 0, 0, 0, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 1, 9, 6, 6, 3, 9, 0, 3, 1, 1, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 9, 8, 5, 1, 0, 0, 0, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 9, 8, 0, 1, 7, 0, 0, 8, 8, 8, 9, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3258_valid : lpqSparseCertificateCheck lpqOrder10Cert3258 = true := by
  decide +kernel

theorem lpqOrder10Cert3258_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3258 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3258_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3258.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3258 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3258 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3258 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3258 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3258 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3258 lpqOrder10Cert3258_semantic_valid) s

theorem lpqOrder10Cert3258_real_primal_bound (x : Fin lpqOrder10Cert3258.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3258 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3258 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3258 lpqOrder10Cert3258_valid x h

def lpqOrder10Cert3259 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9621,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 9, 0, 2, 2, 0, 2, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3259_valid : lpqSparseCertificateCheck lpqOrder10Cert3259 = true := by
  decide +kernel

theorem lpqOrder10Cert3259_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3259 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3259_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3259.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3259 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3259 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3259 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3259 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3259 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3259 lpqOrder10Cert3259_semantic_valid) s

theorem lpqOrder10Cert3259_real_primal_bound (x : Fin lpqOrder10Cert3259.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3259 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3259 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3259 lpqOrder10Cert3259_valid x h

def lpqOrder10Cert3260 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9624,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 9, 7, 7, 3, 8, 1, 2, 3, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 1, 0, 6, 5, 6, 9, 9, 0, 6, 2, 2, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3260_valid : lpqSparseCertificateCheck lpqOrder10Cert3260 = true := by
  decide +kernel

theorem lpqOrder10Cert3260_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3260 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3260_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3260.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3260 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3260 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3260 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3260 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3260 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3260 lpqOrder10Cert3260_semantic_valid) s

theorem lpqOrder10Cert3260_real_primal_bound (x : Fin lpqOrder10Cert3260.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3260 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3260 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3260 lpqOrder10Cert3260_valid x h

def lpqOrder10Cert3261 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9626,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3261_valid : lpqSparseCertificateCheck lpqOrder10Cert3261 = true := by
  decide +kernel

theorem lpqOrder10Cert3261_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3261 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3261_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3261.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3261 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3261 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3261 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3261 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3261 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3261 lpqOrder10Cert3261_semantic_valid) s

theorem lpqOrder10Cert3261_real_primal_bound (x : Fin lpqOrder10Cert3261.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3261 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3261 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3261 lpqOrder10Cert3261_valid x h

def lpqOrder10Cert3262 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9633,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3262_valid : lpqSparseCertificateCheck lpqOrder10Cert3262 = true := by
  decide +kernel

theorem lpqOrder10Cert3262_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3262 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3262_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3262.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3262 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3262 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3262 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3262 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3262 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3262 lpqOrder10Cert3262_semantic_valid) s

theorem lpqOrder10Cert3262_real_primal_bound (x : Fin lpqOrder10Cert3262.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3262 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3262 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3262 lpqOrder10Cert3262_valid x h

def lpqOrder10Cert3263 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9634,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 5, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3263_valid : lpqSparseCertificateCheck lpqOrder10Cert3263 = true := by
  decide +kernel

theorem lpqOrder10Cert3263_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3263 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3263_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3263.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3263 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3263 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3263 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3263 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3263 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3263 lpqOrder10Cert3263_semantic_valid) s

theorem lpqOrder10Cert3263_real_primal_bound (x : Fin lpqOrder10Cert3263.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3263 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3263 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3263 lpqOrder10Cert3263_valid x h

end Erdos23
