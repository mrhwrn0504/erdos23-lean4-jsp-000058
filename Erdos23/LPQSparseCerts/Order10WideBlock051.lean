module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2448 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6293,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (5, 9), (7, 8)],
  sideColors := [0, 0, 1, 1, 0, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 4, 1, 1, 4, 3, 2, 2, 0, 3, 3, 2, 3, 1, 2, 1, 4, 3, 3, 0, 2, 3, 2, 4, 1, 2, 1, 5, 3, 2, 0, 3, 4, 4, 1, 2, 3, 4, 2, 3, 3, 0, 5, 3, 2, 1, 4, 1, 3, 2, 4, 5, 0, 2, 3, 4, 1, 1, 1, 4, 4, 3, 2, 0, 3, 2, 3, 4, 2, 1, 1, 2, 3, 3, 0, 1, 2, 3, 1, 2, 2, 1, 4, 2, 1, 0, 3, 2, 4, 1, 3, 4, 1, 3, 2, 3, 0],
  parents := [0, 6, 9, 7, 8, 0, 0, 2, 1, 5, 6, 1, 7, 7, 8, 0, 1, 8, 1, 5, 5, 8, 2, 7, 8, 9, 1, 2, 7, 2, 5, 8, 7, 3, 8, 9, 1, 3, 7, 2, 6, 8, 7, 7, 4, 0, 1, 8, 4, 2, 5, 6, 9, 7, 8, 5, 0, 2, 1, 5, 6, 6, 9, 7, 8, 0, 6, 8, 1, 5, 5, 8, 7, 7, 8, 9, 1, 7, 7, 2, 6, 8, 7, 7, 8, 0, 1, 8, 8, 2, 5, 8, 9, 7, 8, 9, 0, 2, 7, 9],
  demands := [(0, 4), (0, 7), (1, 9), (2, 6), (3, 5), (3, 6), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(207, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2448_valid : lpqSparseCertificateCheck lpqOrder10Cert2448 = true := by
  decide +kernel

theorem lpqOrder10Cert2448_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2448 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2448_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2448.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2448 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2448 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2448 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2448 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2448 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2448 lpqOrder10Cert2448_semantic_valid) s

theorem lpqOrder10Cert2448_real_primal_bound (x : Fin lpqOrder10Cert2448.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2448 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2448 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2448 lpqOrder10Cert2448_valid x h

def lpqOrder10Cert2449 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6294,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 3, 5, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 5, 4, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 8, 9, 0, 1, 1, 0, 0, 8, 7, 2, 8, 9, 0, 1, 2, 2, 0, 8, 6, 8, 3, 9, 0, 0, 2, 3, 3, 9, 6, 8, 9, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 8, 9, 0, 1, 7, 2, 0, 8, 6, 8, 8, 9, 0, 0, 2, 8, 0, 9, 6, 8, 9, 9, 0, 0, 1, 0, 9],
  demands := [(1, 3), (1, 4), (2, 4), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2449_valid : lpqSparseCertificateCheck lpqOrder10Cert2449 = true := by
  decide +kernel

theorem lpqOrder10Cert2449_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2449 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2449_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2449.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2449 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2449 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2449 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2449 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2449 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2449 lpqOrder10Cert2449_semantic_valid) s

theorem lpqOrder10Cert2449_real_primal_bound (x : Fin lpqOrder10Cert2449.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2449 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2449 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2449 lpqOrder10Cert2449_valid x h

def lpqOrder10Cert2450 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6295,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 2, 6, 1, 7, 8, 8, 0, 1, 1, 0, 2, 8, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 6, 8, 3, 8, 0, 0, 2, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 2, 5, 6, 8, 8, 8, 5, 0, 1, 0, 2, 6, 6, 8, 8, 8, 0, 6, 1, 0, 2, 6, 7, 7, 8, 8, 0, 1, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 8, 7, 9, 9, 8, 0, 1, 2, 2, 9],
  demands := [(1, 3), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2450_valid : lpqSparseCertificateCheck lpqOrder10Cert2450 = true := by
  decide +kernel

theorem lpqOrder10Cert2450_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2450 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2450_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2450.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2450 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2450 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2450 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2450 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2450 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2450 lpqOrder10Cert2450_semantic_valid) s

theorem lpqOrder10Cert2450_real_primal_bound (x : Fin lpqOrder10Cert2450.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2450 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2450 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2450 lpqOrder10Cert2450_valid x h

def lpqOrder10Cert2451 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6296,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 5, 5, 5, 0, 2, 4, 6, 4, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 3, 6, 4, 2, 0, 2, 5, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 4, 4, 4, 1, 1, 3, 5, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 5, 6, 1, 7, 8, 9, 0, 1, 1, 1, 5, 8, 7, 2, 8, 9, 0, 1, 2, 2, 5, 8, 8, 8, 3, 9, 0, 0, 1, 3, 5, 5, 6, 8, 8, 4, 9, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 5, 6, 6, 8, 8, 9, 0, 6, 1, 0, 5, 6, 7, 7, 8, 9, 0, 1, 7, 1, 5, 8, 8, 8, 8, 9, 0, 0, 1, 8, 5, 5, 6, 8, 8, 9, 9, 0, 1, 0, 9],
  demands := [(1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2451_valid : lpqSparseCertificateCheck lpqOrder10Cert2451 = true := by
  decide +kernel

theorem lpqOrder10Cert2451_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2451 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2451_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2451.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2451 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2451 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2451 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2451 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2451 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2451 lpqOrder10Cert2451_semantic_valid) s

theorem lpqOrder10Cert2451_real_primal_bound (x : Fin lpqOrder10Cert2451.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2451 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2451 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2451 lpqOrder10Cert2451_valid x h

def lpqOrder10Cert2452 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6297,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 5, 6, 1, 7, 8, 9, 0, 1, 1, 1, 8, 8, 7, 2, 8, 9, 0, 1, 2, 2, 8, 8, 8, 8, 3, 9, 0, 0, 1, 3, 8, 5, 8, 8, 8, 4, 9, 0, 1, 9, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 5, 6, 6, 8, 8, 9, 0, 6, 1, 0, 5, 6, 7, 7, 8, 9, 0, 1, 7, 1, 8, 8, 8, 8, 8, 9, 0, 0, 1, 8, 8, 5, 8, 8, 8, 9, 9, 0, 1, 9, 9],
  demands := [(4, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2452_valid : lpqSparseCertificateCheck lpqOrder10Cert2452 = true := by
  decide +kernel

theorem lpqOrder10Cert2452_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2452 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2452_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2452.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2452 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2452 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2452 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2452 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2452 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2452 lpqOrder10Cert2452_semantic_valid) s

theorem lpqOrder10Cert2452_real_primal_bound (x : Fin lpqOrder10Cert2452.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2452 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2452 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2452 lpqOrder10Cert2452_valid x h

def lpqOrder10Cert2453 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6320,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 9, 9, 0, 1, 1, 0, 1, 8, 7, 2, 8, 9, 0, 1, 2, 2, 1, 8, 9, 8, 3, 9, 0, 0, 2, 3, 3, 9, 9, 8, 9, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 8, 9, 9, 0, 0, 1, 0, 9],
  demands := [(2, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2453_valid : lpqSparseCertificateCheck lpqOrder10Cert2453 = true := by
  decide +kernel

theorem lpqOrder10Cert2453_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2453 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2453_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2453.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2453 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2453 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2453 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2453 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2453 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2453 lpqOrder10Cert2453_semantic_valid) s

theorem lpqOrder10Cert2453_real_primal_bound (x : Fin lpqOrder10Cert2453.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2453 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2453 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2453 lpqOrder10Cert2453_valid x h

def lpqOrder10Cert2454 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6321,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 8, 9, 0, 1, 1, 0, 0, 8, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 6, 8, 3, 9, 0, 0, 2, 3, 3, 9, 6, 9, 9, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 8, 9, 0, 1, 7, 2, 2, 8, 6, 8, 8, 9, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 3), (1, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2454_valid : lpqSparseCertificateCheck lpqOrder10Cert2454 = true := by
  decide +kernel

theorem lpqOrder10Cert2454_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2454 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2454_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2454.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2454 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2454 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2454 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2454 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2454 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2454 lpqOrder10Cert2454_semantic_valid) s

theorem lpqOrder10Cert2454_real_primal_bound (x : Fin lpqOrder10Cert2454.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2454 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2454 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2454 lpqOrder10Cert2454_valid x h

def lpqOrder10Cert2455 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6322,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 1, 6, 1, 7, 9, 9, 0, 1, 1, 0, 1, 8, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 9, 8, 3, 9, 0, 0, 2, 3, 3, 6, 9, 9, 9, 4, 0, 1, 1, 2, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 1, 6, 6, 8, 8, 9, 0, 6, 1, 0, 1, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 9, 0, 0, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(0, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2455_valid : lpqSparseCertificateCheck lpqOrder10Cert2455 = true := by
  decide +kernel

theorem lpqOrder10Cert2455_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2455 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2455_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2455.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2455 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2455 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2455 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2455 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2455 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2455 lpqOrder10Cert2455_semantic_valid) s

theorem lpqOrder10Cert2455_real_primal_bound (x : Fin lpqOrder10Cert2455.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2455 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2455 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2455 lpqOrder10Cert2455_valid x h

def lpqOrder10Cert2456 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6323,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 9, 9, 0, 1, 1, 0, 1, 8, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 9, 8, 3, 9, 0, 0, 2, 3, 3, 9, 9, 9, 9, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2456_valid : lpqSparseCertificateCheck lpqOrder10Cert2456 = true := by
  decide +kernel

theorem lpqOrder10Cert2456_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2456 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2456_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2456.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2456 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2456 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2456 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2456 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2456 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2456 lpqOrder10Cert2456_semantic_valid) s

theorem lpqOrder10Cert2456_real_primal_bound (x : Fin lpqOrder10Cert2456.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2456 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2456 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2456 lpqOrder10Cert2456_valid x h

def lpqOrder10Cert2457 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6334,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 8, 9, 0, 1, 1, 1, 1, 8, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 9, 9, 9, 9, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 8, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2457_valid : lpqSparseCertificateCheck lpqOrder10Cert2457 = true := by
  decide +kernel

theorem lpqOrder10Cert2457_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2457 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2457_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2457.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2457 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2457 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2457 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2457 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2457 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2457 lpqOrder10Cert2457_semantic_valid) s

theorem lpqOrder10Cert2457_real_primal_bound (x : Fin lpqOrder10Cert2457.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2457 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2457 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2457 lpqOrder10Cert2457_valid x h

def lpqOrder10Cert2458 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6341,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 9, 0, 5, 6, 1, 7, 8, 9, 0, 1, 1, 1, 6, 8, 7, 2, 8, 9, 9, 1, 2, 2, 7, 8, 8, 8, 3, 9, 0, 0, 1, 3, 5, 5, 6, 7, 8, 4, 9, 9, 9, 0, 4, 5, 6, 8, 8, 9, 5, 0, 9, 0, 5, 6, 6, 8, 8, 9, 0, 6, 1, 0, 6, 6, 7, 7, 8, 9, 9, 1, 7, 1, 7, 8, 8, 8, 8, 9, 0, 0, 1, 8, 5, 5, 6, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2458_valid : lpqSparseCertificateCheck lpqOrder10Cert2458 = true := by
  decide +kernel

theorem lpqOrder10Cert2458_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2458 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2458_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2458.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2458 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2458 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2458 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2458 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2458 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2458 lpqOrder10Cert2458_semantic_valid) s

theorem lpqOrder10Cert2458_real_primal_bound (x : Fin lpqOrder10Cert2458.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2458 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2458 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2458 lpqOrder10Cert2458_valid x h

def lpqOrder10Cert2459 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6343,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 9, 0, 5, 6, 1, 7, 8, 9, 0, 1, 1, 1, 6, 8, 7, 2, 8, 9, 9, 1, 2, 2, 7, 8, 8, 8, 3, 9, 0, 0, 1, 3, 8, 5, 6, 7, 8, 4, 9, 9, 9, 9, 4, 5, 6, 8, 8, 9, 5, 0, 9, 0, 5, 6, 6, 8, 8, 9, 0, 6, 1, 0, 6, 6, 7, 7, 8, 9, 9, 1, 7, 1, 7, 8, 8, 8, 8, 9, 0, 0, 1, 8, 8, 5, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2459_valid : lpqSparseCertificateCheck lpqOrder10Cert2459 = true := by
  decide +kernel

theorem lpqOrder10Cert2459_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2459 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2459_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2459.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2459 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2459 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2459 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2459 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2459 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2459 lpqOrder10Cert2459_semantic_valid) s

theorem lpqOrder10Cert2459_real_primal_bound (x : Fin lpqOrder10Cert2459.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2459 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2459 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2459 lpqOrder10Cert2459_valid x h

def lpqOrder10Cert2460 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6345,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 4, 1, 5, 1, 3, 3, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 5, 3, 5, 5, 0, 6, 2, 4, 4, 5, 1, 3, 3, 5, 6, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 2, 2, 7, 1, 8, 8, 9, 0, 1, 2, 1, 2, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 7, 8, 8, 3, 9, 0, 1, 2, 3, 3, 7, 8, 9, 9, 4, 0, 1, 2, 2, 4, 5, 8, 7, 8, 9, 5, 1, 0, 2, 2, 7, 6, 8, 8, 9, 0, 6, 2, 1, 2, 7, 8, 7, 8, 9, 0, 1, 7, 2, 2, 7, 8, 8, 8, 9, 0, 1, 2, 8, 2, 7, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 3), (0, 4), (1, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2460_valid : lpqSparseCertificateCheck lpqOrder10Cert2460 = true := by
  decide +kernel

theorem lpqOrder10Cert2460_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2460 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2460_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2460.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2460 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2460 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2460 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2460 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2460 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2460 lpqOrder10Cert2460_semantic_valid) s

theorem lpqOrder10Cert2460_real_primal_bound (x : Fin lpqOrder10Cert2460.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2460 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2460 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2460 lpqOrder10Cert2460_valid x h

def lpqOrder10Cert2461 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6346,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 4, 6, 3, 1, 1, 3, 5, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 4, 6, 4, 2, 0, 5, 5, 5, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 3, 1, 1, 3, 5, 4, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 5, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 3, 6, 1, 7, 8, 9, 0, 1, 1, 0, 3, 8, 7, 2, 8, 9, 0, 1, 2, 2, 3, 8, 6, 8, 3, 9, 0, 0, 2, 3, 3, 8, 6, 8, 9, 4, 0, 0, 2, 3, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 3, 6, 6, 8, 8, 9, 0, 6, 1, 0, 3, 6, 7, 7, 8, 9, 0, 1, 7, 2, 3, 8, 6, 8, 8, 9, 0, 0, 2, 8, 3, 8, 6, 8, 9, 9, 0, 0, 2, 3, 9],
  demands := [(0, 4), (1, 3), (1, 4), (2, 4), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2461_valid : lpqSparseCertificateCheck lpqOrder10Cert2461 = true := by
  decide +kernel

theorem lpqOrder10Cert2461_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2461 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2461_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2461.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2461 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2461 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2461 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2461 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2461 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2461 lpqOrder10Cert2461_semantic_valid) s

theorem lpqOrder10Cert2461_real_primal_bound (x : Fin lpqOrder10Cert2461.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2461 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2461 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2461 lpqOrder10Cert2461_valid x h

def lpqOrder10Cert2462 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6347,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 4, 5, 3, 1, 3, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 4, 4, 2, 0, 7, 5, 5, 1, 3, 6, 3, 5, 5, 7, 0, 2, 4, 6, 4, 1, 1, 3, 3, 5, 2, 0, 2, 4, 2, 1, 1, 1, 3, 5, 4, 2, 0, 4, 2, 3, 3, 3, 1, 1, 6, 4, 4, 0, 2, 5, 1, 1, 1, 3, 4, 2, 2, 2, 0, 3, 2, 4, 4, 6, 1, 1, 3, 5, 3, 0],
  parents := [0, 6, 8, 7, 9, 0, 0, 2, 0, 5, 6, 1, 8, 7, 9, 0, 1, 2, 1, 5, 8, 8, 2, 7, 9, 0, 0, 2, 2, 5, 8, 8, 7, 3, 9, 0, 0, 3, 2, 5, 5, 6, 8, 7, 4, 9, 0, 2, 0, 4, 5, 6, 8, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 9, 0, 6, 2, 0, 5, 8, 8, 7, 7, 9, 0, 0, 7, 2, 5, 8, 8, 8, 7, 9, 0, 0, 2, 8, 5, 5, 6, 8, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ))), (264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2462_valid : lpqSparseCertificateCheck lpqOrder10Cert2462 = true := by
  decide +kernel

theorem lpqOrder10Cert2462_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2462 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2462_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2462.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2462 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2462 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2462 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2462 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2462 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2462 lpqOrder10Cert2462_semantic_valid) s

theorem lpqOrder10Cert2462_real_primal_bound (x : Fin lpqOrder10Cert2462.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2462 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2462 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2462 lpqOrder10Cert2462_valid x h

def lpqOrder10Cert2463 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6348,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0, 5, 5, 5, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 3, 1, 1, 3, 5, 4, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 3, 6, 1, 7, 8, 9, 0, 1, 1, 1, 3, 8, 7, 2, 8, 9, 0, 1, 2, 2, 3, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 8, 8, 8, 9, 4, 0, 0, 1, 3, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 3, 6, 6, 8, 8, 9, 0, 6, 1, 0, 3, 6, 7, 7, 8, 9, 0, 1, 7, 1, 3, 8, 8, 8, 8, 9, 0, 0, 1, 8, 3, 8, 8, 8, 9, 9, 0, 0, 1, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2463_valid : lpqSparseCertificateCheck lpqOrder10Cert2463 = true := by
  decide +kernel

theorem lpqOrder10Cert2463_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2463 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2463_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2463.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2463 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2463 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2463 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2463 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2463 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2463 lpqOrder10Cert2463_semantic_valid) s

theorem lpqOrder10Cert2463_real_primal_bound (x : Fin lpqOrder10Cert2463.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2463 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2463 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2463 lpqOrder10Cert2463_valid x h

def lpqOrder10Cert2464 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6349,
  edges := [(0, 5), (0, 6), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 4, 1, 1, 5, 5, 3, 2, 0, 2, 4, 2, 3, 1, 3, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 4, 7, 5, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 5, 7, 5, 0, 2, 6, 6, 4, 1, 1, 3, 5, 3, 2, 0, 4, 4, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 5, 3, 1, 1, 3, 6, 4, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 0, 0, 2, 2, 1, 6, 1, 9, 7, 9, 0, 1, 2, 2, 1, 6, 9, 2, 7, 9, 0, 1, 2, 2, 2, 6, 9, 7, 3, 9, 0, 1, 3, 3, 2, 6, 9, 9, 7, 4, 0, 1, 2, 2, 4, 5, 6, 9, 7, 9, 5, 0, 2, 2, 1, 6, 6, 9, 7, 9, 0, 6, 2, 2, 1, 6, 9, 7, 7, 9, 0, 1, 7, 2, 2, 6, 9, 8, 8, 9, 0, 1, 2, 8, 2, 6, 9, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (3, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(198, ((24 : ℚ) / (1 : ℚ))), (462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2464_valid : lpqSparseCertificateCheck lpqOrder10Cert2464 = true := by
  decide +kernel

theorem lpqOrder10Cert2464_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2464 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2464_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2464.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2464 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2464 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2464 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2464 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2464 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2464 lpqOrder10Cert2464_semantic_valid) s

theorem lpqOrder10Cert2464_real_primal_bound (x : Fin lpqOrder10Cert2464.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2464 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2464 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2464 lpqOrder10Cert2464_valid x h

def lpqOrder10Cert2465 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6350,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 4, 5, 3, 1, 5, 3, 4, 2, 4, 0, 2, 5, 3, 3, 1, 1, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 4, 3, 5, 5, 5, 0, 2, 4, 6, 4, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 4, 2, 0, 4, 2, 3, 3, 5, 1, 1, 6, 4, 4, 0, 2, 5, 1, 3, 1, 1, 4, 2, 2, 2, 0, 3, 2, 4, 4, 4, 1, 1, 3, 5, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 5, 6, 1, 8, 8, 9, 0, 1, 2, 0, 5, 8, 6, 2, 7, 9, 0, 0, 2, 2, 5, 8, 6, 7, 3, 9, 0, 0, 3, 3, 5, 5, 6, 8, 8, 4, 9, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 0, 6, 2, 0, 5, 8, 6, 7, 7, 9, 0, 0, 7, 2, 5, 8, 6, 8, 8, 9, 0, 0, 2, 8, 5, 5, 6, 8, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 9), (2, 9), (3, 9), (4, 6), (4, 7), (4, 8), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(33, ((1 : ℚ) / (2 : ℚ))), (198, ((49 : ℚ) / (2 : ℚ))), (280, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2465_valid : lpqSparseCertificateCheck lpqOrder10Cert2465 = true := by
  decide +kernel

theorem lpqOrder10Cert2465_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2465 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2465_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2465.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2465 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2465 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2465 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2465 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2465 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2465 lpqOrder10Cert2465_semantic_valid) s

theorem lpqOrder10Cert2465_real_primal_bound (x : Fin lpqOrder10Cert2465.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2465 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2465 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2465 lpqOrder10Cert2465_valid x h

def lpqOrder10Cert2466 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6351,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 4, 4, 5, 3, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 5, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 0, 3, 6, 1, 7, 8, 8, 0, 1, 1, 1, 3, 6, 7, 2, 8, 8, 0, 1, 2, 1, 3, 8, 8, 7, 3, 8, 0, 0, 1, 3, 3, 8, 8, 7, 8, 4, 0, 0, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 0, 3, 6, 6, 7, 8, 8, 0, 6, 1, 0, 3, 6, 7, 7, 8, 8, 0, 1, 7, 1, 3, 8, 8, 7, 8, 8, 0, 0, 1, 8, 3, 8, 8, 7, 9, 9, 0, 0, 1, 3, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2466_valid : lpqSparseCertificateCheck lpqOrder10Cert2466 = true := by
  decide +kernel

theorem lpqOrder10Cert2466_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2466 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2466_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2466.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2466 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2466 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2466 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2466 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2466 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2466 lpqOrder10Cert2466_semantic_valid) s

theorem lpqOrder10Cert2466_real_primal_bound (x : Fin lpqOrder10Cert2466.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2466 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2466 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2466 lpqOrder10Cert2466_valid x h

def lpqOrder10Cert2467 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6352,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 6, 1, 1, 3, 5, 7, 2, 0, 2, 4, 4, 3, 1, 1, 3, 5, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 6, 4, 2, 0, 2, 7, 5, 3, 1, 1, 6, 4, 2, 2, 0, 7, 5, 3, 1, 1, 1, 3, 5, 7, 7, 0, 2, 4, 6, 8, 1, 1, 3, 5, 5, 2, 0, 2, 4, 6, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 7, 5, 3, 1, 1, 8, 6, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 2, 3, 6, 1, 7, 8, 8, 0, 1, 1, 2, 3, 6, 7, 2, 8, 8, 0, 1, 2, 2, 3, 6, 7, 8, 3, 8, 0, 1, 2, 3, 3, 6, 7, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 2, 3, 6, 6, 7, 8, 8, 0, 6, 1, 2, 3, 6, 7, 7, 8, 8, 0, 1, 7, 2, 3, 6, 7, 8, 8, 8, 0, 1, 2, 8, 3, 6, 7, 8, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  weights := [25, 49, 49, 25, 25, 25, 49, 81, 25, 49, 25],
  dualCuts := [(396, ((25 : ℚ) / (1 : ℚ))), (462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((31 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2467_valid : lpqSparseCertificateCheck lpqOrder10Cert2467 = true := by
  decide +kernel

theorem lpqOrder10Cert2467_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2467 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2467_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2467.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2467 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2467 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2467 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2467 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2467 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2467 lpqOrder10Cert2467_semantic_valid) s

theorem lpqOrder10Cert2467_real_primal_bound (x : Fin lpqOrder10Cert2467.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2467 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2467 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2467 lpqOrder10Cert2467_valid x h

def lpqOrder10Cert2468 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6353,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 4, 4, 3, 1, 1, 3, 5, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 5, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 3, 6, 1, 7, 8, 8, 0, 1, 1, 0, 3, 8, 7, 2, 8, 8, 0, 1, 2, 2, 3, 8, 6, 8, 3, 8, 0, 0, 2, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 3, 6, 6, 8, 8, 8, 0, 6, 1, 0, 3, 6, 7, 7, 8, 8, 0, 1, 7, 2, 3, 8, 6, 8, 8, 8, 0, 0, 2, 8, 3, 8, 6, 8, 9, 9, 0, 0, 2, 3, 9],
  demands := [(1, 3), (1, 4), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (97, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2468_valid : lpqSparseCertificateCheck lpqOrder10Cert2468 = true := by
  decide +kernel

theorem lpqOrder10Cert2468_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2468 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2468_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2468.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2468 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2468 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2468 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2468 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2468 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2468 lpqOrder10Cert2468_semantic_valid) s

theorem lpqOrder10Cert2468_real_primal_bound (x : Fin lpqOrder10Cert2468.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2468 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2468 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2468 lpqOrder10Cert2468_valid x h

def lpqOrder10Cert2469 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6354,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 6, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 1, 3, 6, 1, 7, 8, 8, 0, 1, 1, 1, 3, 6, 7, 2, 8, 8, 0, 1, 2, 2, 3, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 1, 3, 6, 6, 7, 8, 8, 0, 6, 1, 1, 3, 6, 7, 7, 8, 8, 0, 1, 7, 1, 3, 6, 8, 8, 8, 8, 0, 1, 1, 8, 3, 6, 8, 8, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ))), (7, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2469_valid : lpqSparseCertificateCheck lpqOrder10Cert2469 = true := by
  decide +kernel

theorem lpqOrder10Cert2469_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2469 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2469_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2469.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2469 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2469 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2469 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2469 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2469 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2469 lpqOrder10Cert2469_semantic_valid) s

theorem lpqOrder10Cert2469_real_primal_bound (x : Fin lpqOrder10Cert2469.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2469 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2469 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2469 lpqOrder10Cert2469_valid x h

def lpqOrder10Cert2470 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6355,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 3, 6, 1, 7, 8, 8, 0, 1, 1, 1, 3, 8, 7, 2, 8, 8, 0, 1, 2, 2, 3, 8, 8, 8, 3, 8, 0, 0, 1, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 3, 6, 6, 8, 8, 8, 0, 6, 1, 0, 3, 6, 7, 7, 8, 8, 0, 1, 7, 1, 3, 8, 8, 8, 8, 8, 0, 0, 1, 8, 3, 8, 8, 8, 9, 9, 0, 0, 1, 3, 9],
  demands := [(5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(256, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2470_valid : lpqSparseCertificateCheck lpqOrder10Cert2470 = true := by
  decide +kernel

theorem lpqOrder10Cert2470_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2470 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2470_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2470.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2470 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2470 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2470 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2470 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2470 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2470 lpqOrder10Cert2470_semantic_valid) s

theorem lpqOrder10Cert2470_real_primal_bound (x : Fin lpqOrder10Cert2470.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2470 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2470 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2470 lpqOrder10Cert2470_valid x h

def lpqOrder10Cert2471 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6366,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 4, 2, 4, 4, 0, 2, 5, 3, 3, 1, 4, 2, 4, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 5, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 9, 9, 0, 1, 0, 1, 8, 1, 7, 7, 9, 9, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 2, 1, 8, 7, 7, 3, 9, 9, 0, 3, 1, 1, 8, 9, 7, 7, 4, 9, 0, 1, 1, 4, 8, 9, 7, 7, 9, 5, 0, 1, 1, 5, 6, 8, 8, 7, 9, 9, 6, 1, 0, 1, 8, 7, 7, 7, 9, 9, 0, 7, 1, 1, 8, 8, 8, 7, 9, 9, 0, 1, 8, 1, 8, 9, 7, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ))), (479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2471_valid : lpqSparseCertificateCheck lpqOrder10Cert2471 = true := by
  decide +kernel

theorem lpqOrder10Cert2471_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2471 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2471_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2471.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2471 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2471 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2471 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2471 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2471 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2471 lpqOrder10Cert2471_semantic_valid) s

theorem lpqOrder10Cert2471_real_primal_bound (x : Fin lpqOrder10Cert2471.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2471 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2471 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2471 lpqOrder10Cert2471_valid x h

def lpqOrder10Cert2472 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6367,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 4, 4, 0, 2, 3, 5, 3, 1, 4, 2, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 5, 2, 0, 2, 4, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 1, 6, 8, 8, 3, 9, 9, 1, 2, 3, 1, 6, 9, 8, 8, 4, 9, 1, 0, 1, 4, 6, 9, 8, 8, 9, 5, 1, 0, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 1, 7, 6, 7, 8, 9, 9, 0, 7, 2, 1, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 6, 9, 8, 8, 9, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2472_valid : lpqSparseCertificateCheck lpqOrder10Cert2472 = true := by
  decide +kernel

theorem lpqOrder10Cert2472_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2472 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2472_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2472.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2472 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2472 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2472 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2472 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2472 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2472 lpqOrder10Cert2472_semantic_valid) s

theorem lpqOrder10Cert2472_real_primal_bound (x : Fin lpqOrder10Cert2472.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2472 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2472 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2472 lpqOrder10Cert2472_valid x h

def lpqOrder10Cert2473 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6368,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 4, 2, 0, 6, 6, 5, 1, 3, 5, 2, 4, 4, 6, 0, 2, 3, 5, 3, 1, 2, 4, 4, 6, 2, 0, 3, 5, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 5, 5, 4, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 7, 9, 9, 0, 2, 0, 0, 6, 1, 8, 7, 9, 9, 1, 2, 1, 0, 8, 8, 2, 7, 9, 9, 0, 2, 2, 0, 8, 8, 7, 3, 9, 9, 0, 3, 2, 0, 9, 6, 8, 7, 4, 9, 0, 2, 0, 4, 9, 6, 8, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 9, 9, 6, 2, 0, 0, 8, 8, 7, 7, 9, 9, 0, 7, 2, 0, 8, 8, 8, 7, 9, 9, 0, 2, 8, 0, 9, 6, 8, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2473_valid : lpqSparseCertificateCheck lpqOrder10Cert2473 = true := by
  decide +kernel

theorem lpqOrder10Cert2473_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2473 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2473_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2473.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2473 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2473 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2473 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2473 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2473 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2473 lpqOrder10Cert2473_semantic_valid) s

theorem lpqOrder10Cert2473_real_primal_bound (x : Fin lpqOrder10Cert2473.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2473 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2473 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2473 lpqOrder10Cert2473_valid x h

def lpqOrder10Cert2474 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6369,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 4, 4, 4, 2, 1, 3, 3, 3, 2, 0, 4, 4, 4, 2, 1, 1, 3, 3, 4, 4, 0, 2, 4, 2, 3, 1, 1, 3, 4, 4, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 3, 3, 3, 1, 0],
  parents := [0, 6, 8, 9, 9, 0, 0, 1, 0, 8, 6, 1, 7, 9, 9, 0, 1, 1, 1, 8, 8, 7, 2, 9, 9, 0, 1, 2, 2, 8, 8, 8, 8, 3, 9, 0, 0, 1, 9, 3, 8, 8, 8, 9, 4, 0, 0, 1, 9, 4, 5, 6, 8, 9, 9, 5, 0, 1, 0, 8, 6, 6, 8, 9, 9, 0, 6, 1, 0, 8, 6, 7, 7, 9, 9, 0, 1, 7, 1, 8, 8, 8, 8, 9, 9, 0, 0, 1, 8, 8, 8, 8, 8, 9, 9, 0, 0, 1, 9, 9],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2474_valid : lpqSparseCertificateCheck lpqOrder10Cert2474 = true := by
  decide +kernel

theorem lpqOrder10Cert2474_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2474 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2474_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2474.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2474 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2474 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2474 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2474 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2474 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2474 lpqOrder10Cert2474_semantic_valid) s

theorem lpqOrder10Cert2474_real_primal_bound (x : Fin lpqOrder10Cert2474.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2474 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2474 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2474 lpqOrder10Cert2474_valid x h

def lpqOrder10Cert2475 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6374,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 8, 9, 0, 1, 1, 1, 1, 8, 7, 2, 8, 9, 0, 1, 2, 2, 1, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 9, 9, 8, 9, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 8, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 8, 9, 9, 0, 0, 1, 0, 9],
  demands := [(2, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2475_valid : lpqSparseCertificateCheck lpqOrder10Cert2475 = true := by
  decide +kernel

theorem lpqOrder10Cert2475_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2475 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2475_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2475.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2475 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2475 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2475 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2475 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2475 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2475 lpqOrder10Cert2475_semantic_valid) s

theorem lpqOrder10Cert2475_real_primal_bound (x : Fin lpqOrder10Cert2475.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2475 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2475 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2475 lpqOrder10Cert2475_valid x h

def lpqOrder10Cert2476 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6375,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 9, 7, 2, 9, 9, 0, 1, 2, 1, 2, 8, 8, 9, 3, 8, 0, 0, 1, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 6, 9, 8, 8, 5, 0, 1, 0, 0, 6, 6, 9, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 9, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2476_valid : lpqSparseCertificateCheck lpqOrder10Cert2476 = true := by
  decide +kernel

theorem lpqOrder10Cert2476_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2476 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2476_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2476.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2476 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2476 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2476 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2476 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2476 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2476 lpqOrder10Cert2476_semantic_valid) s

theorem lpqOrder10Cert2476_real_primal_bound (x : Fin lpqOrder10Cert2476.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2476 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2476 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2476 lpqOrder10Cert2476_valid x h

def lpqOrder10Cert2477 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6386,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 5, 5, 2, 3, 1, 4, 1, 3, 3, 5, 0, 2, 5, 2, 4, 1, 4, 3, 3, 5, 2, 0, 5, 2, 4, 1, 4, 2, 4, 2, 5, 5, 0, 3, 3, 4, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 4, 4, 3, 2, 0, 3, 2, 2, 2, 4, 1, 1, 4, 1, 3, 0, 3, 1, 3, 1, 4, 4, 1, 2, 2, 3, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 0, 6, 1, 7, 8, 8, 9, 1, 1, 6, 0, 7, 7, 2, 8, 8, 9, 0, 2, 6, 2, 6, 6, 7, 3, 8, 9, 8, 0, 3, 0, 6, 6, 7, 8, 4, 9, 8, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 6, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 0, 7, 7, 7, 8, 8, 9, 0, 7, 6, 0, 6, 6, 7, 8, 8, 9, 8, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 6, 9],
  demands := [(1, 5), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2477_valid : lpqSparseCertificateCheck lpqOrder10Cert2477 = true := by
  decide +kernel

theorem lpqOrder10Cert2477_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2477 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2477_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2477.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2477 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2477 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2477 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2477 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2477 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2477 lpqOrder10Cert2477_semantic_valid) s

theorem lpqOrder10Cert2477_real_primal_bound (x : Fin lpqOrder10Cert2477.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2477 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2477 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2477 lpqOrder10Cert2477_valid x h

def lpqOrder10Cert2478 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6387,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 9), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 1, 3, 1, 2, 1, 2, 0, 2, 3, 4, 3, 1, 1, 2, 3, 2, 2, 0, 5, 2, 3, 3, 1, 4, 1, 3, 3, 5, 0, 5, 2, 2, 4, 1, 4, 2, 4, 2, 5, 0, 3, 5, 3, 4, 1, 1, 3, 3, 2, 3, 0, 2, 2, 1, 2, 3, 1, 3, 2, 5, 2, 0, 2, 1, 4, 1, 1, 1, 4, 3, 2, 2, 0, 3, 2, 2, 2, 4, 1, 4, 1, 1, 3, 0, 3, 1, 3, 1, 4, 1, 2, 4, 2, 3, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 0, 7, 1, 7, 8, 9, 8, 1, 1, 6, 0, 7, 7, 2, 8, 9, 0, 1, 2, 5, 2, 5, 6, 7, 3, 9, 8, 8, 0, 3, 0, 9, 7, 9, 8, 4, 0, 8, 0, 5, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 0, 7, 6, 7, 8, 9, 8, 6, 1, 6, 0, 7, 7, 7, 8, 9, 0, 1, 7, 5, 0, 5, 6, 7, 8, 9, 8, 8, 0, 8, 0, 9, 7, 9, 8, 9, 0, 8, 0, 5, 9],
  demands := [(1, 4), (2, 8), (3, 7), (3, 9), (4, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(165, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2478_valid : lpqSparseCertificateCheck lpqOrder10Cert2478 = true := by
  decide +kernel

theorem lpqOrder10Cert2478_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2478 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2478_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2478.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2478 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2478 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2478 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2478 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2478 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2478 lpqOrder10Cert2478_semantic_valid) s

theorem lpqOrder10Cert2478_real_primal_bound (x : Fin lpqOrder10Cert2478.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2478 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2478 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2478 lpqOrder10Cert2478_valid x h

def lpqOrder10Cert2479 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6388,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 1, 1, 3, 5, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 4, 2, 2, 0, 7, 5, 3, 1, 3, 1, 3, 5, 5, 7, 0, 2, 4, 6, 4, 1, 1, 3, 3, 5, 2, 0, 2, 4, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 0, 0, 1, 2, 1, 6, 1, 7, 9, 8, 0, 1, 1, 2, 1, 6, 7, 2, 8, 8, 0, 1, 2, 2, 2, 6, 9, 8, 3, 8, 0, 1, 2, 3, 3, 6, 7, 8, 8, 4, 0, 1, 2, 4, 2, 5, 6, 7, 9, 8, 5, 0, 1, 2, 1, 6, 6, 7, 9, 8, 0, 6, 1, 2, 1, 6, 7, 7, 9, 8, 0, 1, 7, 2, 1, 6, 7, 8, 8, 8, 0, 1, 2, 8, 2, 6, 9, 9, 9, 8, 0, 1, 1, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (5, 8), (5, 9), (6, 8)],
  weights := [25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ))), (463, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2479_valid : lpqSparseCertificateCheck lpqOrder10Cert2479 = true := by
  decide +kernel

theorem lpqOrder10Cert2479_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2479 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2479_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2479.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2479 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2479 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2479 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2479 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2479 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2479 lpqOrder10Cert2479_semantic_valid) s

theorem lpqOrder10Cert2479_real_primal_bound (x : Fin lpqOrder10Cert2479.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2479 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2479 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2479 lpqOrder10Cert2479_valid x h

def lpqOrder10Cert2480 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6389,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 2, 6, 1, 7, 8, 9, 0, 1, 1, 1, 2, 8, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 8, 7, 9, 9, 4, 0, 1, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 2, 6, 6, 8, 8, 9, 0, 6, 1, 0, 2, 6, 7, 7, 8, 9, 0, 1, 7, 1, 2, 8, 8, 8, 8, 9, 0, 0, 1, 8, 2, 8, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2480_valid : lpqSparseCertificateCheck lpqOrder10Cert2480 = true := by
  decide +kernel

theorem lpqOrder10Cert2480_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2480 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2480_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2480.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2480 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2480 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2480 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2480 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2480 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2480 lpqOrder10Cert2480_semantic_valid) s

theorem lpqOrder10Cert2480_real_primal_bound (x : Fin lpqOrder10Cert2480.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2480 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2480 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2480 lpqOrder10Cert2480_valid x h

def lpqOrder10Cert2481 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6390,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 0, 3, 6, 1, 7, 8, 8, 0, 1, 1, 1, 2, 6, 7, 2, 9, 9, 0, 1, 2, 1, 2, 8, 8, 9, 3, 8, 0, 0, 1, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 0, 3, 6, 6, 7, 8, 8, 0, 6, 1, 0, 3, 6, 7, 7, 8, 8, 0, 1, 7, 1, 2, 8, 8, 7, 8, 8, 0, 0, 1, 8, 3, 8, 7, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 2), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2481_valid : lpqSparseCertificateCheck lpqOrder10Cert2481 = true := by
  decide +kernel

theorem lpqOrder10Cert2481_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2481 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2481_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2481.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2481 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2481 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2481 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2481 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2481 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2481 lpqOrder10Cert2481_semantic_valid) s

theorem lpqOrder10Cert2481_real_primal_bound (x : Fin lpqOrder10Cert2481.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2481 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2481 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2481 lpqOrder10Cert2481_valid x h

def lpqOrder10Cert2482 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6391,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 1, 2, 0, 6, 1, 7, 9, 9, 0, 1, 1, 2, 0, 9, 7, 2, 8, 8, 0, 1, 2, 2, 2, 9, 7, 8, 3, 8, 0, 0, 2, 3, 3, 9, 7, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 9, 9, 9, 5, 0, 1, 2, 0, 6, 6, 9, 9, 9, 0, 6, 1, 2, 0, 6, 7, 7, 8, 8, 0, 1, 7, 2, 2, 9, 7, 8, 8, 8, 0, 1, 2, 8, 2, 9, 6, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(1, 3), (1, 4), (5, 7), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2482_valid : lpqSparseCertificateCheck lpqOrder10Cert2482 = true := by
  decide +kernel

theorem lpqOrder10Cert2482_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2482 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2482_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2482.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2482 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2482 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2482 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2482 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2482 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2482 lpqOrder10Cert2482_semantic_valid) s

theorem lpqOrder10Cert2482_real_primal_bound (x : Fin lpqOrder10Cert2482.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2482 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2482 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2482 lpqOrder10Cert2482_valid x h

def lpqOrder10Cert2483 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6392,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 5, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 6, 4, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 0, 0, 1, 2, 1, 6, 1, 7, 9, 9, 0, 1, 1, 2, 1, 6, 7, 2, 8, 8, 0, 1, 2, 2, 2, 6, 9, 8, 3, 8, 0, 1, 2, 3, 3, 6, 9, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 7, 9, 9, 5, 0, 1, 2, 1, 6, 6, 7, 9, 9, 0, 6, 1, 2, 1, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 6, 7, 8, 8, 8, 0, 1, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2483_valid : lpqSparseCertificateCheck lpqOrder10Cert2483 = true := by
  decide +kernel

theorem lpqOrder10Cert2483_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2483 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2483_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2483.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2483 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2483 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2483 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2483 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2483 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2483 lpqOrder10Cert2483_semantic_valid) s

theorem lpqOrder10Cert2483_real_primal_bound (x : Fin lpqOrder10Cert2483.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2483 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2483 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2483 lpqOrder10Cert2483_valid x h

def lpqOrder10Cert2484 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6393,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 1, 2, 0, 6, 1, 7, 9, 9, 0, 1, 1, 2, 1, 9, 7, 2, 8, 8, 0, 1, 2, 2, 2, 9, 9, 8, 3, 8, 0, 0, 2, 3, 3, 9, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 9, 9, 9, 5, 0, 1, 2, 0, 6, 6, 9, 9, 9, 0, 6, 1, 2, 0, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 9, 7, 8, 8, 8, 0, 1, 2, 8, 2, 9, 9, 9, 9, 9, 0, 0, 1, 2, 9],
  demands := [(5, 7), (5, 8), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2484_valid : lpqSparseCertificateCheck lpqOrder10Cert2484 = true := by
  decide +kernel

theorem lpqOrder10Cert2484_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2484 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2484_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2484.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2484 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2484 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2484 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2484 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2484 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2484 lpqOrder10Cert2484_semantic_valid) s

theorem lpqOrder10Cert2484_real_primal_bound (x : Fin lpqOrder10Cert2484.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2484 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2484 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2484 lpqOrder10Cert2484_valid x h

def lpqOrder10Cert2485 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6411,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 1, 1, 2, 0, 4, 6, 6, 2, 1, 5, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 4, 6, 2, 0, 2, 4, 5, 1, 5, 3, 4, 6, 2, 2, 0, 4, 5, 1, 5, 3, 2, 2, 2, 4, 4, 0, 3, 3, 1, 1, 1, 1, 3, 5, 5, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 4, 2, 1, 1, 3, 5, 5, 1, 2, 4, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 7, 8, 0, 2, 0, 0, 6, 1, 9, 7, 7, 8, 1, 2, 1, 0, 9, 6, 2, 7, 7, 9, 0, 2, 0, 2, 9, 6, 7, 3, 7, 9, 0, 3, 0, 2, 9, 6, 7, 7, 4, 9, 0, 4, 0, 2, 8, 8, 9, 7, 7, 5, 0, 2, 5, 5, 6, 6, 9, 7, 7, 8, 6, 2, 0, 0, 9, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 8, 9, 7, 7, 8, 0, 2, 8, 0, 9, 6, 9, 7, 7, 9, 0, 2, 0, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (3, 5), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(78, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2485_valid : lpqSparseCertificateCheck lpqOrder10Cert2485 = true := by
  decide +kernel

theorem lpqOrder10Cert2485_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2485 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2485_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2485.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2485 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2485 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2485 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2485 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2485 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2485 lpqOrder10Cert2485_semantic_valid) s

theorem lpqOrder10Cert2485_real_primal_bound (x : Fin lpqOrder10Cert2485.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2485 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2485 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2485 lpqOrder10Cert2485_valid x h

def lpqOrder10Cert2486 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6414,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 3, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 0, 0, 7, 7, 2, 9, 8, 8, 0, 2, 0, 2, 8, 6, 9, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 0, 8, 6, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2486_valid : lpqSparseCertificateCheck lpqOrder10Cert2486 = true := by
  decide +kernel

theorem lpqOrder10Cert2486_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2486 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2486_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2486.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2486 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2486 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2486 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2486 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2486 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2486 lpqOrder10Cert2486_semantic_valid) s

theorem lpqOrder10Cert2486_real_primal_bound (x : Fin lpqOrder10Cert2486.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2486 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2486 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2486 lpqOrder10Cert2486_valid x h

def lpqOrder10Cert2487 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6415,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 9, 9, 0, 1, 1, 0, 1, 8, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 9, 8, 3, 8, 0, 0, 2, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2487_valid : lpqSparseCertificateCheck lpqOrder10Cert2487 = true := by
  decide +kernel

theorem lpqOrder10Cert2487_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2487 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2487_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2487.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2487 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2487 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2487 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2487 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2487 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2487 lpqOrder10Cert2487_semantic_valid) s

theorem lpqOrder10Cert2487_real_primal_bound (x : Fin lpqOrder10Cert2487.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2487 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2487 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2487 lpqOrder10Cert2487_valid x h

def lpqOrder10Cert2488 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6416,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 9, 9, 0, 1, 1, 0, 1, 8, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 9, 8, 3, 8, 0, 0, 2, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2488_valid : lpqSparseCertificateCheck lpqOrder10Cert2488 = true := by
  decide +kernel

theorem lpqOrder10Cert2488_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2488 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2488_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2488.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2488 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2488 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2488 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2488 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2488 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2488 lpqOrder10Cert2488_semantic_valid) s

theorem lpqOrder10Cert2488_real_primal_bound (x : Fin lpqOrder10Cert2488.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2488 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2488 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2488 lpqOrder10Cert2488_valid x h

def lpqOrder10Cert2489 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6428,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 1, 1, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 9, 7, 2, 8, 8, 0, 1, 2, 2, 2, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 9, 9, 9, 5, 0, 1, 1, 0, 6, 6, 9, 9, 9, 0, 6, 1, 1, 0, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [(5, 7), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2489_valid : lpqSparseCertificateCheck lpqOrder10Cert2489 = true := by
  decide +kernel

theorem lpqOrder10Cert2489_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2489 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2489_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2489.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2489 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2489 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2489 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2489 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2489 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2489 lpqOrder10Cert2489_semantic_valid) s

theorem lpqOrder10Cert2489_real_primal_bound (x : Fin lpqOrder10Cert2489.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2489 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2489 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2489 lpqOrder10Cert2489_valid x h

def lpqOrder10Cert2490 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6437,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 8, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 1, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2490_valid : lpqSparseCertificateCheck lpqOrder10Cert2490 = true := by
  decide +kernel

theorem lpqOrder10Cert2490_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2490 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2490_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2490.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2490 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2490 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2490 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2490 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2490 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2490 lpqOrder10Cert2490_semantic_valid) s

theorem lpqOrder10Cert2490_real_primal_bound (x : Fin lpqOrder10Cert2490.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2490 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2490 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2490 lpqOrder10Cert2490_valid x h

def lpqOrder10Cert2491 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6503,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 7, 8, 9, 0, 1, 1, 1, 0, 7, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 7, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 7, 8, 9, 0, 6, 1, 1, 0, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2491_valid : lpqSparseCertificateCheck lpqOrder10Cert2491 = true := by
  decide +kernel

theorem lpqOrder10Cert2491_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2491 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2491_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2491.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2491 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2491 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2491 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2491 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2491 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2491 lpqOrder10Cert2491_semantic_valid) s

theorem lpqOrder10Cert2491_real_primal_bound (x : Fin lpqOrder10Cert2491.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2491 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2491 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2491 lpqOrder10Cert2491_valid x h

def lpqOrder10Cert2492 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6504,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 8, 9, 0, 1, 1, 1, 0, 8, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 9, 6, 9, 9, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 8, 9, 0, 1, 7, 1, 2, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2492_valid : lpqSparseCertificateCheck lpqOrder10Cert2492 = true := by
  decide +kernel

theorem lpqOrder10Cert2492_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2492 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2492_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2492.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2492 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2492 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2492 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2492 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2492 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2492 lpqOrder10Cert2492_semantic_valid) s

theorem lpqOrder10Cert2492_real_primal_bound (x : Fin lpqOrder10Cert2492.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2492 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2492 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2492 lpqOrder10Cert2492_valid x h

def lpqOrder10Cert2493 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6505,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 9, 0, 0, 1, 0, 0, 6, 1, 7, 7, 9, 0, 1, 1, 1, 0, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 9, 6, 9, 9, 4, 0, 0, 2, 0, 4, 5, 6, 8, 9, 9, 5, 0, 1, 0, 0, 6, 6, 8, 9, 9, 0, 6, 1, 0, 0, 6, 7, 7, 7, 9, 0, 1, 7, 1, 2, 8, 8, 8, 9, 9, 0, 0, 1, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2493_valid : lpqSparseCertificateCheck lpqOrder10Cert2493 = true := by
  decide +kernel

theorem lpqOrder10Cert2493_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2493 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2493_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2493.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2493 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2493 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2493 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2493 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2493 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2493 lpqOrder10Cert2493_semantic_valid) s

theorem lpqOrder10Cert2493_real_primal_bound (x : Fin lpqOrder10Cert2493.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2493 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2493 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2493 lpqOrder10Cert2493_valid x h

def lpqOrder10Cert2494 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6506,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 0, 0, 0, 0, 2, 6, 1, 7, 8, 9, 0, 1, 1, 1, 2, 7, 7, 2, 8, 9, 0, 0, 2, 2, 2, 8, 8, 8, 3, 9, 0, 0, 0, 3, 3, 7, 7, 9, 9, 4, 0, 0, 2, 2, 4, 5, 6, 7, 8, 9, 5, 0, 0, 0, 2, 6, 6, 7, 8, 9, 0, 6, 0, 0, 2, 7, 7, 7, 8, 9, 0, 0, 7, 0, 2, 8, 8, 8, 8, 9, 0, 0, 0, 8, 2, 7, 7, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2494_valid : lpqSparseCertificateCheck lpqOrder10Cert2494 = true := by
  decide +kernel

theorem lpqOrder10Cert2494_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2494 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2494_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2494.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2494 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2494 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2494 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2494 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2494 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2494 lpqOrder10Cert2494_semantic_valid) s

theorem lpqOrder10Cert2494_real_primal_bound (x : Fin lpqOrder10Cert2494.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2494 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2494 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2494 lpqOrder10Cert2494_valid x h

def lpqOrder10Cert2495 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6507,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 0, 0, 0, 0, 0, 6, 1, 7, 8, 9, 0, 1, 1, 1, 0, 7, 7, 2, 8, 9, 0, 0, 2, 2, 2, 8, 8, 8, 3, 9, 0, 0, 0, 3, 3, 9, 6, 9, 9, 4, 0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 5, 0, 0, 0, 0, 6, 6, 7, 8, 9, 0, 6, 0, 0, 0, 7, 7, 7, 8, 9, 0, 0, 7, 0, 0, 8, 8, 8, 8, 9, 0, 0, 0, 8, 0, 9, 6, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2495_valid : lpqSparseCertificateCheck lpqOrder10Cert2495 = true := by
  decide +kernel

theorem lpqOrder10Cert2495_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2495 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2495_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2495.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2495 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2495 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2495 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2495 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2495 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2495 lpqOrder10Cert2495_semantic_valid) s

theorem lpqOrder10Cert2495_real_primal_bound (x : Fin lpqOrder10Cert2495.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2495 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2495 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2495 lpqOrder10Cert2495_valid x h

end Erdos23
