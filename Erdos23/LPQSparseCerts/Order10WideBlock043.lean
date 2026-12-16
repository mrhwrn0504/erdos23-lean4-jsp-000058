module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2064 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4960,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 7, 0, 3, 3, 3, 7, 7, 8, 7, 4, 7, 0, 4, 4, 4, 7, 7, 8, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 7, 6, 7, 7, 7, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2064_valid : lpqSparseCertificateCheck lpqOrder10Cert2064 = true := by
  decide +kernel

theorem lpqOrder10Cert2064_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2064 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2064_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2064.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2064 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2064 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2064 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2064 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2064 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2064 lpqOrder10Cert2064_semantic_valid) s

theorem lpqOrder10Cert2064_real_primal_bound (x : Fin lpqOrder10Cert2064.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2064 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2064 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2064 lpqOrder10Cert2064_valid x h

def lpqOrder10Cert2065 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4961,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 1, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 7, 0, 3, 3, 3, 7, 7, 8, 7, 4, 7, 0, 4, 4, 4, 7, 7, 8, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 7, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2065_valid : lpqSparseCertificateCheck lpqOrder10Cert2065 = true := by
  decide +kernel

theorem lpqOrder10Cert2065_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2065 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2065_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2065.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2065 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2065 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2065 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2065 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2065 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2065 lpqOrder10Cert2065_semantic_valid) s

theorem lpqOrder10Cert2065_real_primal_bound (x : Fin lpqOrder10Cert2065.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2065 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2065 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2065 lpqOrder10Cert2065_valid x h

def lpqOrder10Cert2066 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4962,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 1, 1, 1, 6, 6, 2, 7, 7, 7, 2, 2, 2, 2, 7, 7, 7, 3, 7, 7, 0, 3, 3, 3, 7, 7, 7, 7, 4, 7, 0, 4, 4, 4, 7, 7, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 7, 7, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2066_valid : lpqSparseCertificateCheck lpqOrder10Cert2066 = true := by
  decide +kernel

theorem lpqOrder10Cert2066_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2066 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2066_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2066.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2066 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2066 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2066 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2066 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2066 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2066 lpqOrder10Cert2066_semantic_valid) s

theorem lpqOrder10Cert2066_real_primal_bound (x : Fin lpqOrder10Cert2066.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2066 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2066 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2066 lpqOrder10Cert2066_valid x h

def lpqOrder10Cert2067 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4977,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 1, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 9, 9, 0, 0, 0, 0, 6, 1, 6, 6, 9, 9, 1, 1, 1, 1, 6, 6, 2, 6, 9, 9, 2, 2, 2, 2, 6, 6, 6, 3, 9, 9, 3, 3, 3, 0, 9, 9, 9, 6, 4, 9, 0, 0, 0, 4, 9, 9, 9, 6, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2067_valid : lpqSparseCertificateCheck lpqOrder10Cert2067 = true := by
  decide +kernel

theorem lpqOrder10Cert2067_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2067 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2067_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2067.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2067 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2067 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2067 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2067 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2067 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2067 lpqOrder10Cert2067_semantic_valid) s

theorem lpqOrder10Cert2067_real_primal_bound (x : Fin lpqOrder10Cert2067.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2067 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2067 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2067 lpqOrder10Cert2067_valid x h

def lpqOrder10Cert2068 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4978,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 9, 9, 0, 0, 0, 0, 6, 1, 6, 6, 9, 9, 1, 1, 1, 1, 6, 6, 2, 6, 9, 9, 2, 2, 2, 2, 6, 6, 6, 3, 9, 9, 3, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2068_valid : lpqSparseCertificateCheck lpqOrder10Cert2068 = true := by
  decide +kernel

theorem lpqOrder10Cert2068_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2068 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2068_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2068.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2068 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2068 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2068 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2068 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2068 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2068 lpqOrder10Cert2068_semantic_valid) s

theorem lpqOrder10Cert2068_real_primal_bound (x : Fin lpqOrder10Cert2068.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2068 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2068 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2068 lpqOrder10Cert2068_valid x h

def lpqOrder10Cert2069 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4979,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 6, 6, 6, 6, 1, 7, 7, 7, 7, 1, 6, 6, 6, 6, 6, 2, 7, 7, 7, 7, 2, 2, 2, 6, 6, 7, 3, 7, 7, 7, 3, 3, 3, 6, 6, 7, 7, 4, 7, 7, 4, 4, 4, 6, 6, 7, 7, 7, 5, 7, 5, 5, 5, 6, 6, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 2, 2, 6, 6, 8, 8, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2069_valid : lpqSparseCertificateCheck lpqOrder10Cert2069 = true := by
  decide +kernel

theorem lpqOrder10Cert2069_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2069 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2069_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2069.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2069 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2069 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2069 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2069 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2069 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2069 lpqOrder10Cert2069_semantic_valid) s

theorem lpqOrder10Cert2069_real_primal_bound (x : Fin lpqOrder10Cert2069.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2069 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2069 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2069 lpqOrder10Cert2069_valid x h

def lpqOrder10Cert2070 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4981,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 9, 0, 0, 0, 0, 6, 1, 6, 6, 8, 9, 1, 1, 1, 1, 6, 6, 2, 6, 8, 9, 2, 2, 2, 2, 6, 6, 6, 3, 8, 9, 3, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 6, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2070_valid : lpqSparseCertificateCheck lpqOrder10Cert2070 = true := by
  decide +kernel

theorem lpqOrder10Cert2070_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2070 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2070_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2070.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2070 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2070 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2070 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2070 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2070 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2070 lpqOrder10Cert2070_semantic_valid) s

theorem lpqOrder10Cert2070_real_primal_bound (x : Fin lpqOrder10Cert2070.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2070 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2070 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2070 lpqOrder10Cert2070_valid x h

def lpqOrder10Cert2071 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4982,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 9, 0, 0, 0, 0, 6, 1, 6, 6, 8, 9, 1, 1, 1, 1, 6, 6, 2, 6, 8, 9, 2, 2, 2, 2, 6, 6, 6, 3, 8, 9, 3, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2071_valid : lpqSparseCertificateCheck lpqOrder10Cert2071 = true := by
  decide +kernel

theorem lpqOrder10Cert2071_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2071 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2071_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2071.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2071 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2071 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2071 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2071 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2071 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2071 lpqOrder10Cert2071_semantic_valid) s

theorem lpqOrder10Cert2071_real_primal_bound (x : Fin lpqOrder10Cert2071.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2071 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2071 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2071 lpqOrder10Cert2071_valid x h

def lpqOrder10Cert2072 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4983,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 4, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 9, 0, 0, 0, 0, 6, 1, 6, 6, 8, 9, 1, 1, 1, 1, 6, 6, 2, 6, 8, 9, 2, 2, 2, 2, 6, 6, 6, 3, 8, 9, 3, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 6, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2072_valid : lpqSparseCertificateCheck lpqOrder10Cert2072 = true := by
  decide +kernel

theorem lpqOrder10Cert2072_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2072 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2072_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2072.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2072 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2072 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2072 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2072 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2072 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2072 lpqOrder10Cert2072_semantic_valid) s

theorem lpqOrder10Cert2072_real_primal_bound (x : Fin lpqOrder10Cert2072.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2072 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2072 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2072 lpqOrder10Cert2072_valid x h

def lpqOrder10Cert2073 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4984,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 1, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 2, 6, 6, 6, 3, 8, 8, 3, 3, 0, 0, 8, 8, 8, 6, 4, 8, 0, 0, 4, 4, 8, 8, 8, 6, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2073_valid : lpqSparseCertificateCheck lpqOrder10Cert2073 = true := by
  decide +kernel

theorem lpqOrder10Cert2073_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2073 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2073_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2073.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2073 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2073 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2073 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2073 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2073 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2073 lpqOrder10Cert2073_semantic_valid) s

theorem lpqOrder10Cert2073_real_primal_bound (x : Fin lpqOrder10Cert2073.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2073 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2073 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2073 lpqOrder10Cert2073_valid x h

def lpqOrder10Cert2074 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4985,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 0, 6, 6, 6, 3, 9, 9, 3, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2074_valid : lpqSparseCertificateCheck lpqOrder10Cert2074 = true := by
  decide +kernel

theorem lpqOrder10Cert2074_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2074 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2074_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2074.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2074 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2074 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2074 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2074 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2074 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2074 lpqOrder10Cert2074_semantic_valid) s

theorem lpqOrder10Cert2074_real_primal_bound (x : Fin lpqOrder10Cert2074.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2074 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2074 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2074 lpqOrder10Cert2074_valid x h

def lpqOrder10Cert2075 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4986,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 2, 6, 6, 6, 3, 9, 9, 3, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2075_valid : lpqSparseCertificateCheck lpqOrder10Cert2075 = true := by
  decide +kernel

theorem lpqOrder10Cert2075_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2075 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2075_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2075.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2075 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2075 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2075 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2075 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2075 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2075 lpqOrder10Cert2075_semantic_valid) s

theorem lpqOrder10Cert2075_real_primal_bound (x : Fin lpqOrder10Cert2075.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2075 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2075 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2075 lpqOrder10Cert2075_valid x h

def lpqOrder10Cert2076 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4987,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 2, 6, 6, 6, 3, 8, 8, 3, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2076_valid : lpqSparseCertificateCheck lpqOrder10Cert2076 = true := by
  decide +kernel

theorem lpqOrder10Cert2076_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2076 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2076_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2076.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2076 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2076 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2076 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2076 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2076 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2076 lpqOrder10Cert2076_semantic_valid) s

theorem lpqOrder10Cert2076_real_primal_bound (x : Fin lpqOrder10Cert2076.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2076 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2076 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2076 lpqOrder10Cert2076_valid x h

def lpqOrder10Cert2077 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4989,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 4, 1, 1, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 9, 0, 0, 0, 0, 6, 1, 6, 6, 8, 9, 1, 1, 1, 1, 6, 6, 2, 6, 8, 9, 2, 2, 2, 2, 6, 6, 6, 3, 8, 9, 3, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 6, 8, 5, 0, 0, 0, 5, 6, 6, 6, 6, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 6, 8, 9, 0, 0, 0, 9],
  demands := [(3, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2077_valid : lpqSparseCertificateCheck lpqOrder10Cert2077 = true := by
  decide +kernel

theorem lpqOrder10Cert2077_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2077 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2077_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2077.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2077 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2077 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2077 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2077 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2077 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2077 lpqOrder10Cert2077_semantic_valid) s

theorem lpqOrder10Cert2077_real_primal_bound (x : Fin lpqOrder10Cert2077.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2077 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2077 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2077 lpqOrder10Cert2077_valid x h

def lpqOrder10Cert2078 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4990,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 1, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 2, 6, 6, 6, 3, 8, 8, 3, 3, 0, 0, 8, 8, 8, 6, 4, 8, 0, 0, 4, 4, 8, 8, 8, 6, 8, 5, 0, 0, 5, 0, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 9, 6, 9, 8, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2078_valid : lpqSparseCertificateCheck lpqOrder10Cert2078 = true := by
  decide +kernel

theorem lpqOrder10Cert2078_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2078 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2078_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2078.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2078 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2078 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2078 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2078 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2078 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2078 lpqOrder10Cert2078_semantic_valid) s

theorem lpqOrder10Cert2078_real_primal_bound (x : Fin lpqOrder10Cert2078.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2078 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2078 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2078 lpqOrder10Cert2078_valid x h

def lpqOrder10Cert2079 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4991,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 4, 1, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 0, 6, 6, 6, 3, 9, 8, 3, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 6, 8, 5, 0, 0, 5, 0, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2079_valid : lpqSparseCertificateCheck lpqOrder10Cert2079 = true := by
  decide +kernel

theorem lpqOrder10Cert2079_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2079 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2079_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2079.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2079 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2079 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2079 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2079 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2079 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2079 lpqOrder10Cert2079_semantic_valid) s

theorem lpqOrder10Cert2079_real_primal_bound (x : Fin lpqOrder10Cert2079.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2079 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2079 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2079 lpqOrder10Cert2079_valid x h

def lpqOrder10Cert2080 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4992,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 2, 6, 6, 6, 3, 8, 8, 3, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 6, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2080_valid : lpqSparseCertificateCheck lpqOrder10Cert2080 = true := by
  decide +kernel

theorem lpqOrder10Cert2080_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2080 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2080_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2080.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2080 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2080 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2080 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2080 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2080 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2080 lpqOrder10Cert2080_semantic_valid) s

theorem lpqOrder10Cert2080_real_primal_bound (x : Fin lpqOrder10Cert2080.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2080 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2080 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2080 lpqOrder10Cert2080_valid x h

def lpqOrder10Cert2081 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4994,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2081_valid : lpqSparseCertificateCheck lpqOrder10Cert2081 = true := by
  decide +kernel

theorem lpqOrder10Cert2081_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2081 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2081_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2081.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2081 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2081 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2081 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2081 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2081 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2081 lpqOrder10Cert2081_semantic_valid) s

theorem lpqOrder10Cert2081_real_primal_bound (x : Fin lpqOrder10Cert2081.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2081 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2081 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2081 lpqOrder10Cert2081_valid x h

def lpqOrder10Cert2082 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4995,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 0, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2082_valid : lpqSparseCertificateCheck lpqOrder10Cert2082 = true := by
  decide +kernel

theorem lpqOrder10Cert2082_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2082 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2082_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2082.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2082 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2082 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2082 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2082 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2082 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2082 lpqOrder10Cert2082_semantic_valid) s

theorem lpqOrder10Cert2082_real_primal_bound (x : Fin lpqOrder10Cert2082.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2082 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2082 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2082 lpqOrder10Cert2082_valid x h

def lpqOrder10Cert2083 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4996,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2083_valid : lpqSparseCertificateCheck lpqOrder10Cert2083 = true := by
  decide +kernel

theorem lpqOrder10Cert2083_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2083 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2083_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2083.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2083 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2083 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2083 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2083 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2083 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2083 lpqOrder10Cert2083_semantic_valid) s

theorem lpqOrder10Cert2083_real_primal_bound (x : Fin lpqOrder10Cert2083.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2083 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2083 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2083 lpqOrder10Cert2083_valid x h

def lpqOrder10Cert2084 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4998,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2084_valid : lpqSparseCertificateCheck lpqOrder10Cert2084 = true := by
  decide +kernel

theorem lpqOrder10Cert2084_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2084 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2084_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2084.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2084 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2084 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2084 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2084 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2084 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2084 lpqOrder10Cert2084_semantic_valid) s

theorem lpqOrder10Cert2084_real_primal_bound (x : Fin lpqOrder10Cert2084.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2084 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2084 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2084 lpqOrder10Cert2084_valid x h

def lpqOrder10Cert2085 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4999,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 4, 1, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 0, 7, 7, 7, 8, 4, 9, 0, 4, 4, 0, 9, 9, 9, 6, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 6, 7, 9, 0, 0, 0, 9],
  demands := [(3, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2085_valid : lpqSparseCertificateCheck lpqOrder10Cert2085 = true := by
  decide +kernel

theorem lpqOrder10Cert2085_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2085 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2085_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2085.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2085 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2085 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2085 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2085 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2085 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2085 lpqOrder10Cert2085_semantic_valid) s

theorem lpqOrder10Cert2085_real_primal_bound (x : Fin lpqOrder10Cert2085.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2085 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2085 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2085 lpqOrder10Cert2085_valid x h

def lpqOrder10Cert2086 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5000,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 9, 9, 3, 0, 0, 3, 7, 7, 7, 9, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 6, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2086_valid : lpqSparseCertificateCheck lpqOrder10Cert2086 = true := by
  decide +kernel

theorem lpqOrder10Cert2086_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2086 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2086_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2086.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2086 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2086 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2086 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2086 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2086 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2086 lpqOrder10Cert2086_semantic_valid) s

theorem lpqOrder10Cert2086_real_primal_bound (x : Fin lpqOrder10Cert2086.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2086 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2086 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2086 lpqOrder10Cert2086_valid x h

def lpqOrder10Cert2087 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5001,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 9, 9, 3, 0, 0, 3, 7, 7, 7, 9, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 6, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2087_valid : lpqSparseCertificateCheck lpqOrder10Cert2087 = true := by
  decide +kernel

theorem lpqOrder10Cert2087_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2087 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2087_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2087.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2087 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2087 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2087 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2087 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2087 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2087 lpqOrder10Cert2087_semantic_valid) s

theorem lpqOrder10Cert2087_real_primal_bound (x : Fin lpqOrder10Cert2087.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2087 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2087 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2087 lpqOrder10Cert2087_valid x h

def lpqOrder10Cert2088 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5002,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2088_valid : lpqSparseCertificateCheck lpqOrder10Cert2088 = true := by
  decide +kernel

theorem lpqOrder10Cert2088_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2088 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2088_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2088.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2088 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2088 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2088 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2088 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2088 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2088 lpqOrder10Cert2088_semantic_valid) s

theorem lpqOrder10Cert2088_real_primal_bound (x : Fin lpqOrder10Cert2088.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2088 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2088 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2088 lpqOrder10Cert2088_valid x h

def lpqOrder10Cert2089 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5003,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 2, 1, 3, 1, 1, 2, 2, 2, 4, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 7, 8, 3, 0, 3, 3, 7, 7, 7, 6, 4, 8, 0, 4, 0, 0, 8, 8, 8, 8, 7, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2089_valid : lpqSparseCertificateCheck lpqOrder10Cert2089 = true := by
  decide +kernel

theorem lpqOrder10Cert2089_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2089 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2089_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2089.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2089 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2089 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2089 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2089 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2089 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2089 lpqOrder10Cert2089_semantic_valid) s

theorem lpqOrder10Cert2089_real_primal_bound (x : Fin lpqOrder10Cert2089.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2089 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2089 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2089 lpqOrder10Cert2089_valid x h

def lpqOrder10Cert2090 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5004,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 2, 1, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 7, 8, 3, 0, 3, 0, 7, 7, 7, 6, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2090_valid : lpqSparseCertificateCheck lpqOrder10Cert2090 = true := by
  decide +kernel

theorem lpqOrder10Cert2090_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2090 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2090_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2090.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2090 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2090 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2090 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2090 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2090 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2090 lpqOrder10Cert2090_semantic_valid) s

theorem lpqOrder10Cert2090_real_primal_bound (x : Fin lpqOrder10Cert2090.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2090 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2090 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2090 lpqOrder10Cert2090_valid x h

def lpqOrder10Cert2091 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5005,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 9, 8, 3, 0, 3, 3, 7, 7, 7, 9, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2091_valid : lpqSparseCertificateCheck lpqOrder10Cert2091 = true := by
  decide +kernel

theorem lpqOrder10Cert2091_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2091 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2091_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2091.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2091 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2091 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2091 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2091 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2091 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2091 lpqOrder10Cert2091_semantic_valid) s

theorem lpqOrder10Cert2091_real_primal_bound (x : Fin lpqOrder10Cert2091.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2091 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2091 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2091 lpqOrder10Cert2091_valid x h

def lpqOrder10Cert2092 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5006,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 9, 8, 3, 0, 3, 3, 7, 7, 7, 9, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2092_valid : lpqSparseCertificateCheck lpqOrder10Cert2092 = true := by
  decide +kernel

theorem lpqOrder10Cert2092_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2092 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2092_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2092.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2092 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2092 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2092 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2092 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2092 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2092 lpqOrder10Cert2092_semantic_valid) s

theorem lpqOrder10Cert2092_real_primal_bound (x : Fin lpqOrder10Cert2092.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2092 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2092 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2092 lpqOrder10Cert2092_valid x h

def lpqOrder10Cert2093 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5007,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 0, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2093_valid : lpqSparseCertificateCheck lpqOrder10Cert2093 = true := by
  decide +kernel

theorem lpqOrder10Cert2093_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2093 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2093_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2093.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2093 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2093 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2093 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2093 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2093 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2093 lpqOrder10Cert2093_semantic_valid) s

theorem lpqOrder10Cert2093_real_primal_bound (x : Fin lpqOrder10Cert2093.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2093 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2093 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2093 lpqOrder10Cert2093_valid x h

def lpqOrder10Cert2094 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5008,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 0, 0, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2094_valid : lpqSparseCertificateCheck lpqOrder10Cert2094 = true := by
  decide +kernel

theorem lpqOrder10Cert2094_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2094 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2094_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2094.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2094 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2094 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2094 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2094 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2094 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2094 lpqOrder10Cert2094_semantic_valid) s

theorem lpqOrder10Cert2094_real_primal_bound (x : Fin lpqOrder10Cert2094.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2094 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2094 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2094 lpqOrder10Cert2094_valid x h

def lpqOrder10Cert2095 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5009,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 0, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2095_valid : lpqSparseCertificateCheck lpqOrder10Cert2095 = true := by
  decide +kernel

theorem lpqOrder10Cert2095_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2095 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2095_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2095.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2095 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2095 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2095 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2095 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2095 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2095 lpqOrder10Cert2095_semantic_valid) s

theorem lpqOrder10Cert2095_real_primal_bound (x : Fin lpqOrder10Cert2095.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2095 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2095 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2095 lpqOrder10Cert2095_valid x h

def lpqOrder10Cert2096 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5010,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2096_valid : lpqSparseCertificateCheck lpqOrder10Cert2096 = true := by
  decide +kernel

theorem lpqOrder10Cert2096_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2096 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2096_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2096.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2096 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2096 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2096 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2096 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2096 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2096 lpqOrder10Cert2096_semantic_valid) s

theorem lpqOrder10Cert2096_real_primal_bound (x : Fin lpqOrder10Cert2096.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2096 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2096 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2096 lpqOrder10Cert2096_valid x h

def lpqOrder10Cert2097 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5011,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2097_valid : lpqSparseCertificateCheck lpqOrder10Cert2097 = true := by
  decide +kernel

theorem lpqOrder10Cert2097_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2097 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2097_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2097.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2097 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2097 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2097 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2097 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2097 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2097 lpqOrder10Cert2097_semantic_valid) s

theorem lpqOrder10Cert2097_real_primal_bound (x : Fin lpqOrder10Cert2097.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2097 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2097 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2097 lpqOrder10Cert2097_valid x h

def lpqOrder10Cert2098 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5013,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 2, 6, 6, 6, 3, 7, 9, 3, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2098_valid : lpqSparseCertificateCheck lpqOrder10Cert2098 = true := by
  decide +kernel

theorem lpqOrder10Cert2098_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2098 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2098_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2098.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2098 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2098 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2098 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2098 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2098 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2098 lpqOrder10Cert2098_semantic_valid) s

theorem lpqOrder10Cert2098_real_primal_bound (x : Fin lpqOrder10Cert2098.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2098 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2098 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2098 lpqOrder10Cert2098_valid x h

def lpqOrder10Cert2099 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5014,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 2, 6, 6, 6, 3, 7, 9, 3, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2099_valid : lpqSparseCertificateCheck lpqOrder10Cert2099 = true := by
  decide +kernel

theorem lpqOrder10Cert2099_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2099 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2099_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2099.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2099 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2099 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2099 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2099 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2099 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2099 lpqOrder10Cert2099_semantic_valid) s

theorem lpqOrder10Cert2099_real_primal_bound (x : Fin lpqOrder10Cert2099.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2099 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2099 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2099 lpqOrder10Cert2099_valid x h

def lpqOrder10Cert2100 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5015,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 7, 8, 3, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2100_valid : lpqSparseCertificateCheck lpqOrder10Cert2100 = true := by
  decide +kernel

theorem lpqOrder10Cert2100_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2100 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2100_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2100.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2100 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2100 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2100 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2100 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2100 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2100 lpqOrder10Cert2100_semantic_valid) s

theorem lpqOrder10Cert2100_real_primal_bound (x : Fin lpqOrder10Cert2100.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2100 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2100 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2100 lpqOrder10Cert2100_valid x h

def lpqOrder10Cert2101 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5016,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 7, 8, 3, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2101_valid : lpqSparseCertificateCheck lpqOrder10Cert2101 = true := by
  decide +kernel

theorem lpqOrder10Cert2101_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2101 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2101_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2101.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2101 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2101 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2101 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2101 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2101 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2101 lpqOrder10Cert2101_semantic_valid) s

theorem lpqOrder10Cert2101_real_primal_bound (x : Fin lpqOrder10Cert2101.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2101 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2101 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2101 lpqOrder10Cert2101_valid x h

def lpqOrder10Cert2102 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5017,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 4, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 9, 0, 0, 0, 0, 6, 1, 6, 6, 8, 9, 1, 1, 1, 1, 6, 6, 2, 6, 8, 9, 2, 2, 2, 0, 6, 6, 6, 3, 8, 9, 3, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 6, 6, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2102_valid : lpqSparseCertificateCheck lpqOrder10Cert2102 = true := by
  decide +kernel

theorem lpqOrder10Cert2102_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2102 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2102_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2102.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2102 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2102 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2102 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2102 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2102 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2102 lpqOrder10Cert2102_semantic_valid) s

theorem lpqOrder10Cert2102_real_primal_bound (x : Fin lpqOrder10Cert2102.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2102 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2102 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2102 lpqOrder10Cert2102_valid x h

def lpqOrder10Cert2103 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5018,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 1, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 0, 6, 6, 6, 3, 8, 8, 3, 3, 0, 0, 8, 8, 8, 6, 4, 8, 0, 0, 4, 4, 8, 8, 8, 6, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2103_valid : lpqSparseCertificateCheck lpqOrder10Cert2103 = true := by
  decide +kernel

theorem lpqOrder10Cert2103_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2103 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2103_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2103.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2103 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2103 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2103 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2103 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2103 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2103 lpqOrder10Cert2103_semantic_valid) s

theorem lpqOrder10Cert2103_real_primal_bound (x : Fin lpqOrder10Cert2103.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2103 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2103 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2103 lpqOrder10Cert2103_valid x h

def lpqOrder10Cert2104 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5019,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 0, 6, 6, 2, 6, 8, 8, 2, 2, 2, 0, 6, 6, 6, 3, 9, 9, 3, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2104_valid : lpqSparseCertificateCheck lpqOrder10Cert2104 = true := by
  decide +kernel

theorem lpqOrder10Cert2104_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2104 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2104_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2104.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2104 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2104 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2104 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2104 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2104 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2104 lpqOrder10Cert2104_semantic_valid) s

theorem lpqOrder10Cert2104_real_primal_bound (x : Fin lpqOrder10Cert2104.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2104 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2104 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2104 lpqOrder10Cert2104_valid x h

def lpqOrder10Cert2105 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5020,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 6, 1, 6, 6, 8, 8, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 2, 2, 0, 6, 6, 6, 3, 8, 8, 3, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2105_valid : lpqSparseCertificateCheck lpqOrder10Cert2105 = true := by
  decide +kernel

theorem lpqOrder10Cert2105_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2105 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2105_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2105.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2105 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2105 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2105 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2105 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2105 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2105 lpqOrder10Cert2105_semantic_valid) s

theorem lpqOrder10Cert2105_real_primal_bound (x : Fin lpqOrder10Cert2105.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2105 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2105 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2105 lpqOrder10Cert2105_valid x h

def lpqOrder10Cert2106 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5021,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 0, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 0, 9, 9, 6, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2106_valid : lpqSparseCertificateCheck lpqOrder10Cert2106 = true := by
  decide +kernel

theorem lpqOrder10Cert2106_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2106 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2106_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2106.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2106 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2106 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2106 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2106 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2106 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2106 lpqOrder10Cert2106_semantic_valid) s

theorem lpqOrder10Cert2106_real_primal_bound (x : Fin lpqOrder10Cert2106.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2106 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2106 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2106 lpqOrder10Cert2106_valid x h

def lpqOrder10Cert2107 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5022,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 4, 2, 1, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 7, 8, 3, 0, 3, 0, 7, 7, 7, 6, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2107_valid : lpqSparseCertificateCheck lpqOrder10Cert2107 = true := by
  decide +kernel

theorem lpqOrder10Cert2107_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2107 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2107_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2107.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2107 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2107 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2107 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2107 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2107 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2107 lpqOrder10Cert2107_semantic_valid) s

theorem lpqOrder10Cert2107_real_primal_bound (x : Fin lpqOrder10Cert2107.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2107 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2107 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2107 lpqOrder10Cert2107_valid x h

def lpqOrder10Cert2108 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5023,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 0, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 0, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2108_valid : lpqSparseCertificateCheck lpqOrder10Cert2108 = true := by
  decide +kernel

theorem lpqOrder10Cert2108_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2108 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2108_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2108.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2108 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2108 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2108 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2108 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2108 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2108 lpqOrder10Cert2108_semantic_valid) s

theorem lpqOrder10Cert2108_real_primal_bound (x : Fin lpqOrder10Cert2108.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2108 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2108 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2108 lpqOrder10Cert2108_valid x h

def lpqOrder10Cert2109 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5024,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 0, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2109_valid : lpqSparseCertificateCheck lpqOrder10Cert2109 = true := by
  decide +kernel

theorem lpqOrder10Cert2109_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2109 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2109_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2109.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2109 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2109 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2109 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2109 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2109 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2109 lpqOrder10Cert2109_semantic_valid) s

theorem lpqOrder10Cert2109_real_primal_bound (x : Fin lpqOrder10Cert2109.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2109 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2109 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2109 lpqOrder10Cert2109_valid x h

def lpqOrder10Cert2110 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5025,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 2, 6, 1, 6, 6, 7, 9, 1, 1, 1, 2, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 4, 6, 6, 9, 9, 9, 5, 2, 2, 3, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 2, 7, 7, 7, 6, 7, 9, 0, 7, 0, 2, 8, 8, 6, 8, 8, 9, 0, 0, 8, 3, 6, 6, 9, 9, 9, 9, 2, 2, 3, 9],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2110_valid : lpqSparseCertificateCheck lpqOrder10Cert2110 = true := by
  decide +kernel

theorem lpqOrder10Cert2110_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2110 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2110_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2110.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2110 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2110 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2110 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2110 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2110 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2110 lpqOrder10Cert2110_semantic_valid) s

theorem lpqOrder10Cert2110_real_primal_bound (x : Fin lpqOrder10Cert2110.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2110 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2110 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2110 lpqOrder10Cert2110_valid x h

def lpqOrder10Cert2111 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5026,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 0, 6, 6, 2, 6, 7, 9, 2, 2, 2, 0, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2111_valid : lpqSparseCertificateCheck lpqOrder10Cert2111 = true := by
  decide +kernel

theorem lpqOrder10Cert2111_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2111 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2111_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2111.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2111 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2111 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2111 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2111 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2111 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2111 lpqOrder10Cert2111_semantic_valid) s

theorem lpqOrder10Cert2111_real_primal_bound (x : Fin lpqOrder10Cert2111.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2111 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2111 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2111 lpqOrder10Cert2111_valid x h

end Erdos23
