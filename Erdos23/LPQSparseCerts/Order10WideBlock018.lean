module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0864 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2596,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 7, 8, 0, 1, 1, 1, 9, 7, 2, 7, 7, 8, 0, 2, 2, 2, 9, 7, 7, 3, 7, 8, 0, 3, 3, 3, 9, 7, 7, 7, 4, 9, 0, 4, 1, 4, 9, 8, 8, 8, 9, 5, 0, 1, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 7, 8, 0, 7, 1, 1, 9, 8, 8, 8, 7, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0864_valid : lpqSparseCertificateCheck lpqOrder10Cert0864 = true := by
  decide +kernel

theorem lpqOrder10Cert0864_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0864 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0864_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0864.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0864 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0864 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0864 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0864 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0864 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0864 lpqOrder10Cert0864_semantic_valid) s

theorem lpqOrder10Cert0864_real_primal_bound (x : Fin lpqOrder10Cert0864.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0864 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0864 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0864 lpqOrder10Cert0864_valid x h

def lpqOrder10Cert0865 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2597,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 7, 9, 0, 1, 1, 1, 8, 7, 2, 7, 7, 9, 0, 2, 2, 2, 8, 7, 7, 3, 7, 9, 0, 3, 3, 3, 8, 7, 7, 7, 4, 9, 0, 4, 4, 1, 9, 9, 9, 9, 8, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 7, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 8, 9, 0, 1, 0, 9],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0865_valid : lpqSparseCertificateCheck lpqOrder10Cert0865 = true := by
  decide +kernel

theorem lpqOrder10Cert0865_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0865 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0865_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0865.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0865 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0865 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0865 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0865 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0865 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0865 lpqOrder10Cert0865_semantic_valid) s

theorem lpqOrder10Cert0865_real_primal_bound (x : Fin lpqOrder10Cert0865.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0865 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0865 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0865 lpqOrder10Cert0865_valid x h

def lpqOrder10Cert0866 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2598,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 4, 5, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 5, 3, 0, 4, 2, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 8, 0, 1, 0, 0, 8, 1, 7, 7, 7, 8, 0, 1, 1, 1, 8, 7, 2, 7, 7, 8, 0, 2, 2, 2, 8, 7, 7, 3, 7, 8, 0, 3, 3, 3, 8, 7, 7, 7, 4, 8, 0, 4, 1, 1, 8, 8, 8, 8, 7, 5, 0, 1, 5, 5, 6, 8, 8, 8, 7, 8, 6, 1, 0, 0, 8, 7, 7, 7, 7, 8, 0, 7, 1, 1, 8, 8, 8, 8, 7, 8, 0, 1, 8, 0, 9, 9, 9, 9, 7, 9, 0, 1, 0, 9],
  demands := [(0, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0866_valid : lpqSparseCertificateCheck lpqOrder10Cert0866 = true := by
  decide +kernel

theorem lpqOrder10Cert0866_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0866 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0866_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0866.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0866 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0866 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0866 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0866 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0866 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0866 lpqOrder10Cert0866_semantic_valid) s

theorem lpqOrder10Cert0866_real_primal_bound (x : Fin lpqOrder10Cert0866.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0866 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0866 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0866 lpqOrder10Cert0866_valid x h

def lpqOrder10Cert0867 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2599,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 8, 0, 1, 0, 0, 8, 1, 7, 7, 7, 8, 0, 1, 1, 1, 8, 7, 2, 7, 7, 8, 0, 2, 2, 2, 8, 7, 7, 3, 7, 8, 0, 3, 3, 1, 9, 7, 7, 7, 4, 9, 0, 4, 1, 4, 8, 8, 8, 8, 9, 5, 0, 1, 5, 5, 6, 8, 8, 8, 9, 8, 6, 1, 0, 0, 8, 7, 7, 7, 7, 8, 0, 7, 1, 1, 8, 8, 8, 8, 9, 8, 0, 1, 8, 0, 9, 9, 9, 8, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0867_valid : lpqSparseCertificateCheck lpqOrder10Cert0867 = true := by
  decide +kernel

theorem lpqOrder10Cert0867_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0867 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0867_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0867.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0867 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0867 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0867 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0867 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0867 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0867 lpqOrder10Cert0867_semantic_valid) s

theorem lpqOrder10Cert0867_real_primal_bound (x : Fin lpqOrder10Cert0867.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0867 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0867 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0867 lpqOrder10Cert0867_valid x h

def lpqOrder10Cert0868 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2600,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 8, 0, 1, 0, 0, 8, 1, 7, 7, 7, 8, 0, 1, 1, 1, 8, 7, 2, 7, 7, 8, 0, 2, 2, 2, 8, 7, 7, 3, 7, 8, 0, 3, 3, 3, 9, 7, 7, 7, 4, 9, 0, 4, 1, 4, 8, 8, 8, 8, 9, 5, 0, 1, 5, 5, 6, 8, 8, 8, 9, 8, 6, 1, 0, 0, 8, 7, 7, 7, 7, 8, 0, 7, 1, 1, 8, 8, 8, 8, 9, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0868_valid : lpqSparseCertificateCheck lpqOrder10Cert0868 = true := by
  decide +kernel

theorem lpqOrder10Cert0868_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0868 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0868_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0868.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0868 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0868 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0868 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0868 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0868 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0868 lpqOrder10Cert0868_semantic_valid) s

theorem lpqOrder10Cert0868_real_primal_bound (x : Fin lpqOrder10Cert0868.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0868 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0868 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0868 lpqOrder10Cert0868_valid x h

def lpqOrder10Cert0869 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2605,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 7, 9, 0, 1, 1, 1, 8, 7, 2, 7, 7, 9, 0, 2, 2, 2, 8, 7, 7, 3, 7, 9, 0, 3, 3, 3, 8, 7, 7, 7, 4, 9, 0, 4, 4, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 7, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0869_valid : lpqSparseCertificateCheck lpqOrder10Cert0869 = true := by
  decide +kernel

theorem lpqOrder10Cert0869_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0869 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0869_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0869.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0869 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0869 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0869 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0869 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0869 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0869 lpqOrder10Cert0869_semantic_valid) s

theorem lpqOrder10Cert0869_real_primal_bound (x : Fin lpqOrder10Cert0869.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0869 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0869 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0869 lpqOrder10Cert0869_valid x h

def lpqOrder10Cert0870 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2606,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 5, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 5, 3, 0, 4, 2, 4, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 8, 0, 1, 0, 1, 8, 1, 7, 7, 7, 8, 0, 1, 1, 1, 8, 7, 2, 7, 7, 8, 0, 2, 2, 2, 8, 7, 7, 3, 7, 8, 0, 3, 3, 3, 8, 7, 7, 7, 4, 9, 0, 4, 1, 4, 8, 8, 8, 8, 9, 5, 0, 1, 5, 5, 6, 8, 8, 8, 7, 8, 6, 1, 0, 1, 8, 7, 7, 7, 7, 8, 0, 7, 1, 1, 8, 8, 8, 8, 7, 8, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0870_valid : lpqSparseCertificateCheck lpqOrder10Cert0870 = true := by
  decide +kernel

theorem lpqOrder10Cert0870_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0870 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0870_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0870.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0870 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0870 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0870 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0870 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0870 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0870 lpqOrder10Cert0870_semantic_valid) s

theorem lpqOrder10Cert0870_real_primal_bound (x : Fin lpqOrder10Cert0870.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0870 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0870 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0870 lpqOrder10Cert0870_valid x h

def lpqOrder10Cert0871 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2608,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 7, 8, 0, 1, 1, 1, 9, 7, 2, 7, 7, 8, 0, 2, 2, 2, 9, 7, 7, 3, 7, 8, 0, 3, 3, 3, 9, 7, 7, 7, 4, 8, 0, 4, 4, 4, 9, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 7, 8, 0, 7, 1, 1, 9, 8, 8, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0871_valid : lpqSparseCertificateCheck lpqOrder10Cert0871 = true := by
  decide +kernel

theorem lpqOrder10Cert0871_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0871 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0871_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0871.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0871 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0871 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0871 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0871 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0871 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0871 lpqOrder10Cert0871_semantic_valid) s

theorem lpqOrder10Cert0871_real_primal_bound (x : Fin lpqOrder10Cert0871.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0871 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0871 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0871 lpqOrder10Cert0871_valid x h

def lpqOrder10Cert0872 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2609,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 7, 8, 0, 1, 1, 1, 8, 7, 2, 7, 7, 8, 0, 2, 2, 2, 8, 7, 7, 3, 7, 8, 0, 3, 3, 3, 8, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 8, 8, 8, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 7, 8, 0, 7, 1, 1, 8, 8, 8, 8, 8, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0872_valid : lpqSparseCertificateCheck lpqOrder10Cert0872 = true := by
  decide +kernel

theorem lpqOrder10Cert0872_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0872 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0872_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0872.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0872 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0872 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0872 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0872 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0872 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0872 lpqOrder10Cert0872_semantic_valid) s

theorem lpqOrder10Cert0872_real_primal_bound (x : Fin lpqOrder10Cert0872.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0872 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0872 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0872 lpqOrder10Cert0872_valid x h

def lpqOrder10Cert0873 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2612,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 9, 0, 0, 0, 0, 7, 1, 7, 7, 7, 9, 0, 1, 1, 1, 7, 7, 2, 7, 7, 9, 0, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 7, 7, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0873_valid : lpqSparseCertificateCheck lpqOrder10Cert0873 = true := by
  decide +kernel

theorem lpqOrder10Cert0873_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0873 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0873_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0873.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0873 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0873 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0873 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0873 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0873 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0873 lpqOrder10Cert0873_semantic_valid) s

theorem lpqOrder10Cert0873_real_primal_bound (x : Fin lpqOrder10Cert0873.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0873 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0873 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0873 lpqOrder10Cert0873_valid x h

def lpqOrder10Cert0874 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2613,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 9, 0, 0, 0, 0, 7, 1, 7, 7, 7, 9, 0, 1, 1, 1, 7, 7, 2, 7, 7, 9, 0, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0874_valid : lpqSparseCertificateCheck lpqOrder10Cert0874 = true := by
  decide +kernel

theorem lpqOrder10Cert0874_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0874 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0874_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0874.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0874 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0874 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0874 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0874 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0874 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0874 lpqOrder10Cert0874_semantic_valid) s

theorem lpqOrder10Cert0874_real_primal_bound (x : Fin lpqOrder10Cert0874.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0874 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0874 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0874 lpqOrder10Cert0874_valid x h

def lpqOrder10Cert0875 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2617,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 0, 0, 0, 0, 7, 1, 7, 7, 7, 8, 0, 1, 1, 1, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 0, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 7, 7, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0875_valid : lpqSparseCertificateCheck lpqOrder10Cert0875 = true := by
  decide +kernel

theorem lpqOrder10Cert0875_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0875 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0875_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0875.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0875 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0875 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0875 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0875 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0875 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0875 lpqOrder10Cert0875_semantic_valid) s

theorem lpqOrder10Cert0875_real_primal_bound (x : Fin lpqOrder10Cert0875.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0875 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0875 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0875 lpqOrder10Cert0875_valid x h

def lpqOrder10Cert0876 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2618,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 0, 0, 0, 0, 7, 1, 7, 7, 7, 8, 0, 1, 1, 1, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 7, 7, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0876_valid : lpqSparseCertificateCheck lpqOrder10Cert0876 = true := by
  decide +kernel

theorem lpqOrder10Cert0876_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0876 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0876_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0876.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0876 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0876 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0876 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0876 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0876 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0876 lpqOrder10Cert0876_semantic_valid) s

theorem lpqOrder10Cert0876_real_primal_bound (x : Fin lpqOrder10Cert0876.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0876 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0876 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0876 lpqOrder10Cert0876_valid x h

def lpqOrder10Cert0877 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2621,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 0, 0, 0, 0, 7, 1, 7, 7, 7, 8, 0, 1, 1, 1, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0877_valid : lpqSparseCertificateCheck lpqOrder10Cert0877 = true := by
  decide +kernel

theorem lpqOrder10Cert0877_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0877 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0877_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0877.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0877 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0877 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0877 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0877 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0877 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0877 lpqOrder10Cert0877_semantic_valid) s

theorem lpqOrder10Cert0877_real_primal_bound (x : Fin lpqOrder10Cert0877.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0877 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0877 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0877 lpqOrder10Cert0877_valid x h

def lpqOrder10Cert0878 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2627,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 9, 0, 0, 0, 1, 7, 1, 7, 7, 7, 9, 0, 1, 1, 1, 7, 7, 2, 7, 7, 9, 0, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 7, 7, 9, 6, 0, 0, 1, 7, 7, 7, 7, 7, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0878_valid : lpqSparseCertificateCheck lpqOrder10Cert0878 = true := by
  decide +kernel

theorem lpqOrder10Cert0878_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0878 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0878_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0878.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0878 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0878 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0878 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0878 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0878 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0878 lpqOrder10Cert0878_semantic_valid) s

theorem lpqOrder10Cert0878_real_primal_bound (x : Fin lpqOrder10Cert0878.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0878 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0878 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0878 lpqOrder10Cert0878_valid x h

def lpqOrder10Cert0879 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2628,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 0, 0, 0, 1, 7, 1, 7, 7, 7, 8, 0, 1, 1, 1, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 7, 7, 7, 7, 8, 6, 0, 0, 1, 7, 7, 7, 7, 7, 8, 0, 7, 0, 1, 8, 8, 8, 8, 7, 8, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0879_valid : lpqSparseCertificateCheck lpqOrder10Cert0879 = true := by
  decide +kernel

theorem lpqOrder10Cert0879_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0879 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0879_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0879.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0879 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0879 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0879 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0879 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0879 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0879 lpqOrder10Cert0879_semantic_valid) s

theorem lpqOrder10Cert0879_real_primal_bound (x : Fin lpqOrder10Cert0879.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0879 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0879 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0879 lpqOrder10Cert0879_valid x h

def lpqOrder10Cert0880 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2629,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 0, 0, 0, 1, 7, 1, 7, 7, 7, 8, 0, 1, 1, 1, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 7, 8, 6, 0, 0, 1, 7, 7, 7, 7, 7, 8, 0, 7, 0, 1, 8, 8, 8, 8, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0880_valid : lpqSparseCertificateCheck lpqOrder10Cert0880 = true := by
  decide +kernel

theorem lpqOrder10Cert0880_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0880 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0880_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0880.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0880 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0880 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0880 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0880 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0880 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0880 lpqOrder10Cert0880_semantic_valid) s

theorem lpqOrder10Cert0880_real_primal_bound (x : Fin lpqOrder10Cert0880.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0880 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0880 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0880 lpqOrder10Cert0880_valid x h

def lpqOrder10Cert0881 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2633,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 5, 1, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 7, 0, 1, 0, 1, 8, 1, 7, 7, 7, 7, 0, 1, 1, 1, 8, 7, 2, 7, 7, 7, 0, 2, 2, 2, 8, 7, 7, 3, 7, 7, 0, 3, 3, 3, 8, 7, 7, 7, 4, 7, 0, 4, 4, 4, 8, 7, 7, 7, 7, 5, 0, 5, 1, 5, 6, 8, 8, 8, 8, 7, 6, 1, 0, 1, 8, 7, 7, 7, 7, 7, 0, 7, 1, 1, 8, 8, 8, 8, 8, 7, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0881_valid : lpqSparseCertificateCheck lpqOrder10Cert0881 = true := by
  decide +kernel

theorem lpqOrder10Cert0881_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0881 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0881_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0881.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0881 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0881 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0881 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0881 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0881 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0881 lpqOrder10Cert0881_semantic_valid) s

theorem lpqOrder10Cert0881_real_primal_bound (x : Fin lpqOrder10Cert0881.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0881 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0881 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0881 lpqOrder10Cert0881_valid x h

def lpqOrder10Cert0882 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2635,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 1, 1, 4, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 7, 7, 0, 1, 1, 1, 9, 7, 2, 7, 7, 7, 0, 2, 2, 2, 9, 7, 7, 3, 7, 7, 0, 3, 3, 3, 9, 7, 7, 7, 4, 7, 0, 4, 4, 4, 9, 7, 7, 7, 7, 5, 0, 5, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 7, 7, 0, 7, 1, 1, 9, 8, 8, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0882_valid : lpqSparseCertificateCheck lpqOrder10Cert0882 = true := by
  decide +kernel

theorem lpqOrder10Cert0882_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0882 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0882_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0882.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0882 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0882 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0882 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0882 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0882 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0882 lpqOrder10Cert0882_semantic_valid) s

theorem lpqOrder10Cert0882_real_primal_bound (x : Fin lpqOrder10Cert0882.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0882 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0882 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0882 lpqOrder10Cert0882_valid x h

def lpqOrder10Cert0883 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2636,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 7, 7, 0, 1, 1, 1, 8, 7, 2, 7, 7, 7, 0, 2, 2, 2, 8, 7, 7, 3, 7, 7, 0, 3, 3, 3, 8, 7, 7, 7, 4, 7, 0, 4, 4, 4, 8, 7, 7, 7, 7, 5, 0, 5, 5, 5, 6, 8, 8, 8, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 7, 7, 0, 7, 1, 1, 8, 8, 8, 8, 8, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0883_valid : lpqSparseCertificateCheck lpqOrder10Cert0883 = true := by
  decide +kernel

theorem lpqOrder10Cert0883_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0883 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0883_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0883.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0883 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0883 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0883 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0883 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0883 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0883 lpqOrder10Cert0883_semantic_valid) s

theorem lpqOrder10Cert0883_real_primal_bound (x : Fin lpqOrder10Cert0883.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0883 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0883 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0883 lpqOrder10Cert0883_valid x h

def lpqOrder10Cert0884 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2638,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 7, 0, 0, 0, 0, 7, 1, 7, 7, 7, 7, 0, 1, 1, 1, 7, 7, 2, 7, 7, 7, 0, 2, 2, 2, 7, 7, 7, 3, 7, 7, 0, 3, 3, 3, 7, 7, 7, 7, 4, 7, 0, 4, 4, 4, 7, 7, 7, 7, 7, 5, 0, 5, 5, 5, 6, 7, 7, 7, 7, 7, 6, 0, 0, 0, 7, 7, 7, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0884_valid : lpqSparseCertificateCheck lpqOrder10Cert0884 = true := by
  decide +kernel

theorem lpqOrder10Cert0884_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0884 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0884_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0884.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0884 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0884 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0884 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0884 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0884 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0884 lpqOrder10Cert0884_semantic_valid) s

theorem lpqOrder10Cert0884_real_primal_bound (x : Fin lpqOrder10Cert0884.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0884 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0884 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0884 lpqOrder10Cert0884_valid x h

def lpqOrder10Cert0885 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2651,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 4, 4, 6, 1, 1, 3, 5, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 4, 3, 3, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 6, 2, 4, 4, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 5, 2, 0, 2, 4, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 3, 3, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 2, 6, 1, 8, 8, 8, 9, 1, 1, 0, 2, 8, 6, 2, 8, 8, 9, 0, 0, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 2, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 8, 6, 9, 8, 8, 5, 0, 0, 2, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 2, 7, 7, 8, 8, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 8, 6, 9, 8, 8, 9, 0, 0, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ))), (414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0885_valid : lpqSparseCertificateCheck lpqOrder10Cert0885 = true := by
  decide +kernel

theorem lpqOrder10Cert0885_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0885 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0885_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0885.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0885 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0885 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0885 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0885 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0885 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0885 lpqOrder10Cert0885_semantic_valid) s

theorem lpqOrder10Cert0885_real_primal_bound (x : Fin lpqOrder10Cert0885.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0885 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0885 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0885 lpqOrder10Cert0885_valid x h

def lpqOrder10Cert0886 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2652,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 4, 4, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 3, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 2, 6, 1, 8, 8, 8, 9, 1, 1, 1, 2, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 2, 8, 8, 8, 8, 4, 9, 0, 0, 4, 2, 8, 8, 9, 8, 8, 5, 0, 0, 2, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 2, 7, 7, 8, 8, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 8, 8, 9, 8, 8, 9, 0, 0, 2, 9],
  demands := [(0, 5), (1, 5), (3, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0886_valid : lpqSparseCertificateCheck lpqOrder10Cert0886 = true := by
  decide +kernel

theorem lpqOrder10Cert0886_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0886 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0886_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0886.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0886 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0886 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0886 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0886 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0886 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0886 lpqOrder10Cert0886_semantic_valid) s

theorem lpqOrder10Cert0886_real_primal_bound (x : Fin lpqOrder10Cert0886.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0886 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0886 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0886 lpqOrder10Cert0886_valid x h

def lpqOrder10Cert0887 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2654,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 1, 3, 5, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 3, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 4, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 5, 1, 1, 3, 3, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 2, 6, 1, 8, 8, 8, 8, 1, 1, 0, 2, 8, 6, 2, 8, 8, 8, 0, 0, 2, 2, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 2, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 8, 8, 8, 8, 6, 0, 0, 2, 7, 7, 8, 8, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 8, 6, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0887_valid : lpqSparseCertificateCheck lpqOrder10Cert0887 = true := by
  decide +kernel

theorem lpqOrder10Cert0887_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0887 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0887_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0887.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0887 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0887 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0887 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0887 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0887 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0887 lpqOrder10Cert0887_semantic_valid) s

theorem lpqOrder10Cert0887_real_primal_bound (x : Fin lpqOrder10Cert0887.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0887 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0887 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0887 lpqOrder10Cert0887_valid x h

def lpqOrder10Cert0888 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2655,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 4, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 3, 3, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 2, 6, 1, 8, 8, 8, 8, 1, 1, 1, 2, 8, 8, 2, 8, 8, 8, 0, 0, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 2, 8, 8, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 8, 8, 8, 8, 6, 0, 0, 2, 7, 7, 8, 8, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 8, 8, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0888_valid : lpqSparseCertificateCheck lpqOrder10Cert0888 = true := by
  decide +kernel

theorem lpqOrder10Cert0888_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0888 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0888_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0888.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0888 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0888 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0888 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0888 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0888 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0888 lpqOrder10Cert0888_semantic_valid) s

theorem lpqOrder10Cert0888_real_primal_bound (x : Fin lpqOrder10Cert0888.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0888 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0888 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0888 lpqOrder10Cert0888_valid x h

def lpqOrder10Cert0889 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2660,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 7), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 5, 5, 4, 4, 1, 4, 1, 3, 3, 5, 0, 2, 3, 3, 4, 1, 4, 2, 3, 5, 2, 0, 3, 3, 4, 1, 4, 2, 2, 4, 3, 3, 0, 2, 3, 2, 3, 1, 2, 4, 3, 3, 2, 0, 3, 2, 3, 1, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 4, 1, 1, 2, 2, 3, 0, 3, 1, 1, 1, 4, 4, 3, 3, 2, 3, 0, 2, 1, 3, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 9, 0, 0, 6, 1, 7, 7, 9, 9, 1, 9, 1, 0, 9, 6, 2, 7, 9, 9, 0, 2, 0, 7, 9, 6, 7, 3, 9, 9, 0, 3, 0, 7, 9, 6, 7, 7, 4, 9, 0, 9, 0, 4, 9, 6, 7, 7, 9, 5, 0, 9, 0, 5, 6, 6, 7, 7, 9, 9, 6, 9, 0, 0, 9, 6, 7, 7, 9, 9, 0, 7, 0, 7, 8, 8, 7, 7, 9, 9, 0, 9, 8, 0, 9, 6, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(1, 4), (1, 5), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0889_valid : lpqSparseCertificateCheck lpqOrder10Cert0889 = true := by
  decide +kernel

theorem lpqOrder10Cert0889_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0889 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0889_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0889.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0889 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0889 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0889 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0889 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0889 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0889 lpqOrder10Cert0889_semantic_valid) s

theorem lpqOrder10Cert0889_real_primal_bound (x : Fin lpqOrder10Cert0889.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0889 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0889 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0889 lpqOrder10Cert0889_valid x h

def lpqOrder10Cert0890 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2661,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 3, 3, 3, 3, 2, 0, 4, 4, 2, 1, 1, 1, 3, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 8, 6, 1, 8, 8, 9, 9, 1, 1, 1, 8, 8, 8, 2, 8, 9, 9, 0, 0, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 8, 8, 8, 8, 4, 9, 0, 0, 9, 4, 8, 8, 8, 8, 9, 5, 0, 0, 9, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 8, 7, 7, 8, 8, 9, 9, 0, 7, 0, 8, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 8, 8, 8, 8, 9, 9, 0, 0, 9, 9],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0890_valid : lpqSparseCertificateCheck lpqOrder10Cert0890 = true := by
  decide +kernel

theorem lpqOrder10Cert0890_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0890 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0890_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0890.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0890 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0890 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0890 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0890 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0890 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0890 lpqOrder10Cert0890_semantic_valid) s

theorem lpqOrder10Cert0890_real_primal_bound (x : Fin lpqOrder10Cert0890.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0890 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0890 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0890 lpqOrder10Cert0890_valid x h

def lpqOrder10Cert0891 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2665,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 1, 1, 1, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 9, 8, 4, 9, 0, 0, 0, 4, 9, 9, 9, 8, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0891_valid : lpqSparseCertificateCheck lpqOrder10Cert0891 = true := by
  decide +kernel

theorem lpqOrder10Cert0891_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0891 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0891_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0891.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0891 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0891 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0891 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0891 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0891 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0891 lpqOrder10Cert0891_semantic_valid) s

theorem lpqOrder10Cert0891_real_primal_bound (x : Fin lpqOrder10Cert0891.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0891 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0891 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0891 lpqOrder10Cert0891_valid x h

def lpqOrder10Cert0892 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2666,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 1, 1, 0, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 6, 9, 9, 4, 9, 0, 0, 0, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0892_valid : lpqSparseCertificateCheck lpqOrder10Cert0892 = true := by
  decide +kernel

theorem lpqOrder10Cert0892_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0892 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0892_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0892.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0892 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0892 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0892 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0892 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0892 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0892 lpqOrder10Cert0892_semantic_valid) s

theorem lpqOrder10Cert0892_real_primal_bound (x : Fin lpqOrder10Cert0892.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0892 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0892 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0892 lpqOrder10Cert0892_valid x h

def lpqOrder10Cert0893 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2667,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 1, 1, 1, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0893_valid : lpqSparseCertificateCheck lpqOrder10Cert0893 = true := by
  decide +kernel

theorem lpqOrder10Cert0893_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0893 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0893_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0893.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0893 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0893 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0893 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0893 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0893 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0893 lpqOrder10Cert0893_semantic_valid) s

theorem lpqOrder10Cert0893_real_primal_bound (x : Fin lpqOrder10Cert0893.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0893 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0893 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0893 lpqOrder10Cert0893_valid x h

def lpqOrder10Cert0894 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2672,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 5, 5, 3, 3, 1, 4, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 2, 4, 1, 3, 3, 5, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 1, 1, 6, 8, 8, 2, 8, 9, 9, 0, 0, 2, 6, 8, 8, 8, 3, 9, 9, 0, 0, 3, 6, 6, 6, 8, 8, 4, 9, 9, 9, 0, 4, 6, 6, 8, 8, 9, 5, 9, 9, 0, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 8, 8, 9, 9, 9, 9, 0, 9],
  demands := [(2, 9), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0894_valid : lpqSparseCertificateCheck lpqOrder10Cert0894 = true := by
  decide +kernel

theorem lpqOrder10Cert0894_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0894 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0894_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0894.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0894 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0894 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0894 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0894 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0894 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0894 lpqOrder10Cert0894_semantic_valid) s

theorem lpqOrder10Cert0894_real_primal_bound (x : Fin lpqOrder10Cert0894.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0894 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0894 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0894 lpqOrder10Cert0894_valid x h

def lpqOrder10Cert0895 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2675,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 1, 1, 6, 8, 8, 2, 8, 9, 9, 0, 0, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 6, 8, 8, 4, 9, 9, 9, 9, 4, 6, 6, 8, 8, 9, 5, 9, 9, 9, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 8, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0895_valid : lpqSparseCertificateCheck lpqOrder10Cert0895 = true := by
  decide +kernel

theorem lpqOrder10Cert0895_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0895 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0895_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0895.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0895 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0895 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0895 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0895 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0895 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0895 lpqOrder10Cert0895_semantic_valid) s

theorem lpqOrder10Cert0895_real_primal_bound (x : Fin lpqOrder10Cert0895.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0895 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0895 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0895 lpqOrder10Cert0895_valid x h

def lpqOrder10Cert0896 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2682,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 4, 2, 4, 0, 2, 5, 5, 3, 1, 4, 4, 2, 4, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 3, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 2, 6, 1, 8, 8, 9, 9, 1, 1, 1, 2, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 2, 8, 8, 9, 8, 4, 9, 0, 0, 2, 4, 8, 8, 9, 8, 9, 5, 0, 0, 2, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 2, 7, 7, 8, 8, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 8, 8, 9, 8, 9, 9, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0896_valid : lpqSparseCertificateCheck lpqOrder10Cert0896 = true := by
  decide +kernel

theorem lpqOrder10Cert0896_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0896 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0896_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0896.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0896 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0896 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0896 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0896 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0896 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0896 lpqOrder10Cert0896_semantic_valid) s

theorem lpqOrder10Cert0896_real_primal_bound (x : Fin lpqOrder10Cert0896.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0896 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0896 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0896 lpqOrder10Cert0896_valid x h

def lpqOrder10Cert0897 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2684,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 4, 4, 6, 4, 1, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 4, 6, 2, 2, 0, 4, 5, 5, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 1, 1, 3, 3, 5, 3, 2, 0, 4, 2, 3, 5, 1, 1, 1, 3, 4, 4, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 9, 0, 0, 2, 0, 6, 1, 9, 9, 8, 9, 1, 1, 2, 0, 9, 6, 2, 8, 8, 9, 0, 0, 2, 2, 9, 6, 8, 3, 8, 9, 0, 0, 3, 3, 9, 6, 8, 8, 4, 9, 0, 0, 4, 2, 9, 6, 9, 9, 8, 5, 0, 0, 2, 5, 6, 6, 9, 9, 8, 9, 6, 0, 2, 0, 7, 7, 9, 9, 8, 9, 0, 7, 2, 0, 9, 6, 8, 8, 8, 9, 0, 0, 8, 2, 9, 6, 9, 9, 8, 9, 0, 0, 2, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(8, ((24 : ℚ) / (1 : ℚ))), (414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0897_valid : lpqSparseCertificateCheck lpqOrder10Cert0897 = true := by
  decide +kernel

theorem lpqOrder10Cert0897_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0897 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0897_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0897.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0897 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0897 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0897 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0897 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0897 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0897 lpqOrder10Cert0897_semantic_valid) s

theorem lpqOrder10Cert0897_real_primal_bound (x : Fin lpqOrder10Cert0897.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0897 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0897 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0897 lpqOrder10Cert0897_valid x h

def lpqOrder10Cert0898 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2685,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 4, 5, 5, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 1, 1, 3, 3, 5, 3, 2, 0, 4, 2, 3, 3, 1, 1, 1, 3, 4, 4, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 9, 0, 0, 2, 0, 6, 1, 9, 9, 8, 9, 1, 1, 2, 1, 9, 9, 2, 8, 8, 9, 0, 0, 2, 2, 9, 9, 8, 3, 8, 9, 0, 0, 3, 3, 9, 9, 8, 8, 4, 9, 0, 0, 4, 2, 9, 9, 9, 9, 8, 5, 0, 0, 2, 5, 6, 6, 9, 9, 8, 9, 6, 0, 2, 0, 7, 7, 9, 9, 8, 9, 0, 7, 2, 0, 9, 9, 8, 8, 8, 9, 0, 0, 8, 2, 9, 9, 9, 9, 8, 9, 0, 0, 2, 9],
  demands := [(0, 4), (1, 4), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0898_valid : lpqSparseCertificateCheck lpqOrder10Cert0898 = true := by
  decide +kernel

theorem lpqOrder10Cert0898_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0898 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0898_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0898.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0898 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0898 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0898 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0898 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0898 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0898 lpqOrder10Cert0898_semantic_valid) s

theorem lpqOrder10Cert0898_real_primal_bound (x : Fin lpqOrder10Cert0898.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0898 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0898 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0898 lpqOrder10Cert0898_valid x h

def lpqOrder10Cert0899 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2687,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 4, 4, 4, 1, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 3, 5, 1, 1, 1, 3, 4, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 0, 2, 0, 6, 1, 9, 9, 9, 9, 1, 1, 2, 0, 9, 6, 2, 8, 8, 9, 0, 0, 2, 2, 9, 6, 8, 3, 8, 9, 0, 0, 3, 3, 9, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 9, 9, 9, 9, 6, 0, 2, 0, 7, 7, 9, 9, 9, 9, 0, 7, 2, 0, 9, 6, 8, 8, 8, 9, 0, 0, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0899_valid : lpqSparseCertificateCheck lpqOrder10Cert0899 = true := by
  decide +kernel

theorem lpqOrder10Cert0899_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0899 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0899_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0899.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0899 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0899 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0899 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0899 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0899 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0899 lpqOrder10Cert0899_semantic_valid) s

theorem lpqOrder10Cert0899_real_primal_bound (x : Fin lpqOrder10Cert0899.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0899 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0899 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0899 lpqOrder10Cert0899_valid x h

def lpqOrder10Cert0900 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2688,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 3, 3, 1, 1, 1, 3, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 0, 2, 0, 6, 1, 9, 9, 9, 9, 1, 1, 2, 1, 9, 9, 2, 8, 8, 9, 0, 0, 2, 2, 9, 9, 8, 3, 8, 9, 0, 0, 3, 3, 9, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 9, 9, 9, 9, 6, 0, 2, 0, 7, 7, 9, 9, 9, 9, 0, 7, 2, 0, 9, 9, 8, 8, 8, 9, 0, 0, 8, 2, 9, 9, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0900_valid : lpqSparseCertificateCheck lpqOrder10Cert0900 = true := by
  decide +kernel

theorem lpqOrder10Cert0900_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0900 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0900_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0900.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0900 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0900 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0900 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0900 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0900 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0900 lpqOrder10Cert0900_semantic_valid) s

theorem lpqOrder10Cert0900_real_primal_bound (x : Fin lpqOrder10Cert0900.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0900 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0900 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0900 lpqOrder10Cert0900_valid x h

def lpqOrder10Cert0901 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2689,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 3, 1, 3, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 1, 2, 4, 4, 0, 2, 2, 3, 3, 1, 3, 2, 4, 4, 2, 0, 2, 3, 3, 1, 3, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 3, 3, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 0, 7, 1, 7, 8, 8, 8, 0, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 2, 8, 7, 7, 3, 8, 8, 0, 0, 3, 0, 8, 7, 7, 8, 4, 8, 0, 0, 4, 0, 8, 7, 7, 8, 8, 5, 0, 0, 5, 0, 6, 7, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 7, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 8, 8, 8, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0901_valid : lpqSparseCertificateCheck lpqOrder10Cert0901 = true := by
  decide +kernel

theorem lpqOrder10Cert0901_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0901 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0901_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0901.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0901 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0901 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0901 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0901 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0901 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0901 lpqOrder10Cert0901_semantic_valid) s

theorem lpqOrder10Cert0901_real_primal_bound (x : Fin lpqOrder10Cert0901.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0901 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0901 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0901 lpqOrder10Cert0901_valid x h

def lpqOrder10Cert0902 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2692,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 1, 6, 1, 9, 9, 8, 9, 1, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 6, 9, 9, 9, 8, 5, 1, 1, 2, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 1, 7, 7, 8, 8, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 8, 9, 1, 1, 2, 9],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0902_valid : lpqSparseCertificateCheck lpqOrder10Cert0902 = true := by
  decide +kernel

theorem lpqOrder10Cert0902_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0902 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0902_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0902.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0902 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0902 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0902 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0902 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0902 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0902 lpqOrder10Cert0902_semantic_valid) s

theorem lpqOrder10Cert0902_real_primal_bound (x : Fin lpqOrder10Cert0902.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0902 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0902 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0902 lpqOrder10Cert0902_valid x h

def lpqOrder10Cert0903 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2693,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 9, 9, 8, 9, 1, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0903_valid : lpqSparseCertificateCheck lpqOrder10Cert0903 = true := by
  decide +kernel

theorem lpqOrder10Cert0903_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0903 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0903_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0903.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0903 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0903 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0903 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0903 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0903 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0903 lpqOrder10Cert0903_semantic_valid) s

theorem lpqOrder10Cert0903_real_primal_bound (x : Fin lpqOrder10Cert0903.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0903 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0903 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0903 lpqOrder10Cert0903_valid x h

def lpqOrder10Cert0904 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2694,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 1, 0, 0, 8, 6, 2, 8, 8, 9, 0, 0, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0904_valid : lpqSparseCertificateCheck lpqOrder10Cert0904 = true := by
  decide +kernel

theorem lpqOrder10Cert0904_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0904 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0904_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0904.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0904 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0904 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0904 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0904 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0904 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0904 lpqOrder10Cert0904_semantic_valid) s

theorem lpqOrder10Cert0904_real_primal_bound (x : Fin lpqOrder10Cert0904.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0904 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0904 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0904 lpqOrder10Cert0904_valid x h

def lpqOrder10Cert0905 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2695,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 9, 9, 5, 1, 1, 2, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 1, 7, 7, 8, 8, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0905_valid : lpqSparseCertificateCheck lpqOrder10Cert0905 = true := by
  decide +kernel

theorem lpqOrder10Cert0905_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0905 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0905_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0905.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0905 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0905 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0905 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0905 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0905 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0905 lpqOrder10Cert0905_semantic_valid) s

theorem lpqOrder10Cert0905_real_primal_bound (x : Fin lpqOrder10Cert0905.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0905 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0905 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0905 lpqOrder10Cert0905_valid x h

def lpqOrder10Cert0906 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2696,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0906_valid : lpqSparseCertificateCheck lpqOrder10Cert0906 = true := by
  decide +kernel

theorem lpqOrder10Cert0906_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0906 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0906_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0906.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0906 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0906 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0906 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0906 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0906 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0906 lpqOrder10Cert0906_semantic_valid) s

theorem lpqOrder10Cert0906_real_primal_bound (x : Fin lpqOrder10Cert0906.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0906 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0906 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0906 lpqOrder10Cert0906_valid x h

def lpqOrder10Cert0907 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2706,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 1, 1, 1, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0907_valid : lpqSparseCertificateCheck lpqOrder10Cert0907 = true := by
  decide +kernel

theorem lpqOrder10Cert0907_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0907 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0907_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0907.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0907 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0907 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0907 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0907 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0907 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0907 lpqOrder10Cert0907_semantic_valid) s

theorem lpqOrder10Cert0907_real_primal_bound (x : Fin lpqOrder10Cert0907.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0907 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0907 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0907 lpqOrder10Cert0907_valid x h

def lpqOrder10Cert0908 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2707,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 1, 1, 1, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0908_valid : lpqSparseCertificateCheck lpqOrder10Cert0908 = true := by
  decide +kernel

theorem lpqOrder10Cert0908_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0908 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0908_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0908.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0908 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0908 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0908 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0908 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0908 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0908 lpqOrder10Cert0908_semantic_valid) s

theorem lpqOrder10Cert0908_real_primal_bound (x : Fin lpqOrder10Cert0908.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0908 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0908 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0908 lpqOrder10Cert0908_valid x h

def lpqOrder10Cert0909 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2711,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 5, 3, 1, 4, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 3, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 2, 6, 1, 8, 8, 9, 9, 1, 1, 1, 2, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 8, 8, 9, 9, 4, 9, 0, 0, 2, 4, 8, 8, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 2, 7, 7, 8, 8, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 8, 8, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0909_valid : lpqSparseCertificateCheck lpqOrder10Cert0909 = true := by
  decide +kernel

theorem lpqOrder10Cert0909_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0909 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0909_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0909.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0909 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0909 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0909 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0909 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0909 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0909 lpqOrder10Cert0909_semantic_valid) s

theorem lpqOrder10Cert0909_real_primal_bound (x : Fin lpqOrder10Cert0909.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0909 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0909 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0909 lpqOrder10Cert0909_valid x h

def lpqOrder10Cert0910 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2712,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 4, 4, 6, 1, 1, 3, 5, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 6, 2, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 5, 2, 0, 2, 4, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 2, 6, 1, 8, 8, 8, 9, 1, 1, 0, 2, 8, 6, 2, 8, 8, 9, 0, 0, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 8, 6, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 2, 7, 7, 8, 8, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 8, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0910_valid : lpqSparseCertificateCheck lpqOrder10Cert0910 = true := by
  decide +kernel

theorem lpqOrder10Cert0910_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0910 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0910_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0910.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0910 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0910 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0910 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0910 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0910 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0910 lpqOrder10Cert0910_semantic_valid) s

theorem lpqOrder10Cert0910_real_primal_bound (x : Fin lpqOrder10Cert0910.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0910 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0910 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0910 lpqOrder10Cert0910_valid x h

def lpqOrder10Cert0911 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2713,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 2, 6, 1, 8, 8, 8, 9, 1, 1, 1, 2, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 8, 8, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 2, 7, 7, 8, 8, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 8, 8, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0911_valid : lpqSparseCertificateCheck lpqOrder10Cert0911 = true := by
  decide +kernel

theorem lpqOrder10Cert0911_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0911 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0911_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0911.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0911 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0911 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0911 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0911 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0911 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0911 lpqOrder10Cert0911_semantic_valid) s

theorem lpqOrder10Cert0911_real_primal_bound (x : Fin lpqOrder10Cert0911.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0911 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0911 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0911 lpqOrder10Cert0911_valid x h

end Erdos23
