module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0768 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2370,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 4, 4, 6, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 4, 6, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 3, 7, 1, 7, 8, 8, 9, 0, 1, 1, 3, 7, 7, 2, 8, 8, 9, 0, 2, 0, 3, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 8, 8, 7, 9, 9, 5, 0, 0, 3, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 8, 8, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0768_valid : lpqSparseCertificateCheck lpqOrder10Cert0768 = true := by
  decide +kernel

theorem lpqOrder10Cert0768_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0768 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0768_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0768.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0768 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0768 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0768 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0768 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0768 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0768 lpqOrder10Cert0768_semantic_valid) s

theorem lpqOrder10Cert0768_real_primal_bound (x : Fin lpqOrder10Cert0768.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0768 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0768 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0768 lpqOrder10Cert0768_valid x h

def lpqOrder10Cert0769 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2371,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 5, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 5, 4, 2, 4, 0, 2, 2, 5, 3, 1, 1, 4, 2, 4, 2, 0, 2, 5, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 6, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 5, 3, 5, 1, 1, 1, 6, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 3, 7, 1, 7, 8, 8, 8, 0, 1, 1, 3, 7, 7, 2, 8, 8, 8, 0, 2, 1, 3, 7, 8, 7, 3, 8, 8, 0, 1, 3, 3, 7, 8, 7, 8, 4, 8, 0, 1, 4, 4, 7, 8, 7, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 1, 3, 7, 7, 7, 8, 8, 8, 0, 7, 1, 3, 7, 8, 7, 8, 8, 8, 0, 1, 8, 3, 7, 8, 7, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0769_valid : lpqSparseCertificateCheck lpqOrder10Cert0769 = true := by
  decide +kernel

theorem lpqOrder10Cert0769_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0769 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0769_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0769.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0769 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0769 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0769 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0769 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0769 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0769 lpqOrder10Cert0769_semantic_valid) s

theorem lpqOrder10Cert0769_real_primal_bound (x : Fin lpqOrder10Cert0769.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0769 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0769 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0769 lpqOrder10Cert0769_valid x h

def lpqOrder10Cert0770 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2372,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 3, 7, 1, 7, 8, 8, 8, 0, 1, 1, 3, 7, 7, 2, 8, 8, 8, 0, 2, 0, 3, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 8, 8, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0770_valid : lpqSparseCertificateCheck lpqOrder10Cert0770 = true := by
  decide +kernel

theorem lpqOrder10Cert0770_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0770 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0770_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0770.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0770 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0770 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0770 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0770 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0770 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0770 lpqOrder10Cert0770_semantic_valid) s

theorem lpqOrder10Cert0770_real_primal_bound (x : Fin lpqOrder10Cert0770.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0770 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0770 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0770 lpqOrder10Cert0770_valid x h

def lpqOrder10Cert0771 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2373,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 2, 5, 5, 3, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 0, 0, 3, 7, 1, 7, 8, 9, 9, 0, 1, 1, 3, 7, 7, 2, 8, 9, 9, 0, 2, 2, 3, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 8, 8, 8, 9, 4, 9, 0, 0, 3, 4, 8, 8, 8, 9, 9, 5, 0, 0, 3, 5, 6, 7, 7, 8, 9, 9, 6, 0, 0, 3, 7, 7, 7, 8, 9, 9, 0, 7, 0, 3, 8, 8, 8, 8, 9, 9, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0771_valid : lpqSparseCertificateCheck lpqOrder10Cert0771 = true := by
  decide +kernel

theorem lpqOrder10Cert0771_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0771 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0771_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0771.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0771 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0771 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0771 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0771 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0771 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0771 lpqOrder10Cert0771_semantic_valid) s

theorem lpqOrder10Cert0771_real_primal_bound (x : Fin lpqOrder10Cert0771.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0771 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0771 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0771 lpqOrder10Cert0771_valid x h

def lpqOrder10Cert0772 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2374,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 6, 1, 1, 3, 5, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 6, 4, 4, 2, 2, 0, 7, 5, 3, 1, 1, 3, 3, 5, 5, 7, 0, 2, 4, 6, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 5, 3, 3, 1, 1, 1, 6, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 1, 3, 7, 1, 7, 8, 8, 9, 0, 1, 1, 3, 7, 7, 2, 8, 8, 9, 0, 2, 2, 3, 7, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 4, 7, 8, 8, 9, 9, 5, 0, 1, 3, 5, 6, 7, 7, 8, 8, 9, 6, 0, 1, 3, 7, 7, 7, 8, 8, 9, 0, 7, 1, 3, 7, 8, 8, 8, 8, 9, 0, 1, 8, 3, 7, 8, 8, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 49, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0772_valid : lpqSparseCertificateCheck lpqOrder10Cert0772 = true := by
  decide +kernel

theorem lpqOrder10Cert0772_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0772 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0772_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0772.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0772 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0772 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0772 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0772 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0772 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0772 lpqOrder10Cert0772_semantic_valid) s

theorem lpqOrder10Cert0772_real_primal_bound (x : Fin lpqOrder10Cert0772.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0772 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0772 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0772 lpqOrder10Cert0772_valid x h

def lpqOrder10Cert0773 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2375,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 3, 7, 1, 7, 8, 8, 9, 0, 1, 1, 3, 7, 7, 2, 8, 8, 9, 0, 2, 2, 3, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 8, 8, 8, 9, 9, 5, 0, 0, 3, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0773_valid : lpqSparseCertificateCheck lpqOrder10Cert0773 = true := by
  decide +kernel

theorem lpqOrder10Cert0773_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0773 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0773_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0773.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0773 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0773 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0773 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0773 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0773 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0773 lpqOrder10Cert0773_semantic_valid) s

theorem lpqOrder10Cert0773_real_primal_bound (x : Fin lpqOrder10Cert0773.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0773 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0773 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0773 lpqOrder10Cert0773_valid x h

def lpqOrder10Cert0774 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2376,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 5, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 6, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 5, 3, 3, 1, 1, 1, 6, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 3, 7, 1, 7, 8, 8, 8, 0, 1, 1, 3, 7, 7, 2, 8, 8, 8, 0, 2, 2, 3, 7, 8, 8, 3, 8, 8, 0, 1, 3, 3, 7, 8, 8, 8, 4, 8, 0, 1, 4, 4, 7, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 1, 3, 7, 7, 7, 8, 8, 8, 0, 7, 1, 3, 7, 8, 8, 8, 8, 8, 0, 1, 8, 3, 7, 8, 8, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0774_valid : lpqSparseCertificateCheck lpqOrder10Cert0774 = true := by
  decide +kernel

theorem lpqOrder10Cert0774_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0774 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0774_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0774.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0774 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0774 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0774 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0774 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0774 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0774 lpqOrder10Cert0774_semantic_valid) s

theorem lpqOrder10Cert0774_real_primal_bound (x : Fin lpqOrder10Cert0774.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0774 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0774 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0774 lpqOrder10Cert0774_valid x h

def lpqOrder10Cert0775 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2377,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 3, 7, 1, 7, 8, 8, 8, 0, 1, 1, 3, 7, 7, 2, 8, 8, 8, 0, 2, 2, 3, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0775_valid : lpqSparseCertificateCheck lpqOrder10Cert0775 = true := by
  decide +kernel

theorem lpqOrder10Cert0775_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0775 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0775_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0775.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0775 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0775 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0775 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0775 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0775 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0775 lpqOrder10Cert0775_semantic_valid) s

theorem lpqOrder10Cert0775_real_primal_bound (x : Fin lpqOrder10Cert0775.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0775 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0775 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0775 lpqOrder10Cert0775_valid x h

def lpqOrder10Cert0776 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2378,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 5, 5, 5, 3, 1, 4, 6, 2, 2, 0, 5, 5, 5, 3, 1, 4, 6, 3, 5, 5, 0, 2, 2, 2, 4, 1, 1, 3, 5, 5, 2, 0, 2, 2, 4, 1, 1, 3, 5, 5, 2, 2, 0, 2, 4, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 4, 2, 0, 3, 5, 2, 4, 4, 1, 1, 1, 1, 3, 0, 2, 4, 6, 6, 1, 1, 1, 3, 5, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 6, 3, 7, 1, 7, 8, 8, 8, 0, 1, 6, 3, 7, 7, 2, 8, 8, 8, 0, 2, 6, 3, 6, 7, 7, 3, 8, 8, 8, 0, 3, 3, 6, 7, 7, 8, 4, 8, 8, 0, 4, 4, 6, 7, 7, 8, 8, 5, 8, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 6, 3, 7, 7, 7, 8, 8, 8, 0, 7, 6, 3, 6, 7, 7, 8, 8, 8, 8, 0, 8, 3, 6, 7, 7, 9, 9, 9, 8, 0, 3, 9],
  demands := [(0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(412, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0776_valid : lpqSparseCertificateCheck lpqOrder10Cert0776 = true := by
  decide +kernel

theorem lpqOrder10Cert0776_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0776 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0776_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0776.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0776 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0776 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0776 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0776 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0776 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0776 lpqOrder10Cert0776_semantic_valid) s

theorem lpqOrder10Cert0776_real_primal_bound (x : Fin lpqOrder10Cert0776.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0776 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0776 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0776 lpqOrder10Cert0776_valid x h

def lpqOrder10Cert0777 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2385,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 1, 1, 3, 0, 2, 2, 3, 3, 4, 1, 4, 2, 3, 2, 0, 2, 3, 3, 4, 1, 4, 2, 3, 2, 2, 0, 3, 3, 4, 1, 4, 2, 2, 3, 3, 3, 0, 2, 3, 2, 1, 1, 2, 3, 3, 3, 2, 0, 3, 2, 1, 1, 1, 4, 4, 4, 3, 3, 0, 3, 2, 2, 2, 1, 1, 1, 2, 2, 3, 0, 3, 1, 1, 4, 4, 4, 1, 1, 2, 3, 0, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 9, 0, 0, 9, 1, 7, 7, 9, 9, 0, 1, 0, 7, 9, 7, 2, 7, 9, 9, 0, 2, 0, 7, 9, 7, 7, 3, 9, 9, 0, 3, 0, 7, 8, 7, 7, 7, 4, 8, 0, 9, 4, 4, 8, 7, 7, 7, 8, 5, 0, 9, 5, 5, 6, 7, 7, 7, 8, 8, 6, 9, 0, 0, 9, 7, 7, 7, 9, 9, 0, 7, 0, 7, 8, 7, 7, 7, 8, 8, 0, 9, 8, 0, 9, 7, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(71, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0777_valid : lpqSparseCertificateCheck lpqOrder10Cert0777 = true := by
  decide +kernel

theorem lpqOrder10Cert0777_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0777 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0777_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0777.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0777 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0777 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0777 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0777 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0777 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0777 lpqOrder10Cert0777_semantic_valid) s

theorem lpqOrder10Cert0777_real_primal_bound (x : Fin lpqOrder10Cert0777.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0777 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0777 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0777 lpqOrder10Cert0777_valid x h

def lpqOrder10Cert0778 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2387,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 4, 1, 3, 0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 3, 3, 4, 1, 1, 2, 2, 3, 3, 3, 0, 2, 3, 2, 4, 1, 2, 3, 3, 3, 2, 0, 3, 2, 4, 1, 1, 4, 4, 4, 3, 3, 0, 3, 5, 2, 2, 1, 1, 1, 2, 2, 3, 0, 2, 1, 4, 1, 1, 1, 4, 4, 5, 2, 0, 3, 1, 2, 2, 2, 1, 1, 2, 1, 3, 0],
  parents := [0, 7, 7, 7, 9, 9, 0, 9, 1, 0, 9, 1, 7, 7, 9, 9, 0, 1, 1, 7, 9, 7, 2, 7, 9, 9, 0, 2, 2, 7, 9, 7, 7, 3, 9, 9, 0, 3, 3, 7, 9, 7, 7, 7, 4, 9, 0, 9, 1, 4, 9, 7, 7, 7, 9, 5, 0, 9, 1, 5, 6, 7, 7, 7, 9, 9, 6, 9, 1, 0, 9, 7, 7, 7, 9, 9, 0, 7, 1, 7, 9, 8, 8, 8, 9, 9, 0, 1, 8, 7, 9, 7, 7, 7, 9, 9, 0, 9, 1, 9],
  demands := [(0, 8), (1, 6), (2, 6), (3, 6), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0778_valid : lpqSparseCertificateCheck lpqOrder10Cert0778 = true := by
  decide +kernel

theorem lpqOrder10Cert0778_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0778 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0778_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0778.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0778 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0778 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0778 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0778 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0778 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0778 lpqOrder10Cert0778_semantic_valid) s

theorem lpqOrder10Cert0778_real_primal_bound (x : Fin lpqOrder10Cert0778.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0778 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0778 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0778 lpqOrder10Cert0778_valid x h

def lpqOrder10Cert0779 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2388,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 3, 2, 3, 1, 2, 1, 2, 2, 0, 3, 3, 2, 3, 1, 2, 1, 3, 3, 3, 0, 2, 5, 2, 2, 1, 4, 3, 3, 3, 2, 0, 5, 2, 2, 1, 4, 4, 2, 2, 5, 5, 0, 5, 3, 4, 1, 1, 3, 3, 2, 2, 5, 0, 2, 1, 4, 1, 1, 1, 2, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 1, 4, 1, 1, 0, 3, 3, 1, 1, 4, 4, 1, 4, 2, 3, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 6, 1, 7, 1, 7, 8, 8, 9, 0, 1, 7, 1, 7, 7, 2, 8, 8, 9, 0, 2, 7, 2, 6, 7, 7, 3, 8, 9, 8, 8, 3, 1, 6, 7, 7, 8, 4, 9, 8, 8, 4, 1, 7, 9, 9, 8, 8, 5, 0, 1, 7, 5, 6, 7, 7, 8, 8, 9, 6, 0, 6, 1, 7, 7, 7, 8, 8, 9, 0, 7, 7, 1, 6, 7, 7, 8, 8, 9, 8, 8, 8, 1, 7, 9, 9, 8, 8, 9, 0, 1, 7, 9],
  demands := [(0, 5), (3, 9), (4, 9), (5, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0779_valid : lpqSparseCertificateCheck lpqOrder10Cert0779 = true := by
  decide +kernel

theorem lpqOrder10Cert0779_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0779 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0779_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0779.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0779 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0779 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0779 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0779 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0779 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0779 lpqOrder10Cert0779_semantic_valid) s

theorem lpqOrder10Cert0779_real_primal_bound (x : Fin lpqOrder10Cert0779.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0779 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0779 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0779 lpqOrder10Cert0779_valid x h

def lpqOrder10Cert0780 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2389,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 4, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 6, 3, 7, 1, 7, 8, 8, 8, 0, 1, 7, 3, 7, 7, 2, 8, 8, 8, 0, 2, 7, 3, 6, 7, 7, 3, 8, 8, 8, 8, 3, 3, 6, 7, 7, 8, 4, 8, 8, 8, 4, 4, 6, 7, 7, 8, 8, 5, 8, 8, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 6, 3, 7, 7, 7, 8, 8, 8, 0, 7, 7, 3, 6, 7, 7, 8, 8, 8, 8, 8, 8, 3, 6, 7, 7, 9, 9, 9, 8, 8, 3, 9],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0780_valid : lpqSparseCertificateCheck lpqOrder10Cert0780 = true := by
  decide +kernel

theorem lpqOrder10Cert0780_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0780 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0780_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0780.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0780 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0780 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0780 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0780 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0780 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0780 lpqOrder10Cert0780_semantic_valid) s

theorem lpqOrder10Cert0780_real_primal_bound (x : Fin lpqOrder10Cert0780.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0780 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0780 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0780 lpqOrder10Cert0780_valid x h

def lpqOrder10Cert0781 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2390,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 6, 6, 1, 3, 1, 5, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 1, 3, 1, 6, 4, 4, 2, 0, 2, 7, 3, 5, 1, 6, 4, 4, 2, 2, 0, 7, 3, 5, 1, 1, 3, 3, 5, 7, 7, 0, 4, 2, 6, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 5, 5, 2, 2, 0, 4, 5, 3, 3, 1, 1, 1, 6, 2, 4, 0],
  parents := [0, 8, 8, 7, 9, 9, 0, 1, 0, 3, 8, 1, 7, 7, 9, 9, 0, 1, 1, 3, 8, 7, 2, 7, 9, 9, 0, 2, 2, 3, 8, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 7, 7, 9, 4, 9, 0, 3, 1, 4, 8, 7, 7, 9, 9, 5, 0, 3, 1, 5, 6, 8, 8, 7, 9, 9, 6, 1, 0, 3, 8, 7, 7, 7, 9, 9, 0, 7, 1, 3, 8, 8, 8, 7, 9, 9, 0, 1, 8, 3, 8, 7, 7, 9, 9, 9, 0, 3, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 49, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(280, ((24 : ℚ) / (1 : ℚ))), (348, ((1 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0781_valid : lpqSparseCertificateCheck lpqOrder10Cert0781 = true := by
  decide +kernel

theorem lpqOrder10Cert0781_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0781 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0781_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0781.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0781 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0781 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0781 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0781 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0781 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0781 lpqOrder10Cert0781_semantic_valid) s

theorem lpqOrder10Cert0781_real_primal_bound (x : Fin lpqOrder10Cert0781.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0781 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0781 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0781 lpqOrder10Cert0781_valid x h

def lpqOrder10Cert0782 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2391,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 2, 4, 4, 0, 2, 5, 3, 3, 1, 4, 2, 4, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 7, 9, 9, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 2, 1, 8, 7, 7, 3, 9, 9, 0, 3, 3, 1, 8, 9, 7, 7, 4, 9, 0, 1, 1, 4, 8, 9, 7, 7, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 7, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 1, 8, 9, 7, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0782_valid : lpqSparseCertificateCheck lpqOrder10Cert0782 = true := by
  decide +kernel

theorem lpqOrder10Cert0782_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0782 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0782_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0782.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0782 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0782 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0782 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0782 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0782 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0782 lpqOrder10Cert0782_semantic_valid) s

theorem lpqOrder10Cert0782_real_primal_bound (x : Fin lpqOrder10Cert0782.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0782 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0782 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0782 lpqOrder10Cert0782_valid x h

def lpqOrder10Cert0783 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2392,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 5, 5, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 9, 0, 1, 0, 4, 8, 1, 7, 7, 8, 9, 0, 1, 1, 2, 8, 7, 2, 7, 9, 9, 0, 2, 1, 2, 8, 7, 7, 3, 8, 9, 0, 3, 1, 2, 8, 8, 9, 7, 4, 9, 0, 1, 4, 4, 8, 7, 9, 7, 9, 5, 0, 2, 4, 5, 6, 8, 7, 7, 8, 9, 6, 1, 0, 4, 8, 7, 7, 7, 8, 9, 0, 7, 1, 2, 8, 8, 7, 7, 8, 9, 0, 1, 8, 4, 8, 7, 9, 7, 9, 9, 0, 2, 4, 9],
  demands := [(0, 2), (0, 3), (0, 5), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (4 : ℚ))), (16, ((25 : ℚ) / (4 : ℚ))), (342, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (4 : ℚ))), (475, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0783_valid : lpqSparseCertificateCheck lpqOrder10Cert0783 = true := by
  decide +kernel

theorem lpqOrder10Cert0783_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0783 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0783_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0783.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0783 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0783 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0783 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0783 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0783 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0783 lpqOrder10Cert0783_semantic_valid) s

theorem lpqOrder10Cert0783_real_primal_bound (x : Fin lpqOrder10Cert0783.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0783 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0783 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0783 lpqOrder10Cert0783_valid x h

def lpqOrder10Cert0784 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2393,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 2, 4, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 1, 8, 7, 7, 3, 8, 9, 0, 3, 1, 1, 8, 8, 8, 7, 4, 9, 0, 1, 4, 4, 8, 9, 7, 7, 9, 5, 0, 1, 1, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 7, 8, 9, 0, 1, 8, 1, 8, 9, 7, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 5), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0784_valid : lpqSparseCertificateCheck lpqOrder10Cert0784 = true := by
  decide +kernel

theorem lpqOrder10Cert0784_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0784 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0784_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0784.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0784 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0784 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0784 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0784 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0784 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0784 lpqOrder10Cert0784_semantic_valid) s

theorem lpqOrder10Cert0784_real_primal_bound (x : Fin lpqOrder10Cert0784.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0784 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0784 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0784 lpqOrder10Cert0784_valid x h

def lpqOrder10Cert0785 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2395,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 4, 8, 1, 7, 7, 8, 9, 0, 1, 1, 3, 8, 7, 2, 7, 8, 9, 0, 2, 2, 3, 8, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 9, 0, 1, 4, 4, 8, 7, 7, 9, 9, 5, 0, 3, 4, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 4, 8, 7, 7, 7, 8, 9, 0, 7, 1, 3, 8, 8, 8, 7, 8, 9, 0, 1, 8, 4, 8, 7, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 3), (0, 5), (1, 5), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0785_valid : lpqSparseCertificateCheck lpqOrder10Cert0785 = true := by
  decide +kernel

theorem lpqOrder10Cert0785_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0785 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0785_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0785.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0785 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0785 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0785 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0785 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0785 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0785 lpqOrder10Cert0785_semantic_valid) s

theorem lpqOrder10Cert0785_real_primal_bound (x : Fin lpqOrder10Cert0785.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0785 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0785 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0785 lpqOrder10Cert0785_valid x h

def lpqOrder10Cert0786 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2397,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 1, 8, 7, 7, 3, 8, 9, 0, 3, 3, 1, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 8, 9, 7, 7, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 1, 8, 9, 7, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (2, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0786_valid : lpqSparseCertificateCheck lpqOrder10Cert0786 = true := by
  decide +kernel

theorem lpqOrder10Cert0786_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0786 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0786_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0786.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0786 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0786 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0786 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0786 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0786 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0786 lpqOrder10Cert0786_semantic_valid) s

theorem lpqOrder10Cert0786_real_primal_bound (x : Fin lpqOrder10Cert0786.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0786 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0786 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0786 lpqOrder10Cert0786_valid x h

def lpqOrder10Cert0787 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2399,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 2, 1, 3, 3, 1, 4, 0, 2, 2, 2, 2, 5, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 5, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 3, 3, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 2, 4, 0, 9, 1, 7, 7, 8, 8, 0, 1, 1, 2, 9, 7, 2, 7, 9, 9, 0, 2, 1, 2, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 9, 8, 9, 9, 4, 8, 0, 1, 4, 4, 9, 8, 9, 9, 8, 5, 0, 1, 5, 5, 6, 7, 9, 9, 9, 9, 6, 2, 4, 0, 9, 7, 7, 7, 8, 8, 0, 7, 1, 2, 9, 8, 7, 7, 8, 8, 0, 1, 8, 4, 9, 7, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(0, 1), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0787_valid : lpqSparseCertificateCheck lpqOrder10Cert0787 = true := by
  decide +kernel

theorem lpqOrder10Cert0787_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0787 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0787_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0787.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0787 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0787 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0787 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0787 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0787 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0787 lpqOrder10Cert0787_semantic_valid) s

theorem lpqOrder10Cert0787_real_primal_bound (x : Fin lpqOrder10Cert0787.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0787 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0787 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0787 lpqOrder10Cert0787_valid x h

def lpqOrder10Cert0788 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2401,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 3, 3, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 8, 0, 1, 1, 1, 9, 7, 2, 7, 9, 9, 0, 2, 1, 2, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 9, 8, 9, 9, 4, 8, 0, 1, 4, 4, 9, 8, 9, 9, 8, 5, 0, 1, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 8, 0, 7, 1, 1, 9, 8, 7, 7, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0788_valid : lpqSparseCertificateCheck lpqOrder10Cert0788 = true := by
  decide +kernel

theorem lpqOrder10Cert0788_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0788 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0788_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0788.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0788 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0788 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0788 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0788 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0788 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0788 lpqOrder10Cert0788_semantic_valid) s

theorem lpqOrder10Cert0788_real_primal_bound (x : Fin lpqOrder10Cert0788.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0788 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0788 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0788 lpqOrder10Cert0788_valid x h

def lpqOrder10Cert0789 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2403,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 7, 9, 9, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 2, 1, 8, 7, 7, 3, 9, 9, 0, 3, 3, 1, 9, 9, 8, 8, 4, 9, 0, 1, 0, 4, 9, 9, 8, 8, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 7, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 8, 8, 9, 9, 0, 1, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0789_valid : lpqSparseCertificateCheck lpqOrder10Cert0789 = true := by
  decide +kernel

theorem lpqOrder10Cert0789_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0789 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0789_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0789.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0789 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0789 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0789 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0789 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0789 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0789 lpqOrder10Cert0789_semantic_valid) s

theorem lpqOrder10Cert0789_real_primal_bound (x : Fin lpqOrder10Cert0789.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0789 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0789 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0789 lpqOrder10Cert0789_valid x h

def lpqOrder10Cert0790 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2404,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 1, 8, 7, 7, 3, 8, 9, 0, 3, 1, 1, 8, 8, 8, 7, 4, 9, 0, 1, 4, 4, 9, 9, 8, 7, 9, 5, 0, 1, 0, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 7, 8, 9, 0, 1, 8, 0, 9, 9, 8, 7, 9, 9, 0, 1, 0, 9],
  demands := [(0, 3), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0790_valid : lpqSparseCertificateCheck lpqOrder10Cert0790 = true := by
  decide +kernel

theorem lpqOrder10Cert0790_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0790 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0790_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0790.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0790 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0790 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0790 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0790 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0790 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0790 lpqOrder10Cert0790_semantic_valid) s

theorem lpqOrder10Cert0790_real_primal_bound (x : Fin lpqOrder10Cert0790.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0790 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0790 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0790 lpqOrder10Cert0790_valid x h

def lpqOrder10Cert0791 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2405,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 3, 8, 7, 2, 7, 8, 9, 0, 2, 2, 3, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 9, 0, 1, 4, 4, 9, 8, 8, 9, 9, 5, 0, 3, 0, 5, 6, 8, 8, 9, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 3, 8, 8, 8, 9, 8, 9, 0, 1, 8, 0, 9, 8, 8, 9, 9, 9, 0, 3, 0, 9],
  demands := [(1, 5), (2, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0791_valid : lpqSparseCertificateCheck lpqOrder10Cert0791 = true := by
  decide +kernel

theorem lpqOrder10Cert0791_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0791 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0791_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0791.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0791 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0791 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0791 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0791 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0791 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0791 lpqOrder10Cert0791_semantic_valid) s

theorem lpqOrder10Cert0791_real_primal_bound (x : Fin lpqOrder10Cert0791.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0791 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0791 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0791 lpqOrder10Cert0791_valid x h

def lpqOrder10Cert0792 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2406,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 4, 5, 1, 1, 3, 4, 2, 2, 0, 2, 4, 5, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 5, 5, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 1, 9, 7, 7, 3, 8, 9, 0, 3, 3, 1, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 7, 7, 9, 5, 0, 1, 1, 5, 6, 9, 7, 7, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 7, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (2, 5), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0792_valid : lpqSparseCertificateCheck lpqOrder10Cert0792 = true := by
  decide +kernel

theorem lpqOrder10Cert0792_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0792 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0792_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0792.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0792 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0792 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0792 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0792 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0792 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0792 lpqOrder10Cert0792_semantic_valid) s

theorem lpqOrder10Cert0792_real_primal_bound (x : Fin lpqOrder10Cert0792.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0792 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0792 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0792 lpqOrder10Cert0792_valid x h

def lpqOrder10Cert0793 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2407,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 1, 8, 7, 7, 3, 8, 9, 0, 3, 3, 1, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 8, 8, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 8, 8, 9, 9, 0, 1, 0, 9],
  demands := [(2, 5), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0793_valid : lpqSparseCertificateCheck lpqOrder10Cert0793 = true := by
  decide +kernel

theorem lpqOrder10Cert0793_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0793 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0793_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0793.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0793 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0793 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0793 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0793 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0793 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0793 lpqOrder10Cert0793_semantic_valid) s

theorem lpqOrder10Cert0793_real_primal_bound (x : Fin lpqOrder10Cert0793.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0793 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0793 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0793 lpqOrder10Cert0793_valid x h

def lpqOrder10Cert0794 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2408,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 4, 5, 1, 3, 3, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 4, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 3, 5, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 8, 7, 2, 7, 8, 8, 0, 2, 1, 1, 8, 7, 7, 3, 8, 8, 0, 3, 1, 1, 8, 8, 7, 7, 4, 8, 0, 1, 4, 4, 8, 8, 7, 7, 8, 5, 0, 1, 5, 5, 6, 8, 7, 7, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 7, 7, 8, 8, 0, 1, 8, 0, 9, 9, 7, 7, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0794_valid : lpqSparseCertificateCheck lpqOrder10Cert0794 = true := by
  decide +kernel

theorem lpqOrder10Cert0794_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0794 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0794_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0794.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0794 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0794 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0794 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0794 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0794 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0794 lpqOrder10Cert0794_semantic_valid) s

theorem lpqOrder10Cert0794_real_primal_bound (x : Fin lpqOrder10Cert0794.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0794 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0794 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0794 lpqOrder10Cert0794_valid x h

def lpqOrder10Cert0795 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2409,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 7, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 2, 9, 7, 2, 7, 9, 9, 0, 2, 1, 2, 8, 7, 7, 3, 8, 8, 0, 3, 1, 2, 8, 8, 9, 7, 4, 8, 0, 1, 4, 4, 8, 8, 9, 7, 8, 5, 0, 1, 5, 5, 6, 8, 9, 7, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 2, 8, 8, 9, 7, 8, 8, 0, 1, 8, 0, 9, 8, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0795_valid : lpqSparseCertificateCheck lpqOrder10Cert0795 = true := by
  decide +kernel

theorem lpqOrder10Cert0795_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0795 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0795_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0795.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0795 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0795 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0795 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0795 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0795 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0795 lpqOrder10Cert0795_semantic_valid) s

theorem lpqOrder10Cert0795_real_primal_bound (x : Fin lpqOrder10Cert0795.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0795 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0795 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0795 lpqOrder10Cert0795_valid x h

def lpqOrder10Cert0796 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2410,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 7, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 9, 7, 2, 7, 9, 9, 0, 2, 1, 2, 8, 7, 7, 3, 8, 8, 0, 3, 1, 1, 8, 8, 9, 7, 4, 8, 0, 1, 4, 4, 8, 8, 9, 7, 8, 5, 0, 1, 5, 5, 6, 8, 9, 7, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 9, 7, 8, 8, 0, 1, 8, 0, 9, 9, 9, 7, 9, 9, 0, 1, 0, 9],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0796_valid : lpqSparseCertificateCheck lpqOrder10Cert0796 = true := by
  decide +kernel

theorem lpqOrder10Cert0796_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0796 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0796_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0796.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0796 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0796 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0796 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0796 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0796 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0796 lpqOrder10Cert0796_semantic_valid) s

theorem lpqOrder10Cert0796_real_primal_bound (x : Fin lpqOrder10Cert0796.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0796 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0796 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0796 lpqOrder10Cert0796_valid x h

def lpqOrder10Cert0797 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2411,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 9, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 2, 9, 7, 2, 7, 9, 9, 0, 2, 1, 2, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 9, 9, 4, 8, 0, 1, 4, 4, 8, 8, 9, 9, 8, 5, 0, 1, 5, 5, 6, 8, 9, 9, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 2, 8, 8, 9, 9, 8, 8, 0, 1, 8, 0, 9, 8, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0797_valid : lpqSparseCertificateCheck lpqOrder10Cert0797 = true := by
  decide +kernel

theorem lpqOrder10Cert0797_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0797 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0797_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0797.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0797 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0797 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0797 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0797 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0797 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0797 lpqOrder10Cert0797_semantic_valid) s

theorem lpqOrder10Cert0797_real_primal_bound (x : Fin lpqOrder10Cert0797.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0797 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0797 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0797 lpqOrder10Cert0797_valid x h

def lpqOrder10Cert0798 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2412,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 4, 2, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 5, 3, 3, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 8, 0, 1, 0, 1, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 1, 2, 8, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 9, 9, 4, 8, 0, 1, 4, 4, 8, 8, 9, 9, 8, 5, 0, 1, 5, 5, 6, 8, 7, 7, 8, 8, 6, 1, 0, 1, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 7, 7, 8, 8, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0798_valid : lpqSparseCertificateCheck lpqOrder10Cert0798 = true := by
  decide +kernel

theorem lpqOrder10Cert0798_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0798 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0798_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0798.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0798 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0798 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0798 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0798 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0798 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0798 lpqOrder10Cert0798_semantic_valid) s

theorem lpqOrder10Cert0798_real_primal_bound (x : Fin lpqOrder10Cert0798.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0798 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0798 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0798 lpqOrder10Cert0798_valid x h

def lpqOrder10Cert0799 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2413,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 9, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 9, 7, 2, 7, 9, 9, 0, 2, 1, 2, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 9, 9, 4, 8, 0, 1, 4, 4, 8, 8, 9, 9, 8, 5, 0, 1, 5, 5, 6, 8, 9, 9, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 9, 9, 8, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0799_valid : lpqSparseCertificateCheck lpqOrder10Cert0799 = true := by
  decide +kernel

theorem lpqOrder10Cert0799_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0799 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0799_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0799.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0799 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0799 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0799 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0799 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0799 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0799 lpqOrder10Cert0799_semantic_valid) s

theorem lpqOrder10Cert0799_real_primal_bound (x : Fin lpqOrder10Cert0799.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0799 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0799 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0799 lpqOrder10Cert0799_valid x h

def lpqOrder10Cert0800 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2425,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 2, 2, 4, 0, 2, 5, 3, 3, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 7, 9, 9, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 2, 2, 8, 7, 7, 3, 9, 9, 0, 3, 3, 1, 8, 9, 9, 7, 4, 9, 0, 1, 1, 4, 8, 9, 9, 7, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 7, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 1, 8, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(56, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0800_valid : lpqSparseCertificateCheck lpqOrder10Cert0800 = true := by
  decide +kernel

theorem lpqOrder10Cert0800_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0800 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0800_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0800.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0800 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0800 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0800 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0800 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0800 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0800 lpqOrder10Cert0800_semantic_valid) s

theorem lpqOrder10Cert0800_real_primal_bound (x : Fin lpqOrder10Cert0800.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0800 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0800 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0800 lpqOrder10Cert0800_valid x h

def lpqOrder10Cert0801 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2426,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 1, 1, 8, 8, 8, 7, 4, 9, 0, 1, 4, 4, 8, 9, 9, 7, 9, 5, 0, 1, 1, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 7, 8, 9, 0, 1, 8, 1, 8, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (475, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0801_valid : lpqSparseCertificateCheck lpqOrder10Cert0801 = true := by
  decide +kernel

theorem lpqOrder10Cert0801_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0801 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0801_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0801.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0801 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0801 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0801 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0801 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0801 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0801 lpqOrder10Cert0801_semantic_valid) s

theorem lpqOrder10Cert0801_real_primal_bound (x : Fin lpqOrder10Cert0801.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0801 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0801 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0801 lpqOrder10Cert0801_valid x h

def lpqOrder10Cert0802 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2427,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 1, 8, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 9, 0, 1, 4, 4, 8, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 7, 8, 9, 0, 1, 8, 1, 8, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 5), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0802_valid : lpqSparseCertificateCheck lpqOrder10Cert0802 = true := by
  decide +kernel

theorem lpqOrder10Cert0802_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0802 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0802_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0802.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0802 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0802 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0802 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0802 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0802 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0802 lpqOrder10Cert0802_semantic_valid) s

theorem lpqOrder10Cert0802_real_primal_bound (x : Fin lpqOrder10Cert0802.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0802 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0802 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0802 lpqOrder10Cert0802_valid x h

def lpqOrder10Cert0803 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2429,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 3, 1, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 8, 9, 9, 7, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 1, 8, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0803_valid : lpqSparseCertificateCheck lpqOrder10Cert0803 = true := by
  decide +kernel

theorem lpqOrder10Cert0803_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0803 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0803_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0803.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0803 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0803 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0803 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0803 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0803 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0803 lpqOrder10Cert0803_semantic_valid) s

theorem lpqOrder10Cert0803_real_primal_bound (x : Fin lpqOrder10Cert0803.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0803 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0803 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0803 lpqOrder10Cert0803_valid x h

def lpqOrder10Cert0804 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2430,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 5, 5, 3, 3, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 8, 0, 1, 0, 1, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 1, 2, 8, 7, 7, 3, 8, 8, 0, 3, 1, 1, 8, 8, 9, 7, 4, 8, 0, 1, 4, 4, 8, 8, 9, 7, 8, 5, 0, 1, 5, 5, 6, 8, 7, 7, 8, 8, 6, 1, 0, 1, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 7, 7, 8, 8, 0, 1, 8, 1, 8, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (475, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0804_valid : lpqSparseCertificateCheck lpqOrder10Cert0804 = true := by
  decide +kernel

theorem lpqOrder10Cert0804_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0804 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0804_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0804.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0804 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0804 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0804 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0804 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0804 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0804 lpqOrder10Cert0804_semantic_valid) s

theorem lpqOrder10Cert0804_real_primal_bound (x : Fin lpqOrder10Cert0804.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0804 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0804 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0804 lpqOrder10Cert0804_valid x h

def lpqOrder10Cert0805 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2432,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 1, 4, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 8, 0, 1, 1, 1, 9, 7, 2, 7, 8, 8, 0, 2, 2, 2, 9, 7, 7, 3, 8, 8, 0, 3, 1, 1, 9, 8, 8, 7, 4, 8, 0, 1, 4, 4, 9, 8, 8, 7, 8, 5, 0, 1, 5, 5, 6, 9, 9, 7, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 8, 0, 7, 1, 1, 9, 8, 8, 7, 8, 8, 0, 1, 8, 1, 9, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0805_valid : lpqSparseCertificateCheck lpqOrder10Cert0805 = true := by
  decide +kernel

theorem lpqOrder10Cert0805_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0805 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0805_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0805.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0805 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0805 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0805 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0805 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0805 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0805 lpqOrder10Cert0805_semantic_valid) s

theorem lpqOrder10Cert0805_real_primal_bound (x : Fin lpqOrder10Cert0805.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0805 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0805 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0805 lpqOrder10Cert0805_valid x h

def lpqOrder10Cert0806 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2433,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 4, 2, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 5, 3, 3, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 8, 0, 1, 0, 4, 8, 1, 7, 7, 8, 8, 0, 1, 1, 2, 8, 7, 2, 7, 9, 9, 0, 2, 1, 2, 8, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 9, 9, 4, 8, 0, 1, 4, 4, 8, 8, 9, 9, 8, 5, 0, 1, 5, 5, 6, 8, 7, 7, 8, 8, 6, 1, 0, 4, 8, 7, 7, 7, 8, 8, 0, 7, 1, 2, 8, 8, 7, 7, 8, 8, 0, 1, 8, 4, 8, 7, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(0, 2), (0, 3), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0806_valid : lpqSparseCertificateCheck lpqOrder10Cert0806 = true := by
  decide +kernel

theorem lpqOrder10Cert0806_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0806 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0806_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0806.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0806 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0806 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0806 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0806 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0806 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0806 lpqOrder10Cert0806_semantic_valid) s

theorem lpqOrder10Cert0806_real_primal_bound (x : Fin lpqOrder10Cert0806.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0806 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0806 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0806 lpqOrder10Cert0806_valid x h

def lpqOrder10Cert0807 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2435,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 1, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 8, 0, 1, 1, 1, 9, 7, 2, 7, 8, 8, 0, 2, 2, 1, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 9, 8, 8, 9, 4, 8, 0, 1, 4, 4, 9, 8, 8, 9, 8, 5, 0, 1, 5, 5, 6, 9, 7, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 8, 0, 7, 1, 1, 9, 8, 8, 7, 8, 8, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0807_valid : lpqSparseCertificateCheck lpqOrder10Cert0807 = true := by
  decide +kernel

theorem lpqOrder10Cert0807_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0807 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0807_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0807.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0807 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0807 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0807 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0807 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0807 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0807 lpqOrder10Cert0807_semantic_valid) s

theorem lpqOrder10Cert0807_real_primal_bound (x : Fin lpqOrder10Cert0807.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0807 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0807 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0807 lpqOrder10Cert0807_valid x h

def lpqOrder10Cert0808 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2437,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 8, 0, 1, 1, 1, 9, 7, 2, 7, 8, 8, 0, 2, 2, 2, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 9, 8, 8, 9, 4, 8, 0, 1, 4, 4, 9, 8, 8, 9, 8, 5, 0, 1, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 8, 0, 7, 1, 1, 9, 8, 8, 7, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0808_valid : lpqSparseCertificateCheck lpqOrder10Cert0808 = true := by
  decide +kernel

theorem lpqOrder10Cert0808_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0808 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0808_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0808.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0808 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0808 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0808 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0808 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0808 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0808 lpqOrder10Cert0808_semantic_valid) s

theorem lpqOrder10Cert0808_real_primal_bound (x : Fin lpqOrder10Cert0808.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0808 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0808 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0808 lpqOrder10Cert0808_valid x h

def lpqOrder10Cert0809 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2439,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 3, 1, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 8, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 8, 9, 9, 0, 1, 0, 9],
  demands := [(3, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0809_valid : lpqSparseCertificateCheck lpqOrder10Cert0809 = true := by
  decide +kernel

theorem lpqOrder10Cert0809_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0809 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0809_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0809.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0809 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0809 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0809 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0809 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0809 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0809 lpqOrder10Cert0809_semantic_valid) s

theorem lpqOrder10Cert0809_real_primal_bound (x : Fin lpqOrder10Cert0809.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0809 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0809 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0809 lpqOrder10Cert0809_valid x h

def lpqOrder10Cert0810 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2440,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 8, 7, 2, 7, 8, 8, 0, 2, 2, 2, 8, 7, 7, 3, 8, 8, 0, 3, 1, 1, 8, 8, 8, 7, 4, 8, 0, 1, 4, 4, 8, 8, 8, 7, 8, 5, 0, 1, 5, 5, 6, 8, 8, 7, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 8, 7, 8, 8, 0, 1, 8, 0, 9, 9, 9, 7, 9, 9, 0, 1, 0, 9],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0810_valid : lpqSparseCertificateCheck lpqOrder10Cert0810 = true := by
  decide +kernel

theorem lpqOrder10Cert0810_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0810 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0810_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0810.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0810 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0810 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0810 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0810 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0810 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0810 lpqOrder10Cert0810_semantic_valid) s

theorem lpqOrder10Cert0810_real_primal_bound (x : Fin lpqOrder10Cert0810.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0810 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0810 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0810 lpqOrder10Cert0810_valid x h

def lpqOrder10Cert0811 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2441,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 8, 7, 2, 7, 8, 8, 0, 2, 2, 1, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 8, 0, 1, 4, 4, 8, 8, 8, 9, 8, 5, 0, 1, 5, 5, 6, 8, 8, 9, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 8, 9, 8, 8, 0, 1, 8, 0, 9, 9, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0811_valid : lpqSparseCertificateCheck lpqOrder10Cert0811 = true := by
  decide +kernel

theorem lpqOrder10Cert0811_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0811 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0811_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0811.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0811 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0811 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0811 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0811 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0811 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0811 lpqOrder10Cert0811_semantic_valid) s

theorem lpqOrder10Cert0811_real_primal_bound (x : Fin lpqOrder10Cert0811.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0811 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0811 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0811 lpqOrder10Cert0811_valid x h

def lpqOrder10Cert0812 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2442,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 8, 7, 2, 7, 8, 8, 0, 2, 2, 2, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 8, 0, 1, 4, 4, 8, 8, 8, 9, 8, 5, 0, 1, 5, 5, 6, 8, 8, 9, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 8, 9, 8, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0812_valid : lpqSparseCertificateCheck lpqOrder10Cert0812 = true := by
  decide +kernel

theorem lpqOrder10Cert0812_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0812 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0812_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0812.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0812 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0812 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0812 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0812 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0812 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0812 lpqOrder10Cert0812_semantic_valid) s

theorem lpqOrder10Cert0812_real_primal_bound (x : Fin lpqOrder10Cert0812.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0812 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0812 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0812 lpqOrder10Cert0812_valid x h

def lpqOrder10Cert0813 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2447,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0813_valid : lpqSparseCertificateCheck lpqOrder10Cert0813 = true := by
  decide +kernel

theorem lpqOrder10Cert0813_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0813 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0813_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0813.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0813 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0813 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0813 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0813 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0813 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0813 lpqOrder10Cert0813_semantic_valid) s

theorem lpqOrder10Cert0813_real_primal_bound (x : Fin lpqOrder10Cert0813.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0813 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0813 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0813 lpqOrder10Cert0813_valid x h

def lpqOrder10Cert0814 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2448,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 8, 0, 1, 0, 1, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 8, 7, 2, 7, 8, 8, 0, 2, 2, 2, 8, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 8, 0, 1, 4, 4, 8, 8, 8, 9, 8, 5, 0, 1, 5, 5, 6, 8, 8, 7, 8, 8, 6, 1, 0, 1, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 8, 7, 8, 8, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0814_valid : lpqSparseCertificateCheck lpqOrder10Cert0814 = true := by
  decide +kernel

theorem lpqOrder10Cert0814_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0814 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0814_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0814.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0814 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0814 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0814 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0814 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0814 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0814 lpqOrder10Cert0814_semantic_valid) s

theorem lpqOrder10Cert0814_real_primal_bound (x : Fin lpqOrder10Cert0814.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0814 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0814 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0814 lpqOrder10Cert0814_valid x h

def lpqOrder10Cert0815 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2450,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 8, 0, 1, 1, 1, 9, 7, 2, 7, 8, 8, 0, 2, 2, 2, 9, 7, 7, 3, 8, 8, 0, 3, 3, 3, 9, 8, 8, 8, 4, 8, 0, 1, 4, 4, 9, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 8, 0, 7, 1, 1, 9, 8, 8, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0815_valid : lpqSparseCertificateCheck lpqOrder10Cert0815 = true := by
  decide +kernel

theorem lpqOrder10Cert0815_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0815 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0815_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0815.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0815 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0815 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0815 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0815 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0815 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0815 lpqOrder10Cert0815_semantic_valid) s

theorem lpqOrder10Cert0815_real_primal_bound (x : Fin lpqOrder10Cert0815.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0815 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0815 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0815 lpqOrder10Cert0815_valid x h

end Erdos23
