module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0720 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2233,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 3, 4, 2, 2, 2, 2, 0, 5, 3, 1, 3, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 7, 8, 8, 3, 8, 8, 0, 1, 3, 3, 7, 8, 8, 8, 4, 8, 0, 1, 4, 1, 7, 8, 8, 8, 8, 5, 0, 1, 5, 1, 6, 7, 7, 8, 8, 8, 6, 0, 1, 1, 7, 7, 7, 8, 8, 8, 0, 7, 1, 1, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 7, 9, 9, 9, 8, 8, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0720_valid : lpqSparseCertificateCheck lpqOrder10Cert0720 = true := by
  decide +kernel

theorem lpqOrder10Cert0720_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0720 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0720_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0720.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0720 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0720 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0720 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0720 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0720 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0720 lpqOrder10Cert0720_semantic_valid) s

theorem lpqOrder10Cert0720_real_primal_bound (x : Fin lpqOrder10Cert0720.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0720 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0720 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0720 lpqOrder10Cert0720_valid x h

def lpqOrder10Cert0721 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2234,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 1, 8, 8, 8, 8, 8, 5, 0, 0, 5, 1, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 8, 8, 8, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 8, 8, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0721_valid : lpqSparseCertificateCheck lpqOrder10Cert0721 = true := by
  decide +kernel

theorem lpqOrder10Cert0721_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0721 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0721_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0721.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0721 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0721 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0721 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0721 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0721 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0721 lpqOrder10Cert0721_semantic_valid) s

theorem lpqOrder10Cert0721_real_primal_bound (x : Fin lpqOrder10Cert0721.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0721 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0721 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0721 lpqOrder10Cert0721_valid x h

def lpqOrder10Cert0722 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2240,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 5, 5, 2, 3, 1, 4, 1, 2, 2, 0, 5, 5, 2, 3, 1, 4, 1, 3, 5, 5, 0, 2, 7, 2, 4, 1, 6, 3, 5, 5, 2, 0, 7, 2, 4, 1, 6, 4, 2, 2, 7, 7, 0, 5, 3, 6, 1, 1, 3, 3, 2, 2, 5, 0, 2, 1, 4, 1, 1, 1, 4, 4, 3, 2, 0, 3, 2, 2, 4, 4, 1, 1, 6, 1, 3, 0, 5, 3, 1, 1, 6, 6, 1, 4, 2, 5, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 6, 1, 7, 1, 7, 8, 8, 9, 0, 1, 6, 1, 7, 7, 2, 8, 8, 9, 0, 2, 6, 2, 6, 7, 7, 3, 8, 9, 8, 0, 3, 1, 6, 7, 7, 8, 4, 9, 8, 0, 4, 1, 7, 9, 9, 8, 8, 5, 0, 1, 6, 5, 6, 7, 7, 8, 8, 9, 6, 0, 6, 1, 7, 7, 7, 8, 8, 9, 0, 7, 6, 1, 6, 7, 7, 8, 8, 9, 8, 0, 8, 1, 7, 9, 9, 8, 8, 9, 0, 1, 6, 9],
  demands := [(0, 5), (1, 8), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 49, 49, 25],
  dualCuts := [(339, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0722_valid : lpqSparseCertificateCheck lpqOrder10Cert0722 = true := by
  decide +kernel

theorem lpqOrder10Cert0722_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0722 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0722_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0722.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0722 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0722 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0722 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0722 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0722 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0722 lpqOrder10Cert0722_semantic_valid) s

theorem lpqOrder10Cert0722_real_primal_bound (x : Fin lpqOrder10Cert0722.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0722 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0722 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0722 lpqOrder10Cert0722_valid x h

def lpqOrder10Cert0723 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2247,
  edges := [(0, 6), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (7, 8), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 4, 1, 2, 1, 3, 3, 0, 2, 3, 3, 3, 4, 1, 2, 2, 3, 2, 0, 3, 3, 3, 4, 1, 2, 2, 2, 3, 3, 0, 2, 2, 3, 2, 1, 1, 2, 3, 3, 2, 0, 2, 3, 2, 1, 1, 4, 3, 3, 2, 2, 0, 5, 2, 3, 1, 1, 4, 4, 3, 3, 5, 0, 3, 2, 4, 2, 1, 1, 2, 2, 2, 3, 0, 1, 1, 1, 2, 2, 1, 1, 3, 2, 1, 0, 2, 3, 2, 2, 1, 1, 1, 4, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 8, 0, 3, 8, 1, 7, 8, 8, 9, 0, 1, 7, 7, 8, 7, 2, 8, 8, 9, 0, 2, 7, 7, 8, 7, 7, 3, 8, 9, 0, 8, 3, 3, 8, 7, 7, 8, 4, 9, 0, 8, 4, 4, 8, 7, 7, 9, 9, 5, 0, 9, 3, 5, 6, 7, 7, 8, 8, 9, 6, 8, 0, 3, 8, 7, 7, 8, 8, 9, 0, 7, 7, 7, 8, 7, 7, 8, 8, 9, 0, 8, 8, 3, 8, 7, 7, 9, 9, 9, 0, 9, 3, 9],
  demands := [(0, 5), (1, 6), (2, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0723_valid : lpqSparseCertificateCheck lpqOrder10Cert0723 = true := by
  decide +kernel

theorem lpqOrder10Cert0723_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0723 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0723_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0723.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0723 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0723 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0723 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0723 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0723 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0723 lpqOrder10Cert0723_semantic_valid) s

theorem lpqOrder10Cert0723_real_primal_bound (x : Fin lpqOrder10Cert0723.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0723 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0723 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0723 lpqOrder10Cert0723_valid x h

def lpqOrder10Cert0724 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2249,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 4, 2, 3, 1, 1, 3, 3, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 6, 7, 7, 1, 7, 8, 8, 9, 0, 1, 7, 7, 7, 7, 2, 8, 8, 9, 0, 2, 7, 7, 6, 7, 7, 3, 8, 9, 8, 8, 3, 3, 6, 7, 7, 8, 4, 9, 8, 8, 4, 4, 7, 7, 7, 9, 9, 5, 8, 9, 3, 5, 6, 7, 7, 8, 8, 9, 6, 0, 6, 7, 7, 7, 7, 8, 8, 9, 0, 7, 7, 7, 6, 7, 7, 8, 8, 9, 8, 8, 8, 3, 7, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0724_valid : lpqSparseCertificateCheck lpqOrder10Cert0724 = true := by
  decide +kernel

theorem lpqOrder10Cert0724_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0724 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0724_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0724.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0724 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0724 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0724 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0724 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0724 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0724 lpqOrder10Cert0724_semantic_valid) s

theorem lpqOrder10Cert0724_real_primal_bound (x : Fin lpqOrder10Cert0724.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0724 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0724 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0724 lpqOrder10Cert0724_valid x h

def lpqOrder10Cert0725 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2256,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 4, 5, 1, 1, 3, 4, 2, 2, 0, 4, 4, 5, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 5, 5, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 9, 9, 0, 1, 1, 1, 9, 7, 2, 7, 9, 9, 0, 2, 2, 1, 9, 7, 7, 3, 9, 9, 0, 3, 3, 1, 9, 9, 7, 7, 4, 9, 0, 1, 1, 4, 9, 9, 7, 7, 9, 5, 0, 1, 1, 5, 6, 9, 7, 7, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 9, 9, 0, 7, 1, 1, 9, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 7, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0725_valid : lpqSparseCertificateCheck lpqOrder10Cert0725 = true := by
  decide +kernel

theorem lpqOrder10Cert0725_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0725 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0725_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0725.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0725 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0725 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0725 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0725 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0725 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0725 lpqOrder10Cert0725_semantic_valid) s

theorem lpqOrder10Cert0725_real_primal_bound (x : Fin lpqOrder10Cert0725.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0725 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0725 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0725 lpqOrder10Cert0725_valid x h

def lpqOrder10Cert0726 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2258,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 5, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 9, 9, 0, 1, 1, 1, 9, 7, 2, 7, 9, 9, 0, 2, 2, 2, 9, 7, 7, 3, 9, 9, 0, 3, 3, 1, 9, 9, 9, 7, 4, 9, 0, 1, 1, 4, 9, 9, 9, 7, 9, 5, 0, 1, 1, 5, 6, 9, 9, 7, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 9, 9, 0, 7, 1, 1, 9, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0726_valid : lpqSparseCertificateCheck lpqOrder10Cert0726 = true := by
  decide +kernel

theorem lpqOrder10Cert0726_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0726 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0726_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0726.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0726 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0726 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0726 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0726 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0726 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0726 lpqOrder10Cert0726_semantic_valid) s

theorem lpqOrder10Cert0726_real_primal_bound (x : Fin lpqOrder10Cert0726.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0726 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0726 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0726 lpqOrder10Cert0726_valid x h

def lpqOrder10Cert0727 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2260,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 9, 9, 0, 1, 1, 1, 9, 7, 2, 7, 9, 9, 0, 2, 2, 2, 9, 7, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 1, 1, 4, 9, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 9, 9, 0, 7, 1, 1, 9, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0727_valid : lpqSparseCertificateCheck lpqOrder10Cert0727 = true := by
  decide +kernel

theorem lpqOrder10Cert0727_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0727 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0727_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0727.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0727 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0727 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0727 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0727 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0727 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0727 lpqOrder10Cert0727_semantic_valid) s

theorem lpqOrder10Cert0727_real_primal_bound (x : Fin lpqOrder10Cert0727.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0727 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0727 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0727 lpqOrder10Cert0727_valid x h

def lpqOrder10Cert0728 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2263,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 2, 1, 3, 0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 3, 3, 4, 1, 1, 2, 2, 3, 3, 3, 0, 2, 3, 2, 2, 1, 2, 3, 3, 3, 2, 0, 3, 2, 2, 1, 1, 4, 4, 4, 3, 3, 0, 3, 3, 2, 2, 1, 1, 1, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 2, 2, 3, 2, 0, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 0],
  parents := [0, 7, 7, 7, 9, 9, 0, 9, 9, 0, 9, 1, 7, 7, 9, 9, 0, 1, 1, 7, 9, 7, 2, 7, 9, 9, 0, 2, 2, 7, 9, 7, 7, 3, 9, 9, 0, 3, 3, 7, 9, 7, 7, 7, 4, 9, 0, 9, 9, 4, 9, 7, 7, 7, 9, 5, 0, 9, 9, 5, 6, 7, 7, 7, 9, 9, 6, 9, 9, 0, 9, 7, 7, 7, 9, 9, 0, 7, 1, 7, 9, 8, 8, 8, 9, 9, 0, 1, 8, 8, 9, 7, 7, 7, 9, 9, 0, 9, 9, 9],
  demands := [(1, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0728_valid : lpqSparseCertificateCheck lpqOrder10Cert0728 = true := by
  decide +kernel

theorem lpqOrder10Cert0728_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0728 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0728_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0728.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0728 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0728 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0728 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0728 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0728 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0728 lpqOrder10Cert0728_semantic_valid) s

theorem lpqOrder10Cert0728_real_primal_bound (x : Fin lpqOrder10Cert0728.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0728 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0728 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0728 lpqOrder10Cert0728_valid x h

def lpqOrder10Cert0729 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2266,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 7, 9, 9, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 2, 2, 8, 7, 7, 3, 9, 9, 0, 3, 3, 1, 9, 9, 9, 8, 4, 9, 0, 1, 0, 4, 9, 9, 9, 8, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 7, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 9, 8, 9, 9, 0, 1, 0, 9],
  demands := [(3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0729_valid : lpqSparseCertificateCheck lpqOrder10Cert0729 = true := by
  decide +kernel

theorem lpqOrder10Cert0729_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0729 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0729_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0729.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0729 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0729 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0729 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0729 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0729 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0729 lpqOrder10Cert0729_semantic_valid) s

theorem lpqOrder10Cert0729_real_primal_bound (x : Fin lpqOrder10Cert0729.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0729 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0729 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0729 lpqOrder10Cert0729_valid x h

def lpqOrder10Cert0730 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2267,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 7, 9, 9, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 2, 2, 8, 7, 7, 3, 9, 9, 0, 3, 3, 3, 8, 9, 9, 9, 4, 9, 0, 1, 1, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 7, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0730_valid : lpqSparseCertificateCheck lpqOrder10Cert0730 = true := by
  decide +kernel

theorem lpqOrder10Cert0730_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0730 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0730_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0730.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0730 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0730 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0730 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0730 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0730 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0730 lpqOrder10Cert0730_semantic_valid) s

theorem lpqOrder10Cert0730_real_primal_bound (x : Fin lpqOrder10Cert0730.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0730 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0730 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0730 lpqOrder10Cert0730_valid x h

def lpqOrder10Cert0731 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2268,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 7, 9, 9, 0, 1, 1, 1, 8, 7, 2, 7, 9, 9, 0, 2, 2, 2, 8, 7, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 1, 0, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 7, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0731_valid : lpqSparseCertificateCheck lpqOrder10Cert0731 = true := by
  decide +kernel

theorem lpqOrder10Cert0731_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0731 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0731_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0731.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0731 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0731 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0731 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0731 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0731 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0731 lpqOrder10Cert0731_semantic_valid) s

theorem lpqOrder10Cert0731_real_primal_bound (x : Fin lpqOrder10Cert0731.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0731 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0731 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0731 lpqOrder10Cert0731_valid x h

def lpqOrder10Cert0732 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2274,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 4, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 6, 7, 7, 1, 7, 9, 9, 9, 0, 1, 6, 7, 7, 7, 2, 9, 9, 9, 0, 2, 6, 7, 6, 7, 7, 3, 8, 8, 8, 9, 3, 3, 6, 7, 7, 8, 4, 8, 8, 9, 4, 4, 6, 7, 7, 8, 8, 5, 8, 9, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 6, 7, 7, 7, 7, 9, 9, 9, 0, 7, 6, 7, 6, 7, 7, 8, 8, 8, 8, 9, 8, 3, 7, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(1, 8), (2, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0732_valid : lpqSparseCertificateCheck lpqOrder10Cert0732 = true := by
  decide +kernel

theorem lpqOrder10Cert0732_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0732 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0732_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0732.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0732 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0732 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0732 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0732 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0732 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0732 lpqOrder10Cert0732_semantic_valid) s

theorem lpqOrder10Cert0732_real_primal_bound (x : Fin lpqOrder10Cert0732.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0732 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0732 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0732 lpqOrder10Cert0732_valid x h

def lpqOrder10Cert0733 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2280,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 2, 4, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 0, 1, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 1, 7, 9, 7, 9, 8, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 7, 8, 8, 9, 0, 0, 8, 1, 7, 9, 7, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 5), (2, 3), (2, 4), (2, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (276, ((25 : ℚ) / (2 : ℚ))), (413, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0733_valid : lpqSparseCertificateCheck lpqOrder10Cert0733 = true := by
  decide +kernel

theorem lpqOrder10Cert0733_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0733 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0733_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0733.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0733 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0733 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0733 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0733 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0733 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0733 lpqOrder10Cert0733_semantic_valid) s

theorem lpqOrder10Cert0733_real_primal_bound (x : Fin lpqOrder10Cert0733.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0733 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0733 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0733 lpqOrder10Cert0733_valid x h

def lpqOrder10Cert0734 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2281,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 3, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 9, 9, 8, 0, 1, 0, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 1, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 9, 7, 8, 4, 8, 0, 0, 4, 4, 8, 7, 7, 8, 8, 5, 0, 0, 5, 3, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 7, 7, 8, 8, 8, 0, 0, 8, 3, 7, 9, 7, 9, 9, 8, 0, 1, 3, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0734_valid : lpqSparseCertificateCheck lpqOrder10Cert0734 = true := by
  decide +kernel

theorem lpqOrder10Cert0734_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0734 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0734_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0734.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0734 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0734 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0734 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0734 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0734 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0734 lpqOrder10Cert0734_semantic_valid) s

theorem lpqOrder10Cert0734_real_primal_bound (x : Fin lpqOrder10Cert0734.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0734 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0734 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0734 lpqOrder10Cert0734_valid x h

def lpqOrder10Cert0735 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2282,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 4, 2, 4, 0, 2, 2, 5, 3, 1, 1, 4, 2, 4, 2, 0, 2, 5, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 1, 3, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 3, 1, 3, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 1, 1, 7, 8, 7, 3, 8, 8, 0, 1, 3, 3, 7, 8, 7, 8, 4, 8, 0, 1, 4, 4, 7, 8, 7, 8, 8, 5, 0, 1, 5, 1, 6, 7, 7, 8, 8, 8, 6, 0, 1, 1, 7, 7, 7, 8, 8, 8, 0, 7, 1, 1, 7, 8, 7, 8, 8, 8, 0, 1, 8, 1, 7, 9, 7, 9, 9, 8, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0735_valid : lpqSparseCertificateCheck lpqOrder10Cert0735 = true := by
  decide +kernel

theorem lpqOrder10Cert0735_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0735 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0735_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0735.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0735 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0735 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0735 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0735 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0735 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0735 lpqOrder10Cert0735_semantic_valid) s

theorem lpqOrder10Cert0735_real_primal_bound (x : Fin lpqOrder10Cert0735.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0735 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0735 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0735 lpqOrder10Cert0735_valid x h

def lpqOrder10Cert0736 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2283,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 0, 1, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 1, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 8, 7, 8, 8, 8, 0, 0, 8, 1, 7, 9, 7, 9, 9, 8, 0, 1, 1, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0736_valid : lpqSparseCertificateCheck lpqOrder10Cert0736 = true := by
  decide +kernel

theorem lpqOrder10Cert0736_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0736 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0736_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0736.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0736 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0736 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0736 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0736 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0736 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0736 lpqOrder10Cert0736_semantic_valid) s

theorem lpqOrder10Cert0736_real_primal_bound (x : Fin lpqOrder10Cert0736.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0736 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0736 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0736 lpqOrder10Cert0736_valid x h

def lpqOrder10Cert0737 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2284,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 4, 4, 0, 2, 5, 3, 3, 1, 4, 2, 4, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 0, 0, 1, 7, 1, 7, 8, 9, 9, 0, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 2, 1, 8, 8, 8, 3, 9, 9, 0, 0, 3, 1, 7, 9, 7, 8, 4, 9, 0, 1, 1, 4, 7, 9, 7, 8, 9, 5, 0, 1, 1, 5, 6, 7, 7, 8, 9, 9, 6, 0, 0, 1, 7, 7, 7, 8, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 7, 9, 7, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0737_valid : lpqSparseCertificateCheck lpqOrder10Cert0737 = true := by
  decide +kernel

theorem lpqOrder10Cert0737_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0737 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0737_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0737.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0737 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0737 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0737 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0737 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0737 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0737 lpqOrder10Cert0737_semantic_valid) s

theorem lpqOrder10Cert0737_real_primal_bound (x : Fin lpqOrder10Cert0737.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0737 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0737 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0737 lpqOrder10Cert0737_valid x h

def lpqOrder10Cert0738 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2285,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 2, 7, 1, 7, 8, 8, 9, 0, 1, 1, 2, 7, 7, 2, 9, 8, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 3, 7, 7, 9, 9, 8, 5, 0, 2, 3, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 7, 7, 9, 9, 8, 9, 0, 2, 3, 9],
  demands := [(0, 5), (1, 5), (2, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0738_valid : lpqSparseCertificateCheck lpqOrder10Cert0738 = true := by
  decide +kernel

theorem lpqOrder10Cert0738_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0738 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0738_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0738.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0738 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0738 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0738 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0738 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0738 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0738 lpqOrder10Cert0738_semantic_valid) s

theorem lpqOrder10Cert0738_real_primal_bound (x : Fin lpqOrder10Cert0738.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0738 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0738 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0738 lpqOrder10Cert0738_valid x h

def lpqOrder10Cert0739 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2286,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 4, 2, 4, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 3, 1, 3, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 1, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 1, 7, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 1, 7, 9, 7, 9, 8, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 1, 1, 7, 7, 7, 8, 8, 9, 0, 7, 1, 1, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 7, 9, 7, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (4, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0739_valid : lpqSparseCertificateCheck lpqOrder10Cert0739 = true := by
  decide +kernel

theorem lpqOrder10Cert0739_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0739 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0739_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0739.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0739 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0739 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0739 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0739 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0739 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0739 lpqOrder10Cert0739_semantic_valid) s

theorem lpqOrder10Cert0739_real_primal_bound (x : Fin lpqOrder10Cert0739.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0739 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0739 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0739 lpqOrder10Cert0739_valid x h

def lpqOrder10Cert0740 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2287,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 4, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 1, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 2, 1, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 1, 7, 9, 7, 9, 8, 5, 0, 1, 1, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 1, 7, 7, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 7, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 5), (2, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0740_valid : lpqSparseCertificateCheck lpqOrder10Cert0740 = true := by
  decide +kernel

theorem lpqOrder10Cert0740_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0740 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0740_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0740.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0740 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0740 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0740 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0740 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0740 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0740 lpqOrder10Cert0740_semantic_valid) s

theorem lpqOrder10Cert0740_real_primal_bound (x : Fin lpqOrder10Cert0740.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0740 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0740 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0740 lpqOrder10Cert0740_valid x h

def lpqOrder10Cert0741 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2288,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 1, 3, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 2, 7, 1, 7, 8, 8, 8, 0, 1, 1, 2, 7, 7, 2, 9, 9, 8, 0, 2, 1, 2, 7, 8, 9, 3, 8, 8, 0, 1, 3, 3, 7, 8, 9, 8, 4, 8, 0, 1, 4, 4, 7, 8, 7, 8, 8, 5, 0, 1, 5, 3, 6, 7, 7, 8, 8, 8, 6, 0, 1, 2, 7, 7, 7, 8, 8, 8, 0, 7, 1, 2, 7, 8, 7, 8, 8, 8, 0, 1, 8, 3, 7, 7, 9, 9, 9, 8, 0, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0741_valid : lpqSparseCertificateCheck lpqOrder10Cert0741 = true := by
  decide +kernel

theorem lpqOrder10Cert0741_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0741 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0741_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0741.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0741 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0741 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0741 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0741 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0741 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0741 lpqOrder10Cert0741_semantic_valid) s

theorem lpqOrder10Cert0741_real_primal_bound (x : Fin lpqOrder10Cert0741.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0741 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0741 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0741 lpqOrder10Cert0741_valid x h

def lpqOrder10Cert0742 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2289,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 2, 7, 1, 7, 8, 8, 8, 0, 1, 1, 2, 7, 7, 2, 9, 9, 8, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 3, 6, 7, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 7, 7, 9, 9, 9, 8, 0, 2, 3, 9],
  demands := [(2, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0742_valid : lpqSparseCertificateCheck lpqOrder10Cert0742 = true := by
  decide +kernel

theorem lpqOrder10Cert0742_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0742 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0742_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0742.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0742 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0742 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0742 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0742 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0742 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0742 lpqOrder10Cert0742_semantic_valid) s

theorem lpqOrder10Cert0742_real_primal_bound (x : Fin lpqOrder10Cert0742.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0742 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0742 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0742 lpqOrder10Cert0742_valid x h

def lpqOrder10Cert0743 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2290,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 3, 1, 3, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 3, 1, 3, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 1, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 1, 7, 8, 8, 3, 8, 8, 0, 1, 3, 3, 7, 8, 8, 8, 4, 8, 0, 1, 4, 4, 7, 8, 8, 8, 8, 5, 0, 1, 5, 1, 6, 7, 7, 8, 8, 8, 6, 0, 1, 1, 7, 7, 7, 8, 8, 8, 0, 7, 1, 1, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 7, 9, 7, 9, 9, 8, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0743_valid : lpqSparseCertificateCheck lpqOrder10Cert0743 = true := by
  decide +kernel

theorem lpqOrder10Cert0743_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0743 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0743_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0743.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0743 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0743 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0743 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0743 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0743 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0743 lpqOrder10Cert0743_semantic_valid) s

theorem lpqOrder10Cert0743_real_primal_bound (x : Fin lpqOrder10Cert0743.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0743 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0743 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0743 lpqOrder10Cert0743_valid x h

def lpqOrder10Cert0744 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2291,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 1, 7, 1, 7, 8, 8, 8, 0, 1, 1, 1, 7, 7, 2, 8, 8, 8, 0, 2, 2, 1, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 1, 6, 7, 7, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 8, 8, 8, 8, 8, 0, 0, 8, 1, 7, 9, 7, 9, 9, 8, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0744_valid : lpqSparseCertificateCheck lpqOrder10Cert0744 = true := by
  decide +kernel

theorem lpqOrder10Cert0744_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0744 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0744_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0744.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0744 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0744 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0744 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0744 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0744 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0744 lpqOrder10Cert0744_semantic_valid) s

theorem lpqOrder10Cert0744_real_primal_bound (x : Fin lpqOrder10Cert0744.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0744 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0744 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0744 lpqOrder10Cert0744_valid x h

def lpqOrder10Cert0745 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2311,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 0, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 7, 9, 8, 4, 9, 0, 0, 0, 4, 9, 7, 9, 8, 9, 5, 0, 0, 0, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 7, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0745_valid : lpqSparseCertificateCheck lpqOrder10Cert0745 = true := by
  decide +kernel

theorem lpqOrder10Cert0745_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0745 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0745_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0745.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0745 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0745 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0745 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0745 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0745 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0745 lpqOrder10Cert0745_semantic_valid) s

theorem lpqOrder10Cert0745_real_primal_bound (x : Fin lpqOrder10Cert0745.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0745 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0745 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0745 lpqOrder10Cert0745_valid x h

def lpqOrder10Cert0746 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2317,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 4, 2, 2, 4, 0, 4, 5, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 5, 5, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 3, 4, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 8, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 2, 9, 7, 7, 3, 8, 9, 0, 3, 1, 1, 9, 8, 8, 7, 4, 9, 0, 1, 4, 1, 9, 9, 9, 7, 8, 5, 0, 1, 1, 5, 6, 9, 9, 7, 8, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 7, 8, 9, 0, 1, 8, 1, 9, 9, 9, 7, 8, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (40, ((25 : ℚ) / (2 : ℚ))), (207, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0746_valid : lpqSparseCertificateCheck lpqOrder10Cert0746 = true := by
  decide +kernel

theorem lpqOrder10Cert0746_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0746 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0746_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0746.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0746 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0746 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0746 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0746 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0746 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0746 lpqOrder10Cert0746_semantic_valid) s

theorem lpqOrder10Cert0746_real_primal_bound (x : Fin lpqOrder10Cert0746.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0746 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0746 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0746 lpqOrder10Cert0746_valid x h

def lpqOrder10Cert0747 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2318,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 6, 1, 3, 1, 5, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 4, 2, 0, 2, 4, 2, 5, 1, 3, 1, 4, 2, 2, 0, 4, 2, 5, 1, 3, 1, 2, 2, 4, 4, 0, 6, 3, 3, 1, 5, 6, 4, 2, 2, 6, 0, 7, 3, 5, 1, 1, 3, 5, 5, 3, 7, 0, 4, 2, 6, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 5, 2, 2, 0, 4, 5, 3, 1, 1, 5, 1, 6, 2, 4, 0],
  parents := [0, 8, 7, 7, 8, 9, 0, 1, 0, 2, 8, 1, 7, 7, 8, 9, 0, 1, 1, 2, 8, 7, 2, 7, 8, 9, 0, 2, 1, 2, 8, 7, 7, 3, 8, 9, 0, 3, 1, 3, 8, 8, 7, 7, 4, 9, 0, 1, 4, 2, 8, 7, 9, 9, 8, 5, 0, 2, 1, 5, 6, 8, 7, 7, 8, 9, 6, 1, 0, 2, 8, 7, 7, 7, 8, 9, 0, 7, 1, 2, 8, 8, 7, 7, 8, 9, 0, 1, 8, 2, 8, 7, 9, 9, 8, 9, 0, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 5), (1, 5), (2, 4), (3, 4), (4, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 25, 49, 25, 25, 25, 49, 25, 49, 25],
  dualCuts := [(342, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0747_valid : lpqSparseCertificateCheck lpqOrder10Cert0747 = true := by
  decide +kernel

theorem lpqOrder10Cert0747_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0747 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0747_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0747.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0747 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0747 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0747 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0747 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0747 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0747 lpqOrder10Cert0747_semantic_valid) s

theorem lpqOrder10Cert0747_real_primal_bound (x : Fin lpqOrder10Cert0747.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0747 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0747 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0747 lpqOrder10Cert0747_valid x h

def lpqOrder10Cert0748 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2319,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 4, 5, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 4, 5, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 3, 5, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 3, 4, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 8, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 1, 9, 7, 7, 3, 8, 9, 0, 3, 1, 3, 9, 8, 8, 7, 4, 9, 0, 1, 4, 1, 9, 9, 7, 9, 8, 5, 0, 1, 1, 5, 6, 9, 7, 9, 8, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 7, 8, 9, 0, 1, 8, 1, 9, 9, 7, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 4), (2, 5), (3, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(203, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0748_valid : lpqSparseCertificateCheck lpqOrder10Cert0748 = true := by
  decide +kernel

theorem lpqOrder10Cert0748_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0748 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0748_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0748.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0748 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0748 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0748 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0748 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0748 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0748 lpqOrder10Cert0748_semantic_valid) s

theorem lpqOrder10Cert0748_real_primal_bound (x : Fin lpqOrder10Cert0748.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0748 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0748 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0748 lpqOrder10Cert0748_valid x h

def lpqOrder10Cert0749 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2321,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 4, 5, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 8, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 2, 9, 7, 7, 3, 8, 9, 0, 3, 1, 3, 9, 8, 8, 7, 4, 9, 0, 1, 4, 1, 9, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 9, 9, 9, 8, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 7, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 4), (3, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0749_valid : lpqSparseCertificateCheck lpqOrder10Cert0749 = true := by
  decide +kernel

theorem lpqOrder10Cert0749_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0749 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0749_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0749.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0749 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0749 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0749 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0749 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0749 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0749 lpqOrder10Cert0749_semantic_valid) s

theorem lpqOrder10Cert0749_real_primal_bound (x : Fin lpqOrder10Cert0749.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0749 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0749 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0749 lpqOrder10Cert0749_valid x h

def lpqOrder10Cert0750 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2322,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 2, 1, 3, 3, 1, 4, 0, 2, 2, 2, 4, 5, 1, 1, 3, 4, 2, 0, 2, 2, 4, 5, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 5, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 3, 4, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 3, 4, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 3, 9, 7, 2, 7, 8, 9, 0, 2, 2, 3, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 9, 8, 8, 9, 4, 9, 0, 1, 4, 4, 9, 7, 7, 9, 9, 5, 0, 3, 4, 5, 6, 7, 7, 9, 9, 9, 6, 3, 4, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 3, 9, 8, 8, 7, 8, 9, 0, 1, 8, 4, 9, 7, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 1), (0, 2), (1, 5), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0750_valid : lpqSparseCertificateCheck lpqOrder10Cert0750 = true := by
  decide +kernel

theorem lpqOrder10Cert0750_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0750 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0750_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0750.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0750 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0750 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0750 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0750 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0750 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0750 lpqOrder10Cert0750_semantic_valid) s

theorem lpqOrder10Cert0750_real_primal_bound (x : Fin lpqOrder10Cert0750.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0750 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0750 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0750 lpqOrder10Cert0750_valid x h

def lpqOrder10Cert0751 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2324,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 4, 5, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 3, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 1, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 9, 8, 8, 9, 4, 9, 0, 1, 4, 4, 9, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 9, 7, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 7, 8, 9, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0751_valid : lpqSparseCertificateCheck lpqOrder10Cert0751 = true := by
  decide +kernel

theorem lpqOrder10Cert0751_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0751 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0751_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0751.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0751 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0751 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0751 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0751 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0751 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0751 lpqOrder10Cert0751_semantic_valid) s

theorem lpqOrder10Cert0751_real_primal_bound (x : Fin lpqOrder10Cert0751.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0751 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0751 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0751 lpqOrder10Cert0751_valid x h

def lpqOrder10Cert0752 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2326,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 2, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 9, 8, 8, 9, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 7, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0752_valid : lpqSparseCertificateCheck lpqOrder10Cert0752 = true := by
  decide +kernel

theorem lpqOrder10Cert0752_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0752 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0752_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0752.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0752 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0752 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0752 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0752 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0752 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0752 lpqOrder10Cert0752_semantic_valid) s

theorem lpqOrder10Cert0752_real_primal_bound (x : Fin lpqOrder10Cert0752.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0752 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0752 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0752 lpqOrder10Cert0752_valid x h

def lpqOrder10Cert0753 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2328,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 3, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 0, 7, 1, 8, 8, 8, 9, 0, 1, 0, 0, 8, 7, 2, 8, 8, 9, 0, 0, 2, 2, 8, 7, 8, 3, 8, 9, 0, 0, 3, 3, 8, 7, 8, 8, 4, 9, 0, 0, 4, 0, 9, 7, 9, 9, 8, 5, 0, 0, 0, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 7, 8, 8, 8, 9, 0, 0, 8, 0, 9, 7, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0753_valid : lpqSparseCertificateCheck lpqOrder10Cert0753 = true := by
  decide +kernel

theorem lpqOrder10Cert0753_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0753 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0753_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0753.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0753 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0753 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0753 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0753 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0753 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0753 lpqOrder10Cert0753_semantic_valid) s

theorem lpqOrder10Cert0753_real_primal_bound (x : Fin lpqOrder10Cert0753.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0753 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0753 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0753 lpqOrder10Cert0753_valid x h

def lpqOrder10Cert0754 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2333,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 1, 1, 8, 8, 8, 7, 4, 9, 0, 1, 4, 0, 9, 9, 9, 7, 8, 5, 0, 1, 0, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 7, 8, 9, 0, 1, 8, 0, 9, 9, 9, 7, 8, 9, 0, 1, 0, 9],
  demands := [(0, 3), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0754_valid : lpqSparseCertificateCheck lpqOrder10Cert0754 = true := by
  decide +kernel

theorem lpqOrder10Cert0754_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0754 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0754_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0754.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0754 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0754 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0754 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0754 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0754 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0754 lpqOrder10Cert0754_semantic_valid) s

theorem lpqOrder10Cert0754_real_primal_bound (x : Fin lpqOrder10Cert0754.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0754 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0754 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0754 lpqOrder10Cert0754_valid x h

def lpqOrder10Cert0755 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2334,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 1, 9, 7, 7, 3, 8, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 9, 0, 1, 4, 0, 9, 9, 8, 9, 8, 5, 0, 1, 0, 5, 6, 8, 8, 9, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 9, 8, 9, 0, 1, 8, 0, 9, 9, 8, 9, 8, 9, 0, 1, 0, 9],
  demands := [(2, 5), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0755_valid : lpqSparseCertificateCheck lpqOrder10Cert0755 = true := by
  decide +kernel

theorem lpqOrder10Cert0755_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0755 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0755_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0755.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0755 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0755 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0755 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0755 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0755 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0755 lpqOrder10Cert0755_semantic_valid) s

theorem lpqOrder10Cert0755_real_primal_bound (x : Fin lpqOrder10Cert0755.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0755 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0755 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0755 lpqOrder10Cert0755_valid x h

def lpqOrder10Cert0756 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2335,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 9, 7, 7, 3, 8, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 9, 0, 1, 4, 0, 9, 9, 9, 9, 8, 5, 0, 1, 0, 5, 6, 8, 8, 9, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 9, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 8, 9, 0, 1, 0, 9],
  demands := [(3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0756_valid : lpqSparseCertificateCheck lpqOrder10Cert0756 = true := by
  decide +kernel

theorem lpqOrder10Cert0756_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0756 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0756_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0756.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0756 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0756 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0756 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0756 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0756 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0756 lpqOrder10Cert0756_semantic_valid) s

theorem lpqOrder10Cert0756_real_primal_bound (x : Fin lpqOrder10Cert0756.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0756 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0756 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0756 lpqOrder10Cert0756_valid x h

def lpqOrder10Cert0757 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2336,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 1, 1, 8, 8, 8, 7, 4, 9, 0, 1, 4, 4, 9, 9, 9, 7, 9, 5, 0, 1, 0, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 7, 8, 9, 0, 1, 8, 0, 9, 9, 9, 7, 9, 9, 0, 1, 0, 9],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0757_valid : lpqSparseCertificateCheck lpqOrder10Cert0757 = true := by
  decide +kernel

theorem lpqOrder10Cert0757_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0757 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0757_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0757.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0757 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0757 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0757 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0757 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0757 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0757 lpqOrder10Cert0757_semantic_valid) s

theorem lpqOrder10Cert0757_real_primal_bound (x : Fin lpqOrder10Cert0757.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0757 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0757 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0757 lpqOrder10Cert0757_valid x h

def lpqOrder10Cert0758 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2337,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 1, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 9, 0, 1, 4, 4, 9, 9, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 9, 8, 9, 0, 1, 8, 0, 9, 9, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(2, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0758_valid : lpqSparseCertificateCheck lpqOrder10Cert0758 = true := by
  decide +kernel

theorem lpqOrder10Cert0758_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0758 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0758_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0758.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0758 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0758 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0758 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0758 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0758 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0758 lpqOrder10Cert0758_semantic_valid) s

theorem lpqOrder10Cert0758_real_primal_bound (x : Fin lpqOrder10Cert0758.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0758 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0758 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0758 lpqOrder10Cert0758_valid x h

def lpqOrder10Cert0759 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2338,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 9, 0, 1, 4, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 7, 8, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0759_valid : lpqSparseCertificateCheck lpqOrder10Cert0759 = true := by
  decide +kernel

theorem lpqOrder10Cert0759_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0759 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0759_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0759.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0759 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0759 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0759 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0759 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0759 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0759 lpqOrder10Cert0759_semantic_valid) s

theorem lpqOrder10Cert0759_real_primal_bound (x : Fin lpqOrder10Cert0759.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0759 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0759 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0759 lpqOrder10Cert0759_valid x h

def lpqOrder10Cert0760 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2339,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 9, 7, 7, 3, 9, 9, 0, 3, 1, 3, 8, 8, 8, 9, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 9, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0760_valid : lpqSparseCertificateCheck lpqOrder10Cert0760 = true := by
  decide +kernel

theorem lpqOrder10Cert0760_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0760 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0760_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0760.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0760 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0760 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0760 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0760 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0760 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0760 lpqOrder10Cert0760_semantic_valid) s

theorem lpqOrder10Cert0760_real_primal_bound (x : Fin lpqOrder10Cert0760.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0760 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0760 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0760 lpqOrder10Cert0760_valid x h

def lpqOrder10Cert0761 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2356,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 2, 5, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 5, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 1, 3, 8, 8, 8, 7, 4, 9, 0, 1, 4, 1, 8, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 8, 8, 7, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 7, 8, 9, 0, 1, 8, 1, 8, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 5), (3, 4), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(343, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0761_valid : lpqSparseCertificateCheck lpqOrder10Cert0761 = true := by
  decide +kernel

theorem lpqOrder10Cert0761_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0761 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0761_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0761.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0761 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0761 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0761 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0761 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0761 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0761 lpqOrder10Cert0761_semantic_valid) s

theorem lpqOrder10Cert0761_real_primal_bound (x : Fin lpqOrder10Cert0761.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0761 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0761 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0761 lpqOrder10Cert0761_valid x h

def lpqOrder10Cert0762 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2358,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 8, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 2, 9, 7, 7, 3, 8, 9, 0, 3, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 1, 9, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 9, 9, 9, 8, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0762_valid : lpqSparseCertificateCheck lpqOrder10Cert0762 = true := by
  decide +kernel

theorem lpqOrder10Cert0762_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0762 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0762_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0762.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0762 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0762 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0762 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0762 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0762 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0762 lpqOrder10Cert0762_semantic_valid) s

theorem lpqOrder10Cert0762_real_primal_bound (x : Fin lpqOrder10Cert0762.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0762 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0762 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0762 lpqOrder10Cert0762_valid x h

def lpqOrder10Cert0763 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2359,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 4, 5, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 2, 9, 7, 7, 3, 8, 9, 0, 3, 3, 1, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 7, 9, 5, 0, 1, 1, 5, 6, 9, 9, 7, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0763_valid : lpqSparseCertificateCheck lpqOrder10Cert0763 = true := by
  decide +kernel

theorem lpqOrder10Cert0763_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0763 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0763_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0763.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0763 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0763 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0763 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0763 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0763 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0763 lpqOrder10Cert0763_semantic_valid) s

theorem lpqOrder10Cert0763_real_primal_bound (x : Fin lpqOrder10Cert0763.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0763 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0763 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0763 lpqOrder10Cert0763_valid x h

def lpqOrder10Cert0764 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2361,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 8, 9, 0, 1, 1, 1, 9, 7, 2, 7, 8, 9, 0, 2, 2, 2, 9, 7, 7, 3, 8, 9, 0, 3, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 8, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0764_valid : lpqSparseCertificateCheck lpqOrder10Cert0764 = true := by
  decide +kernel

theorem lpqOrder10Cert0764_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0764 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0764_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0764.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0764 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0764 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0764 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0764 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0764 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0764 lpqOrder10Cert0764_semantic_valid) s

theorem lpqOrder10Cert0764_real_primal_bound (x : Fin lpqOrder10Cert0764.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0764 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0764 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0764 lpqOrder10Cert0764_valid x h

def lpqOrder10Cert0765 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2364,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 0, 9, 9, 9, 9, 8, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 8, 9, 0, 1, 0, 9],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0765_valid : lpqSparseCertificateCheck lpqOrder10Cert0765 = true := by
  decide +kernel

theorem lpqOrder10Cert0765_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0765 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0765_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0765.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0765 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0765 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0765 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0765 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0765 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0765 lpqOrder10Cert0765_semantic_valid) s

theorem lpqOrder10Cert0765_real_primal_bound (x : Fin lpqOrder10Cert0765.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0765 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0765 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0765 lpqOrder10Cert0765_valid x h

def lpqOrder10Cert0766 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2365,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 2, 2, 8, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0766_valid : lpqSparseCertificateCheck lpqOrder10Cert0766 = true := by
  decide +kernel

theorem lpqOrder10Cert0766_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0766 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0766_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0766.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0766 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0766 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0766 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0766 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0766 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0766 lpqOrder10Cert0766_semantic_valid) s

theorem lpqOrder10Cert0766_real_primal_bound (x : Fin lpqOrder10Cert0766.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0766 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0766 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0766 lpqOrder10Cert0766_valid x h

def lpqOrder10Cert0767 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2369,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 3, 1, 3, 5, 2, 2, 0, 4, 4, 4, 3, 1, 3, 5, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 5, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 3, 7, 1, 7, 8, 8, 8, 0, 1, 0, 3, 7, 7, 2, 8, 8, 8, 0, 2, 0, 3, 8, 7, 7, 3, 8, 8, 0, 0, 3, 3, 8, 7, 7, 8, 4, 8, 0, 0, 4, 4, 8, 7, 7, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 7, 7, 8, 8, 8, 0, 0, 8, 3, 8, 7, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0767_valid : lpqSparseCertificateCheck lpqOrder10Cert0767 = true := by
  decide +kernel

theorem lpqOrder10Cert0767_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0767 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0767_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0767.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0767 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0767 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0767 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0767 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0767 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0767 lpqOrder10Cert0767_semantic_valid) s

theorem lpqOrder10Cert0767_real_primal_bound (x : Fin lpqOrder10Cert0767.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0767 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0767 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0767 lpqOrder10Cert0767_valid x h

end Erdos23
