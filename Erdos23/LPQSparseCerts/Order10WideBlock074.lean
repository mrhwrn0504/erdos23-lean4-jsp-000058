module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3552 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10395,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 4, 3, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 9, 7, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 4, 0, 9, 6, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3552_valid : lpqSparseCertificateCheck lpqOrder10Cert3552 = true := by
  decide +kernel

theorem lpqOrder10Cert3552_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3552 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3552_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3552.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3552 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3552 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3552 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3552 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3552 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3552 lpqOrder10Cert3552_semantic_valid) s

theorem lpqOrder10Cert3552_real_primal_bound (x : Fin lpqOrder10Cert3552.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3552 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3552 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3552 lpqOrder10Cert3552_valid x h

def lpqOrder10Cert3553 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10396,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3553_valid : lpqSparseCertificateCheck lpqOrder10Cert3553 = true := by
  decide +kernel

theorem lpqOrder10Cert3553_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3553 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3553_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3553.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3553 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3553 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3553 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3553 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3553 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3553 lpqOrder10Cert3553_semantic_valid) s

theorem lpqOrder10Cert3553_real_primal_bound (x : Fin lpqOrder10Cert3553.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3553 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3553 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3553 lpqOrder10Cert3553_valid x h

def lpqOrder10Cert3554 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10397,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 5, 6, 7, 7, 0, 6, 0, 2, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3554_valid : lpqSparseCertificateCheck lpqOrder10Cert3554 = true := by
  decide +kernel

theorem lpqOrder10Cert3554_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3554 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3554_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3554.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3554 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3554 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3554 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3554 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3554 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3554 lpqOrder10Cert3554_semantic_valid) s

theorem lpqOrder10Cert3554_real_primal_bound (x : Fin lpqOrder10Cert3554.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3554 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3554 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3554 lpqOrder10Cert3554_valid x h

def lpqOrder10Cert3555 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10398,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 3, 3, 3, 9, 8, 8, 8, 4, 1, 2, 2, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 5, 7, 7, 9, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3555_valid : lpqSparseCertificateCheck lpqOrder10Cert3555 = true := by
  decide +kernel

theorem lpqOrder10Cert3555_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3555 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3555_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3555.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3555 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3555 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3555 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3555 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3555 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3555 lpqOrder10Cert3555_semantic_valid) s

theorem lpqOrder10Cert3555_real_primal_bound (x : Fin lpqOrder10Cert3555.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3555 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3555 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3555 lpqOrder10Cert3555_valid x h

def lpqOrder10Cert3556 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10408,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 1, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 7, 7, 7, 9, 4, 0, 1, 4, 0, 4, 5, 7, 7, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 8, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3556_valid : lpqSparseCertificateCheck lpqOrder10Cert3556 = true := by
  decide +kernel

theorem lpqOrder10Cert3556_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3556 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3556_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3556.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3556 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3556 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3556 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3556 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3556 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3556 lpqOrder10Cert3556_semantic_valid) s

theorem lpqOrder10Cert3556_real_primal_bound (x : Fin lpqOrder10Cert3556.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3556 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3556 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3556 lpqOrder10Cert3556_valid x h

def lpqOrder10Cert3557 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10409,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 1, 9, 6, 6, 3, 9, 0, 3, 1, 1, 3, 7, 7, 7, 9, 4, 0, 1, 4, 4, 4, 5, 7, 7, 9, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 9, 7, 0, 1, 7, 0, 0, 8, 8, 8, 9, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3557_valid : lpqSparseCertificateCheck lpqOrder10Cert3557 = true := by
  decide +kernel

theorem lpqOrder10Cert3557_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3557 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3557_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3557.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3557 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3557 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3557 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3557 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3557 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3557 lpqOrder10Cert3557_semantic_valid) s

theorem lpqOrder10Cert3557_real_primal_bound (x : Fin lpqOrder10Cert3557.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3557 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3557 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3557 lpqOrder10Cert3557_valid x h

def lpqOrder10Cert3558 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10410,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 1, 0, 0, 5, 1, 7, 7, 9, 1, 0, 1, 1, 1, 6, 7, 2, 6, 9, 0, 2, 2, 2, 2, 6, 7, 6, 3, 9, 0, 3, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 1, 0, 4, 5, 5, 6, 6, 9, 5, 0, 1, 0, 0, 6, 5, 6, 6, 9, 0, 6, 2, 0, 0, 5, 7, 7, 7, 9, 1, 2, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3558_valid : lpqSparseCertificateCheck lpqOrder10Cert3558 = true := by
  decide +kernel

theorem lpqOrder10Cert3558_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3558 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3558_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3558.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3558 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3558 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3558 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3558 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3558 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3558 lpqOrder10Cert3558_semantic_valid) s

theorem lpqOrder10Cert3558_real_primal_bound (x : Fin lpqOrder10Cert3558.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3558 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3558 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3558 lpqOrder10Cert3558_valid x h

def lpqOrder10Cert3559 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10411,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 6, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3559_valid : lpqSparseCertificateCheck lpqOrder10Cert3559 = true := by
  decide +kernel

theorem lpqOrder10Cert3559_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3559 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3559_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3559.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3559 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3559 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3559 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3559 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3559 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3559 lpqOrder10Cert3559_semantic_valid) s

theorem lpqOrder10Cert3559_real_primal_bound (x : Fin lpqOrder10Cert3559.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3559 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3559 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3559 lpqOrder10Cert3559_valid x h

def lpqOrder10Cert3560 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10412,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 7, 8, 7, 1, 2, 1, 1, 1, 7, 7, 2, 6, 7, 0, 2, 2, 2, 3, 8, 8, 6, 3, 9, 0, 3, 2, 3, 3, 7, 7, 7, 9, 4, 0, 2, 4, 0, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 3, 7, 7, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 7, 0, 2, 0, 8, 0, 9, 9, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3560_valid : lpqSparseCertificateCheck lpqOrder10Cert3560 = true := by
  decide +kernel

theorem lpqOrder10Cert3560_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3560 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3560_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3560.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3560 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3560 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3560 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3560 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3560 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3560 lpqOrder10Cert3560_semantic_valid) s

theorem lpqOrder10Cert3560_real_primal_bound (x : Fin lpqOrder10Cert3560.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3560 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3560 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3560 lpqOrder10Cert3560_valid x h

def lpqOrder10Cert3561 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10413,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 7, 6, 3, 9, 0, 3, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 6, 8, 0, 0, 1, 8, 0, 9, 9, 6, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3561_valid : lpqSparseCertificateCheck lpqOrder10Cert3561 = true := by
  decide +kernel

theorem lpqOrder10Cert3561_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3561 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3561_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3561.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3561 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3561 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3561 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3561 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3561 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3561 lpqOrder10Cert3561_semantic_valid) s

theorem lpqOrder10Cert3561_real_primal_bound (x : Fin lpqOrder10Cert3561.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3561 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3561 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3561 lpqOrder10Cert3561_valid x h

def lpqOrder10Cert3562 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10414,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 9, 0, 3, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 6, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3562_valid : lpqSparseCertificateCheck lpqOrder10Cert3562 = true := by
  decide +kernel

theorem lpqOrder10Cert3562_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3562 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3562_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3562.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3562 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3562 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3562 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3562 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3562 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3562 lpqOrder10Cert3562_semantic_valid) s

theorem lpqOrder10Cert3562_real_primal_bound (x : Fin lpqOrder10Cert3562.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3562 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3562 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3562 lpqOrder10Cert3562_valid x h

def lpqOrder10Cert3563 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10416,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 0, 5, 1, 7, 9, 7, 1, 2, 1, 1, 1, 7, 7, 2, 6, 7, 0, 2, 2, 2, 3, 9, 9, 6, 3, 9, 0, 3, 2, 2, 3, 7, 7, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 3, 7, 7, 7, 9, 7, 0, 2, 7, 0, 0, 8, 8, 8, 9, 8, 0, 2, 0, 8, 0, 9, 9, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3563_valid : lpqSparseCertificateCheck lpqOrder10Cert3563 = true := by
  decide +kernel

theorem lpqOrder10Cert3563_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3563 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3563_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3563.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3563 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3563 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3563 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3563 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3563 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3563 lpqOrder10Cert3563_semantic_valid) s

theorem lpqOrder10Cert3563_real_primal_bound (x : Fin lpqOrder10Cert3563.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3563 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3563 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3563 lpqOrder10Cert3563_valid x h

def lpqOrder10Cert3564 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10417,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 9, 1, 0, 1, 0, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 9, 1, 2, 7, 2, 1, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3564_valid : lpqSparseCertificateCheck lpqOrder10Cert3564 = true := by
  decide +kernel

theorem lpqOrder10Cert3564_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3564 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3564_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3564.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3564 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3564 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3564 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3564 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3564 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3564 lpqOrder10Cert3564_semantic_valid) s

theorem lpqOrder10Cert3564_real_primal_bound (x : Fin lpqOrder10Cert3564.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3564 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3564 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3564 lpqOrder10Cert3564_valid x h

def lpqOrder10Cert3565 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10419,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3565_valid : lpqSparseCertificateCheck lpqOrder10Cert3565 = true := by
  decide +kernel

theorem lpqOrder10Cert3565_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3565 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3565_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3565.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3565 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3565 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3565 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3565 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3565 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3565 lpqOrder10Cert3565_semantic_valid) s

theorem lpqOrder10Cert3565_real_primal_bound (x : Fin lpqOrder10Cert3565.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3565 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3565 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3565 lpqOrder10Cert3565_valid x h

def lpqOrder10Cert3566 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10423,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 0, 0, 0, 0, 0, 6, 1, 6, 6, 8, 0, 1, 1, 1, 1, 6, 6, 2, 6, 8, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 6, 8, 5, 0, 0, 0, 0, 6, 6, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 6, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3566_valid : lpqSparseCertificateCheck lpqOrder10Cert3566 = true := by
  decide +kernel

theorem lpqOrder10Cert3566_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3566 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3566_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3566.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3566 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3566 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3566 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3566 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3566 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3566 lpqOrder10Cert3566_semantic_valid) s

theorem lpqOrder10Cert3566_real_primal_bound (x : Fin lpqOrder10Cert3566.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3566 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3566 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3566 lpqOrder10Cert3566_valid x h

def lpqOrder10Cert3567 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10424,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3567_valid : lpqSparseCertificateCheck lpqOrder10Cert3567 = true := by
  decide +kernel

theorem lpqOrder10Cert3567_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3567 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3567_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3567.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3567 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3567 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3567 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3567 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3567 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3567 lpqOrder10Cert3567_semantic_valid) s

theorem lpqOrder10Cert3567_real_primal_bound (x : Fin lpqOrder10Cert3567.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3567 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3567 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3567 lpqOrder10Cert3567_valid x h

def lpqOrder10Cert3568 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10425,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 1, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 6, 6, 0, 1, 1, 1, 1, 7, 6, 2, 6, 6, 0, 2, 2, 2, 2, 7, 6, 6, 3, 6, 0, 3, 3, 3, 1, 9, 6, 6, 6, 4, 0, 4, 1, 1, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 6, 6, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3568_valid : lpqSparseCertificateCheck lpqOrder10Cert3568 = true := by
  decide +kernel

theorem lpqOrder10Cert3568_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3568 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3568_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3568.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3568 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3568 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3568 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3568 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3568 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3568 lpqOrder10Cert3568_semantic_valid) s

theorem lpqOrder10Cert3568_real_primal_bound (x : Fin lpqOrder10Cert3568.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3568 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3568 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3568 lpqOrder10Cert3568_valid x h

def lpqOrder10Cert3569 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10426,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3569_valid : lpqSparseCertificateCheck lpqOrder10Cert3569 = true := by
  decide +kernel

theorem lpqOrder10Cert3569_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3569 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3569_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3569.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3569 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3569 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3569 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3569 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3569 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3569 lpqOrder10Cert3569_semantic_valid) s

theorem lpqOrder10Cert3569_real_primal_bound (x : Fin lpqOrder10Cert3569.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3569 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3569 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3569 lpqOrder10Cert3569_valid x h

def lpqOrder10Cert3570 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10427,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 1, 9, 6, 6, 3, 9, 0, 3, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 9, 8, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3570_valid : lpqSparseCertificateCheck lpqOrder10Cert3570 = true := by
  decide +kernel

theorem lpqOrder10Cert3570_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3570 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3570_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3570.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3570 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3570 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3570 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3570 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3570 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3570 lpqOrder10Cert3570_semantic_valid) s

theorem lpqOrder10Cert3570_real_primal_bound (x : Fin lpqOrder10Cert3570.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3570 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3570 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3570 lpqOrder10Cert3570_valid x h

def lpqOrder10Cert3571 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10428,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 2, 5, 1, 6, 8, 8, 1, 1, 0, 1, 2, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 2, 5, 5, 6, 7, 7, 5, 0, 0, 1, 2, 6, 6, 6, 7, 7, 0, 6, 0, 1, 2, 7, 5, 7, 7, 7, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 6, 6, 9, 9, 7, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3571_valid : lpqSparseCertificateCheck lpqOrder10Cert3571 = true := by
  decide +kernel

theorem lpqOrder10Cert3571_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3571 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3571_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3571.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3571 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3571 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3571 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3571 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3571 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3571 lpqOrder10Cert3571_semantic_valid) s

theorem lpqOrder10Cert3571_real_primal_bound (x : Fin lpqOrder10Cert3571.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3571 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3571 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3571 lpqOrder10Cert3571_valid x h

def lpqOrder10Cert3572 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10429,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 7, 6, 3, 8, 0, 3, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 6, 6, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3572_valid : lpqSparseCertificateCheck lpqOrder10Cert3572 = true := by
  decide +kernel

theorem lpqOrder10Cert3572_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3572 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3572_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3572.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3572 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3572 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3572 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3572 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3572 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3572 lpqOrder10Cert3572_semantic_valid) s

theorem lpqOrder10Cert3572_real_primal_bound (x : Fin lpqOrder10Cert3572.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3572 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3572 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3572 lpqOrder10Cert3572_valid x h

def lpqOrder10Cert3573 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10433,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 0, 7, 7, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 7, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 7, 9, 0, 0, 0, 9],
  demands := [(3, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3573_valid : lpqSparseCertificateCheck lpqOrder10Cert3573 = true := by
  decide +kernel

theorem lpqOrder10Cert3573_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3573 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3573_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3573.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3573 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3573 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3573 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3573 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3573 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3573 lpqOrder10Cert3573_semantic_valid) s

theorem lpqOrder10Cert3573_real_primal_bound (x : Fin lpqOrder10Cert3573.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3573 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3573 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3573 lpqOrder10Cert3573_valid x h

def lpqOrder10Cert3574 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10434,
  edges := [(0, 4), (0, 5), (0, 7), (1, 5), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 1, 3, 1, 2, 3, 2, 0, 2, 2, 3, 1, 3, 3, 2, 1, 2, 2, 0, 2, 3, 3, 1, 1, 2, 1, 2, 2, 2, 0, 3, 3, 1, 1, 2, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 4, 1, 1, 3, 3, 2, 0, 2, 2, 1, 2, 3, 3, 1, 1, 2, 2, 0, 2, 1, 2, 1, 3, 1, 1, 2, 2, 2, 0, 3, 2, 2, 2, 2, 2, 1, 1, 1, 3, 0, 3, 3, 1, 1, 1, 4, 2, 2, 2, 3, 0],
  parents := [0, 5, 7, 7, 0, 0, 8, 0, 4, 1, 5, 1, 9, 9, 0, 1, 8, 0, 5, 1, 7, 9, 2, 6, 8, 8, 2, 2, 6, 2, 7, 9, 6, 3, 8, 8, 3, 3, 6, 3, 4, 5, 7, 7, 4, 0, 8, 0, 4, 1, 5, 5, 7, 7, 0, 5, 8, 0, 5, 1, 7, 9, 6, 6, 8, 8, 6, 2, 6, 2, 7, 5, 7, 7, 0, 0, 2, 7, 4, 2, 4, 5, 6, 6, 8, 8, 8, 0, 8, 1, 5, 9, 9, 9, 0, 1, 2, 2, 5, 9],
  demands := [(4, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3574_valid : lpqSparseCertificateCheck lpqOrder10Cert3574 = true := by
  decide +kernel

theorem lpqOrder10Cert3574_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3574 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3574_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3574.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3574 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3574 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3574 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3574 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3574 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3574 lpqOrder10Cert3574_semantic_valid) s

theorem lpqOrder10Cert3574_real_primal_bound (x : Fin lpqOrder10Cert3574.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3574 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3574 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3574 lpqOrder10Cert3574_valid x h

def lpqOrder10Cert3575 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10435,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 1, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 3, 3, 2, 5, 8, 8, 8, 4, 1, 2, 2, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 1, 1, 6, 5, 6, 6, 8, 0, 6, 0, 2, 2, 7, 5, 7, 7, 8, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 5, 9, 9, 8, 9, 1, 2, 2, 1, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3575_valid : lpqSparseCertificateCheck lpqOrder10Cert3575 = true := by
  decide +kernel

theorem lpqOrder10Cert3575_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3575 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3575_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3575.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3575 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3575 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3575 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3575 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3575 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3575 lpqOrder10Cert3575_semantic_valid) s

theorem lpqOrder10Cert3575_real_primal_bound (x : Fin lpqOrder10Cert3575.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3575 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3575 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3575 lpqOrder10Cert3575_valid x h

def lpqOrder10Cert3576 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10436,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 1, 2, 5, 1, 7, 8, 8, 1, 0, 1, 1, 2, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 1, 2, 6, 5, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 7, 6, 8, 0, 0, 7, 1, 2, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3576_valid : lpqSparseCertificateCheck lpqOrder10Cert3576 = true := by
  decide +kernel

theorem lpqOrder10Cert3576_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3576 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3576_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3576.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3576 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3576 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3576 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3576 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3576 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3576 lpqOrder10Cert3576_semantic_valid) s

theorem lpqOrder10Cert3576_real_primal_bound (x : Fin lpqOrder10Cert3576.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3576 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3576 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3576 lpqOrder10Cert3576_valid x h

def lpqOrder10Cert3577 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10437,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 4, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 0, 0, 7, 7, 2, 6, 6, 0, 2, 2, 2, 3, 8, 7, 6, 3, 6, 0, 3, 2, 3, 3, 8, 7, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 3, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(1, 3), (1, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3577_valid : lpqSparseCertificateCheck lpqOrder10Cert3577 = true := by
  decide +kernel

theorem lpqOrder10Cert3577_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3577 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3577_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3577.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3577 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3577 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3577 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3577 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3577 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3577 lpqOrder10Cert3577_semantic_valid) s

theorem lpqOrder10Cert3577_real_primal_bound (x : Fin lpqOrder10Cert3577.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3577 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3577 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3577 lpqOrder10Cert3577_valid x h

def lpqOrder10Cert3578 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10438,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 2, 5, 1, 8, 8, 7, 1, 0, 1, 1, 4, 6, 8, 2, 6, 8, 0, 2, 0, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 8, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 2, 6, 5, 6, 6, 7, 0, 6, 0, 2, 2, 7, 7, 6, 6, 7, 0, 0, 7, 1, 4, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 6, 8, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3578_valid : lpqSparseCertificateCheck lpqOrder10Cert3578 = true := by
  decide +kernel

theorem lpqOrder10Cert3578_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3578 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3578_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3578.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3578 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3578 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3578 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3578 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3578 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3578 lpqOrder10Cert3578_semantic_valid) s

theorem lpqOrder10Cert3578_real_primal_bound (x : Fin lpqOrder10Cert3578.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3578 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3578 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3578 lpqOrder10Cert3578_valid x h

def lpqOrder10Cert3579 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10439,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 2, 5, 1, 8, 8, 7, 1, 0, 1, 1, 4, 6, 8, 2, 6, 8, 0, 2, 0, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 8, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 2, 6, 5, 6, 6, 7, 0, 6, 0, 0, 2, 7, 7, 6, 6, 7, 0, 0, 7, 0, 4, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 8, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3579_valid : lpqSparseCertificateCheck lpqOrder10Cert3579 = true := by
  decide +kernel

theorem lpqOrder10Cert3579_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3579 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3579_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3579.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3579 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3579 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3579 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3579 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3579 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3579 lpqOrder10Cert3579_semantic_valid) s

theorem lpqOrder10Cert3579_real_primal_bound (x : Fin lpqOrder10Cert3579.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3579 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3579 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3579 lpqOrder10Cert3579_valid x h

def lpqOrder10Cert3580 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10443,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 7, 7, 8, 2, 0, 2, 0, 7, 7, 6, 3, 7, 9, 0, 3, 0, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 7, 7, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3580_valid : lpqSparseCertificateCheck lpqOrder10Cert3580 = true := by
  decide +kernel

theorem lpqOrder10Cert3580_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3580 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3580_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3580.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3580 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3580 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3580 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3580 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3580 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3580 lpqOrder10Cert3580_semantic_valid) s

theorem lpqOrder10Cert3580_real_primal_bound (x : Fin lpqOrder10Cert3580.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3580 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3580 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3580 lpqOrder10Cert3580_valid x h

def lpqOrder10Cert3581 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10444,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 3, 3, 0, 9, 8, 8, 8, 4, 1, 2, 2, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 5, 7, 7, 9, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 9, 6, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3581_valid : lpqSparseCertificateCheck lpqOrder10Cert3581 = true := by
  decide +kernel

theorem lpqOrder10Cert3581_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3581 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3581_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3581.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3581 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3581 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3581 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3581 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3581 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3581 lpqOrder10Cert3581_semantic_valid) s

theorem lpqOrder10Cert3581_real_primal_bound (x : Fin lpqOrder10Cert3581.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3581 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3581 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3581 lpqOrder10Cert3581_valid x h

def lpqOrder10Cert3582 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10445,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 0, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 9, 5, 9, 9, 7, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3582_valid : lpqSparseCertificateCheck lpqOrder10Cert3582 = true := by
  decide +kernel

theorem lpqOrder10Cert3582_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3582 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3582_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3582.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3582 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3582 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3582 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3582 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3582 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3582 lpqOrder10Cert3582_semantic_valid) s

theorem lpqOrder10Cert3582_real_primal_bound (x : Fin lpqOrder10Cert3582.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3582 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3582 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3582 lpqOrder10Cert3582_valid x h

def lpqOrder10Cert3583 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10446,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 1, 5, 1, 6, 8, 8, 1, 1, 0, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 1, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 5, 7, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 6, 9, 9, 1, 1, 3, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3583_valid : lpqSparseCertificateCheck lpqOrder10Cert3583 = true := by
  decide +kernel

theorem lpqOrder10Cert3583_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3583 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3583_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3583.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3583 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3583 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3583 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3583 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3583 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3583 lpqOrder10Cert3583_semantic_valid) s

theorem lpqOrder10Cert3583_real_primal_bound (x : Fin lpqOrder10Cert3583.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3583 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3583 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3583 lpqOrder10Cert3583_valid x h

def lpqOrder10Cert3584 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10466,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 1, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 9, 7, 7, 9, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 8, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3584_valid : lpqSparseCertificateCheck lpqOrder10Cert3584 = true := by
  decide +kernel

theorem lpqOrder10Cert3584_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3584 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3584_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3584.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3584 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3584 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3584 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3584 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3584 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3584 lpqOrder10Cert3584_semantic_valid) s

theorem lpqOrder10Cert3584_real_primal_bound (x : Fin lpqOrder10Cert3584.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3584 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3584 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3584 lpqOrder10Cert3584_valid x h

def lpqOrder10Cert3585 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10467,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 9, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 3, 8, 8, 6, 3, 9, 0, 3, 2, 3, 3, 7, 9, 7, 9, 4, 0, 2, 4, 0, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 2, 3, 7, 5, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 7, 0, 2, 0, 8, 0, 9, 9, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3585_valid : lpqSparseCertificateCheck lpqOrder10Cert3585 = true := by
  decide +kernel

theorem lpqOrder10Cert3585_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3585 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3585_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3585.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3585 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3585 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3585 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3585 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3585 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3585 lpqOrder10Cert3585_semantic_valid) s

theorem lpqOrder10Cert3585_real_primal_bound (x : Fin lpqOrder10Cert3585.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3585 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3585 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3585 lpqOrder10Cert3585_valid x h

def lpqOrder10Cert3586 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10468,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 7, 6, 3, 9, 0, 3, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 8, 8, 8, 6, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3586_valid : lpqSparseCertificateCheck lpqOrder10Cert3586 = true := by
  decide +kernel

theorem lpqOrder10Cert3586_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3586 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3586_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3586.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3586 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3586 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3586 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3586 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3586 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3586 lpqOrder10Cert3586_semantic_valid) s

theorem lpqOrder10Cert3586_real_primal_bound (x : Fin lpqOrder10Cert3586.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3586 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3586 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3586 lpqOrder10Cert3586_valid x h

def lpqOrder10Cert3587 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10469,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 0, 5, 1, 8, 9, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 3, 9, 9, 6, 3, 9, 0, 3, 2, 2, 3, 7, 8, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 2, 3, 7, 5, 7, 9, 7, 0, 2, 7, 0, 0, 8, 8, 8, 9, 8, 0, 2, 0, 8, 0, 9, 9, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3587_valid : lpqSparseCertificateCheck lpqOrder10Cert3587 = true := by
  decide +kernel

theorem lpqOrder10Cert3587_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3587 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3587_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3587.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3587 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3587 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3587 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3587 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3587 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3587 lpqOrder10Cert3587_semantic_valid) s

theorem lpqOrder10Cert3587_real_primal_bound (x : Fin lpqOrder10Cert3587.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3587 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3587 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3587 lpqOrder10Cert3587_valid x h

def lpqOrder10Cert3588 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10470,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 6, 9, 0, 0, 2, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3588_valid : lpqSparseCertificateCheck lpqOrder10Cert3588 = true := by
  decide +kernel

theorem lpqOrder10Cert3588_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3588 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3588_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3588.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3588 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3588 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3588 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3588 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3588 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3588 lpqOrder10Cert3588_semantic_valid) s

theorem lpqOrder10Cert3588_real_primal_bound (x : Fin lpqOrder10Cert3588.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3588 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3588 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3588 lpqOrder10Cert3588_valid x h

def lpqOrder10Cert3589 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10472,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 6, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3589_valid : lpqSparseCertificateCheck lpqOrder10Cert3589 = true := by
  decide +kernel

theorem lpqOrder10Cert3589_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3589 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3589_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3589.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3589 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3589 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3589 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3589 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3589 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3589 lpqOrder10Cert3589_semantic_valid) s

theorem lpqOrder10Cert3589_real_primal_bound (x : Fin lpqOrder10Cert3589.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3589 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3589 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3589 lpqOrder10Cert3589_valid x h

def lpqOrder10Cert3590 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10473,
  edges := [(0, 4), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 2, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 3, 3, 0],
  parents := [0, 8, 7, 7, 0, 9, 9, 0, 0, 4, 8, 1, 5, 6, 9, 1, 1, 2, 1, 5, 7, 5, 2, 7, 9, 2, 1, 2, 2, 5, 7, 6, 7, 3, 9, 1, 3, 3, 1, 6, 4, 8, 7, 7, 4, 9, 9, 0, 0, 4, 8, 5, 5, 6, 9, 5, 1, 2, 1, 5, 8, 6, 5, 6, 9, 1, 6, 3, 1, 6, 7, 8, 7, 7, 0, 2, 3, 7, 0, 4, 8, 8, 8, 7, 0, 1, 1, 0, 8, 4, 4, 5, 5, 6, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3590_valid : lpqSparseCertificateCheck lpqOrder10Cert3590 = true := by
  decide +kernel

theorem lpqOrder10Cert3590_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3590 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3590_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3590.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3590 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3590 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3590 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3590 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3590 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3590 lpqOrder10Cert3590_semantic_valid) s

theorem lpqOrder10Cert3590_real_primal_bound (x : Fin lpqOrder10Cert3590.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3590 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3590 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3590 lpqOrder10Cert3590_valid x h

def lpqOrder10Cert3591 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10474,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 1, 5, 1, 7, 7, 9, 1, 0, 1, 0, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 2, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 1, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 9, 1, 2, 7, 2, 1, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 5, 9, 9, 7, 9, 1, 2, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3591_valid : lpqSparseCertificateCheck lpqOrder10Cert3591 = true := by
  decide +kernel

theorem lpqOrder10Cert3591_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3591 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3591_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3591.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3591 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3591 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3591 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3591 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3591 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3591 lpqOrder10Cert3591_semantic_valid) s

theorem lpqOrder10Cert3591_real_primal_bound (x : Fin lpqOrder10Cert3591.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3591 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3591 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3591 lpqOrder10Cert3591_valid x h

def lpqOrder10Cert3592 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10475,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 2, 5, 1, 7, 7, 8, 1, 0, 1, 1, 2, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 9, 0, 3, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 2, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 8, 1, 2, 7, 1, 2, 8, 8, 8, 6, 8, 0, 0, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3592_valid : lpqSparseCertificateCheck lpqOrder10Cert3592 = true := by
  decide +kernel

theorem lpqOrder10Cert3592_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3592 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3592_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3592.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3592 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3592 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3592 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3592 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3592 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3592 lpqOrder10Cert3592_semantic_valid) s

theorem lpqOrder10Cert3592_real_primal_bound (x : Fin lpqOrder10Cert3592.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3592 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3592 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3592 lpqOrder10Cert3592_valid x h

def lpqOrder10Cert3593 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10476,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 2, 5, 1, 8, 8, 8, 1, 0, 0, 1, 2, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 2, 6, 5, 6, 6, 7, 0, 6, 0, 2, 2, 7, 5, 7, 6, 7, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 2, 2, 8, 2, 6, 8, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3593_valid : lpqSparseCertificateCheck lpqOrder10Cert3593 = true := by
  decide +kernel

theorem lpqOrder10Cert3593_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3593 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3593_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3593.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3593 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3593 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3593 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3593 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3593 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3593 lpqOrder10Cert3593_semantic_valid) s

theorem lpqOrder10Cert3593_real_primal_bound (x : Fin lpqOrder10Cert3593.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3593 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3593 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3593 lpqOrder10Cert3593_valid x h

def lpqOrder10Cert3594 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10477,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 3, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 1, 6, 5, 6, 6, 7, 0, 6, 0, 2, 3, 7, 5, 7, 6, 7, 0, 0, 7, 2, 4, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 5, 9, 8, 9, 9, 1, 3, 4, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3594_valid : lpqSparseCertificateCheck lpqOrder10Cert3594 = true := by
  decide +kernel

theorem lpqOrder10Cert3594_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3594 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3594_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3594.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3594 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3594 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3594 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3594 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3594 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3594 lpqOrder10Cert3594_semantic_valid) s

theorem lpqOrder10Cert3594_real_primal_bound (x : Fin lpqOrder10Cert3594.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3594 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3594 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3594 lpqOrder10Cert3594_valid x h

def lpqOrder10Cert3595 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10478,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 3, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 1, 6, 5, 6, 6, 7, 0, 6, 0, 0, 3, 7, 5, 7, 6, 7, 0, 0, 7, 0, 4, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 8, 9, 9, 1, 3, 4, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3595_valid : lpqSparseCertificateCheck lpqOrder10Cert3595 = true := by
  decide +kernel

theorem lpqOrder10Cert3595_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3595 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3595_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3595.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3595 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3595 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3595 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3595 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3595 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3595 lpqOrder10Cert3595_semantic_valid) s

theorem lpqOrder10Cert3595_real_primal_bound (x : Fin lpqOrder10Cert3595.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3595 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3595 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3595 lpqOrder10Cert3595_valid x h

def lpqOrder10Cert3596 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10480,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 7, 9, 9, 2, 0, 0, 2, 7, 7, 6, 3, 7, 8, 0, 3, 3, 0, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3596_valid : lpqSparseCertificateCheck lpqOrder10Cert3596 = true := by
  decide +kernel

theorem lpqOrder10Cert3596_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3596 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3596_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3596.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3596 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3596 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3596 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3596 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3596 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3596 lpqOrder10Cert3596_semantic_valid) s

theorem lpqOrder10Cert3596_real_primal_bound (x : Fin lpqOrder10Cert3596.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3596 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3596 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3596 lpqOrder10Cert3596_valid x h

def lpqOrder10Cert3597 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10481,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 1, 5, 1, 8, 9, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 2, 7, 9, 6, 3, 9, 1, 3, 2, 2, 3, 7, 8, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 1, 7, 8, 6, 6, 7, 0, 6, 2, 2, 2, 7, 5, 7, 6, 7, 0, 2, 7, 0, 2, 8, 8, 8, 9, 8, 0, 2, 0, 8, 1, 5, 9, 9, 9, 9, 1, 2, 2, 1, 9],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3597_valid : lpqSparseCertificateCheck lpqOrder10Cert3597 = true := by
  decide +kernel

theorem lpqOrder10Cert3597_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3597 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3597_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3597.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3597 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3597 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3597 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3597 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3597 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3597 lpqOrder10Cert3597_semantic_valid) s

theorem lpqOrder10Cert3597_real_primal_bound (x : Fin lpqOrder10Cert3597.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3597 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3597 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3597 lpqOrder10Cert3597_valid x h

def lpqOrder10Cert3598 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10482,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 4, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 8, 7, 8, 1, 2, 0, 1, 0, 7, 8, 2, 6, 6, 0, 2, 2, 2, 3, 7, 8, 6, 3, 6, 0, 3, 3, 2, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 8, 6, 6, 6, 0, 6, 2, 2, 3, 7, 5, 7, 7, 8, 0, 2, 7, 0, 0, 8, 8, 8, 7, 8, 0, 2, 0, 8, 0, 9, 5, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3598_valid : lpqSparseCertificateCheck lpqOrder10Cert3598 = true := by
  decide +kernel

theorem lpqOrder10Cert3598_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3598 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3598_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3598.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3598 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3598 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3598 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3598 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3598 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3598 lpqOrder10Cert3598_semantic_valid) s

theorem lpqOrder10Cert3598_real_primal_bound (x : Fin lpqOrder10Cert3598.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3598 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3598 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3598 lpqOrder10Cert3598_valid x h

def lpqOrder10Cert3599 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10483,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3599_valid : lpqSparseCertificateCheck lpqOrder10Cert3599 = true := by
  decide +kernel

theorem lpqOrder10Cert3599_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3599 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3599_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3599.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3599 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3599 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3599 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3599 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3599 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3599 lpqOrder10Cert3599_semantic_valid) s

theorem lpqOrder10Cert3599_real_primal_bound (x : Fin lpqOrder10Cert3599.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3599 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3599 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3599 lpqOrder10Cert3599_valid x h

end Erdos23
