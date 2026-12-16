module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0576 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1754,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 2, 4, 0, 2, 5, 3, 3, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 1, 3, 1, 8, 9, 9, 8, 4, 9, 0, 1, 1, 4, 8, 9, 9, 8, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 1, 8, 9, 9, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(347, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0576_valid : lpqSparseCertificateCheck lpqOrder10Cert0576 = true := by
  decide +kernel

theorem lpqOrder10Cert0576_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0576 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0576_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0576.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0576 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0576 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0576 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0576 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0576 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0576 lpqOrder10Cert0576_semantic_valid) s

theorem lpqOrder10Cert0576_real_primal_bound (x : Fin lpqOrder10Cert0576.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0576 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0576 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0576 lpqOrder10Cert0576_valid x h

def lpqOrder10Cert0577 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1755,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 5, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 9, 8, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 9, 0, 1, 3, 3, 8, 8, 7, 8, 4, 9, 0, 1, 4, 1, 8, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 7, 8, 8, 9, 0, 1, 8, 1, 8, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 5), (2, 4), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0577_valid : lpqSparseCertificateCheck lpqOrder10Cert0577 = true := by
  decide +kernel

theorem lpqOrder10Cert0577_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0577 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0577_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0577.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0577 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0577 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0577 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0577 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0577 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0577 lpqOrder10Cert0577_semantic_valid) s

theorem lpqOrder10Cert0577_real_primal_bound (x : Fin lpqOrder10Cert0577.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0577 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0577 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0577 lpqOrder10Cert0577_valid x h

def lpqOrder10Cert0578 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1757,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 8, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 8, 8, 9, 0, 2, 2, 2, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 1, 9, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 9, 9, 9, 8, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0578_valid : lpqSparseCertificateCheck lpqOrder10Cert0578 = true := by
  decide +kernel

theorem lpqOrder10Cert0578_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0578 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0578_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0578.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0578 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0578 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0578 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0578 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0578 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0578 lpqOrder10Cert0578_semantic_valid) s

theorem lpqOrder10Cert0578_real_primal_bound (x : Fin lpqOrder10Cert0578.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0578 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0578 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0578 lpqOrder10Cert0578_valid x h

def lpqOrder10Cert0579 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1758,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 4, 5, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 8, 8, 9, 0, 2, 2, 1, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 9, 7, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0579_valid : lpqSparseCertificateCheck lpqOrder10Cert0579 = true := by
  decide +kernel

theorem lpqOrder10Cert0579_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0579 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0579_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0579.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0579 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0579 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0579 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0579 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0579 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0579 lpqOrder10Cert0579_semantic_valid) s

theorem lpqOrder10Cert0579_real_primal_bound (x : Fin lpqOrder10Cert0579.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0579 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0579 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0579 lpqOrder10Cert0579_valid x h

def lpqOrder10Cert0580 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1760,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 8, 8, 9, 0, 2, 2, 2, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0580_valid : lpqSparseCertificateCheck lpqOrder10Cert0580 = true := by
  decide +kernel

theorem lpqOrder10Cert0580_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0580 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0580_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0580.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0580 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0580 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0580 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0580 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0580 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0580 lpqOrder10Cert0580_semantic_valid) s

theorem lpqOrder10Cert0580_real_primal_bound (x : Fin lpqOrder10Cert0580.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0580 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0580 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0580 lpqOrder10Cert0580_valid x h

def lpqOrder10Cert0581 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1763,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 1, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 0, 9, 9, 9, 9, 8, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 8, 9, 0, 1, 0, 9],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0581_valid : lpqSparseCertificateCheck lpqOrder10Cert0581 = true := by
  decide +kernel

theorem lpqOrder10Cert0581_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0581 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0581_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0581.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0581 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0581 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0581 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0581 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0581 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0581 lpqOrder10Cert0581_semantic_valid) s

theorem lpqOrder10Cert0581_real_primal_bound (x : Fin lpqOrder10Cert0581.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0581 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0581 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0581 lpqOrder10Cert0581_valid x h

def lpqOrder10Cert0582 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1764,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 1, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0582_valid : lpqSparseCertificateCheck lpqOrder10Cert0582 = true := by
  decide +kernel

theorem lpqOrder10Cert0582_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0582 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0582_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0582.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0582 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0582 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0582 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0582 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0582 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0582 lpqOrder10Cert0582_semantic_valid) s

theorem lpqOrder10Cert0582_real_primal_bound (x : Fin lpqOrder10Cert0582.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0582 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0582 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0582 lpqOrder10Cert0582_valid x h

def lpqOrder10Cert0583 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1769,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 4, 2, 0, 4, 6, 6, 5, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 4, 4, 6, 2, 0, 2, 5, 5, 3, 1, 4, 4, 6, 2, 2, 0, 5, 5, 3, 1, 1, 3, 5, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 5, 5, 4, 0, 2, 4, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 3, 8, 1, 7, 8, 9, 9, 0, 1, 1, 3, 8, 7, 2, 8, 9, 9, 0, 2, 1, 3, 8, 8, 7, 3, 9, 9, 0, 1, 3, 3, 8, 8, 7, 9, 4, 9, 0, 1, 3, 4, 8, 8, 7, 9, 9, 5, 0, 1, 3, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 3, 8, 7, 7, 8, 9, 9, 0, 7, 1, 3, 8, 8, 7, 8, 9, 9, 0, 1, 8, 3, 8, 8, 7, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 2), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(66, ((24 : ℚ) / (1 : ℚ))), (67, ((1 : ℚ) / (2 : ℚ))), (284, ((49 : ℚ) / (2 : ℚ))), (479, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0583_valid : lpqSparseCertificateCheck lpqOrder10Cert0583 = true := by
  decide +kernel

theorem lpqOrder10Cert0583_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0583 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0583_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0583.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0583 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0583 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0583 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0583 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0583 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0583 lpqOrder10Cert0583_semantic_valid) s

theorem lpqOrder10Cert0583_real_primal_bound (x : Fin lpqOrder10Cert0583.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0583 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0583 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0583 lpqOrder10Cert0583_valid x h

def lpqOrder10Cert0584 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1771,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 2, 5, 5, 3, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 5, 5, 4, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 3, 8, 1, 7, 8, 9, 9, 0, 1, 1, 3, 8, 7, 2, 8, 9, 9, 0, 2, 2, 3, 8, 8, 8, 3, 9, 9, 0, 1, 3, 3, 8, 8, 8, 9, 4, 9, 0, 1, 3, 4, 8, 8, 8, 9, 9, 5, 0, 1, 3, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 3, 8, 7, 7, 8, 9, 9, 0, 7, 1, 3, 8, 8, 8, 8, 9, 9, 0, 1, 8, 3, 8, 8, 8, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0584_valid : lpqSparseCertificateCheck lpqOrder10Cert0584 = true := by
  decide +kernel

theorem lpqOrder10Cert0584_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0584 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0584_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0584.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0584 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0584 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0584 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0584 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0584 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0584 lpqOrder10Cert0584_semantic_valid) s

theorem lpqOrder10Cert0584_real_primal_bound (x : Fin lpqOrder10Cert0584.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0584 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0584 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0584 lpqOrder10Cert0584_valid x h

def lpqOrder10Cert0585 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1774,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 4, 2, 0, 4, 4, 6, 5, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 4, 6, 2, 2, 0, 5, 5, 3, 1, 1, 3, 5, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 5, 4, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 3, 8, 1, 7, 8, 8, 9, 0, 1, 1, 3, 8, 7, 2, 8, 8, 9, 0, 2, 1, 3, 8, 8, 7, 3, 8, 9, 0, 1, 3, 3, 8, 8, 7, 8, 4, 9, 0, 1, 4, 4, 8, 8, 7, 9, 9, 5, 0, 1, 3, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 3, 8, 7, 7, 8, 8, 9, 0, 7, 1, 3, 8, 8, 7, 8, 8, 9, 0, 1, 8, 3, 8, 8, 7, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 2), (0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (413, ((24 : ℚ) / (1 : ℚ))), (479, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0585_valid : lpqSparseCertificateCheck lpqOrder10Cert0585 = true := by
  decide +kernel

theorem lpqOrder10Cert0585_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0585 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0585_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0585.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0585 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0585 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0585 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0585 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0585 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0585 lpqOrder10Cert0585_semantic_valid) s

theorem lpqOrder10Cert0585_real_primal_bound (x : Fin lpqOrder10Cert0585.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0585 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0585 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0585 lpqOrder10Cert0585_valid x h

def lpqOrder10Cert0586 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1776,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 5, 4, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 3, 8, 1, 7, 8, 8, 9, 0, 1, 1, 3, 8, 7, 2, 8, 8, 9, 0, 2, 2, 3, 8, 8, 8, 3, 8, 9, 0, 1, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 8, 8, 8, 9, 9, 5, 0, 1, 3, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 3, 8, 7, 7, 8, 8, 9, 0, 7, 1, 3, 8, 8, 8, 8, 8, 9, 0, 1, 8, 3, 8, 8, 8, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0586_valid : lpqSparseCertificateCheck lpqOrder10Cert0586 = true := by
  decide +kernel

theorem lpqOrder10Cert0586_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0586 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0586_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0586.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0586 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0586 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0586 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0586 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0586 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0586 lpqOrder10Cert0586_semantic_valid) s

theorem lpqOrder10Cert0586_real_primal_bound (x : Fin lpqOrder10Cert0586.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0586 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0586 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0586 lpqOrder10Cert0586_valid x h

def lpqOrder10Cert0587 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1780,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 4, 2, 0, 4, 4, 4, 5, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 4, 2, 3, 3, 5, 1, 1, 1, 4, 4, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 9, 0, 1, 3, 0, 9, 1, 7, 9, 9, 9, 0, 1, 3, 1, 9, 7, 2, 9, 9, 9, 0, 2, 3, 1, 9, 9, 7, 3, 8, 8, 0, 1, 3, 3, 9, 9, 7, 8, 4, 8, 0, 1, 4, 4, 9, 9, 7, 8, 8, 5, 0, 1, 5, 5, 6, 9, 7, 9, 9, 9, 6, 1, 3, 0, 9, 7, 7, 9, 9, 9, 0, 7, 3, 1, 9, 9, 7, 8, 8, 8, 0, 1, 8, 3, 9, 9, 7, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0587_valid : lpqSparseCertificateCheck lpqOrder10Cert0587 = true := by
  decide +kernel

theorem lpqOrder10Cert0587_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0587 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0587_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0587.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0587 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0587 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0587 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0587 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0587 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0587 lpqOrder10Cert0587_semantic_valid) s

theorem lpqOrder10Cert0587_real_primal_bound (x : Fin lpqOrder10Cert0587.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0587 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0587 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0587 lpqOrder10Cert0587_valid x h

def lpqOrder10Cert0588 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1782,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 4, 2, 3, 3, 3, 1, 1, 1, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 3, 0, 9, 1, 7, 9, 9, 9, 0, 1, 3, 1, 9, 7, 2, 9, 9, 9, 0, 2, 3, 2, 9, 9, 9, 3, 8, 8, 0, 1, 3, 3, 9, 9, 9, 8, 4, 8, 0, 1, 4, 4, 9, 9, 9, 8, 8, 5, 0, 1, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 3, 0, 9, 7, 7, 9, 9, 9, 0, 7, 3, 1, 9, 9, 9, 8, 8, 8, 0, 1, 8, 3, 9, 9, 9, 9, 9, 9, 0, 1, 3, 9],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0588_valid : lpqSparseCertificateCheck lpqOrder10Cert0588 = true := by
  decide +kernel

theorem lpqOrder10Cert0588_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0588 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0588_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0588.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0588 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0588 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0588 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0588 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0588 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0588 lpqOrder10Cert0588_semantic_valid) s

theorem lpqOrder10Cert0588_real_primal_bound (x : Fin lpqOrder10Cert0588.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0588 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0588 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0588 lpqOrder10Cert0588_valid x h

def lpqOrder10Cert0589 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1783,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 5, 5, 5, 3, 1, 4, 4, 2, 2, 0, 5, 5, 5, 3, 1, 4, 3, 3, 5, 5, 0, 2, 4, 2, 4, 1, 3, 3, 5, 5, 2, 0, 4, 2, 4, 1, 1, 3, 5, 5, 4, 4, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 4, 2, 0, 3, 2, 2, 4, 4, 1, 1, 3, 1, 3, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 7, 7, 1, 8, 8, 9, 9, 0, 1, 1, 7, 7, 8, 2, 8, 9, 9, 0, 1, 2, 7, 7, 8, 8, 3, 9, 9, 0, 1, 3, 7, 7, 7, 8, 8, 4, 9, 0, 9, 1, 4, 7, 7, 8, 8, 9, 5, 0, 9, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 7, 7, 7, 8, 8, 9, 9, 0, 7, 1, 7, 7, 8, 8, 8, 9, 9, 0, 1, 8, 7, 7, 7, 8, 8, 9, 9, 0, 9, 1, 9],
  demands := [(0, 2), (0, 3), (2, 9), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0589_valid : lpqSparseCertificateCheck lpqOrder10Cert0589 = true := by
  decide +kernel

theorem lpqOrder10Cert0589_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0589 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0589_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0589.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0589 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0589 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0589 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0589 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0589 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0589 lpqOrder10Cert0589_semantic_valid) s

theorem lpqOrder10Cert0589_real_primal_bound (x : Fin lpqOrder10Cert0589.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0589 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0589 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0589 lpqOrder10Cert0589_valid x h

def lpqOrder10Cert0590 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1784,
  edges := [(0, 6), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 4, 1, 2, 3, 1, 3, 0, 2, 3, 3, 5, 4, 1, 4, 2, 3, 2, 0, 3, 3, 5, 4, 1, 4, 2, 2, 3, 3, 0, 2, 2, 3, 2, 1, 1, 2, 3, 3, 2, 0, 2, 3, 2, 1, 1, 4, 5, 5, 2, 2, 0, 5, 4, 1, 3, 1, 4, 4, 3, 3, 5, 0, 3, 4, 2, 2, 1, 1, 2, 2, 4, 3, 0, 3, 1, 3, 4, 4, 1, 1, 1, 4, 3, 0, 2, 1, 2, 2, 1, 1, 3, 2, 1, 2, 0],
  parents := [0, 7, 7, 9, 9, 8, 0, 9, 3, 0, 9, 1, 7, 9, 9, 8, 0, 1, 3, 7, 9, 7, 2, 9, 9, 8, 0, 2, 3, 7, 9, 7, 7, 3, 8, 8, 0, 9, 3, 3, 9, 7, 7, 8, 4, 8, 0, 9, 4, 4, 9, 7, 7, 8, 8, 5, 0, 9, 5, 3, 6, 7, 7, 9, 9, 8, 6, 9, 3, 0, 9, 7, 7, 9, 9, 8, 0, 7, 3, 7, 9, 7, 7, 8, 8, 8, 0, 9, 8, 3, 9, 7, 7, 9, 9, 8, 0, 9, 3, 9],
  demands := [(0, 5), (1, 6), (1, 8), (2, 6), (2, 8), (5, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0590_valid : lpqSparseCertificateCheck lpqOrder10Cert0590 = true := by
  decide +kernel

theorem lpqOrder10Cert0590_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0590 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0590_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0590.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0590 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0590 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0590 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0590 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0590 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0590 lpqOrder10Cert0590_semantic_valid) s

theorem lpqOrder10Cert0590_real_primal_bound (x : Fin lpqOrder10Cert0590.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0590 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0590 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0590 lpqOrder10Cert0590_valid x h

def lpqOrder10Cert0591 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1786,
  edges := [(0, 6), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 2, 3, 1, 3, 0, 2, 3, 3, 3, 4, 1, 4, 2, 3, 2, 0, 3, 3, 3, 4, 1, 4, 2, 2, 3, 3, 0, 2, 2, 3, 2, 1, 1, 2, 3, 3, 2, 0, 2, 3, 2, 1, 1, 2, 3, 3, 2, 2, 0, 3, 2, 1, 1, 1, 4, 4, 3, 3, 3, 0, 3, 4, 2, 2, 1, 1, 2, 2, 2, 3, 0, 3, 1, 3, 4, 4, 1, 1, 1, 4, 3, 0, 2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 0, 9, 3, 0, 9, 1, 7, 9, 9, 9, 0, 1, 3, 7, 9, 7, 2, 9, 9, 9, 0, 2, 3, 7, 9, 7, 7, 3, 8, 8, 0, 9, 3, 3, 9, 7, 7, 8, 4, 8, 0, 9, 4, 4, 9, 7, 7, 8, 8, 5, 0, 9, 5, 5, 6, 7, 7, 9, 9, 9, 6, 9, 3, 0, 9, 7, 7, 9, 9, 9, 0, 7, 3, 7, 9, 7, 7, 8, 8, 8, 0, 9, 8, 3, 9, 7, 7, 9, 9, 9, 0, 9, 3, 9],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0591_valid : lpqSparseCertificateCheck lpqOrder10Cert0591 = true := by
  decide +kernel

theorem lpqOrder10Cert0591_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0591 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0591_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0591.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0591 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0591 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0591 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0591 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0591 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0591 lpqOrder10Cert0591_semantic_valid) s

theorem lpqOrder10Cert0591_real_primal_bound (x : Fin lpqOrder10Cert0591.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0591 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0591 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0591 lpqOrder10Cert0591_valid x h

def lpqOrder10Cert0592 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1787,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 2, 4, 4, 2, 1, 3, 3, 3, 2, 0, 2, 4, 4, 2, 1, 3, 3, 3, 2, 2, 0, 4, 4, 2, 1, 1, 3, 3, 4, 4, 4, 0, 4, 2, 3, 3, 1, 1, 4, 4, 4, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 3, 3, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 8, 8, 1, 7, 9, 9, 9, 0, 1, 1, 8, 8, 7, 2, 9, 9, 9, 0, 2, 2, 8, 8, 8, 8, 3, 9, 9, 0, 1, 9, 3, 8, 8, 8, 9, 4, 9, 0, 1, 9, 4, 8, 8, 8, 9, 9, 5, 0, 1, 9, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 8, 8, 7, 7, 9, 9, 9, 0, 7, 1, 8, 8, 8, 8, 9, 9, 9, 0, 1, 8, 8, 8, 8, 8, 9, 9, 9, 0, 1, 9, 9],
  demands := [(3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0592_valid : lpqSparseCertificateCheck lpqOrder10Cert0592 = true := by
  decide +kernel

theorem lpqOrder10Cert0592_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0592 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0592_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0592.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0592 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0592 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0592 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0592 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0592 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0592 lpqOrder10Cert0592_semantic_valid) s

theorem lpqOrder10Cert0592_real_primal_bound (x : Fin lpqOrder10Cert0592.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0592 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0592 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0592 lpqOrder10Cert0592_valid x h

def lpqOrder10Cert0593 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1788,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 5, 3, 1, 2, 4, 4, 2, 2, 0, 3, 5, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 5, 5, 4, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 0, 8, 7, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 1, 3, 3, 9, 8, 8, 9, 4, 9, 0, 1, 0, 4, 9, 8, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 0, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 8, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0593_valid : lpqSparseCertificateCheck lpqOrder10Cert0593 = true := by
  decide +kernel

theorem lpqOrder10Cert0593_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0593 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0593_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0593.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0593 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0593 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0593 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0593 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0593 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0593 lpqOrder10Cert0593_semantic_valid) s

theorem lpqOrder10Cert0593_real_primal_bound (x : Fin lpqOrder10Cert0593.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0593 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0593 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0593 lpqOrder10Cert0593_valid x h

def lpqOrder10Cert0594 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1789,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 4, 2, 0, 4, 4, 6, 5, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 6, 2, 2, 0, 3, 5, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 5, 4, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 5, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 0, 8, 7, 2, 8, 8, 9, 0, 2, 1, 0, 8, 8, 7, 3, 8, 9, 0, 1, 3, 3, 8, 8, 7, 8, 4, 9, 0, 1, 4, 4, 9, 8, 7, 9, 9, 5, 0, 1, 0, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 0, 8, 8, 7, 8, 8, 9, 0, 1, 8, 0, 9, 8, 7, 9, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0594_valid : lpqSparseCertificateCheck lpqOrder10Cert0594 = true := by
  decide +kernel

theorem lpqOrder10Cert0594_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0594 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0594_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0594.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0594 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0594 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0594 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0594 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0594 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0594 lpqOrder10Cert0594_semantic_valid) s

theorem lpqOrder10Cert0594_real_primal_bound (x : Fin lpqOrder10Cert0594.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0594 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0594 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0594 lpqOrder10Cert0594_valid x h

def lpqOrder10Cert0595 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1790,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 2, 1, 5, 3, 1, 4, 0, 2, 2, 2, 4, 5, 1, 1, 3, 4, 2, 0, 2, 2, 4, 5, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 5, 3, 1, 1, 5, 5, 3, 3, 3, 0, 6, 4, 2, 5, 1, 1, 3, 3, 5, 6, 0, 2, 4, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 3, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 3, 9, 7, 2, 8, 8, 9, 0, 2, 2, 3, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 8, 8, 9, 9, 5, 0, 1, 3, 5, 6, 8, 8, 9, 9, 9, 6, 1, 3, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 3, 9, 8, 8, 8, 8, 9, 0, 1, 8, 3, 9, 8, 8, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (1, 5), (2, 5), (6, 7), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0595_valid : lpqSparseCertificateCheck lpqOrder10Cert0595 = true := by
  decide +kernel

theorem lpqOrder10Cert0595_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0595 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0595_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0595.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0595 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0595 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0595 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0595 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0595 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0595 lpqOrder10Cert0595_semantic_valid) s

theorem lpqOrder10Cert0595_real_primal_bound (x : Fin lpqOrder10Cert0595.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0595 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0595 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0595 lpqOrder10Cert0595_valid x h

def lpqOrder10Cert0596 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1791,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 5, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 5, 4, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 0, 8, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 1, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 8, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 0, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 8, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(1, 5), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0596_valid : lpqSparseCertificateCheck lpqOrder10Cert0596 = true := by
  decide +kernel

theorem lpqOrder10Cert0596_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0596 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0596_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0596.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0596 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0596 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0596 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0596 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0596 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0596 lpqOrder10Cert0596_semantic_valid) s

theorem lpqOrder10Cert0596_real_primal_bound (x : Fin lpqOrder10Cert0596.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0596 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0596 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0596 lpqOrder10Cert0596_valid x h

def lpqOrder10Cert0597 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1793,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 4, 2, 0, 4, 4, 4, 5, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 4, 2, 1, 3, 5, 1, 1, 1, 2, 4, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 8, 0, 1, 0, 0, 9, 1, 7, 9, 9, 9, 0, 1, 0, 1, 9, 7, 2, 9, 9, 9, 0, 2, 0, 1, 8, 9, 7, 3, 8, 8, 0, 1, 3, 3, 8, 9, 7, 8, 4, 8, 0, 1, 4, 4, 8, 9, 7, 8, 8, 5, 0, 1, 5, 5, 6, 9, 7, 8, 8, 8, 6, 1, 0, 0, 9, 7, 7, 9, 9, 9, 0, 7, 0, 1, 8, 9, 7, 8, 8, 8, 0, 1, 8, 0, 9, 9, 7, 9, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0597_valid : lpqSparseCertificateCheck lpqOrder10Cert0597 = true := by
  decide +kernel

theorem lpqOrder10Cert0597_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0597 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0597_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0597.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0597 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0597 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0597 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0597 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0597 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0597 lpqOrder10Cert0597_semantic_valid) s

theorem lpqOrder10Cert0597_real_primal_bound (x : Fin lpqOrder10Cert0597.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0597 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0597 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0597 lpqOrder10Cert0597_valid x h

def lpqOrder10Cert0598 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1794,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 2, 1, 5, 1, 3, 4, 0, 2, 2, 2, 2, 5, 1, 3, 1, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 5, 5, 3, 3, 3, 0, 6, 2, 4, 5, 1, 1, 3, 3, 3, 6, 0, 4, 2, 1, 3, 3, 1, 1, 1, 2, 4, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 8, 0, 1, 0, 3, 8, 1, 7, 9, 9, 9, 0, 1, 3, 1, 8, 7, 2, 9, 9, 9, 0, 2, 3, 2, 8, 9, 9, 3, 8, 8, 0, 1, 3, 3, 8, 9, 9, 8, 4, 8, 0, 1, 4, 4, 8, 9, 9, 8, 8, 5, 0, 1, 5, 5, 6, 9, 9, 8, 8, 8, 6, 1, 0, 3, 8, 7, 7, 9, 9, 9, 0, 7, 3, 1, 8, 9, 9, 8, 8, 8, 0, 1, 8, 3, 8, 9, 9, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0598_valid : lpqSparseCertificateCheck lpqOrder10Cert0598 = true := by
  decide +kernel

theorem lpqOrder10Cert0598_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0598 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0598_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0598.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0598 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0598 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0598 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0598 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0598 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0598 lpqOrder10Cert0598_semantic_valid) s

theorem lpqOrder10Cert0598_real_primal_bound (x : Fin lpqOrder10Cert0598.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0598 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0598 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0598 lpqOrder10Cert0598_valid x h

def lpqOrder10Cert0599 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1795,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 4, 2, 1, 3, 3, 1, 1, 1, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 8, 0, 1, 0, 0, 9, 1, 7, 9, 9, 9, 0, 1, 0, 1, 9, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 1, 3, 3, 8, 9, 9, 8, 4, 8, 0, 1, 4, 4, 8, 9, 9, 8, 8, 5, 0, 1, 5, 5, 6, 9, 9, 8, 8, 8, 6, 1, 0, 0, 9, 7, 7, 9, 9, 9, 0, 7, 0, 1, 8, 9, 9, 8, 8, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0599_valid : lpqSparseCertificateCheck lpqOrder10Cert0599 = true := by
  decide +kernel

theorem lpqOrder10Cert0599_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0599 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0599_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0599.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0599 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0599 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0599 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0599 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0599 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0599 lpqOrder10Cert0599_semantic_valid) s

theorem lpqOrder10Cert0599_real_primal_bound (x : Fin lpqOrder10Cert0599.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0599 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0599 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0599 lpqOrder10Cert0599_valid x h

def lpqOrder10Cert0600 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1802,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 2, 1, 1, 3, 0, 2, 3, 3, 3, 4, 1, 4, 2, 3, 2, 0, 3, 3, 3, 4, 1, 4, 2, 2, 3, 3, 0, 2, 2, 3, 2, 1, 1, 2, 3, 3, 2, 0, 2, 3, 2, 1, 1, 2, 3, 3, 2, 2, 0, 3, 2, 1, 1, 1, 4, 4, 3, 3, 3, 0, 3, 2, 2, 2, 1, 1, 2, 2, 2, 3, 0, 3, 1, 1, 4, 4, 1, 1, 1, 2, 3, 0, 2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 9, 0, 0, 9, 1, 7, 9, 9, 9, 0, 1, 0, 7, 9, 7, 2, 9, 9, 9, 0, 2, 0, 7, 8, 7, 7, 3, 8, 8, 0, 9, 3, 3, 8, 7, 7, 8, 4, 8, 0, 9, 4, 4, 8, 7, 7, 8, 8, 5, 0, 9, 5, 5, 6, 7, 7, 8, 8, 8, 6, 9, 0, 0, 9, 7, 7, 9, 9, 9, 0, 7, 0, 7, 8, 7, 7, 8, 8, 8, 0, 9, 8, 0, 9, 7, 7, 9, 9, 9, 0, 9, 0, 9],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0600_valid : lpqSparseCertificateCheck lpqOrder10Cert0600 = true := by
  decide +kernel

theorem lpqOrder10Cert0600_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0600 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0600_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0600.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0600 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0600 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0600 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0600 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0600 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0600 lpqOrder10Cert0600_semantic_valid) s

theorem lpqOrder10Cert0600_real_primal_bound (x : Fin lpqOrder10Cert0600.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0600 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0600 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0600 lpqOrder10Cert0600_valid x h

def lpqOrder10Cert0601 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1804,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 2, 5, 3, 3, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 2, 1, 8, 8, 8, 3, 9, 9, 0, 1, 3, 3, 8, 9, 7, 9, 4, 9, 0, 1, 1, 4, 8, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 1, 8, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0601_valid : lpqSparseCertificateCheck lpqOrder10Cert0601 = true := by
  decide +kernel

theorem lpqOrder10Cert0601_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0601 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0601_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0601.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0601 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0601 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0601 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0601 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0601 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0601 lpqOrder10Cert0601_semantic_valid) s

theorem lpqOrder10Cert0601_real_primal_bound (x : Fin lpqOrder10Cert0601.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0601 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0601 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0601 lpqOrder10Cert0601_valid x h

def lpqOrder10Cert0602 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1805,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 1, 1, 8, 8, 7, 3, 8, 9, 0, 1, 3, 3, 8, 8, 7, 8, 4, 9, 0, 1, 4, 4, 8, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 7, 8, 8, 9, 0, 1, 8, 1, 8, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (477, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0602_valid : lpqSparseCertificateCheck lpqOrder10Cert0602 = true := by
  decide +kernel

theorem lpqOrder10Cert0602_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0602 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0602_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0602.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0602 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0602 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0602 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0602 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0602 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0602 lpqOrder10Cert0602_semantic_valid) s

theorem lpqOrder10Cert0602_real_primal_bound (x : Fin lpqOrder10Cert0602.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0602 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0602 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0602 lpqOrder10Cert0602_valid x h

def lpqOrder10Cert0603 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1806,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 3, 8, 1, 7, 8, 8, 9, 0, 1, 1, 2, 8, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 9, 0, 1, 3, 3, 8, 8, 9, 8, 4, 9, 0, 1, 4, 4, 8, 7, 9, 9, 9, 5, 0, 2, 3, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 3, 8, 7, 7, 8, 8, 9, 0, 7, 1, 2, 8, 8, 7, 8, 8, 9, 0, 1, 8, 3, 8, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 2), (0, 5), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0603_valid : lpqSparseCertificateCheck lpqOrder10Cert0603 = true := by
  decide +kernel

theorem lpqOrder10Cert0603_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0603 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0603_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0603.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0603 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0603 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0603 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0603 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0603 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0603 lpqOrder10Cert0603_semantic_valid) s

theorem lpqOrder10Cert0603_real_primal_bound (x : Fin lpqOrder10Cert0603.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0603 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0603 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0603 lpqOrder10Cert0603_valid x h

def lpqOrder10Cert0604 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1808,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 2, 1, 8, 8, 8, 3, 8, 9, 0, 1, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 8, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 1, 8, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0604_valid : lpqSparseCertificateCheck lpqOrder10Cert0604 = true := by
  decide +kernel

theorem lpqOrder10Cert0604_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0604 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0604_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0604.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0604 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0604 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0604 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0604 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0604 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0604 lpqOrder10Cert0604_semantic_valid) s

theorem lpqOrder10Cert0604_real_primal_bound (x : Fin lpqOrder10Cert0604.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0604 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0604 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0604 lpqOrder10Cert0604_valid x h

def lpqOrder10Cert0605 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1809,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 6, 2, 2, 2, 1, 5, 1, 3, 4, 0, 2, 2, 2, 2, 5, 1, 3, 1, 6, 2, 0, 4, 4, 4, 7, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 5, 7, 3, 3, 3, 0, 6, 2, 4, 5, 1, 1, 3, 3, 3, 6, 0, 4, 2, 1, 3, 5, 1, 1, 1, 2, 4, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 8, 0, 1, 0, 3, 8, 1, 7, 9, 9, 9, 0, 1, 3, 1, 8, 7, 2, 9, 9, 9, 0, 2, 3, 1, 8, 9, 7, 3, 8, 8, 0, 1, 3, 3, 8, 9, 7, 8, 4, 8, 0, 1, 4, 4, 8, 9, 7, 8, 8, 5, 0, 1, 5, 5, 6, 9, 7, 8, 8, 8, 6, 1, 0, 3, 8, 7, 7, 9, 9, 9, 0, 7, 3, 1, 8, 9, 7, 8, 8, 8, 0, 1, 8, 3, 8, 9, 7, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0605_valid : lpqSparseCertificateCheck lpqOrder10Cert0605 = true := by
  decide +kernel

theorem lpqOrder10Cert0605_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0605 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0605_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0605.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0605 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0605 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0605 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0605 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0605 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0605 lpqOrder10Cert0605_semantic_valid) s

theorem lpqOrder10Cert0605_real_primal_bound (x : Fin lpqOrder10Cert0605.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0605 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0605 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0605 lpqOrder10Cert0605_valid x h

def lpqOrder10Cert0606 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1811,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 8, 0, 1, 1, 1, 9, 7, 2, 8, 8, 8, 0, 2, 1, 1, 9, 8, 7, 3, 8, 8, 0, 1, 3, 3, 9, 8, 7, 8, 4, 8, 0, 1, 4, 4, 9, 8, 7, 8, 8, 5, 0, 1, 5, 5, 6, 9, 7, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 8, 0, 7, 1, 1, 9, 8, 7, 8, 8, 8, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0606_valid : lpqSparseCertificateCheck lpqOrder10Cert0606 = true := by
  decide +kernel

theorem lpqOrder10Cert0606_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0606 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0606_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0606.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0606 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0606 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0606 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0606 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0606 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0606 lpqOrder10Cert0606_semantic_valid) s

theorem lpqOrder10Cert0606_real_primal_bound (x : Fin lpqOrder10Cert0606.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0606 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0606 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0606 lpqOrder10Cert0606_valid x h

def lpqOrder10Cert0607 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1813,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 2, 1, 3, 3, 1, 4, 0, 2, 2, 2, 2, 5, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 5, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 2, 3, 0, 9, 1, 7, 8, 8, 8, 0, 1, 1, 2, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 8, 0, 1, 3, 3, 9, 8, 9, 8, 4, 8, 0, 1, 4, 4, 9, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 7, 9, 9, 9, 9, 6, 2, 3, 0, 9, 7, 7, 8, 8, 8, 0, 7, 1, 2, 9, 8, 7, 8, 8, 8, 0, 1, 8, 3, 9, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 1), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0607_valid : lpqSparseCertificateCheck lpqOrder10Cert0607 = true := by
  decide +kernel

theorem lpqOrder10Cert0607_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0607 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0607_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0607.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0607 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0607 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0607 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0607 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0607 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0607 lpqOrder10Cert0607_semantic_valid) s

theorem lpqOrder10Cert0607_real_primal_bound (x : Fin lpqOrder10Cert0607.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0607 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0607 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0607 lpqOrder10Cert0607_valid x h

def lpqOrder10Cert0608 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1815,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 8, 0, 1, 1, 1, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 8, 0, 1, 3, 3, 9, 8, 9, 8, 4, 8, 0, 1, 4, 4, 9, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 8, 0, 7, 1, 1, 9, 8, 7, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0608_valid : lpqSparseCertificateCheck lpqOrder10Cert0608 = true := by
  decide +kernel

theorem lpqOrder10Cert0608_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0608 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0608_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0608.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0608 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0608 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0608 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0608 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0608 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0608 lpqOrder10Cert0608_semantic_valid) s

theorem lpqOrder10Cert0608_real_primal_bound (x : Fin lpqOrder10Cert0608.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0608 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0608 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0608 lpqOrder10Cert0608_valid x h

def lpqOrder10Cert0609 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1818,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 2, 1, 8, 8, 8, 3, 8, 9, 0, 1, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(2, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0609_valid : lpqSparseCertificateCheck lpqOrder10Cert0609 = true := by
  decide +kernel

theorem lpqOrder10Cert0609_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0609 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0609_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0609.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0609 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0609 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0609 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0609 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0609 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0609 lpqOrder10Cert0609_semantic_valid) s

theorem lpqOrder10Cert0609_real_primal_bound (x : Fin lpqOrder10Cert0609.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0609 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0609 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0609 lpqOrder10Cert0609_valid x h

def lpqOrder10Cert0610 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1819,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 8, 0, 1, 0, 0, 8, 1, 7, 8, 8, 8, 0, 1, 1, 1, 8, 7, 2, 8, 8, 8, 0, 2, 1, 1, 8, 8, 7, 3, 8, 8, 0, 1, 3, 3, 8, 8, 7, 8, 4, 8, 0, 1, 4, 4, 8, 8, 7, 8, 8, 5, 0, 1, 5, 5, 6, 8, 7, 8, 8, 8, 6, 1, 0, 0, 8, 7, 7, 8, 8, 8, 0, 7, 1, 1, 8, 8, 7, 8, 8, 8, 0, 1, 8, 0, 9, 9, 7, 9, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0610_valid : lpqSparseCertificateCheck lpqOrder10Cert0610 = true := by
  decide +kernel

theorem lpqOrder10Cert0610_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0610 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0610_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0610.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0610 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0610 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0610 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0610 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0610 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0610 lpqOrder10Cert0610_semantic_valid) s

theorem lpqOrder10Cert0610_real_primal_bound (x : Fin lpqOrder10Cert0610.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0610 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0610 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0610 lpqOrder10Cert0610_valid x h

def lpqOrder10Cert0611 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1820,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 8, 0, 1, 0, 0, 8, 1, 7, 8, 8, 8, 0, 1, 1, 2, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 8, 0, 1, 3, 3, 8, 8, 9, 8, 4, 8, 0, 1, 4, 4, 8, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 8, 9, 8, 8, 8, 6, 1, 0, 0, 8, 7, 7, 8, 8, 8, 0, 7, 1, 2, 8, 8, 9, 8, 8, 8, 0, 1, 8, 0, 9, 8, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0611_valid : lpqSparseCertificateCheck lpqOrder10Cert0611 = true := by
  decide +kernel

theorem lpqOrder10Cert0611_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0611 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0611_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0611.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0611 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0611 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0611 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0611 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0611 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0611 lpqOrder10Cert0611_semantic_valid) s

theorem lpqOrder10Cert0611_real_primal_bound (x : Fin lpqOrder10Cert0611.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0611 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0611 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0611 lpqOrder10Cert0611_valid x h

def lpqOrder10Cert0612 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1821,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 8, 0, 1, 0, 0, 8, 1, 7, 8, 8, 8, 0, 1, 1, 1, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 8, 0, 1, 3, 3, 8, 8, 9, 8, 4, 8, 0, 1, 4, 4, 8, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 8, 9, 8, 8, 8, 6, 1, 0, 0, 8, 7, 7, 8, 8, 8, 0, 7, 1, 1, 8, 8, 9, 8, 8, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0612_valid : lpqSparseCertificateCheck lpqOrder10Cert0612 = true := by
  decide +kernel

theorem lpqOrder10Cert0612_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0612 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0612_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0612.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0612 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0612 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0612 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0612 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0612 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0612 lpqOrder10Cert0612_semantic_valid) s

theorem lpqOrder10Cert0612_real_primal_bound (x : Fin lpqOrder10Cert0612.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0612 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0612 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0612 lpqOrder10Cert0612_valid x h

def lpqOrder10Cert0613 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1826,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 1, 3, 3, 8, 8, 8, 8, 4, 9, 0, 1, 4, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0613_valid : lpqSparseCertificateCheck lpqOrder10Cert0613 = true := by
  decide +kernel

theorem lpqOrder10Cert0613_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0613 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0613_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0613.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0613 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0613 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0613 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0613 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0613 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0613 lpqOrder10Cert0613_semantic_valid) s

theorem lpqOrder10Cert0613_real_primal_bound (x : Fin lpqOrder10Cert0613.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0613 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0613 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0613 lpqOrder10Cert0613_valid x h

def lpqOrder10Cert0614 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1827,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 8, 0, 1, 0, 1, 8, 1, 7, 8, 8, 8, 0, 1, 1, 1, 8, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 8, 0, 1, 3, 3, 8, 8, 9, 8, 4, 8, 0, 1, 4, 4, 8, 8, 9, 8, 8, 5, 0, 1, 5, 5, 6, 8, 7, 8, 8, 8, 6, 1, 0, 1, 8, 7, 7, 8, 8, 8, 0, 7, 1, 1, 8, 8, 7, 8, 8, 8, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0614_valid : lpqSparseCertificateCheck lpqOrder10Cert0614 = true := by
  decide +kernel

theorem lpqOrder10Cert0614_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0614 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0614_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0614.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0614 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0614 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0614 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0614 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0614 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0614 lpqOrder10Cert0614_semantic_valid) s

theorem lpqOrder10Cert0614_real_primal_bound (x : Fin lpqOrder10Cert0614.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0614 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0614 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0614 lpqOrder10Cert0614_valid x h

def lpqOrder10Cert0615 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1829,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 8, 0, 1, 1, 1, 9, 7, 2, 8, 8, 8, 0, 2, 2, 2, 9, 8, 8, 3, 8, 8, 0, 1, 3, 3, 9, 8, 8, 8, 4, 8, 0, 1, 4, 4, 9, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 8, 0, 7, 1, 1, 9, 8, 8, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0615_valid : lpqSparseCertificateCheck lpqOrder10Cert0615 = true := by
  decide +kernel

theorem lpqOrder10Cert0615_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0615 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0615_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0615.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0615 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0615 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0615 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0615 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0615 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0615 lpqOrder10Cert0615_semantic_valid) s

theorem lpqOrder10Cert0615_real_primal_bound (x : Fin lpqOrder10Cert0615.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0615 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0615 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0615 lpqOrder10Cert0615_valid x h

def lpqOrder10Cert0616 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1830,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 0, 1, 0, 0, 8, 1, 7, 8, 8, 8, 0, 1, 1, 1, 8, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 1, 3, 3, 8, 8, 8, 8, 4, 8, 0, 1, 4, 4, 8, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 8, 8, 8, 8, 8, 6, 1, 0, 0, 8, 7, 7, 8, 8, 8, 0, 7, 1, 1, 8, 8, 8, 8, 8, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0616_valid : lpqSparseCertificateCheck lpqOrder10Cert0616 = true := by
  decide +kernel

theorem lpqOrder10Cert0616_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0616 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0616_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0616.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0616 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0616 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0616 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0616 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0616 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0616 lpqOrder10Cert0616_semantic_valid) s

theorem lpqOrder10Cert0616_real_primal_bound (x : Fin lpqOrder10Cert0616.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0616 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0616 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0616 lpqOrder10Cert0616_valid x h

def lpqOrder10Cert0617 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1838,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 4, 4, 6, 6, 3, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 4, 6, 2, 2, 0, 2, 5, 5, 1, 3, 4, 6, 2, 2, 2, 0, 5, 5, 1, 3, 1, 3, 3, 3, 5, 5, 0, 2, 4, 2, 1, 1, 3, 3, 5, 5, 2, 0, 4, 2, 3, 5, 1, 1, 1, 1, 4, 4, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 8, 0, 0, 2, 0, 7, 1, 9, 9, 8, 8, 0, 1, 2, 0, 9, 7, 2, 8, 8, 8, 0, 0, 2, 2, 9, 7, 8, 3, 8, 8, 0, 0, 3, 3, 9, 7, 8, 8, 4, 8, 0, 0, 4, 2, 9, 7, 8, 8, 8, 5, 0, 0, 5, 2, 6, 7, 9, 9, 8, 8, 6, 0, 2, 0, 7, 7, 9, 9, 8, 8, 0, 7, 2, 0, 9, 7, 8, 8, 8, 8, 0, 0, 8, 2, 9, 7, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0617_valid : lpqSparseCertificateCheck lpqOrder10Cert0617 = true := by
  decide +kernel

theorem lpqOrder10Cert0617_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0617 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0617_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0617.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0617 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0617 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0617 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0617 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0617 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0617 lpqOrder10Cert0617_semantic_valid) s

theorem lpqOrder10Cert0617_real_primal_bound (x : Fin lpqOrder10Cert0617.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0617 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0617 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0617 lpqOrder10Cert0617_valid x h

def lpqOrder10Cert0618 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1840,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 5, 5, 3, 3, 1, 4, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 4, 2, 4, 1, 3, 3, 5, 5, 2, 0, 4, 2, 4, 1, 1, 3, 3, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 3, 1, 3, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 7, 7, 1, 8, 8, 9, 9, 0, 1, 1, 7, 8, 8, 2, 8, 9, 9, 0, 0, 2, 7, 8, 8, 8, 3, 9, 9, 0, 0, 3, 7, 7, 7, 8, 8, 4, 9, 0, 9, 0, 4, 7, 7, 8, 8, 9, 5, 0, 9, 0, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 7, 7, 7, 8, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 7, 7, 7, 8, 8, 9, 9, 0, 9, 0, 9],
  demands := [(2, 9), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0618_valid : lpqSparseCertificateCheck lpqOrder10Cert0618 = true := by
  decide +kernel

theorem lpqOrder10Cert0618_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0618 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0618_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0618.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0618 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0618 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0618 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0618 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0618 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0618 lpqOrder10Cert0618_semantic_valid) s

theorem lpqOrder10Cert0618_real_primal_bound (x : Fin lpqOrder10Cert0618.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0618 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0618 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0618 lpqOrder10Cert0618_valid x h

def lpqOrder10Cert0619 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1849,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 4, 2, 2, 0, 2, 4, 5, 3, 1, 3, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 5, 5, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 8, 8, 9, 0, 0, 1, 0, 7, 1, 8, 8, 8, 9, 0, 1, 1, 0, 9, 8, 2, 8, 8, 9, 0, 1, 2, 2, 7, 8, 8, 3, 8, 9, 0, 1, 3, 2, 7, 8, 8, 8, 4, 9, 0, 1, 4, 2, 9, 7, 9, 8, 8, 5, 0, 0, 2, 5, 6, 7, 9, 8, 8, 9, 6, 0, 1, 0, 7, 7, 9, 8, 8, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 9, 0, 1, 8, 2, 9, 7, 9, 8, 8, 9, 0, 0, 2, 9],
  demands := [(0, 3), (0, 4), (1, 5), (3, 5), (4, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(141, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0619_valid : lpqSparseCertificateCheck lpqOrder10Cert0619 = true := by
  decide +kernel

theorem lpqOrder10Cert0619_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0619 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0619_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0619.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0619 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0619 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0619 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0619 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0619 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0619 lpqOrder10Cert0619_semantic_valid) s

theorem lpqOrder10Cert0619_real_primal_bound (x : Fin lpqOrder10Cert0619.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0619 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0619 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0619 lpqOrder10Cert0619_valid x h

def lpqOrder10Cert0620 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1850,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 3, 4, 2, 2, 2, 2, 0, 5, 3, 1, 3, 1, 3, 3, 3, 5, 5, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 8, 0, 0, 1, 0, 7, 1, 8, 8, 8, 8, 0, 1, 1, 0, 9, 8, 2, 8, 8, 8, 0, 1, 2, 2, 9, 8, 8, 3, 8, 8, 0, 1, 3, 3, 7, 8, 8, 8, 4, 8, 0, 1, 4, 2, 7, 8, 8, 8, 8, 5, 0, 1, 5, 2, 6, 7, 9, 9, 8, 8, 6, 0, 1, 0, 7, 7, 9, 9, 8, 8, 0, 7, 1, 0, 7, 8, 8, 8, 8, 8, 0, 1, 8, 2, 9, 7, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0620_valid : lpqSparseCertificateCheck lpqOrder10Cert0620 = true := by
  decide +kernel

theorem lpqOrder10Cert0620_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0620 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0620_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0620.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0620 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0620 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0620 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0620 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0620 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0620 lpqOrder10Cert0620_semantic_valid) s

theorem lpqOrder10Cert0620_real_primal_bound (x : Fin lpqOrder10Cert0620.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0620 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0620 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0620 lpqOrder10Cert0620_valid x h

def lpqOrder10Cert0621 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1855,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (4, 9), (5, 9), (7, 8), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 2, 1, 1, 3, 0, 2, 3, 3, 3, 4, 1, 2, 2, 3, 2, 0, 3, 3, 3, 4, 1, 2, 2, 2, 3, 3, 0, 4, 4, 3, 2, 1, 3, 2, 3, 3, 4, 0, 2, 3, 2, 3, 1, 2, 3, 3, 4, 2, 0, 3, 2, 3, 1, 1, 4, 4, 3, 3, 3, 0, 3, 2, 2, 2, 1, 1, 2, 2, 2, 3, 0, 1, 1, 1, 2, 2, 1, 3, 3, 2, 1, 0, 2, 1, 2, 2, 3, 1, 1, 2, 1, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 8, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 7, 7, 8, 7, 2, 8, 9, 9, 0, 2, 7, 7, 8, 7, 7, 3, 9, 9, 0, 8, 3, 0, 9, 7, 7, 8, 4, 9, 0, 9, 0, 4, 9, 7, 7, 8, 9, 5, 0, 9, 0, 5, 6, 7, 7, 8, 9, 9, 6, 8, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 7, 7, 8, 7, 7, 8, 9, 9, 0, 8, 8, 0, 9, 7, 7, 8, 9, 9, 0, 9, 0, 9],
  demands := [(1, 6), (2, 6), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0621_valid : lpqSparseCertificateCheck lpqOrder10Cert0621 = true := by
  decide +kernel

theorem lpqOrder10Cert0621_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0621 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0621_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0621.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0621 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0621 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0621 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0621 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0621 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0621 lpqOrder10Cert0621_semantic_valid) s

theorem lpqOrder10Cert0621_real_primal_bound (x : Fin lpqOrder10Cert0621.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0621 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0621 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0621 lpqOrder10Cert0621_valid x h

def lpqOrder10Cert0622 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1856,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 5, 3, 1, 2, 4, 2, 2, 0, 3, 3, 5, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 3, 3, 3, 2, 0, 4, 2, 2, 1, 1, 3, 5, 5, 4, 4, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 4, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 1, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 7, 7, 1, 8, 8, 9, 9, 0, 1, 1, 7, 7, 8, 2, 8, 9, 9, 0, 1, 2, 8, 7, 8, 8, 3, 9, 9, 0, 1, 3, 8, 7, 7, 8, 8, 4, 9, 0, 9, 9, 4, 7, 7, 8, 8, 9, 5, 0, 9, 9, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 7, 7, 7, 8, 8, 9, 9, 0, 7, 1, 7, 7, 8, 8, 8, 9, 9, 0, 1, 8, 8, 7, 7, 8, 8, 9, 9, 0, 9, 9, 9],
  demands := [(0, 2), (0, 3), (4, 6), (5, 6), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0622_valid : lpqSparseCertificateCheck lpqOrder10Cert0622 = true := by
  decide +kernel

theorem lpqOrder10Cert0622_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0622 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0622_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0622.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0622 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0622 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0622 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0622 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0622 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0622 lpqOrder10Cert0622_semantic_valid) s

theorem lpqOrder10Cert0622_real_primal_bound (x : Fin lpqOrder10Cert0622.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0622 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0622 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0622 lpqOrder10Cert0622_valid x h

def lpqOrder10Cert0623 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1857,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 3, 3, 3, 2, 0, 4, 2, 2, 1, 1, 3, 3, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 1, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 7, 7, 1, 8, 8, 9, 9, 0, 1, 1, 7, 8, 8, 2, 8, 9, 9, 0, 0, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 7, 7, 8, 8, 4, 9, 0, 9, 9, 4, 7, 7, 8, 8, 9, 5, 0, 9, 9, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 7, 7, 7, 8, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 7, 7, 8, 8, 9, 9, 0, 9, 9, 9],
  demands := [(4, 6), (5, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0623_valid : lpqSparseCertificateCheck lpqOrder10Cert0623 = true := by
  decide +kernel

theorem lpqOrder10Cert0623_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0623 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0623_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0623.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0623 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0623 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0623 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0623 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0623 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0623 lpqOrder10Cert0623_semantic_valid) s

theorem lpqOrder10Cert0623_real_primal_bound (x : Fin lpqOrder10Cert0623.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0623 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0623 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0623 lpqOrder10Cert0623_valid x h

end Erdos23
