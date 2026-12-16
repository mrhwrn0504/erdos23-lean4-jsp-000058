module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0576 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1405,
  edges := [(0, 5), (0, 6), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 1, 1, 2, 2, 3, 0, 2, 3, 1, 2, 2, 1, 1, 3, 2, 0, 1, 3, 2, 2, 1, 1, 2, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 2, 2, 1, 2, 2, 1, 1, 0, 2, 3, 3, 1, 2, 2, 1, 1, 2, 0, 1, 1, 2, 1, 1, 2, 2, 3, 1, 0, 2, 2, 1, 1, 2, 2, 3, 1, 2, 0],
  parents := [0, 4, 3, 5, 5, 0, 0, 6, 6, 5, 1, 7, 5, 1, 4, 4, 1, 1, 5, 7, 2, 2, 5, 3, 3, 2, 2, 5, 7, 3, 3, 5, 3, 3, 2, 2, 5, 4, 7, 5, 4, 4, 4, 1, 1, 5, 4, 3, 5, 5, 5, 0, 6, 6, 6, 4, 3, 6, 6, 0, 6, 6, 6, 6, 7, 7, 2, 1, 4, 7, 7, 1, 6, 8, 8, 2, 1, 4, 8, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0576_valid : lpqSparseCertificateCheck lpqK7Order9Cert0576 = true := by
  decide +kernel

theorem lpqK7Order9Cert0576_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0576 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0576_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0576.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0576 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0576 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0576 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0576 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0576 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0576 lpqK7Order9Cert0576_semantic_valid) s

theorem lpqK7Order9Cert0576_real_primal_bound (x : Fin lpqK7Order9Cert0576.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0576 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0576 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0576 lpqK7Order9Cert0576_valid x h

def lpqK7Order9Cert0577 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1406,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 1, 1, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 3, 1, 1, 2, 1, 2, 1, 2, 0, 1, 3, 3, 1, 2, 1, 2, 3, 1, 0, 2, 2, 1, 2, 1, 2, 1, 3, 2, 0, 2, 1, 2, 1, 2, 1, 3, 2, 2, 0],
  parents := [0, 5, 6, 2, 7, 6, 0, 0, 0, 7, 1, 3, 4, 1, 1, 5, 4, 4, 6, 4, 2, 2, 3, 3, 2, 2, 2, 6, 4, 3, 3, 3, 3, 2, 2, 2, 7, 4, 3, 4, 4, 1, 5, 4, 4, 6, 5, 3, 5, 1, 5, 5, 4, 4, 6, 5, 6, 2, 7, 6, 6, 0, 0, 7, 4, 7, 2, 7, 6, 0, 7, 0, 8, 4, 8, 2, 8, 6, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0577_valid : lpqSparseCertificateCheck lpqK7Order9Cert0577 = true := by
  decide +kernel

theorem lpqK7Order9Cert0577_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0577 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0577_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0577.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0577 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0577 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0577 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0577 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0577 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0577 lpqK7Order9Cert0577_semantic_valid) s

theorem lpqK7Order9Cert0577_real_primal_bound (x : Fin lpqK7Order9Cert0577.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0577 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0577 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0577 lpqK7Order9Cert0577_valid x h

def lpqK7Order9Cert0578 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1407,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 1, 1, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 1, 3, 3, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 1, 2, 1, 2, 3, 1, 2, 0, 2, 1, 2, 1, 2, 3, 1, 2, 2, 0],
  parents := [0, 4, 6, 2, 6, 6, 0, 0, 0, 6, 1, 3, 4, 1, 1, 4, 5, 5, 6, 4, 2, 2, 3, 3, 2, 2, 2, 6, 4, 3, 3, 3, 3, 2, 2, 2, 6, 4, 3, 4, 4, 1, 4, 5, 5, 6, 5, 3, 5, 1, 5, 5, 5, 5, 6, 4, 6, 2, 6, 6, 6, 0, 0, 7, 5, 7, 2, 6, 7, 0, 7, 0, 8, 5, 8, 2, 6, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0578_valid : lpqSparseCertificateCheck lpqK7Order9Cert0578 = true := by
  decide +kernel

theorem lpqK7Order9Cert0578_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0578 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0578_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0578.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0578 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0578 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0578 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0578 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0578 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0578 lpqK7Order9Cert0578_semantic_valid) s

theorem lpqK7Order9Cert0578_real_primal_bound (x : Fin lpqK7Order9Cert0578.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0578 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0578 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0578 lpqK7Order9Cert0578_valid x h

def lpqK7Order9Cert0579 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1408,
  edges := [(0, 2), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 2, 2, 3, 3, 1, 1, 2, 0, 1, 2, 2, 1, 1, 3, 3, 1, 1, 0, 3, 3, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 2, 3, 2, 0, 1, 1, 1, 1, 3, 1, 2, 1, 1, 0, 2, 2, 2, 3, 1, 2, 1, 1, 2, 0, 2, 2, 1, 3, 2, 1, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 2, 0, 7, 7, 1, 1, 0, 0, 2, 1, 1, 5, 5, 1, 1, 0, 0, 2, 2, 2, 7, 7, 1, 1, 0, 0, 7, 5, 1, 3, 5, 3, 3, 3, 3, 7, 5, 1, 5, 4, 4, 4, 4, 4, 2, 5, 1, 5, 5, 5, 1, 3, 3, 2, 6, 1, 6, 6, 1, 6, 3, 3, 7, 2, 0, 7, 7, 3, 3, 7, 0, 8, 2, 0, 8, 8, 3, 3, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0579_valid : lpqSparseCertificateCheck lpqK7Order9Cert0579 = true := by
  decide +kernel

theorem lpqK7Order9Cert0579_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0579 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0579_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0579.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0579 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0579 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0579 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0579 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0579 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0579 lpqK7Order9Cert0579_semantic_valid) s

theorem lpqK7Order9Cert0579_real_primal_bound (x : Fin lpqK7Order9Cert0579.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0579 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0579 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0579 lpqK7Order9Cert0579_valid x h

def lpqK7Order9Cert0580 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1409,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 5, 5, 2, 0, 0, 0, 0, 7, 1, 4, 4, 1, 2, 2, 1, 1, 5, 4, 2, 4, 2, 2, 2, 1, 1, 5, 4, 4, 3, 3, 3, 3, 3, 3, 7, 4, 4, 4, 4, 2, 2, 1, 1, 5, 7, 5, 5, 2, 5, 0, 0, 0, 6, 7, 6, 6, 2, 0, 6, 0, 0, 7, 7, 5, 7, 1, 0, 0, 7, 0, 8, 8, 5, 8, 1, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0580_valid : lpqSparseCertificateCheck lpqK7Order9Cert0580 = true := by
  decide +kernel

theorem lpqK7Order9Cert0580_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0580 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0580_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0580.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0580 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0580 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0580 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0580 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0580 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0580 lpqK7Order9Cert0580_semantic_valid) s

theorem lpqK7Order9Cert0580_real_primal_bound (x : Fin lpqK7Order9Cert0580.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0580 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0580 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0580 lpqK7Order9Cert0580_valid x h

def lpqK7Order9Cert0581 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1410,
  edges := [(0, 2), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 1, 1, 1, 3, 3, 2, 2, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 2, 0, 1, 1, 0, 0, 2, 2, 2, 1, 1, 1, 1, 0, 0, 2, 2, 2, 2, 2, 1, 1, 0, 0, 2, 2, 2, 3, 1, 3, 1, 7, 7, 3, 3, 2, 4, 1, 1, 4, 7, 7, 4, 4, 5, 2, 0, 7, 7, 5, 0, 5, 5, 6, 2, 0, 7, 7, 0, 6, 6, 6, 2, 2, 7, 7, 7, 7, 7, 7, 2, 2, 2, 8, 8, 8, 8, 8, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0581_valid : lpqSparseCertificateCheck lpqK7Order9Cert0581 = true := by
  decide +kernel

theorem lpqK7Order9Cert0581_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0581 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0581_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0581.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0581 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0581 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0581 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0581 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0581 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0581 lpqK7Order9Cert0581_semantic_valid) s

theorem lpqK7Order9Cert0581_real_primal_bound (x : Fin lpqK7Order9Cert0581.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0581 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0581 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0581 lpqK7Order9Cert0581_valid x h

def lpqK7Order9Cert0582 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1411,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 2, 1, 1, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 1, 2, 1, 1, 3, 2, 1, 0, 1, 2, 1, 2, 2, 2, 1, 2, 1, 0, 3, 2, 1, 1, 1, 2, 1, 2, 3, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0],
  parents := [0, 6, 5, 2, 7, 0, 5, 0, 0, 7, 1, 3, 4, 1, 6, 1, 4, 4, 5, 4, 2, 2, 3, 2, 3, 2, 2, 5, 4, 3, 3, 3, 2, 3, 2, 2, 7, 4, 3, 4, 4, 6, 1, 4, 4, 5, 6, 5, 2, 7, 5, 5, 0, 0, 5, 6, 3, 6, 1, 6, 6, 6, 6, 7, 4, 7, 2, 7, 0, 7, 7, 0, 8, 4, 8, 2, 8, 0, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0582_valid : lpqSparseCertificateCheck lpqK7Order9Cert0582 = true := by
  decide +kernel

theorem lpqK7Order9Cert0582_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0582 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0582_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0582.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0582 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0582 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0582 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0582 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0582 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0582 lpqK7Order9Cert0582_semantic_valid) s

theorem lpqK7Order9Cert0582_real_primal_bound (x : Fin lpqK7Order9Cert0582.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0582 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0582 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0582 lpqK7Order9Cert0582_valid x h

def lpqK7Order9Cert0583 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1412,
  edges := [(0, 1), (0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 2, 3, 3, 1, 1, 1, 0, 1, 3, 3, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 1, 2, 3, 2, 0, 2, 1, 1, 1, 1, 2, 3, 2, 2, 0, 1, 1, 1, 1, 3, 2, 1, 1, 1, 0, 2, 2, 2, 3, 2, 1, 1, 1, 2, 0, 2, 2, 1, 2, 1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 0, 1, 7, 7, 2, 2, 0, 0, 1, 1, 1, 7, 7, 2, 2, 0, 0, 1, 2, 2, 5, 5, 2, 2, 2, 2, 7, 2, 5, 3, 5, 3, 3, 3, 3, 7, 2, 5, 5, 4, 4, 4, 4, 4, 1, 2, 5, 5, 5, 5, 2, 2, 2, 1, 2, 6, 6, 6, 2, 6, 2, 2, 7, 0, 7, 7, 7, 2, 2, 7, 0, 8, 0, 8, 8, 8, 2, 2, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0583_valid : lpqSparseCertificateCheck lpqK7Order9Cert0583 = true := by
  decide +kernel

theorem lpqK7Order9Cert0583_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0583 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0583_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0583.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0583 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0583 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0583 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0583 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0583 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0583 lpqK7Order9Cert0583_semantic_valid) s

theorem lpqK7Order9Cert0583_real_primal_bound (x : Fin lpqK7Order9Cert0583.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0583 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0583 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0583 lpqK7Order9Cert0583_valid x h

def lpqK7Order9Cert0584 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1413,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 5, 5, 2, 0, 0, 0, 0, 6, 1, 4, 4, 1, 2, 1, 1, 1, 5, 4, 2, 4, 2, 2, 1, 2, 2, 5, 4, 4, 3, 3, 3, 3, 1, 1, 6, 4, 4, 4, 4, 2, 1, 1, 1, 5, 6, 5, 5, 2, 5, 0, 0, 0, 6, 6, 5, 6, 1, 0, 6, 0, 0, 7, 7, 7, 5, 1, 0, 0, 7, 0, 8, 8, 8, 5, 1, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0584_valid : lpqSparseCertificateCheck lpqK7Order9Cert0584 = true := by
  decide +kernel

theorem lpqK7Order9Cert0584_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0584 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0584_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0584.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0584 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0584 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0584 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0584 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0584 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0584 lpqK7Order9Cert0584_semantic_valid) s

theorem lpqK7Order9Cert0584_real_primal_bound (x : Fin lpqK7Order9Cert0584.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0584 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0584 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0584 lpqK7Order9Cert0584_valid x h

def lpqK7Order9Cert0585 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1414,
  edges := [(0, 4), (0, 6), (0, 7), (0, 8), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 2, 1, 1, 1, 2, 0, 2, 1, 3, 2, 1, 1, 1, 2, 2, 0, 1, 1, 2, 1, 3, 3, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 0, 2, 2, 1, 1, 3, 2, 2, 1, 2, 0, 2, 1, 1, 3, 2, 2, 1, 2, 2, 0],
  parents := [0, 6, 4, 2, 0, 4, 0, 0, 0, 6, 1, 3, 1, 2, 3, 1, 1, 1, 4, 3, 2, 2, 2, 3, 2, 1, 1, 6, 3, 3, 3, 2, 3, 1, 1, 1, 4, 6, 4, 2, 4, 4, 0, 0, 0, 4, 3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 0, 6, 6, 0, 0, 7, 7, 4, 1, 0, 7, 0, 7, 0, 8, 8, 4, 1, 0, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0585_valid : lpqSparseCertificateCheck lpqK7Order9Cert0585 = true := by
  decide +kernel

theorem lpqK7Order9Cert0585_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0585 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0585_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0585.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0585 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0585 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0585 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0585 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0585 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0585 lpqK7Order9Cert0585_semantic_valid) s

theorem lpqK7Order9Cert0585_real_primal_bound (x : Fin lpqK7Order9Cert0585.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0585 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0585 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0585 lpqK7Order9Cert0585_valid x h

def lpqK7Order9Cert0586 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1415,
  edges := [(0, 3), (0, 4), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 1, 1, 2, 2, 1, 1, 2, 0, 1, 3, 3, 2, 2, 1, 1, 3, 1, 0, 2, 2, 1, 1, 2, 2, 1, 3, 2, 0, 2, 1, 1, 2, 2, 1, 3, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0, 2, 1, 1, 2, 2, 1, 1, 1, 2, 0, 1, 1, 1, 1, 2, 2, 2, 1, 1, 0, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0],
  parents := [0, 7, 5, 0, 0, 3, 3, 0, 0, 7, 1, 1, 5, 5, 2, 2, 1, 1, 7, 2, 2, 5, 5, 2, 2, 1, 1, 3, 7, 5, 3, 0, 3, 3, 0, 0, 4, 7, 5, 0, 4, 4, 4, 0, 0, 3, 2, 5, 5, 5, 5, 2, 5, 5, 3, 2, 6, 6, 6, 2, 6, 6, 6, 7, 7, 1, 0, 0, 7, 7, 7, 0, 8, 8, 1, 0, 0, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0586_valid : lpqSparseCertificateCheck lpqK7Order9Cert0586 = true := by
  decide +kernel

theorem lpqK7Order9Cert0586_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0586 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0586_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0586.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0586 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0586 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0586 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0586 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0586 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0586 lpqK7Order9Cert0586_semantic_valid) s

theorem lpqK7Order9Cert0586_real_primal_bound (x : Fin lpqK7Order9Cert0586.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0586 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0586 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0586 lpqK7Order9Cert0586_valid x h

def lpqK7Order9Cert0587 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1416,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 1, 1, 3, 0, 2, 1, 1, 1, 2, 2, 2, 3, 2, 0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 2, 1, 1, 2, 0, 2, 1, 1, 1, 2, 1, 1, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 1, 2, 2, 1, 1, 1, 2, 0, 2, 1, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 3, 3, 6, 6, 6, 0, 0, 0, 6, 1, 3, 1, 1, 1, 3, 3, 3, 6, 3, 2, 2, 2, 2, 3, 3, 3, 6, 3, 3, 3, 1, 1, 3, 3, 3, 6, 4, 4, 1, 4, 1, 4, 4, 4, 6, 5, 5, 1, 1, 5, 5, 5, 5, 6, 3, 3, 6, 6, 6, 6, 0, 0, 7, 3, 3, 7, 7, 7, 0, 7, 0, 8, 3, 3, 8, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0587_valid : lpqSparseCertificateCheck lpqK7Order9Cert0587 = true := by
  decide +kernel

theorem lpqK7Order9Cert0587_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0587 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0587_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0587.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0587 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0587 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0587 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0587 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0587 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0587 lpqK7Order9Cert0587_semantic_valid) s

theorem lpqK7Order9Cert0587_real_primal_bound (x : Fin lpqK7Order9Cert0587.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0587 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0587 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0587 lpqK7Order9Cert0587_valid x h

def lpqK7Order9Cert0588 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1418,
  edges := [(0, 1), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 1, 3, 3, 3, 2, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 0, 5, 5, 5, 1, 1, 1, 1, 1, 1, 5, 5, 5, 1, 1, 1, 1, 1, 5, 2, 5, 5, 2, 2, 2, 2, 1, 5, 5, 3, 5, 3, 3, 3, 3, 1, 5, 5, 5, 4, 4, 4, 4, 4, 1, 5, 5, 5, 5, 5, 1, 1, 1, 1, 6, 6, 6, 6, 1, 6, 1, 1, 1, 7, 7, 7, 7, 1, 1, 7, 1, 1, 8, 8, 8, 8, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0588_valid : lpqSparseCertificateCheck lpqK7Order9Cert0588 = true := by
  decide +kernel

theorem lpqK7Order9Cert0588_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0588 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0588_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0588.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0588 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0588 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0588 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0588 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0588 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0588 lpqK7Order9Cert0588_semantic_valid) s

theorem lpqK7Order9Cert0588_real_primal_bound (x : Fin lpqK7Order9Cert0588.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0588 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0588 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0588 lpqK7Order9Cert0588_valid x h

def lpqK7Order9Cert0589 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1419,
  edges := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 1, 1, 2, 2, 2, 3, 0, 1, 2, 2, 2, 1, 1, 1, 2, 1, 0, 1, 3, 3, 2, 2, 2, 1, 2, 1, 0, 2, 2, 1, 1, 1, 1, 2, 3, 2, 0, 2, 1, 1, 1, 1, 2, 3, 2, 2, 0, 1, 1, 1, 2, 1, 2, 1, 1, 1, 0, 2, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 2, 1, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 0, 0, 0, 3, 3, 3, 3, 1, 1, 2, 6, 6, 1, 1, 1, 3, 2, 2, 2, 6, 6, 1, 1, 1, 3, 2, 3, 3, 0, 0, 3, 3, 3, 4, 6, 3, 0, 4, 0, 4, 4, 4, 5, 6, 3, 0, 0, 5, 5, 5, 5, 3, 6, 1, 6, 6, 6, 6, 1, 1, 3, 7, 1, 7, 7, 7, 1, 7, 1, 3, 8, 1, 8, 8, 8, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0589_valid : lpqSparseCertificateCheck lpqK7Order9Cert0589 = true := by
  decide +kernel

theorem lpqK7Order9Cert0589_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0589 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0589_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0589.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0589 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0589 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0589 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0589 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0589 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0589 lpqK7Order9Cert0589_semantic_valid) s

theorem lpqK7Order9Cert0589_real_primal_bound (x : Fin lpqK7Order9Cert0589.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0589 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0589 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0589 lpqK7Order9Cert0589_valid x h

def lpqK7Order9Cert0590 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1420,
  edges := [(0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 1, 1, 2, 2, 2, 2, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 5, 5, 0, 0, 3, 3, 3, 3, 3, 1, 5, 5, 5, 1, 1, 1, 1, 3, 5, 2, 5, 5, 2, 2, 2, 2, 3, 5, 5, 3, 0, 3, 3, 3, 3, 4, 5, 5, 0, 4, 4, 4, 4, 4, 3, 5, 5, 5, 5, 5, 1, 1, 1, 3, 6, 6, 6, 6, 1, 6, 1, 1, 3, 7, 7, 7, 7, 1, 1, 7, 1, 3, 8, 8, 8, 8, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0590_valid : lpqSparseCertificateCheck lpqK7Order9Cert0590 = true := by
  decide +kernel

theorem lpqK7Order9Cert0590_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0590 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0590_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0590.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0590 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0590 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0590 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0590 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0590 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0590 lpqK7Order9Cert0590_semantic_valid) s

theorem lpqK7Order9Cert0590_real_primal_bound (x : Fin lpqK7Order9Cert0590.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0590 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0590 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0590 lpqK7Order9Cert0590_valid x h

def lpqK7Order9Cert0591 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1421,
  edges := [(0, 4), (0, 5), (0, 7), (0, 8), (1, 3), (1, 5), (1, 7), (1, 8), (2, 3), (2, 4), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 1, 2, 1, 1, 2, 0, 2, 1, 3, 1, 2, 1, 1, 2, 2, 0, 1, 1, 3, 2, 1, 1, 3, 1, 1, 0, 2, 2, 1, 2, 2, 1, 3, 1, 2, 0, 2, 1, 2, 2, 1, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 1, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 2, 0, 0, 4, 0, 0, 5, 1, 3, 1, 2, 1, 3, 1, 1, 4, 3, 2, 2, 2, 1, 3, 2, 2, 5, 3, 3, 3, 2, 1, 3, 1, 1, 4, 5, 4, 2, 4, 0, 4, 0, 0, 5, 5, 4, 1, 0, 5, 5, 0, 0, 4, 3, 3, 6, 6, 6, 6, 6, 6, 7, 7, 7, 1, 0, 0, 7, 7, 0, 8, 8, 8, 1, 0, 0, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0591_valid : lpqSparseCertificateCheck lpqK7Order9Cert0591 = true := by
  decide +kernel

theorem lpqK7Order9Cert0591_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0591 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0591_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0591.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0591 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0591 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0591 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0591 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0591 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0591 lpqK7Order9Cert0591_semantic_valid) s

theorem lpqK7Order9Cert0591_real_primal_bound (x : Fin lpqK7Order9Cert0591.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0591 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0591 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0591 lpqK7Order9Cert0591_valid x h

def lpqK7Order9Cert0592 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1422,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 1, 2, 2, 1, 1, 1, 2, 0, 1, 3, 2, 2, 1, 1, 1, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2, 1, 1, 2, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2, 1, 1, 2, 2, 1, 1, 2, 0, 2, 1, 1, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 6, 4, 0, 3, 3, 0, 0, 0, 6, 1, 1, 4, 2, 2, 1, 1, 1, 6, 2, 2, 4, 2, 2, 1, 1, 1, 3, 6, 4, 3, 3, 3, 0, 0, 0, 3, 2, 4, 4, 4, 2, 4, 4, 4, 3, 2, 5, 5, 2, 5, 5, 5, 5, 6, 6, 1, 0, 6, 6, 6, 0, 0, 7, 7, 1, 0, 7, 7, 0, 7, 0, 8, 8, 1, 0, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0592_valid : lpqSparseCertificateCheck lpqK7Order9Cert0592 = true := by
  decide +kernel

theorem lpqK7Order9Cert0592_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0592 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0592_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0592.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0592 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0592 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0592 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0592 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0592 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0592 lpqK7Order9Cert0592_semantic_valid) s

theorem lpqK7Order9Cert0592_real_primal_bound (x : Fin lpqK7Order9Cert0592.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0592 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0592 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0592 lpqK7Order9Cert0592_valid x h

def lpqK7Order9Cert0593 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1423,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 2, 1, 1, 1, 1, 3, 0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 1, 2, 1, 2, 0, 2, 1, 1, 1, 1, 2, 1, 2, 2, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 2, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 2, 1, 2, 1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 2, 5, 5, 5, 0, 0, 0, 0, 5, 1, 1, 1, 1, 2, 2, 2, 2, 5, 2, 2, 1, 1, 2, 2, 2, 2, 5, 3, 1, 3, 1, 3, 3, 3, 3, 5, 4, 1, 1, 4, 4, 4, 4, 4, 5, 2, 5, 5, 5, 5, 0, 0, 0, 6, 2, 6, 6, 6, 0, 6, 0, 0, 7, 2, 7, 7, 7, 0, 0, 7, 0, 8, 2, 8, 8, 8, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0593_valid : lpqSparseCertificateCheck lpqK7Order9Cert0593 = true := by
  decide +kernel

theorem lpqK7Order9Cert0593_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0593 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0593_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0593.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0593 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0593 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0593 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0593 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0593 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0593 lpqK7Order9Cert0593_semantic_valid) s

theorem lpqK7Order9Cert0593_real_primal_bound (x : Fin lpqK7Order9Cert0593.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0593 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0593 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0593 lpqK7Order9Cert0593_valid x h

def lpqK7Order9Cert0594 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1424,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 4, 4, 0, 0, 0, 0, 0, 4, 1, 4, 4, 1, 1, 1, 1, 1, 4, 4, 2, 4, 2, 2, 2, 2, 2, 4, 4, 4, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 0, 0, 0, 0, 5, 5, 5, 5, 0, 5, 0, 0, 0, 6, 6, 6, 6, 0, 0, 6, 0, 0, 7, 7, 7, 7, 0, 0, 0, 7, 0, 8, 8, 8, 8, 0, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0594_valid : lpqSparseCertificateCheck lpqK7Order9Cert0594 = true := by
  decide +kernel

theorem lpqK7Order9Cert0594_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0594 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0594_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0594.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0594 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0594 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0594 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0594 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0594 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0594 lpqK7Order9Cert0594_semantic_valid) s

theorem lpqK7Order9Cert0594_real_primal_bound (x : Fin lpqK7Order9Cert0594.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0594 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0594 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0594 lpqK7Order9Cert0594_valid x h

def lpqK7Order9Cert0595 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1426,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (4, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 3, 2, 2, 2, 1, 3, 0, 4, 4, 2, 3, 3, 1, 2, 3, 4, 0, 4, 2, 3, 1, 3, 2, 3, 4, 4, 0, 2, 1, 3, 3, 2, 3, 2, 2, 2, 0, 1, 1, 1, 2, 2, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 1, 3, 1, 2, 0, 2, 1, 2, 1, 3, 3, 1, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0],
  parents := [0, 7, 6, 5, 5, 8, 8, 8, 0, 8, 1, 6, 5, 7, 4, 4, 1, 7, 8, 7, 2, 5, 6, 4, 2, 4, 6, 8, 7, 6, 3, 5, 3, 4, 4, 5, 8, 7, 6, 5, 4, 4, 4, 4, 5, 8, 7, 6, 5, 5, 5, 4, 4, 5, 8, 7, 6, 5, 6, 4, 6, 4, 6, 8, 7, 6, 5, 7, 4, 4, 7, 7, 8, 7, 6, 5, 5, 8, 8, 8, 8],
  demands := [(1, 2), (1, 3), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0595_valid : lpqSparseCertificateCheck lpqK7Order9Cert0595 = true := by
  decide +kernel

theorem lpqK7Order9Cert0595_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0595 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0595_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0595.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0595 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0595 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0595 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0595 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0595 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0595 lpqK7Order9Cert0595_semantic_valid) s

theorem lpqK7Order9Cert0595_real_primal_bound (x : Fin lpqK7Order9Cert0595.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0595 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0595 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0595 lpqK7Order9Cert0595_valid x h

def lpqK7Order9Cert0596 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1431,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 4, 1, 2, 0, 2, 2, 3, 3, 1, 2, 1, 2, 2, 0, 2, 3, 1, 3, 2, 1, 2, 2, 2, 0, 1, 3, 3, 2, 1, 3, 3, 3, 1, 0, 2, 2, 1, 2, 3, 3, 1, 3, 2, 0, 2, 1, 2, 3, 1, 3, 3, 2, 2, 0, 1, 2, 4, 2, 2, 2, 1, 1, 1, 0, 3, 1, 1, 1, 1, 2, 2, 2, 3, 0],
  parents := [0, 8, 8, 8, 3, 2, 1, 6, 0, 8, 1, 8, 8, 7, 7, 1, 6, 1, 8, 8, 2, 8, 7, 2, 7, 5, 2, 8, 8, 8, 3, 3, 7, 7, 4, 3, 8, 8, 8, 4, 4, 7, 7, 4, 3, 8, 8, 5, 8, 7, 5, 7, 5, 2, 8, 6, 8, 8, 7, 7, 6, 6, 1, 8, 6, 5, 4, 7, 7, 7, 7, 3, 8, 8, 8, 8, 3, 2, 1, 6, 8],
  demands := [(0, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0596_valid : lpqSparseCertificateCheck lpqK7Order9Cert0596 = true := by
  decide +kernel

theorem lpqK7Order9Cert0596_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0596 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0596_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0596.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0596 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0596 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0596 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0596 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0596 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0596 lpqK7Order9Cert0596_semantic_valid) s

theorem lpqK7Order9Cert0596_real_primal_bound (x : Fin lpqK7Order9Cert0596.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0596 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0596 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0596 lpqK7Order9Cert0596_valid x h

def lpqK7Order9Cert0597 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1433,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 2, 1, 2, 0, 2, 2, 3, 3, 1, 2, 1, 2, 2, 0, 2, 3, 1, 3, 2, 1, 2, 2, 2, 0, 1, 3, 3, 2, 1, 3, 3, 3, 1, 0, 2, 2, 1, 2, 3, 3, 1, 3, 2, 0, 2, 1, 2, 3, 1, 3, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 8, 8, 8, 3, 2, 1, 8, 0, 8, 1, 8, 8, 7, 7, 1, 6, 1, 8, 8, 2, 8, 7, 2, 7, 5, 2, 8, 8, 8, 3, 3, 7, 7, 4, 3, 8, 8, 8, 4, 4, 7, 7, 4, 3, 8, 8, 5, 8, 7, 5, 7, 5, 2, 8, 6, 8, 8, 7, 7, 6, 6, 1, 8, 6, 5, 4, 7, 7, 7, 7, 7, 8, 8, 8, 8, 3, 2, 1, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0597_valid : lpqSparseCertificateCheck lpqK7Order9Cert0597 = true := by
  decide +kernel

theorem lpqK7Order9Cert0597_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0597 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0597_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0597.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0597 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0597 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0597 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0597 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0597 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0597 lpqK7Order9Cert0597_semantic_valid) s

theorem lpqK7Order9Cert0597_real_primal_bound (x : Fin lpqK7Order9Cert0597.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0597 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0597 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0597 lpqK7Order9Cert0597_valid x h

def lpqK7Order9Cert0598 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1436,
  edges := [(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 4, 3, 3, 3, 1, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 4, 4, 0, 4, 3, 1, 3, 3, 2, 4, 4, 4, 0, 1, 3, 3, 3, 2, 3, 3, 3, 1, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 6, 5, 4, 8, 8, 8, 0, 7, 7, 1, 5, 4, 8, 8, 1, 8, 6, 7, 6, 2, 4, 8, 2, 8, 8, 5, 7, 6, 5, 3, 3, 8, 8, 8, 4, 7, 6, 5, 4, 4, 8, 8, 8, 4, 7, 6, 5, 4, 8, 5, 8, 8, 5, 7, 6, 5, 4, 8, 8, 6, 8, 6, 7, 6, 5, 4, 8, 8, 8, 7, 7, 7, 6, 5, 4, 8, 8, 8, 8, 8],
  demands := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ))), (191, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0598_valid : lpqSparseCertificateCheck lpqK7Order9Cert0598 = true := by
  decide +kernel

theorem lpqK7Order9Cert0598_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0598 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0598_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0598.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0598 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0598 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0598 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0598 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0598 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0598 lpqK7Order9Cert0598_semantic_valid) s

theorem lpqK7Order9Cert0598_real_primal_bound (x : Fin lpqK7Order9Cert0598.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0598 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0598 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0598 lpqK7Order9Cert0598_valid x h

def lpqK7Order9Cert0599 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1438,
  edges := [(0, 8), (1, 6), (2, 5), (3, 4), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 2, 3, 3, 2, 1, 4, 0, 4, 5, 4, 3, 1, 2, 3, 4, 4, 0, 5, 4, 1, 3, 2, 3, 3, 5, 5, 0, 1, 4, 4, 3, 2, 2, 4, 4, 1, 0, 3, 3, 2, 1, 3, 3, 1, 4, 3, 0, 2, 1, 2, 3, 1, 3, 4, 3, 2, 0, 1, 2, 2, 2, 2, 3, 2, 1, 1, 0, 1, 1, 3, 3, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 5, 4, 8, 7, 7, 8, 0, 8, 1, 5, 4, 8, 7, 1, 6, 7, 8, 6, 2, 4, 8, 2, 7, 5, 7, 8, 6, 5, 3, 3, 7, 7, 8, 4, 8, 6, 5, 4, 4, 7, 7, 8, 4, 8, 6, 5, 4, 8, 5, 7, 5, 7, 8, 6, 5, 4, 8, 7, 6, 6, 7, 8, 6, 5, 4, 8, 7, 7, 7, 7, 8, 6, 5, 4, 8, 7, 7, 8, 8],
  demands := [(0, 1), (0, 2), (1, 2), (1, 4), (2, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (2 : ℚ))), (33, ((25 : ℚ) / (2 : ℚ))), (115, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0599_valid : lpqSparseCertificateCheck lpqK7Order9Cert0599 = true := by
  decide +kernel

theorem lpqK7Order9Cert0599_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0599 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0599_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0599.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0599 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0599 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0599 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0599 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0599 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0599 lpqK7Order9Cert0599_semantic_valid) s

theorem lpqK7Order9Cert0599_real_primal_bound (x : Fin lpqK7Order9Cert0599.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0599 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0599 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0599 lpqK7Order9Cert0599_valid x h

def lpqK7Order9Cert0600 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1441,
  edges := [(0, 7), (1, 6), (2, 5), (3, 4), (3, 8), (4, 7), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 6, 6, 3, 2, 5, 5, 1, 4, 6, 0, 4, 3, 4, 3, 1, 5, 2, 6, 4, 0, 3, 4, 1, 3, 5, 2, 3, 3, 3, 0, 1, 2, 2, 2, 1, 2, 4, 4, 1, 0, 3, 3, 1, 2, 5, 3, 1, 2, 3, 0, 2, 4, 1, 5, 1, 3, 2, 3, 2, 0, 4, 1, 1, 5, 5, 2, 1, 4, 4, 0, 3, 4, 2, 2, 1, 2, 1, 1, 3, 0],
  parents := [0, 6, 5, 4, 7, 8, 8, 0, 3, 7, 1, 5, 8, 3, 8, 1, 4, 6, 7, 6, 2, 8, 3, 2, 8, 4, 5, 7, 6, 5, 3, 3, 8, 8, 4, 3, 7, 6, 5, 4, 4, 8, 8, 4, 3, 7, 6, 5, 8, 3, 5, 8, 4, 5, 7, 6, 5, 8, 3, 8, 6, 4, 6, 7, 6, 5, 4, 7, 8, 8, 7, 3, 7, 6, 5, 8, 3, 8, 8, 4, 8],
  demands := [(0, 1), (0, 2), (0, 8), (1, 2), (1, 4), (2, 4), (5, 7), (6, 7)],
  weights := [49, 49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (179, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0600_valid : lpqSparseCertificateCheck lpqK7Order9Cert0600 = true := by
  decide +kernel

theorem lpqK7Order9Cert0600_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0600 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0600_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0600.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0600 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0600 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0600 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0600 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0600 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0600 lpqK7Order9Cert0600_semantic_valid) s

theorem lpqK7Order9Cert0600_real_primal_bound (x : Fin lpqK7Order9Cert0600.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0600 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0600 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0600 lpqK7Order9Cert0600_valid x h

def lpqK7Order9Cert0601 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1442,
  edges := [(0, 7), (1, 6), (2, 5), (3, 4), (3, 8), (4, 7), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 2, 3, 3, 1, 2, 4, 0, 4, 3, 4, 3, 1, 3, 2, 4, 4, 0, 3, 4, 1, 3, 3, 2, 3, 3, 3, 0, 1, 2, 2, 2, 1, 2, 4, 4, 1, 0, 3, 3, 1, 2, 3, 3, 1, 2, 3, 0, 2, 2, 1, 3, 1, 3, 2, 3, 2, 0, 2, 1, 1, 3, 3, 2, 1, 2, 2, 0, 1, 2, 2, 2, 1, 2, 1, 1, 1, 0],
  parents := [0, 6, 5, 4, 7, 8, 8, 0, 7, 7, 1, 5, 8, 3, 8, 1, 8, 6, 7, 6, 2, 8, 3, 2, 8, 8, 5, 7, 6, 5, 3, 3, 8, 8, 4, 3, 7, 6, 5, 4, 4, 8, 8, 4, 3, 7, 6, 5, 8, 3, 5, 8, 8, 5, 7, 6, 5, 8, 3, 8, 6, 8, 6, 7, 6, 5, 4, 7, 8, 8, 7, 7, 7, 6, 5, 8, 3, 8, 8, 8, 8],
  demands := [(0, 1), (0, 2), (1, 2), (1, 4), (2, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0601_valid : lpqSparseCertificateCheck lpqK7Order9Cert0601 = true := by
  decide +kernel

theorem lpqK7Order9Cert0601_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0601 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0601_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0601.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0601 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0601 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0601 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0601 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0601 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0601 lpqK7Order9Cert0601_semantic_valid) s

theorem lpqK7Order9Cert0601_real_primal_bound (x : Fin lpqK7Order9Cert0601.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0601 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0601 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0601 lpqK7Order9Cert0601_valid x h

def lpqK7Order9Cert0602 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1446,
  edges := [(0, 8), (1, 7), (2, 6), (3, 4), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 4, 3, 2, 2, 3, 1, 4, 0, 3, 4, 3, 2, 2, 1, 3, 3, 3, 0, 5, 4, 3, 1, 2, 2, 4, 4, 5, 0, 1, 2, 4, 3, 3, 3, 3, 4, 1, 0, 1, 3, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 1, 4, 3, 2, 0, 1, 1, 3, 1, 2, 3, 2, 1, 1, 0, 2, 1, 3, 2, 3, 2, 1, 1, 2, 0],
  parents := [0, 7, 6, 4, 5, 8, 8, 5, 0, 8, 1, 6, 4, 5, 7, 7, 1, 5, 8, 7, 2, 4, 5, 7, 2, 6, 6, 8, 7, 6, 3, 3, 4, 7, 5, 5, 8, 7, 6, 4, 4, 4, 7, 5, 5, 8, 7, 6, 4, 5, 5, 7, 5, 5, 8, 7, 6, 4, 5, 7, 6, 6, 6, 8, 7, 6, 4, 5, 7, 7, 7, 5, 8, 7, 6, 4, 5, 8, 8, 5, 8],
  demands := [(0, 1), (0, 3), (1, 3), (2, 4), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0602_valid : lpqSparseCertificateCheck lpqK7Order9Cert0602 = true := by
  decide +kernel

theorem lpqK7Order9Cert0602_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0602 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0602_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0602.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0602 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0602 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0602 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0602 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0602 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0602 lpqK7Order9Cert0602_semantic_valid) s

theorem lpqK7Order9Cert0602_real_primal_bound (x : Fin lpqK7Order9Cert0602.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0602 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0602 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0602 lpqK7Order9Cert0602_valid x h

def lpqK7Order9Cert0603 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1447,
  edges := [(0, 7), (1, 6), (2, 4), (3, 5), (3, 8), (4, 8), (5, 6), (5, 7), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 2, 3, 1, 2, 4, 0, 4, 3, 3, 2, 1, 3, 2, 4, 4, 0, 3, 1, 4, 3, 3, 2, 3, 3, 3, 0, 2, 1, 2, 2, 1, 3, 3, 1, 2, 0, 3, 2, 2, 1, 2, 2, 4, 1, 3, 0, 1, 1, 2, 3, 1, 3, 2, 2, 1, 0, 2, 1, 1, 3, 3, 2, 2, 1, 2, 0, 1, 2, 2, 2, 1, 1, 2, 1, 1, 0],
  parents := [0, 6, 4, 5, 8, 7, 5, 0, 7, 7, 1, 4, 5, 8, 6, 1, 5, 6, 7, 6, 2, 8, 2, 3, 8, 8, 4, 7, 6, 4, 3, 8, 3, 5, 5, 3, 7, 6, 4, 8, 4, 3, 8, 8, 4, 7, 6, 4, 5, 8, 5, 5, 5, 3, 7, 6, 4, 5, 8, 6, 6, 5, 6, 7, 6, 4, 5, 8, 7, 5, 7, 7, 7, 6, 4, 8, 8, 3, 8, 8, 8],
  demands := [(0, 1), (0, 2), (1, 2), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0603_valid : lpqSparseCertificateCheck lpqK7Order9Cert0603 = true := by
  decide +kernel

theorem lpqK7Order9Cert0603_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0603 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0603_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0603.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0603 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0603 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0603 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0603 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0603 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0603 lpqK7Order9Cert0603_semantic_valid) s

theorem lpqK7Order9Cert0603_real_primal_bound (x : Fin lpqK7Order9Cert0603.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0603 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0603 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0603 lpqK7Order9Cert0603_valid x h

def lpqK7Order9Cert0604 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1450,
  edges := [(0, 8), (1, 6), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 2, 3, 3, 5, 4, 1, 6, 0, 4, 4, 3, 3, 1, 2, 5, 2, 4, 0, 2, 3, 1, 3, 2, 1, 2, 4, 2, 0, 1, 3, 3, 2, 1, 3, 3, 3, 1, 0, 2, 2, 1, 2, 3, 3, 1, 3, 2, 0, 2, 1, 2, 5, 1, 3, 3, 2, 2, 0, 1, 4, 4, 2, 2, 2, 1, 1, 1, 0, 3, 1, 5, 1, 1, 2, 2, 4, 3, 0],
  parents := [0, 6, 8, 8, 3, 2, 7, 5, 0, 8, 1, 5, 4, 7, 7, 1, 6, 3, 8, 6, 2, 8, 7, 2, 7, 5, 2, 8, 6, 8, 3, 3, 7, 7, 4, 3, 8, 6, 8, 4, 4, 7, 7, 4, 3, 8, 6, 5, 8, 7, 5, 7, 5, 2, 8, 6, 5, 4, 7, 7, 6, 6, 3, 8, 6, 5, 4, 7, 7, 7, 7, 3, 8, 6, 8, 8, 3, 2, 7, 5, 8],
  demands := [(0, 1), (0, 7), (1, 2), (1, 3), (6, 8)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(33, ((24 : ℚ) / (1 : ℚ))), (97, ((1 : ℚ) / (1 : ℚ))), (255, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0604_valid : lpqSparseCertificateCheck lpqK7Order9Cert0604 = true := by
  decide +kernel

theorem lpqK7Order9Cert0604_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0604 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0604_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0604.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0604 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0604 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0604 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0604 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0604 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0604 lpqK7Order9Cert0604_semantic_valid) s

theorem lpqK7Order9Cert0604_real_primal_bound (x : Fin lpqK7Order9Cert0604.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0604 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0604 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0604 lpqK7Order9Cert0604_valid x h

def lpqK7Order9Cert0605 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1453,
  edges := [(0, 8), (1, 6), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 3, 3, 2, 1, 4, 0, 4, 4, 3, 3, 1, 2, 3, 2, 4, 0, 2, 3, 1, 3, 2, 1, 2, 4, 2, 0, 1, 3, 3, 2, 1, 3, 3, 3, 1, 0, 2, 2, 1, 2, 3, 3, 1, 3, 2, 0, 2, 1, 2, 3, 1, 3, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 3, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 6, 8, 8, 3, 2, 7, 8, 0, 8, 1, 5, 4, 7, 7, 1, 6, 7, 8, 6, 2, 8, 7, 2, 7, 5, 2, 8, 6, 8, 3, 3, 7, 7, 4, 3, 8, 6, 8, 4, 4, 7, 7, 4, 3, 8, 6, 5, 8, 7, 5, 7, 5, 2, 8, 6, 5, 4, 7, 7, 6, 6, 7, 8, 6, 5, 4, 7, 7, 7, 7, 7, 8, 6, 8, 8, 3, 2, 7, 8, 8],
  demands := [(0, 1), (1, 2), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0605_valid : lpqSparseCertificateCheck lpqK7Order9Cert0605 = true := by
  decide +kernel

theorem lpqK7Order9Cert0605_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0605 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0605_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0605.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0605 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0605 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0605 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0605 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0605 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0605 lpqK7Order9Cert0605_semantic_valid) s

theorem lpqK7Order9Cert0605_real_primal_bound (x : Fin lpqK7Order9Cert0605.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0605 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0605 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0605 lpqK7Order9Cert0605_valid x h

def lpqK7Order9Cert0606 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1454,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 2, 1, 1, 3, 0, 4, 4, 3, 3, 1, 2, 2, 3, 4, 0, 4, 3, 1, 3, 2, 2, 3, 4, 4, 0, 1, 3, 3, 2, 2, 2, 3, 3, 1, 0, 2, 2, 1, 1, 2, 3, 1, 3, 2, 0, 2, 1, 1, 2, 1, 3, 3, 2, 2, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 2, 1, 2, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 6, 5, 4, 7, 7, 7, 0, 0, 7, 1, 5, 4, 7, 7, 1, 6, 6, 7, 6, 2, 4, 7, 2, 7, 5, 5, 7, 6, 5, 3, 3, 7, 7, 4, 4, 7, 6, 5, 4, 4, 7, 7, 4, 4, 7, 6, 5, 4, 7, 5, 7, 5, 5, 7, 6, 5, 4, 7, 7, 6, 6, 6, 7, 6, 5, 4, 7, 7, 7, 7, 0, 8, 6, 5, 4, 8, 8, 8, 0, 8],
  demands := [(1, 2), (1, 3), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0606_valid : lpqSparseCertificateCheck lpqK7Order9Cert0606 = true := by
  decide +kernel

theorem lpqK7Order9Cert0606_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0606 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0606_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0606.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0606 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0606 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0606 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0606 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0606 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0606 lpqK7Order9Cert0606_semantic_valid) s

theorem lpqK7Order9Cert0606_real_primal_bound (x : Fin lpqK7Order9Cert0606.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0606 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0606 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0606 lpqK7Order9Cert0606_valid x h

def lpqK7Order9Cert0607 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1463,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (5, 8), (6, 7)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 2, 3, 4, 1, 2, 0, 3, 2, 3, 2, 1, 2, 1, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 3, 2, 1, 3, 3, 2, 1, 0, 3, 2, 1, 2, 2, 2, 1, 2, 3, 0, 1, 2, 1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 4, 2, 1, 2, 1, 2, 1, 0, 3, 1, 1, 2, 1, 2, 1, 2, 3, 0],
  parents := [0, 8, 5, 8, 3, 8, 1, 6, 0, 8, 1, 5, 8, 7, 6, 1, 6, 1, 8, 6, 2, 8, 7, 2, 5, 2, 5, 8, 8, 7, 3, 3, 8, 7, 4, 3, 8, 8, 7, 4, 4, 8, 7, 4, 3, 8, 6, 5, 8, 7, 5, 5, 2, 5, 8, 6, 5, 8, 7, 6, 6, 6, 1, 8, 6, 7, 4, 7, 2, 7, 7, 5, 8, 8, 5, 8, 3, 8, 1, 6, 8],
  demands := [(0, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0607_valid : lpqSparseCertificateCheck lpqK7Order9Cert0607 = true := by
  decide +kernel

theorem lpqK7Order9Cert0607_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0607 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0607_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0607.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0607 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0607 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0607 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0607 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0607 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0607 lpqK7Order9Cert0607_semantic_valid) s

theorem lpqK7Order9Cert0607_real_primal_bound (x : Fin lpqK7Order9Cert0607.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0607 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0607 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0607 lpqK7Order9Cert0607_valid x h

def lpqK7Order9Cert0608 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1465,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 2, 3, 2, 1, 2, 0, 3, 2, 3, 2, 1, 2, 1, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 3, 2, 1, 3, 3, 2, 1, 0, 3, 2, 1, 2, 2, 2, 1, 2, 3, 0, 1, 2, 1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0],
  parents := [0, 8, 5, 8, 3, 8, 1, 8, 0, 8, 1, 5, 8, 7, 6, 1, 6, 1, 8, 6, 2, 8, 7, 2, 5, 2, 5, 8, 8, 7, 3, 3, 8, 7, 4, 3, 8, 8, 7, 4, 4, 8, 7, 4, 3, 8, 6, 5, 8, 7, 5, 5, 2, 5, 8, 6, 5, 8, 7, 6, 6, 6, 1, 8, 6, 7, 4, 7, 2, 7, 7, 7, 8, 8, 5, 8, 3, 8, 1, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0608_valid : lpqSparseCertificateCheck lpqK7Order9Cert0608 = true := by
  decide +kernel

theorem lpqK7Order9Cert0608_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0608 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0608_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0608.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0608 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0608 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0608 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0608 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0608 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0608 lpqK7Order9Cert0608_semantic_valid) s

theorem lpqK7Order9Cert0608_real_primal_bound (x : Fin lpqK7Order9Cert0608.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0608 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0608 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0608 lpqK7Order9Cert0608_valid x h

def lpqK7Order9Cert0609 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1466,
  edges := [(0, 8), (1, 7), (2, 5), (3, 4), (3, 8), (4, 6), (5, 7), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 2, 3, 4, 2, 3, 1, 4, 0, 3, 4, 3, 2, 2, 1, 3, 5, 3, 0, 5, 4, 1, 3, 2, 4, 2, 4, 5, 0, 1, 4, 2, 3, 1, 3, 3, 4, 1, 0, 3, 1, 2, 2, 4, 2, 1, 4, 3, 0, 2, 1, 3, 2, 2, 3, 2, 1, 2, 0, 1, 1, 3, 1, 2, 3, 2, 1, 1, 0, 2, 1, 3, 4, 1, 2, 3, 1, 2, 0],
  parents := [0, 7, 5, 8, 3, 7, 8, 6, 0, 8, 1, 5, 4, 6, 7, 7, 1, 6, 8, 7, 2, 4, 6, 2, 7, 5, 6, 8, 7, 5, 3, 3, 7, 4, 6, 3, 8, 7, 5, 4, 4, 7, 4, 6, 3, 8, 7, 5, 4, 6, 5, 7, 5, 6, 8, 7, 5, 4, 6, 7, 6, 6, 6, 8, 7, 5, 4, 6, 7, 7, 7, 6, 8, 7, 5, 8, 3, 7, 8, 6, 8],
  demands := [(0, 1), (0, 5), (1, 3), (2, 4), (2, 8), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(83, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0609_valid : lpqSparseCertificateCheck lpqK7Order9Cert0609 = true := by
  decide +kernel

theorem lpqK7Order9Cert0609_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0609 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0609_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0609.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0609 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0609 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0609 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0609 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0609 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0609 lpqK7Order9Cert0609_semantic_valid) s

theorem lpqK7Order9Cert0609_real_primal_bound (x : Fin lpqK7Order9Cert0609.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0609 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0609 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0609 lpqK7Order9Cert0609_valid x h

def lpqK7Order9Cert0610 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1467,
  edges := [(0, 8), (1, 6), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 6, 3, 2, 3, 4, 5, 2, 1, 6, 0, 3, 6, 5, 2, 1, 4, 5, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 6, 3, 0, 1, 4, 5, 2, 1, 3, 5, 2, 1, 0, 3, 4, 1, 2, 4, 2, 1, 4, 3, 0, 1, 2, 3, 5, 1, 2, 5, 4, 1, 0, 3, 4, 2, 4, 1, 2, 1, 2, 3, 0, 1, 1, 5, 2, 1, 2, 3, 4, 1, 0],
  parents := [0, 6, 7, 8, 3, 2, 5, 8, 0, 8, 1, 5, 4, 7, 6, 1, 2, 7, 8, 6, 2, 4, 7, 2, 5, 2, 7, 8, 6, 7, 3, 3, 2, 5, 4, 3, 8, 6, 7, 4, 4, 2, 5, 4, 3, 8, 6, 5, 4, 7, 5, 5, 2, 7, 8, 6, 5, 4, 7, 6, 6, 2, 7, 8, 6, 7, 4, 7, 2, 5, 7, 7, 8, 6, 7, 8, 3, 2, 5, 8, 8],
  demands := [(0, 1), (0, 5), (1, 3), (1, 7), (3, 5), (4, 6), (6, 8)],
  weights := [49, 25, 49, 25, 25, 25, 25],
  dualCuts := [(49, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0610_valid : lpqSparseCertificateCheck lpqK7Order9Cert0610 = true := by
  decide +kernel

theorem lpqK7Order9Cert0610_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0610 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0610_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0610.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0610 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0610 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0610 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0610 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0610 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0610 lpqK7Order9Cert0610_semantic_valid) s

theorem lpqK7Order9Cert0610_real_primal_bound (x : Fin lpqK7Order9Cert0610.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0610 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0610 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0610 lpqK7Order9Cert0610_valid x h

def lpqK7Order9Cert0611 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1468,
  edges := [(0, 7), (1, 6), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 2, 4, 3, 1, 2, 4, 0, 3, 3, 4, 2, 1, 3, 2, 3, 3, 0, 2, 3, 1, 2, 2, 1, 3, 3, 2, 0, 1, 3, 2, 2, 1, 2, 4, 3, 1, 0, 4, 3, 1, 2, 4, 2, 1, 3, 4, 0, 1, 3, 2, 3, 1, 2, 2, 3, 1, 0, 2, 1, 1, 3, 2, 2, 1, 3, 2, 0, 1, 2, 2, 1, 1, 2, 2, 1, 1, 0],
  parents := [0, 6, 8, 4, 7, 2, 8, 0, 7, 7, 1, 5, 8, 3, 6, 1, 8, 6, 7, 6, 2, 8, 3, 2, 5, 8, 2, 7, 6, 8, 3, 3, 2, 8, 4, 3, 7, 6, 8, 4, 4, 2, 8, 4, 3, 7, 6, 5, 8, 3, 5, 5, 8, 2, 7, 6, 5, 8, 3, 6, 6, 8, 6, 7, 6, 8, 4, 7, 2, 8, 7, 7, 7, 6, 8, 8, 3, 2, 8, 8, 8],
  demands := [(0, 1), (0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0611_valid : lpqSparseCertificateCheck lpqK7Order9Cert0611 = true := by
  decide +kernel

theorem lpqK7Order9Cert0611_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0611 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0611_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0611.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0611 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0611 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0611 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0611 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0611 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0611 lpqK7Order9Cert0611_semantic_valid) s

theorem lpqK7Order9Cert0611_real_primal_bound (x : Fin lpqK7Order9Cert0611.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0611 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0611 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0611 lpqK7Order9Cert0611_valid x h

def lpqK7Order9Cert0612 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1474,
  edges := [(0, 8), (1, 6), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 3, 2, 1, 4, 0, 3, 4, 3, 2, 1, 2, 3, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 4, 3, 0, 1, 2, 3, 2, 1, 3, 3, 2, 1, 0, 3, 2, 1, 2, 2, 2, 1, 2, 3, 0, 1, 2, 1, 3, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 3, 2, 1, 2, 1, 2, 1, 0],
  parents := [0, 6, 5, 8, 3, 8, 5, 8, 0, 8, 1, 5, 8, 7, 6, 1, 6, 5, 8, 6, 2, 8, 7, 2, 5, 2, 5, 8, 6, 7, 3, 3, 8, 7, 4, 3, 8, 6, 7, 4, 4, 8, 7, 4, 3, 8, 6, 5, 8, 7, 5, 5, 2, 5, 8, 6, 5, 8, 7, 6, 6, 6, 5, 8, 6, 7, 4, 7, 2, 7, 7, 7, 8, 6, 5, 8, 3, 8, 5, 8, 8],
  demands := [(0, 1), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0612_valid : lpqSparseCertificateCheck lpqK7Order9Cert0612 = true := by
  decide +kernel

theorem lpqK7Order9Cert0612_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0612 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0612_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0612.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0612 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0612 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0612 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0612 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0612 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0612 lpqK7Order9Cert0612_semantic_valid) s

theorem lpqK7Order9Cert0612_real_primal_bound (x : Fin lpqK7Order9Cert0612.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0612 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0612 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0612 lpqK7Order9Cert0612_valid x h

def lpqK7Order9Cert0613 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1479,
  edges := [(0, 8), (1, 5), (2, 4), (3, 7), (3, 8), (4, 7), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 2, 4, 3, 2, 3, 1, 4, 0, 5, 4, 4, 1, 2, 3, 3, 5, 5, 0, 3, 1, 4, 3, 2, 4, 2, 4, 3, 0, 2, 3, 2, 1, 1, 4, 4, 1, 2, 0, 3, 2, 1, 3, 3, 1, 4, 3, 3, 0, 1, 2, 2, 2, 2, 3, 2, 2, 1, 0, 1, 1, 3, 3, 2, 1, 1, 2, 1, 0, 2, 1, 3, 4, 1, 3, 2, 1, 2, 0],
  parents := [0, 5, 4, 8, 7, 6, 8, 3, 0, 8, 1, 4, 7, 7, 1, 5, 6, 6, 8, 5, 2, 7, 2, 6, 7, 4, 3, 8, 5, 4, 3, 7, 6, 7, 3, 3, 8, 5, 4, 7, 4, 6, 7, 4, 3, 8, 5, 4, 7, 7, 5, 5, 6, 6, 8, 5, 4, 7, 7, 6, 6, 6, 6, 8, 5, 4, 7, 7, 6, 7, 7, 3, 8, 5, 4, 8, 7, 6, 8, 3, 8],
  demands := [(0, 1), (0, 4), (1, 3), (1, 4), (2, 5), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (2 : ℚ))), (17, ((25 : ℚ) / (2 : ℚ))), (27, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0613_valid : lpqSparseCertificateCheck lpqK7Order9Cert0613 = true := by
  decide +kernel

theorem lpqK7Order9Cert0613_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0613 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0613_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0613.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0613 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0613 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0613 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0613 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0613 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0613 lpqK7Order9Cert0613_semantic_valid) s

theorem lpqK7Order9Cert0613_real_primal_bound (x : Fin lpqK7Order9Cert0613.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0613 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0613 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0613 lpqK7Order9Cert0613_valid x h

def lpqK7Order9Cert0614 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1480,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 8, 2, 6, 4, 5, 3, 7, 1, 8, 0, 6, 2, 4, 3, 5, 1, 7, 2, 6, 0, 4, 2, 3, 1, 5, 1, 6, 2, 4, 0, 2, 1, 3, 1, 5, 4, 4, 2, 2, 0, 1, 1, 3, 3, 5, 3, 3, 1, 1, 0, 2, 2, 4, 3, 5, 1, 3, 1, 2, 0, 4, 2, 7, 1, 5, 1, 3, 2, 4, 0, 6, 1, 7, 1, 5, 3, 4, 2, 6, 0],
  parents := [0, 7, 8, 5, 6, 4, 2, 3, 0, 8, 1, 6, 7, 5, 3, 4, 1, 2, 8, 7, 2, 5, 6, 4, 2, 3, 2, 8, 7, 6, 3, 5, 3, 4, 3, 2, 8, 7, 6, 5, 4, 4, 4, 3, 2, 8, 7, 6, 5, 5, 5, 4, 3, 2, 8, 7, 6, 5, 6, 4, 6, 3, 2, 8, 7, 6, 7, 5, 3, 4, 7, 2, 8, 7, 8, 5, 6, 4, 2, 3, 8],
  demands := [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (5, 8), (6, 7), (7, 8)],
  weights := [81, 49, 25, 49, 25, 25, 25, 25, 49],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (93, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0614_valid : lpqSparseCertificateCheck lpqK7Order9Cert0614 = true := by
  decide +kernel

theorem lpqK7Order9Cert0614_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0614 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0614_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0614.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0614 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0614 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0614 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0614 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0614 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0614 lpqK7Order9Cert0614_semantic_valid) s

theorem lpqK7Order9Cert0614_real_primal_bound (x : Fin lpqK7Order9Cert0614.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0614 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0614 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0614 lpqK7Order9Cert0614_valid x h

def lpqK7Order9Cert0615 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1481,
  edges := [(0, 8), (1, 6), (2, 5), (2, 8), (3, 4), (3, 7), (4, 5), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 4, 3, 3, 2, 1, 4, 0, 4, 3, 4, 5, 1, 2, 3, 2, 4, 0, 3, 2, 1, 3, 2, 1, 3, 3, 3, 0, 1, 2, 2, 1, 2, 4, 4, 2, 1, 0, 1, 3, 2, 3, 3, 5, 1, 2, 1, 0, 4, 3, 2, 3, 1, 3, 2, 3, 4, 0, 1, 2, 2, 2, 2, 1, 2, 3, 1, 0, 1, 1, 3, 1, 2, 3, 2, 2, 1, 0],
  parents := [0, 6, 8, 7, 5, 2, 7, 8, 0, 8, 1, 8, 7, 3, 4, 1, 6, 7, 8, 6, 2, 4, 5, 2, 7, 8, 2, 8, 6, 5, 3, 3, 4, 7, 3, 7, 8, 6, 5, 4, 4, 4, 7, 3, 7, 8, 6, 5, 4, 5, 5, 7, 8, 2, 8, 6, 8, 7, 3, 4, 6, 6, 7, 8, 6, 8, 7, 3, 4, 7, 7, 7, 8, 6, 8, 7, 5, 2, 7, 8, 8],
  demands := [(0, 1), (0, 4), (1, 2), (1, 4), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0615_valid : lpqSparseCertificateCheck lpqK7Order9Cert0615 = true := by
  decide +kernel

theorem lpqK7Order9Cert0615_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0615 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0615_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0615.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0615 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0615 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0615 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0615 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0615 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0615 lpqK7Order9Cert0615_semantic_valid) s

theorem lpqK7Order9Cert0615_real_primal_bound (x : Fin lpqK7Order9Cert0615.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0615 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0615 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0615 lpqK7Order9Cert0615_valid x h

def lpqK7Order9Cert0616 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1483,
  edges := [(0, 6), (1, 5), (2, 6), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 4, 5, 5, 1, 4, 3, 6, 0, 4, 4, 3, 1, 5, 2, 3, 2, 4, 0, 2, 3, 3, 1, 2, 1, 4, 4, 2, 0, 1, 3, 3, 2, 1, 5, 3, 3, 1, 0, 2, 4, 1, 2, 5, 1, 3, 3, 2, 0, 4, 1, 2, 1, 5, 1, 3, 4, 4, 0, 3, 2, 4, 2, 2, 2, 1, 1, 3, 0, 1, 3, 3, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 5, 6, 8, 3, 7, 0, 8, 2, 6, 1, 8, 4, 7, 1, 2, 5, 7, 6, 5, 2, 8, 3, 7, 2, 8, 2, 6, 5, 8, 3, 3, 7, 2, 4, 3, 6, 5, 8, 4, 4, 7, 2, 4, 3, 6, 5, 8, 4, 7, 5, 2, 5, 7, 6, 5, 6, 8, 3, 7, 6, 8, 2, 6, 5, 8, 4, 7, 7, 2, 7, 7, 6, 5, 8, 8, 3, 7, 2, 8, 8],
  demands := [(0, 1), (0, 3), (0, 7), (1, 2), (1, 3), (4, 6), (5, 6)],
  weights := [49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (221, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0616_valid : lpqSparseCertificateCheck lpqK7Order9Cert0616 = true := by
  decide +kernel

theorem lpqK7Order9Cert0616_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0616 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0616_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0616.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0616 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0616 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0616 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0616 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0616 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0616 lpqK7Order9Cert0616_semantic_valid) s

theorem lpqK7Order9Cert0616_real_primal_bound (x : Fin lpqK7Order9Cert0616.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0616 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0616 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0616 lpqK7Order9Cert0616_valid x h

def lpqK7Order9Cert0617 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1484,
  edges := [(0, 7), (1, 5), (2, 6), (2, 7), (3, 4), (3, 8), (4, 6), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 4, 3, 3, 1, 2, 4, 0, 4, 3, 4, 1, 3, 3, 2, 2, 4, 0, 3, 2, 3, 1, 1, 2, 3, 3, 3, 0, 1, 2, 2, 2, 1, 4, 4, 2, 1, 0, 3, 1, 3, 2, 3, 1, 3, 2, 3, 0, 2, 2, 1, 3, 3, 1, 2, 1, 2, 0, 2, 1, 1, 3, 1, 2, 3, 2, 2, 0, 1, 2, 2, 2, 1, 2, 1, 1, 1, 0],
  parents := [0, 5, 7, 8, 6, 8, 2, 0, 7, 7, 1, 6, 8, 3, 1, 8, 8, 5, 7, 5, 2, 4, 6, 8, 2, 2, 6, 7, 5, 6, 3, 3, 8, 4, 8, 3, 7, 5, 6, 4, 4, 8, 4, 8, 3, 7, 5, 6, 8, 3, 5, 8, 8, 5, 7, 5, 6, 4, 6, 8, 6, 2, 6, 7, 5, 7, 8, 6, 8, 2, 7, 7, 7, 5, 6, 8, 3, 8, 8, 8, 8],
  demands := [(0, 1), (0, 4), (1, 2), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0617_valid : lpqSparseCertificateCheck lpqK7Order9Cert0617 = true := by
  decide +kernel

theorem lpqK7Order9Cert0617_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0617 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0617_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0617.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0617 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0617 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0617 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0617 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0617 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0617 lpqK7Order9Cert0617_semantic_valid) s

theorem lpqK7Order9Cert0617_real_primal_bound (x : Fin lpqK7Order9Cert0617.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0617 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0617 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0617 lpqK7Order9Cert0617_valid x h

def lpqK7Order9Cert0618 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1491,
  edges := [(0, 8), (1, 4), (2, 6), (2, 8), (3, 5), (3, 7), (4, 7), (5, 6), (5, 8), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 3, 2, 3, 2, 1, 4, 0, 4, 3, 1, 4, 3, 2, 3, 2, 4, 0, 3, 3, 2, 1, 2, 1, 3, 3, 3, 0, 2, 1, 2, 1, 2, 3, 1, 3, 2, 0, 3, 2, 1, 2, 2, 4, 2, 1, 3, 0, 1, 2, 1, 3, 3, 1, 2, 2, 1, 0, 1, 2, 2, 2, 2, 1, 1, 2, 1, 0, 1, 1, 3, 1, 2, 2, 1, 2, 1, 0],
  parents := [0, 4, 8, 5, 7, 8, 2, 8, 0, 8, 1, 6, 7, 1, 3, 7, 4, 7, 8, 4, 2, 5, 7, 6, 2, 6, 2, 8, 4, 6, 3, 7, 3, 5, 3, 5, 8, 4, 6, 7, 4, 3, 7, 4, 7, 8, 4, 6, 5, 7, 5, 5, 3, 5, 8, 4, 6, 5, 7, 6, 6, 6, 2, 8, 4, 6, 7, 7, 3, 7, 7, 7, 8, 4, 8, 5, 7, 8, 2, 8, 8],
  demands := [(0, 1), (1, 2), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0618_valid : lpqSparseCertificateCheck lpqK7Order9Cert0618 = true := by
  decide +kernel

theorem lpqK7Order9Cert0618_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0618 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0618_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0618.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0618 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0618 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0618 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0618 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0618 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0618 lpqK7Order9Cert0618_semantic_valid) s

theorem lpqK7Order9Cert0618_real_primal_bound (x : Fin lpqK7Order9Cert0618.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0618 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0618 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0618 lpqK7Order9Cert0618_valid x h

def lpqK7Order9Cert0619 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1493,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 8), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7)],
  sideColors := [0, 0, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 2, 2, 3, 4, 3, 1, 4, 0, 3, 4, 2, 3, 2, 1, 3, 5, 3, 0, 3, 3, 2, 1, 2, 4, 2, 4, 3, 0, 2, 1, 2, 3, 1, 2, 2, 3, 2, 0, 1, 2, 1, 1, 3, 3, 2, 1, 1, 0, 1, 2, 2, 4, 2, 1, 2, 2, 1, 0, 1, 3, 3, 1, 2, 3, 1, 2, 1, 0, 2, 1, 3, 4, 1, 1, 2, 3, 2, 0],
  parents := [0, 7, 6, 8, 8, 3, 5, 4, 0, 8, 1, 6, 5, 7, 4, 7, 1, 4, 8, 7, 2, 5, 5, 6, 2, 6, 3, 8, 7, 6, 3, 5, 3, 5, 4, 3, 8, 7, 6, 5, 4, 4, 5, 4, 4, 8, 7, 6, 5, 5, 5, 5, 4, 3, 8, 7, 6, 5, 5, 6, 6, 6, 3, 8, 7, 6, 5, 7, 4, 7, 7, 4, 8, 7, 6, 8, 8, 3, 5, 4, 8],
  demands := [(0, 1), (0, 6), (1, 3), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0619_valid : lpqSparseCertificateCheck lpqK7Order9Cert0619 = true := by
  decide +kernel

theorem lpqK7Order9Cert0619_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0619 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0619_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0619.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0619 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0619 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0619 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0619 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0619 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0619 lpqK7Order9Cert0619_semantic_valid) s

theorem lpqK7Order9Cert0619_real_primal_bound (x : Fin lpqK7Order9Cert0619.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0619 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0619 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0619 lpqK7Order9Cert0619_valid x h

def lpqK7Order9Cert0620 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1494,
  edges := [(0, 8), (1, 7), (2, 5), (2, 6), (3, 4), (3, 8), (4, 6), (5, 7), (5, 8), (6, 7)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 4, 3, 1, 4, 0, 3, 4, 3, 2, 2, 1, 3, 3, 3, 0, 3, 2, 1, 1, 2, 2, 2, 4, 3, 0, 1, 2, 2, 3, 1, 3, 3, 2, 1, 0, 3, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 4, 2, 1, 2, 1, 2, 0, 1, 3, 3, 1, 2, 3, 2, 1, 1, 0, 2, 1, 3, 2, 1, 2, 1, 3, 2, 0],
  parents := [0, 7, 5, 8, 3, 8, 4, 5, 0, 8, 1, 5, 8, 6, 7, 7, 1, 5, 8, 7, 2, 8, 6, 2, 2, 5, 5, 8, 7, 6, 3, 3, 8, 4, 6, 3, 8, 7, 6, 4, 4, 8, 4, 6, 3, 8, 7, 5, 8, 6, 5, 2, 5, 5, 8, 7, 6, 4, 6, 2, 6, 6, 5, 8, 7, 5, 8, 6, 7, 7, 7, 5, 8, 7, 5, 8, 3, 8, 4, 5, 8],
  demands := [(0, 1), (0, 6), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0620_valid : lpqSparseCertificateCheck lpqK7Order9Cert0620 = true := by
  decide +kernel

theorem lpqK7Order9Cert0620_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0620 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0620_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0620.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0620 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0620 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0620 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0620 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0620 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0620 lpqK7Order9Cert0620_semantic_valid) s

theorem lpqK7Order9Cert0620_real_primal_bound (x : Fin lpqK7Order9Cert0620.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0620 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0620 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0620 lpqK7Order9Cert0620_valid x h

def lpqK7Order9Cert0621 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1495,
  edges := [(0, 7), (1, 6), (2, 5), (2, 8), (3, 4), (3, 7), (4, 5), (4, 8), (5, 6), (6, 8), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 4, 3, 1, 2, 4, 0, 3, 4, 3, 2, 1, 3, 2, 3, 3, 0, 3, 2, 1, 2, 2, 1, 2, 4, 3, 0, 1, 2, 3, 1, 2, 3, 3, 2, 1, 0, 1, 2, 2, 1, 4, 2, 1, 2, 1, 0, 1, 3, 2, 3, 1, 2, 3, 2, 1, 0, 2, 1, 1, 3, 2, 1, 2, 3, 2, 0, 1, 2, 2, 1, 2, 1, 2, 1, 1, 0],
  parents := [0, 6, 8, 7, 3, 4, 8, 0, 7, 7, 1, 5, 4, 5, 6, 1, 8, 6, 7, 6, 2, 4, 5, 2, 5, 8, 2, 7, 6, 5, 3, 3, 4, 5, 3, 4, 7, 6, 5, 4, 4, 4, 5, 3, 4, 7, 6, 5, 4, 5, 5, 5, 8, 2, 7, 6, 5, 4, 5, 6, 6, 8, 6, 7, 6, 8, 7, 3, 4, 8, 7, 7, 7, 6, 8, 4, 8, 2, 8, 8, 8],
  demands := [(0, 1), (0, 5), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0621_valid : lpqSparseCertificateCheck lpqK7Order9Cert0621 = true := by
  decide +kernel

theorem lpqK7Order9Cert0621_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0621 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0621_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0621.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0621 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0621 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0621 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0621 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0621 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0621 lpqK7Order9Cert0621_semantic_valid) s

theorem lpqK7Order9Cert0621_real_primal_bound (x : Fin lpqK7Order9Cert0621.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0621 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0621 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0621 lpqK7Order9Cert0621_valid x h

def lpqK7Order9Cert0622 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1507,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 8), (3, 4), (3, 7), (4, 6), (5, 6), (6, 7)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 5, 3, 4, 3, 1, 2, 0, 2, 2, 3, 3, 2, 1, 1, 2, 2, 0, 4, 3, 1, 2, 3, 1, 4, 2, 4, 0, 1, 3, 2, 1, 3, 5, 3, 3, 1, 0, 2, 1, 2, 4, 3, 3, 1, 3, 2, 0, 1, 2, 2, 4, 2, 2, 2, 1, 1, 0, 1, 3, 3, 1, 3, 1, 2, 2, 1, 0, 2, 1, 1, 1, 3, 4, 2, 3, 2, 0],
  parents := [0, 8, 8, 7, 3, 2, 7, 1, 0, 8, 1, 8, 7, 3, 6, 7, 1, 1, 8, 8, 2, 4, 6, 2, 5, 6, 2, 8, 7, 5, 3, 3, 6, 4, 3, 1, 8, 7, 5, 4, 4, 6, 4, 3, 1, 8, 8, 5, 4, 6, 5, 5, 6, 2, 8, 7, 5, 4, 6, 6, 6, 6, 2, 8, 7, 8, 7, 3, 6, 7, 7, 1, 8, 8, 8, 7, 3, 2, 7, 1, 8],
  demands := [(0, 3), (0, 6), (2, 3), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(108, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0622_valid : lpqSparseCertificateCheck lpqK7Order9Cert0622 = true := by
  decide +kernel

theorem lpqK7Order9Cert0622_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0622 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0622_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0622.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0622 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0622 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0622 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0622 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0622 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0622 lpqK7Order9Cert0622_semantic_valid) s

theorem lpqK7Order9Cert0622_real_primal_bound (x : Fin lpqK7Order9Cert0622.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0622 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0622 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0622 lpqK7Order9Cert0622_valid x h

def lpqK7Order9Cert0623 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1509,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (6, 7), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 4, 3, 2, 1, 2, 0, 3, 2, 3, 2, 1, 2, 1, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 4, 3, 2, 1, 3, 3, 2, 1, 0, 3, 2, 1, 2, 4, 2, 1, 4, 3, 0, 1, 2, 3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 2, 3, 2, 1, 0],
  parents := [0, 8, 7, 8, 3, 6, 1, 8, 0, 8, 1, 5, 8, 7, 6, 1, 6, 1, 8, 6, 2, 4, 7, 2, 5, 2, 7, 8, 8, 7, 3, 3, 2, 7, 4, 3, 8, 8, 7, 4, 4, 2, 7, 4, 3, 8, 6, 5, 4, 7, 5, 5, 2, 7, 8, 6, 5, 8, 7, 6, 6, 6, 1, 8, 6, 7, 4, 7, 2, 7, 7, 7, 8, 8, 7, 8, 3, 6, 1, 8, 8],
  demands := [(0, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0623_valid : lpqSparseCertificateCheck lpqK7Order9Cert0623 = true := by
  decide +kernel

theorem lpqK7Order9Cert0623_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0623 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0623_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0623.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0623 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0623 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0623 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0623 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0623 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0623 lpqK7Order9Cert0623_semantic_valid) s

theorem lpqK7Order9Cert0623_real_primal_bound (x : Fin lpqK7Order9Cert0623.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0623 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0623 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0623 lpqK7Order9Cert0623_valid x h

end Erdos23
