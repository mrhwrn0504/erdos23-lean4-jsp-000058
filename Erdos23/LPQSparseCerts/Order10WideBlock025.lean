module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1200 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3369,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 4, 2, 1, 1, 3, 3, 1, 1, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 8, 0, 2, 0, 0, 6, 1, 9, 9, 8, 8, 1, 2, 1, 1, 9, 9, 2, 7, 9, 9, 0, 2, 0, 2, 9, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 2, 4, 4, 8, 8, 9, 9, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 8, 8, 6, 2, 0, 0, 9, 9, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 9, 9, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1200_valid : lpqSparseCertificateCheck lpqOrder10Cert1200 = true := by
  decide +kernel

theorem lpqOrder10Cert1200_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1200 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1200_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1200.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1200 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1200 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1200 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1200 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1200 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1200 lpqOrder10Cert1200_semantic_valid) s

theorem lpqOrder10Cert1200_real_primal_bound (x : Fin lpqOrder10Cert1200.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1200 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1200 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1200 lpqOrder10Cert1200_valid x h

def lpqOrder10Cert1201 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3372,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 3, 3, 3, 5, 2, 0, 4, 2, 4, 1, 1, 1, 3, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 3, 1, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 7, 6, 1, 7, 8, 9, 9, 1, 1, 1, 7, 7, 7, 2, 8, 9, 9, 0, 2, 2, 7, 8, 8, 8, 3, 9, 9, 0, 0, 3, 7, 7, 7, 7, 8, 4, 9, 0, 9, 0, 4, 7, 7, 7, 8, 9, 5, 0, 9, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 7, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 7, 7, 7, 7, 8, 9, 9, 0, 9, 0, 9],
  demands := [(3, 9), (4, 6), (4, 8), (5, 6), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1201_valid : lpqSparseCertificateCheck lpqOrder10Cert1201 = true := by
  decide +kernel

theorem lpqOrder10Cert1201_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1201 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1201_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1201.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1201 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1201 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1201 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1201 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1201 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1201 lpqOrder10Cert1201_semantic_valid) s

theorem lpqOrder10Cert1201_real_primal_bound (x : Fin lpqOrder10Cert1201.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1201 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1201 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1201 lpqOrder10Cert1201_valid x h

def lpqOrder10Cert1202 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3373,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 3, 3, 2, 2, 1, 2, 1, 1, 3, 3, 0, 2, 3, 3, 4, 1, 4, 2, 3, 3, 2, 0, 3, 3, 4, 1, 4, 2, 2, 2, 3, 3, 0, 2, 3, 2, 1, 1, 2, 2, 3, 3, 2, 0, 3, 2, 1, 1, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 2, 1, 1, 2, 2, 3, 0, 3, 1, 1, 1, 4, 4, 1, 1, 2, 3, 0, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 9, 0, 0, 6, 1, 7, 7, 8, 8, 1, 9, 1, 1, 9, 9, 2, 7, 9, 9, 0, 2, 0, 7, 9, 9, 7, 3, 9, 9, 0, 3, 0, 7, 8, 8, 7, 7, 4, 8, 0, 9, 4, 4, 8, 8, 7, 7, 8, 5, 0, 9, 5, 5, 6, 6, 7, 7, 8, 8, 6, 9, 0, 0, 9, 9, 7, 7, 9, 9, 0, 7, 0, 7, 8, 8, 7, 7, 8, 8, 0, 9, 8, 0, 9, 9, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1202_valid : lpqSparseCertificateCheck lpqOrder10Cert1202 = true := by
  decide +kernel

theorem lpqOrder10Cert1202_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1202 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1202_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1202.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1202 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1202 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1202 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1202 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1202 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1202 lpqOrder10Cert1202_semantic_valid) s

theorem lpqOrder10Cert1202_real_primal_bound (x : Fin lpqOrder10Cert1202.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1202 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1202 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1202 lpqOrder10Cert1202_valid x h

def lpqOrder10Cert1203 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3374,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 0, 6, 1, 8, 8, 9, 9, 1, 2, 1, 0, 8, 8, 2, 7, 9, 9, 0, 2, 2, 2, 8, 8, 7, 3, 9, 9, 0, 3, 3, 2, 9, 6, 9, 8, 4, 9, 0, 2, 0, 4, 9, 6, 9, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 0, 8, 8, 7, 7, 9, 9, 0, 7, 2, 2, 8, 8, 8, 8, 9, 9, 0, 2, 8, 0, 9, 6, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1203_valid : lpqSparseCertificateCheck lpqOrder10Cert1203 = true := by
  decide +kernel

theorem lpqOrder10Cert1203_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1203 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1203_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1203.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1203 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1203 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1203 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1203 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1203 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1203 lpqOrder10Cert1203_semantic_valid) s

theorem lpqOrder10Cert1203_real_primal_bound (x : Fin lpqOrder10Cert1203.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1203 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1203 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1203 lpqOrder10Cert1203_valid x h

def lpqOrder10Cert1204 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3375,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 8, 9, 0, 3, 2, 2, 8, 8, 8, 7, 4, 9, 0, 2, 4, 4, 9, 6, 9, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 7, 8, 9, 0, 2, 8, 0, 9, 6, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (1, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1204_valid : lpqSparseCertificateCheck lpqOrder10Cert1204 = true := by
  decide +kernel

theorem lpqOrder10Cert1204_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1204 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1204_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1204.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1204 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1204 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1204 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1204 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1204 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1204 lpqOrder10Cert1204_semantic_valid) s

theorem lpqOrder10Cert1204_real_primal_bound (x : Fin lpqOrder10Cert1204.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1204 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1204 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1204 lpqOrder10Cert1204_valid x h

def lpqOrder10Cert1205 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3376,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 8, 9, 0, 2, 2, 3, 9, 8, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 4, 9, 6, 8, 9, 9, 5, 0, 3, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 3, 8, 8, 8, 9, 8, 9, 0, 2, 8, 0, 9, 6, 8, 9, 9, 9, 0, 3, 0, 9],
  demands := [(1, 3), (1, 5), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (33, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1205_valid : lpqSparseCertificateCheck lpqOrder10Cert1205 = true := by
  decide +kernel

theorem lpqOrder10Cert1205_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1205 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1205_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1205.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1205 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1205 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1205 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1205 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1205 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1205 lpqOrder10Cert1205_semantic_valid) s

theorem lpqOrder10Cert1205_real_primal_bound (x : Fin lpqOrder10Cert1205.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1205 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1205 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1205 lpqOrder10Cert1205_valid x h

def lpqOrder10Cert1206 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3377,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 8, 9, 0, 3, 3, 2, 8, 8, 8, 8, 4, 9, 0, 2, 4, 4, 9, 6, 9, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 6, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 5), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1206_valid : lpqSparseCertificateCheck lpqOrder10Cert1206 = true := by
  decide +kernel

theorem lpqOrder10Cert1206_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1206 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1206_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1206.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1206 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1206 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1206 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1206 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1206 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1206 lpqOrder10Cert1206_semantic_valid) s

theorem lpqOrder10Cert1206_real_primal_bound (x : Fin lpqOrder10Cert1206.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1206 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1206 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1206 lpqOrder10Cert1206_valid x h

def lpqOrder10Cert1207 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3378,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 4, 6, 2, 0, 4, 4, 5, 1, 3, 3, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 8, 0, 2, 0, 0, 6, 1, 8, 7, 8, 8, 1, 2, 0, 0, 8, 6, 2, 7, 8, 8, 0, 2, 2, 2, 8, 6, 7, 3, 8, 8, 0, 3, 2, 2, 8, 6, 8, 7, 4, 8, 0, 2, 4, 4, 8, 6, 8, 7, 8, 5, 0, 2, 5, 5, 6, 6, 8, 7, 8, 8, 6, 2, 0, 0, 8, 6, 7, 7, 8, 8, 0, 7, 2, 2, 8, 6, 8, 7, 8, 8, 0, 2, 8, 0, 9, 6, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((49 : ℚ) / (2 : ℚ))), (37, ((1 : ℚ) / (2 : ℚ))), (68, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1207_valid : lpqSparseCertificateCheck lpqOrder10Cert1207 = true := by
  decide +kernel

theorem lpqOrder10Cert1207_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1207 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1207_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1207.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1207 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1207 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1207 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1207 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1207 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1207 lpqOrder10Cert1207_semantic_valid) s

theorem lpqOrder10Cert1207_real_primal_bound (x : Fin lpqOrder10Cert1207.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1207 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1207 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1207 lpqOrder10Cert1207_valid x h

def lpqOrder10Cert1208 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3379,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 8, 0, 2, 0, 1, 6, 1, 9, 7, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 8, 0, 2, 2, 2, 8, 9, 7, 3, 8, 8, 0, 3, 2, 2, 8, 9, 8, 7, 4, 8, 0, 2, 4, 4, 8, 9, 8, 7, 8, 5, 0, 2, 5, 5, 6, 6, 8, 7, 8, 8, 6, 2, 0, 1, 8, 9, 7, 7, 8, 8, 0, 7, 2, 2, 8, 6, 8, 7, 8, 8, 0, 2, 8, 2, 6, 9, 9, 7, 9, 9, 1, 2, 2, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1208_valid : lpqSparseCertificateCheck lpqOrder10Cert1208 = true := by
  decide +kernel

theorem lpqOrder10Cert1208_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1208 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1208_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1208.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1208 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1208 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1208 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1208 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1208 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1208 lpqOrder10Cert1208_semantic_valid) s

theorem lpqOrder10Cert1208_real_primal_bound (x : Fin lpqOrder10Cert1208.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1208 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1208 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1208 lpqOrder10Cert1208_valid x h

def lpqOrder10Cert1209 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3380,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 8, 0, 2, 0, 0, 6, 1, 9, 7, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 8, 0, 2, 2, 2, 8, 9, 7, 3, 8, 8, 0, 3, 2, 2, 8, 9, 8, 7, 4, 8, 0, 2, 4, 4, 8, 9, 8, 7, 8, 5, 0, 2, 5, 5, 6, 6, 8, 7, 8, 8, 6, 2, 0, 0, 8, 9, 7, 7, 8, 8, 0, 7, 2, 2, 8, 6, 8, 7, 8, 8, 0, 2, 8, 0, 9, 9, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1209_valid : lpqSparseCertificateCheck lpqOrder10Cert1209 = true := by
  decide +kernel

theorem lpqOrder10Cert1209_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1209 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1209_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1209.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1209 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1209 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1209 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1209 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1209 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1209 lpqOrder10Cert1209_semantic_valid) s

theorem lpqOrder10Cert1209_real_primal_bound (x : Fin lpqOrder10Cert1209.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1209 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1209 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1209 lpqOrder10Cert1209_valid x h

def lpqOrder10Cert1210 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3381,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 3, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 8, 0, 2, 0, 1, 6, 1, 8, 9, 9, 9, 1, 3, 0, 1, 8, 9, 2, 7, 8, 8, 0, 2, 2, 3, 8, 9, 7, 3, 9, 9, 1, 3, 2, 3, 8, 9, 8, 9, 4, 8, 0, 2, 4, 4, 8, 9, 8, 9, 8, 5, 0, 2, 5, 5, 6, 6, 8, 9, 8, 8, 6, 2, 0, 1, 8, 9, 7, 7, 8, 8, 0, 7, 2, 3, 8, 6, 8, 7, 8, 8, 0, 2, 8, 4, 6, 9, 7, 9, 9, 9, 1, 3, 4, 9],
  demands := [(0, 3), (1, 2), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1210_valid : lpqSparseCertificateCheck lpqOrder10Cert1210 = true := by
  decide +kernel

theorem lpqOrder10Cert1210_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1210 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1210_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1210.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1210 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1210 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1210 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1210 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1210 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1210 lpqOrder10Cert1210_semantic_valid) s

theorem lpqOrder10Cert1210_real_primal_bound (x : Fin lpqOrder10Cert1210.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1210 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1210 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1210 lpqOrder10Cert1210_valid x h

def lpqOrder10Cert1211 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3382,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 8, 0, 2, 0, 0, 6, 1, 8, 9, 9, 9, 1, 3, 0, 1, 8, 9, 2, 7, 8, 8, 0, 2, 2, 3, 9, 9, 7, 3, 9, 9, 0, 3, 2, 3, 8, 9, 8, 9, 4, 8, 0, 2, 4, 4, 8, 9, 8, 9, 8, 5, 0, 2, 5, 5, 6, 6, 8, 9, 8, 8, 6, 2, 0, 0, 8, 9, 7, 7, 8, 8, 0, 7, 2, 3, 8, 6, 8, 9, 8, 8, 0, 2, 8, 0, 9, 9, 8, 9, 9, 9, 0, 3, 0, 9],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1211_valid : lpqSparseCertificateCheck lpqOrder10Cert1211 = true := by
  decide +kernel

theorem lpqOrder10Cert1211_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1211 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1211_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1211.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1211 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1211 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1211 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1211 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1211 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1211 lpqOrder10Cert1211_semantic_valid) s

theorem lpqOrder10Cert1211_real_primal_bound (x : Fin lpqOrder10Cert1211.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1211 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1211 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1211 lpqOrder10Cert1211_valid x h

def lpqOrder10Cert1212 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3383,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 8, 0, 2, 0, 0, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 8, 0, 2, 2, 2, 9, 9, 7, 3, 9, 9, 0, 3, 2, 3, 8, 9, 8, 9, 4, 8, 0, 2, 4, 4, 8, 9, 8, 9, 8, 5, 0, 2, 5, 5, 6, 6, 8, 9, 8, 8, 6, 2, 0, 0, 8, 9, 7, 7, 8, 8, 0, 7, 2, 2, 8, 6, 8, 9, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1212_valid : lpqSparseCertificateCheck lpqOrder10Cert1212 = true := by
  decide +kernel

theorem lpqOrder10Cert1212_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1212 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1212_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1212.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1212 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1212 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1212 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1212 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1212 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1212 lpqOrder10Cert1212_semantic_valid) s

theorem lpqOrder10Cert1212_real_primal_bound (x : Fin lpqOrder10Cert1212.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1212 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1212 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1212 lpqOrder10Cert1212_valid x h

def lpqOrder10Cert1213 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3386,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 8, 9, 0, 3, 3, 2, 8, 8, 8, 8, 4, 9, 0, 2, 4, 4, 9, 9, 9, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(3, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1213_valid : lpqSparseCertificateCheck lpqOrder10Cert1213 = true := by
  decide +kernel

theorem lpqOrder10Cert1213_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1213 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1213_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1213.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1213 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1213 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1213 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1213 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1213 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1213 lpqOrder10Cert1213_semantic_valid) s

theorem lpqOrder10Cert1213_real_primal_bound (x : Fin lpqOrder10Cert1213.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1213 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1213 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1213 lpqOrder10Cert1213_valid x h

def lpqOrder10Cert1214 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3387,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 8, 0, 2, 0, 0, 6, 1, 8, 7, 8, 8, 1, 2, 1, 1, 8, 8, 2, 7, 8, 8, 0, 2, 2, 2, 8, 8, 7, 3, 8, 8, 0, 3, 2, 2, 8, 8, 8, 7, 4, 8, 0, 2, 4, 4, 8, 8, 8, 7, 8, 5, 0, 2, 5, 5, 6, 6, 8, 7, 8, 8, 6, 2, 0, 0, 8, 8, 7, 7, 8, 8, 0, 7, 2, 2, 8, 8, 8, 7, 8, 8, 0, 2, 8, 0, 9, 9, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1214_valid : lpqSparseCertificateCheck lpqOrder10Cert1214 = true := by
  decide +kernel

theorem lpqOrder10Cert1214_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1214 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1214_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1214.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1214 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1214 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1214 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1214 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1214 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1214 lpqOrder10Cert1214_semantic_valid) s

theorem lpqOrder10Cert1214_real_primal_bound (x : Fin lpqOrder10Cert1214.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1214 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1214 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1214 lpqOrder10Cert1214_valid x h

def lpqOrder10Cert1215 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3388,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 8, 0, 2, 0, 0, 6, 1, 8, 9, 8, 8, 1, 2, 1, 1, 8, 8, 2, 7, 8, 8, 0, 2, 2, 3, 9, 9, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 8, 0, 2, 4, 4, 8, 8, 8, 9, 8, 5, 0, 2, 5, 5, 6, 6, 8, 9, 8, 8, 6, 2, 0, 0, 8, 8, 7, 7, 8, 8, 0, 7, 2, 3, 8, 8, 8, 9, 8, 8, 0, 2, 8, 0, 9, 9, 8, 9, 9, 9, 0, 3, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1215_valid : lpqSparseCertificateCheck lpqOrder10Cert1215 = true := by
  decide +kernel

theorem lpqOrder10Cert1215_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1215 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1215_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1215.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1215 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1215 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1215 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1215 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1215 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1215 lpqOrder10Cert1215_semantic_valid) s

theorem lpqOrder10Cert1215_real_primal_bound (x : Fin lpqOrder10Cert1215.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1215 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1215 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1215 lpqOrder10Cert1215_valid x h

def lpqOrder10Cert1216 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3389,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 8, 0, 2, 0, 0, 6, 1, 8, 9, 8, 8, 1, 2, 1, 0, 8, 8, 2, 7, 8, 8, 0, 2, 2, 2, 9, 8, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 8, 0, 2, 4, 4, 8, 8, 8, 9, 8, 5, 0, 2, 5, 5, 6, 6, 8, 9, 8, 8, 6, 2, 0, 0, 8, 8, 7, 7, 8, 8, 0, 7, 2, 2, 8, 8, 8, 9, 8, 8, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 3), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1216_valid : lpqSparseCertificateCheck lpqOrder10Cert1216 = true := by
  decide +kernel

theorem lpqOrder10Cert1216_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1216 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1216_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1216.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1216 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1216 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1216 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1216 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1216 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1216 lpqOrder10Cert1216_semantic_valid) s

theorem lpqOrder10Cert1216_real_primal_bound (x : Fin lpqOrder10Cert1216.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1216 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1216 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1216 lpqOrder10Cert1216_valid x h

def lpqOrder10Cert1217 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3390,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 8, 0, 2, 0, 0, 6, 1, 8, 9, 8, 8, 1, 2, 1, 1, 8, 8, 2, 7, 8, 8, 0, 2, 2, 2, 9, 9, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 8, 0, 2, 4, 4, 8, 8, 8, 9, 8, 5, 0, 2, 5, 5, 6, 6, 8, 9, 8, 8, 6, 2, 0, 0, 8, 8, 7, 7, 8, 8, 0, 7, 2, 2, 8, 8, 8, 9, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1217_valid : lpqSparseCertificateCheck lpqOrder10Cert1217 = true := by
  decide +kernel

theorem lpqOrder10Cert1217_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1217 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1217_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1217.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1217 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1217 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1217 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1217 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1217 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1217 lpqOrder10Cert1217_semantic_valid) s

theorem lpqOrder10Cert1217_real_primal_bound (x : Fin lpqOrder10Cert1217.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1217 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1217 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1217 lpqOrder10Cert1217_valid x h

def lpqOrder10Cert1218 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3391,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 0, 6, 1, 8, 8, 8, 8, 1, 2, 1, 1, 8, 8, 2, 7, 8, 8, 0, 2, 2, 2, 8, 8, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 2, 4, 4, 8, 8, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 0, 8, 8, 7, 7, 8, 8, 0, 7, 2, 2, 8, 8, 8, 8, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1218_valid : lpqSparseCertificateCheck lpqOrder10Cert1218 = true := by
  decide +kernel

theorem lpqOrder10Cert1218_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1218 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1218_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1218.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1218 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1218 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1218 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1218 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1218 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1218 lpqOrder10Cert1218_semantic_valid) s

theorem lpqOrder10Cert1218_real_primal_bound (x : Fin lpqOrder10Cert1218.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1218 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1218 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1218 lpqOrder10Cert1218_valid x h

def lpqOrder10Cert1219 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3396,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 4, 4, 6, 6, 1, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 4, 6, 2, 2, 0, 2, 5, 5, 1, 3, 4, 6, 2, 2, 2, 0, 5, 5, 1, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 2, 1, 1, 3, 3, 5, 5, 2, 0, 4, 2, 3, 5, 1, 1, 1, 1, 4, 4, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 8, 0, 0, 2, 0, 6, 1, 9, 9, 8, 8, 1, 1, 2, 0, 9, 6, 2, 8, 8, 8, 0, 0, 2, 2, 9, 6, 8, 3, 8, 8, 0, 0, 3, 3, 9, 6, 8, 8, 4, 8, 0, 0, 4, 2, 9, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 9, 9, 8, 8, 6, 0, 2, 0, 7, 7, 9, 9, 8, 8, 0, 7, 2, 0, 9, 6, 8, 8, 8, 8, 0, 0, 8, 2, 9, 6, 9, 9, 8, 8, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1219_valid : lpqSparseCertificateCheck lpqOrder10Cert1219 = true := by
  decide +kernel

theorem lpqOrder10Cert1219_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1219 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1219_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1219.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1219 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1219 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1219 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1219 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1219 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1219 lpqOrder10Cert1219_semantic_valid) s

theorem lpqOrder10Cert1219_real_primal_bound (x : Fin lpqOrder10Cert1219.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1219 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1219 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1219 lpqOrder10Cert1219_valid x h

def lpqOrder10Cert1220 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3399,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 5, 5, 3, 3, 1, 4, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 3, 3, 5, 5, 2, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 1, 1, 6, 8, 8, 2, 8, 9, 9, 0, 0, 2, 6, 8, 8, 8, 3, 9, 9, 0, 0, 3, 6, 6, 6, 8, 8, 4, 9, 9, 0, 0, 4, 6, 6, 8, 8, 9, 5, 9, 0, 0, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 8, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1220_valid : lpqSparseCertificateCheck lpqOrder10Cert1220 = true := by
  decide +kernel

theorem lpqOrder10Cert1220_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1220 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1220_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1220.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1220 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1220 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1220 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1220 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1220 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1220 lpqOrder10Cert1220_semantic_valid) s

theorem lpqOrder10Cert1220_real_primal_bound (x : Fin lpqOrder10Cert1220.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1220 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1220 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1220 lpqOrder10Cert1220_valid x h

def lpqOrder10Cert1221 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3403,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 4, 4, 2, 1, 1, 3, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 3, 3, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 6, 6, 6, 1, 8, 8, 9, 9, 1, 2, 6, 6, 6, 6, 2, 7, 9, 9, 8, 2, 2, 2, 6, 6, 7, 3, 9, 9, 8, 3, 3, 2, 6, 6, 9, 7, 4, 9, 9, 2, 2, 4, 6, 6, 9, 7, 9, 5, 9, 2, 2, 5, 6, 6, 8, 8, 9, 9, 6, 2, 6, 6, 6, 6, 7, 7, 9, 9, 8, 7, 2, 2, 6, 6, 8, 8, 9, 9, 8, 2, 8, 2, 6, 6, 9, 7, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1221_valid : lpqSparseCertificateCheck lpqOrder10Cert1221 = true := by
  decide +kernel

theorem lpqOrder10Cert1221_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1221 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1221_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1221.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1221 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1221 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1221 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1221 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1221 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1221 lpqOrder10Cert1221_semantic_valid) s

theorem lpqOrder10Cert1221_real_primal_bound (x : Fin lpqOrder10Cert1221.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1221 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1221 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1221 lpqOrder10Cert1221_valid x h

def lpqOrder10Cert1222 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3404,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 1, 1, 6, 8, 8, 2, 8, 9, 9, 0, 0, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 6, 8, 8, 4, 9, 9, 0, 9, 4, 6, 6, 8, 8, 9, 5, 9, 0, 9, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1222_valid : lpqSparseCertificateCheck lpqOrder10Cert1222 = true := by
  decide +kernel

theorem lpqOrder10Cert1222_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1222 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1222_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1222.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1222 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1222 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1222 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1222 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1222 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1222 lpqOrder10Cert1222_semantic_valid) s

theorem lpqOrder10Cert1222_real_primal_bound (x : Fin lpqOrder10Cert1222.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1222 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1222 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1222 lpqOrder10Cert1222_valid x h

def lpqOrder10Cert1223 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3408,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 4, 3, 3, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 1, 6, 1, 9, 8, 8, 9, 1, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 2, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 6, 9, 9, 8, 8, 5, 1, 1, 2, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 1, 7, 7, 8, 8, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 8, 8, 9, 1, 1, 2, 9],
  demands := [(0, 5), (1, 3), (1, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1223_valid : lpqSparseCertificateCheck lpqOrder10Cert1223 = true := by
  decide +kernel

theorem lpqOrder10Cert1223_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1223 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1223_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1223.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1223 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1223 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1223 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1223 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1223 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1223 lpqOrder10Cert1223_semantic_valid) s

theorem lpqOrder10Cert1223_real_primal_bound (x : Fin lpqOrder10Cert1223.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1223 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1223 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1223 lpqOrder10Cert1223_valid x h

def lpqOrder10Cert1224 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3409,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 3, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 1, 6, 1, 9, 9, 8, 8, 1, 1, 0, 1, 8, 9, 2, 8, 8, 8, 0, 0, 2, 2, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 2, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 8, 8, 8, 8, 6, 0, 0, 1, 7, 7, 8, 8, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 8, 8, 1, 1, 2, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1224_valid : lpqSparseCertificateCheck lpqOrder10Cert1224 = true := by
  decide +kernel

theorem lpqOrder10Cert1224_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1224 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1224_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1224.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1224 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1224 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1224 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1224 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1224 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1224 lpqOrder10Cert1224_semantic_valid) s

theorem lpqOrder10Cert1224_real_primal_bound (x : Fin lpqOrder10Cert1224.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1224 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1224 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1224 lpqOrder10Cert1224_valid x h

def lpqOrder10Cert1225 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3411,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 3, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 1, 0, 0, 8, 6, 2, 8, 8, 8, 0, 0, 2, 2, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 0, 8, 6, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 8, 8, 8, 8, 6, 0, 0, 0, 7, 7, 8, 8, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1225_valid : lpqSparseCertificateCheck lpqOrder10Cert1225 = true := by
  decide +kernel

theorem lpqOrder10Cert1225_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1225 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1225_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1225.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1225 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1225 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1225 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1225 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1225 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1225 lpqOrder10Cert1225_semantic_valid) s

theorem lpqOrder10Cert1225_real_primal_bound (x : Fin lpqOrder10Cert1225.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1225 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1225 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1225 lpqOrder10Cert1225_valid x h

def lpqOrder10Cert1226 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3414,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 1, 1, 0, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1226_valid : lpqSparseCertificateCheck lpqOrder10Cert1226 = true := by
  decide +kernel

theorem lpqOrder10Cert1226_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1226 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1226_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1226.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1226 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1226 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1226 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1226 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1226 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1226 lpqOrder10Cert1226_semantic_valid) s

theorem lpqOrder10Cert1226_real_primal_bound (x : Fin lpqOrder10Cert1226.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1226 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1226 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1226 lpqOrder10Cert1226_valid x h

def lpqOrder10Cert1227 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3415,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 1, 1, 0, 8, 8, 2, 8, 8, 8, 0, 0, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 0, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 8, 8, 8, 8, 6, 0, 0, 0, 7, 7, 8, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1227_valid : lpqSparseCertificateCheck lpqOrder10Cert1227 = true := by
  decide +kernel

theorem lpqOrder10Cert1227_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1227 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1227_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1227.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1227 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1227 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1227 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1227 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1227 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1227 lpqOrder10Cert1227_semantic_valid) s

theorem lpqOrder10Cert1227_real_primal_bound (x : Fin lpqOrder10Cert1227.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1227 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1227 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1227 lpqOrder10Cert1227_valid x h

def lpqOrder10Cert1228 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3430,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 3, 3, 5, 5, 2, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 8, 9, 9, 0, 2, 2, 6, 8, 8, 8, 3, 9, 9, 0, 0, 3, 6, 6, 6, 7, 8, 4, 9, 9, 0, 0, 4, 6, 6, 7, 8, 9, 5, 9, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 6, 7, 8, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1228_valid : lpqSparseCertificateCheck lpqOrder10Cert1228 = true := by
  decide +kernel

theorem lpqOrder10Cert1228_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1228 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1228_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1228.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1228 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1228 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1228 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1228 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1228 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1228 lpqOrder10Cert1228_semantic_valid) s

theorem lpqOrder10Cert1228_real_primal_bound (x : Fin lpqOrder10Cert1228.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1228 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1228 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1228 lpqOrder10Cert1228_valid x h

def lpqOrder10Cert1229 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3434,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 4, 2, 3, 1, 3, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 6, 6, 6, 1, 8, 9, 8, 9, 1, 2, 6, 6, 6, 6, 2, 7, 8, 9, 8, 2, 2, 2, 6, 6, 7, 3, 8, 9, 9, 3, 2, 3, 6, 6, 8, 7, 4, 9, 8, 2, 4, 2, 6, 6, 9, 9, 8, 5, 9, 2, 2, 5, 6, 6, 8, 9, 8, 9, 6, 2, 6, 6, 6, 6, 7, 7, 8, 9, 8, 7, 2, 2, 6, 6, 8, 7, 8, 9, 8, 2, 8, 2, 6, 6, 9, 9, 8, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1229_valid : lpqSparseCertificateCheck lpqOrder10Cert1229 = true := by
  decide +kernel

theorem lpqOrder10Cert1229_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1229 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1229_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1229.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1229 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1229 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1229 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1229 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1229 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1229 lpqOrder10Cert1229_semantic_valid) s

theorem lpqOrder10Cert1229_real_primal_bound (x : Fin lpqOrder10Cert1229.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1229 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1229 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1229 lpqOrder10Cert1229_valid x h

def lpqOrder10Cert1230 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3435,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 3, 3, 1, 4, 2, 2, 2, 0, 3, 5, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 5, 5, 2, 0, 4, 4, 4, 1, 3, 3, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 3, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 6, 6, 6, 1, 8, 7, 8, 9, 1, 2, 6, 6, 6, 6, 2, 7, 8, 9, 8, 2, 2, 2, 6, 6, 7, 3, 8, 9, 8, 3, 2, 2, 6, 6, 8, 7, 4, 9, 8, 2, 4, 4, 6, 6, 9, 7, 9, 5, 9, 2, 2, 5, 6, 6, 8, 7, 8, 9, 6, 2, 6, 6, 6, 6, 7, 7, 8, 9, 8, 7, 2, 2, 6, 6, 8, 7, 8, 9, 8, 2, 8, 2, 6, 6, 9, 7, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1230_valid : lpqSparseCertificateCheck lpqOrder10Cert1230 = true := by
  decide +kernel

theorem lpqOrder10Cert1230_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1230 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1230_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1230.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1230 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1230 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1230 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1230 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1230 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1230 lpqOrder10Cert1230_semantic_valid) s

theorem lpqOrder10Cert1230_real_primal_bound (x : Fin lpqOrder10Cert1230.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1230 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1230 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1230 lpqOrder10Cert1230_valid x h

def lpqOrder10Cert1231 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3436,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 4, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 8, 9, 9, 0, 2, 2, 8, 6, 8, 8, 3, 9, 9, 1, 2, 3, 8, 6, 6, 8, 8, 4, 9, 9, 0, 9, 4, 6, 6, 8, 8, 9, 5, 9, 0, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 6, 7, 6, 7, 8, 9, 9, 0, 7, 2, 6, 6, 8, 8, 8, 9, 9, 1, 2, 8, 8, 6, 6, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(0, 3), (4, 7), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1231_valid : lpqSparseCertificateCheck lpqOrder10Cert1231 = true := by
  decide +kernel

theorem lpqOrder10Cert1231_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1231 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1231_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1231.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1231 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1231 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1231 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1231 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1231 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1231 lpqOrder10Cert1231_semantic_valid) s

theorem lpqOrder10Cert1231_real_primal_bound (x : Fin lpqOrder10Cert1231.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1231 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1231 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1231 lpqOrder10Cert1231_valid x h

def lpqOrder10Cert1232 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3437,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 8, 9, 9, 0, 2, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 6, 8, 8, 4, 9, 9, 0, 9, 4, 6, 6, 8, 8, 9, 5, 9, 0, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 6, 7, 8, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1232_valid : lpqSparseCertificateCheck lpqOrder10Cert1232 = true := by
  decide +kernel

theorem lpqOrder10Cert1232_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1232 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1232_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1232.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1232 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1232 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1232 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1232 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1232 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1232 lpqOrder10Cert1232_semantic_valid) s

theorem lpqOrder10Cert1232_real_primal_bound (x : Fin lpqOrder10Cert1232.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1232 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1232 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1232 lpqOrder10Cert1232_valid x h

def lpqOrder10Cert1233 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3439,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 2, 1, 2, 2, 1, 2, 0, 3, 5, 3, 4, 1, 4, 2, 3, 3, 3, 0, 2, 2, 3, 2, 1, 1, 2, 3, 5, 2, 0, 4, 3, 4, 1, 3, 2, 3, 3, 2, 4, 0, 5, 2, 3, 1, 4, 2, 4, 3, 3, 5, 0, 3, 2, 4, 1, 1, 1, 2, 4, 2, 3, 0, 3, 1, 2, 2, 4, 1, 1, 3, 2, 3, 0, 2, 1, 2, 2, 1, 3, 1, 4, 1, 2, 0, 3, 1, 3, 2, 2, 4, 1, 2, 1, 3, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 9, 6, 0, 6, 1, 8, 7, 8, 9, 1, 9, 6, 0, 9, 6, 2, 7, 8, 9, 8, 2, 2, 7, 9, 6, 7, 3, 8, 9, 8, 3, 2, 7, 6, 6, 8, 7, 4, 9, 8, 2, 4, 7, 9, 6, 7, 7, 8, 5, 0, 9, 6, 5, 6, 6, 8, 7, 8, 9, 6, 9, 6, 0, 9, 6, 7, 7, 8, 9, 8, 7, 2, 7, 6, 6, 8, 7, 8, 9, 8, 2, 8, 7, 9, 6, 7, 7, 8, 9, 0, 9, 6, 9],
  demands := [(1, 5), (1, 7), (3, 4), (3, 6), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1233_valid : lpqSparseCertificateCheck lpqOrder10Cert1233 = true := by
  decide +kernel

theorem lpqOrder10Cert1233_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1233 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1233_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1233.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1233 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1233 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1233 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1233 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1233 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1233 lpqOrder10Cert1233_semantic_valid) s

theorem lpqOrder10Cert1233_real_primal_bound (x : Fin lpqOrder10Cert1233.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1233 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1233 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1233 lpqOrder10Cert1233_valid x h

def lpqOrder10Cert1234 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3440,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 4, 2, 4, 0, 3, 3, 5, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 4, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 7, 6, 1, 7, 8, 8, 8, 1, 0, 6, 7, 7, 6, 2, 9, 9, 8, 0, 2, 6, 7, 6, 6, 7, 3, 8, 8, 8, 9, 3, 3, 6, 6, 7, 8, 4, 8, 8, 9, 4, 4, 6, 6, 7, 8, 8, 5, 8, 9, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 7, 7, 6, 7, 9, 9, 8, 0, 7, 6, 7, 6, 6, 7, 8, 8, 8, 8, 9, 8, 3, 7, 6, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [(1, 2), (1, 9), (2, 8), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (412, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1234_valid : lpqSparseCertificateCheck lpqOrder10Cert1234 = true := by
  decide +kernel

theorem lpqOrder10Cert1234_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1234 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1234_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1234.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1234 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1234 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1234 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1234 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1234 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1234 lpqOrder10Cert1234_semantic_valid) s

theorem lpqOrder10Cert1234_real_primal_bound (x : Fin lpqOrder10Cert1234.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1234 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1234 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1234 lpqOrder10Cert1234_valid x h

def lpqOrder10Cert1235 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3445,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 5, 5, 5, 3, 1, 4, 4, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 4, 4, 4, 2, 0, 3, 3, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 0, 6, 6, 7, 6, 2, 8, 8, 8, 0, 2, 6, 6, 6, 6, 7, 3, 8, 8, 8, 0, 3, 3, 6, 6, 7, 8, 4, 8, 8, 0, 4, 4, 6, 6, 7, 8, 8, 5, 8, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 6, 7, 8, 8, 8, 0, 7, 6, 6, 6, 6, 7, 8, 8, 8, 8, 0, 8, 3, 6, 6, 7, 9, 9, 8, 9, 0, 3, 9],
  demands := [(1, 2), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1235_valid : lpqSparseCertificateCheck lpqOrder10Cert1235 = true := by
  decide +kernel

theorem lpqOrder10Cert1235_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1235 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1235_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1235.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1235 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1235 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1235 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1235 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1235 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1235 lpqOrder10Cert1235_semantic_valid) s

theorem lpqOrder10Cert1235_real_primal_bound (x : Fin lpqOrder10Cert1235.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1235 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1235 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1235 lpqOrder10Cert1235_valid x h

def lpqOrder10Cert1236 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3449,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 5, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 1, 3, 3, 3, 5, 2, 4, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 4, 2, 0, 1, 3, 2, 2, 2, 1, 1, 3, 1, 1, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 6, 6, 1, 7, 8, 8, 9, 1, 0, 6, 6, 7, 6, 2, 8, 8, 9, 0, 2, 7, 6, 6, 6, 7, 3, 8, 9, 8, 8, 3, 3, 6, 6, 7, 8, 4, 9, 8, 8, 4, 3, 6, 6, 7, 9, 8, 5, 9, 8, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 6, 7, 6, 7, 8, 8, 9, 0, 7, 7, 6, 6, 6, 7, 8, 8, 9, 8, 8, 8, 3, 6, 6, 7, 9, 8, 9, 9, 8, 3, 9],
  demands := [(1, 2), (2, 9), (4, 5), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1236_valid : lpqSparseCertificateCheck lpqOrder10Cert1236 = true := by
  decide +kernel

theorem lpqOrder10Cert1236_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1236 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1236_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1236.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1236 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1236 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1236 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1236 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1236 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1236 lpqOrder10Cert1236_semantic_valid) s

theorem lpqOrder10Cert1236_real_primal_bound (x : Fin lpqOrder10Cert1236.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1236 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1236 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1236 lpqOrder10Cert1236_valid x h

def lpqOrder10Cert1237 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3450,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 0, 6, 6, 7, 6, 2, 8, 8, 8, 0, 2, 7, 6, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 6, 7, 8, 8, 8, 0, 7, 7, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 6, 6, 7, 9, 9, 8, 9, 8, 3, 9],
  demands := [(1, 2), (2, 9)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1237_valid : lpqSparseCertificateCheck lpqOrder10Cert1237 = true := by
  decide +kernel

theorem lpqOrder10Cert1237_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1237 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1237_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1237.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1237 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1237 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1237 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1237 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1237 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1237 lpqOrder10Cert1237_semantic_valid) s

theorem lpqOrder10Cert1237_real_primal_bound (x : Fin lpqOrder10Cert1237.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1237 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1237 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1237 lpqOrder10Cert1237_valid x h

def lpqOrder10Cert1238 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3461,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 3, 3, 3, 2, 0, 4, 2, 2, 1, 1, 1, 3, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 1, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 7, 6, 1, 7, 8, 9, 9, 1, 1, 1, 7, 7, 7, 2, 8, 9, 9, 0, 2, 2, 7, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 7, 7, 7, 8, 4, 9, 0, 9, 9, 4, 7, 7, 7, 8, 9, 5, 0, 9, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 7, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 7, 7, 7, 8, 9, 9, 0, 9, 9, 9],
  demands := [(4, 6), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1238_valid : lpqSparseCertificateCheck lpqOrder10Cert1238 = true := by
  decide +kernel

theorem lpqOrder10Cert1238_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1238 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1238_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1238.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1238 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1238 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1238 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1238 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1238 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1238 lpqOrder10Cert1238_semantic_valid) s

theorem lpqOrder10Cert1238_real_primal_bound (x : Fin lpqOrder10Cert1238.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1238 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1238 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1238 lpqOrder10Cert1238_valid x h

def lpqOrder10Cert1239 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3463,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 5, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 7, 6, 1, 7, 8, 8, 8, 1, 1, 6, 7, 7, 7, 2, 9, 9, 8, 0, 2, 6, 7, 6, 6, 7, 3, 8, 8, 8, 9, 3, 3, 6, 6, 7, 8, 4, 8, 8, 9, 4, 4, 6, 6, 7, 8, 8, 5, 8, 9, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 7, 7, 7, 7, 9, 9, 8, 0, 7, 6, 7, 6, 6, 7, 8, 8, 8, 8, 9, 8, 3, 7, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [(2, 8), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1239_valid : lpqSparseCertificateCheck lpqOrder10Cert1239 = true := by
  decide +kernel

theorem lpqOrder10Cert1239_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1239 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1239_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1239.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1239 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1239 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1239 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1239 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1239 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1239 lpqOrder10Cert1239_semantic_valid) s

theorem lpqOrder10Cert1239_real_primal_bound (x : Fin lpqOrder10Cert1239.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1239 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1239 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1239 lpqOrder10Cert1239_valid x h

def lpqOrder10Cert1240 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3465,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 7, 6, 1, 7, 8, 8, 8, 1, 1, 6, 7, 7, 7, 2, 8, 8, 8, 0, 2, 7, 7, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 7, 7, 7, 7, 8, 8, 8, 0, 7, 7, 7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 7, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1240_valid : lpqSparseCertificateCheck lpqOrder10Cert1240 = true := by
  decide +kernel

theorem lpqOrder10Cert1240_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1240 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1240_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1240.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1240 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1240 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1240 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1240 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1240 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1240 lpqOrder10Cert1240_semantic_valid) s

theorem lpqOrder10Cert1240_real_primal_bound (x : Fin lpqOrder10Cert1240.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1240 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1240 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1240 lpqOrder10Cert1240_valid x h

def lpqOrder10Cert1241 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3466,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 4, 3, 3, 5, 5, 0, 2, 2, 6, 4, 1, 3, 3, 5, 5, 2, 0, 2, 6, 4, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 1, 3, 3, 1, 1, 6, 6, 4, 0, 2, 5, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 5, 3, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 6, 6, 1, 8, 8, 9, 9, 1, 2, 1, 6, 8, 8, 2, 7, 9, 9, 0, 2, 2, 6, 8, 8, 7, 3, 9, 9, 0, 3, 3, 6, 6, 6, 8, 8, 4, 9, 9, 2, 0, 4, 6, 6, 8, 8, 9, 5, 9, 2, 0, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 6, 8, 8, 7, 7, 9, 9, 0, 7, 2, 6, 8, 8, 8, 8, 9, 9, 0, 2, 8, 6, 6, 6, 8, 8, 9, 9, 9, 2, 0, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ))), (280, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1241_valid : lpqSparseCertificateCheck lpqOrder10Cert1241 = true := by
  decide +kernel

theorem lpqOrder10Cert1241_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1241 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1241_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1241.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1241 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1241 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1241 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1241 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1241 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1241 lpqOrder10Cert1241_semantic_valid) s

theorem lpqOrder10Cert1241_real_primal_bound (x : Fin lpqOrder10Cert1241.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1241 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1241 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1241 lpqOrder10Cert1241_valid x h

def lpqOrder10Cert1242 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3473,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 3, 1, 2, 2, 0, 2, 4, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 3, 5, 1, 3, 2, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 3, 3, 3, 2, 0, 4, 2, 2, 1, 1, 1, 3, 5, 4, 4, 0, 4, 2, 3, 3, 3, 1, 1, 2, 2, 4, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 1, 1, 0],
  parents := [0, 6, 8, 7, 9, 9, 0, 2, 0, 8, 6, 1, 8, 7, 9, 9, 1, 2, 1, 8, 8, 8, 2, 7, 9, 9, 0, 2, 2, 7, 8, 8, 7, 3, 9, 9, 0, 3, 2, 7, 8, 8, 7, 7, 4, 9, 0, 9, 9, 4, 8, 8, 7, 7, 9, 5, 0, 9, 9, 5, 6, 6, 8, 7, 9, 9, 6, 2, 0, 8, 8, 8, 7, 7, 9, 9, 0, 7, 2, 7, 8, 8, 8, 7, 9, 9, 0, 2, 8, 8, 8, 8, 7, 7, 9, 9, 0, 9, 9, 9],
  demands := [(0, 3), (1, 3), (4, 6), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1242_valid : lpqSparseCertificateCheck lpqOrder10Cert1242 = true := by
  decide +kernel

theorem lpqOrder10Cert1242_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1242 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1242_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1242.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1242 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1242 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1242 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1242 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1242 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1242 lpqOrder10Cert1242_semantic_valid) s

theorem lpqOrder10Cert1242_real_primal_bound (x : Fin lpqOrder10Cert1242.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1242 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1242 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1242 lpqOrder10Cert1242_valid x h

def lpqOrder10Cert1243 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3474,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 3, 1, 2, 2, 0, 2, 4, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 5, 5, 5, 1, 3, 4, 3, 3, 3, 5, 0, 2, 2, 4, 2, 1, 3, 3, 3, 5, 2, 0, 2, 4, 2, 1, 1, 1, 3, 5, 2, 2, 0, 4, 2, 1, 3, 3, 1, 1, 4, 4, 4, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 1, 2, 2, 2, 4, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 8, 7, 9, 9, 0, 2, 0, 6, 6, 1, 8, 7, 9, 9, 1, 2, 1, 6, 8, 8, 2, 7, 9, 9, 0, 2, 2, 8, 8, 8, 7, 3, 9, 9, 0, 3, 2, 8, 6, 6, 8, 7, 4, 9, 9, 2, 9, 4, 6, 6, 8, 7, 9, 5, 9, 2, 9, 5, 6, 6, 8, 7, 9, 9, 6, 2, 0, 6, 8, 8, 7, 7, 9, 9, 0, 7, 2, 8, 8, 8, 8, 7, 9, 9, 0, 2, 8, 8, 6, 6, 8, 7, 9, 9, 9, 2, 9, 9],
  demands := [(0, 3), (1, 3), (3, 9), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1243_valid : lpqSparseCertificateCheck lpqOrder10Cert1243 = true := by
  decide +kernel

theorem lpqOrder10Cert1243_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1243 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1243_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1243.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1243 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1243 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1243 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1243 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1243 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1243 lpqOrder10Cert1243_semantic_valid) s

theorem lpqOrder10Cert1243_real_primal_bound (x : Fin lpqOrder10Cert1243.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1243 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1243 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1243 lpqOrder10Cert1243_valid x h

def lpqOrder10Cert1244 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3475,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 1, 3, 3, 1, 1, 4, 4, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 6, 6, 1, 8, 8, 9, 9, 1, 2, 1, 6, 8, 8, 2, 7, 9, 9, 0, 2, 2, 8, 8, 8, 7, 3, 9, 9, 0, 3, 3, 8, 6, 6, 8, 8, 4, 9, 9, 2, 9, 4, 6, 6, 8, 8, 9, 5, 9, 2, 9, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 6, 8, 8, 7, 7, 9, 9, 0, 7, 2, 8, 8, 8, 8, 8, 9, 9, 0, 2, 8, 8, 6, 6, 8, 8, 9, 9, 9, 2, 9, 9],
  demands := [(4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1244_valid : lpqSparseCertificateCheck lpqOrder10Cert1244 = true := by
  decide +kernel

theorem lpqOrder10Cert1244_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1244 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1244_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1244.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1244 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1244 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1244 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1244 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1244 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1244 lpqOrder10Cert1244_semantic_valid) s

theorem lpqOrder10Cert1244_real_primal_bound (x : Fin lpqOrder10Cert1244.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1244 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1244 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1244 lpqOrder10Cert1244_valid x h

def lpqOrder10Cert1245 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3476,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 6, 6, 1, 4, 2, 5, 2, 0, 3, 3, 6, 6, 1, 4, 2, 5, 3, 3, 0, 2, 3, 3, 2, 1, 1, 2, 3, 3, 2, 0, 3, 3, 2, 1, 1, 2, 6, 6, 3, 3, 0, 2, 5, 2, 4, 1, 6, 6, 3, 3, 2, 0, 5, 2, 4, 1, 1, 1, 2, 2, 5, 5, 0, 3, 1, 4, 4, 4, 1, 1, 2, 2, 3, 0, 2, 1, 2, 2, 1, 1, 4, 4, 1, 2, 0, 3, 5, 5, 2, 2, 1, 1, 4, 1, 3, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 6, 7, 6, 1, 8, 8, 9, 9, 1, 2, 6, 7, 6, 6, 2, 7, 9, 9, 8, 2, 2, 7, 6, 6, 7, 3, 9, 9, 8, 3, 3, 7, 6, 6, 7, 7, 4, 9, 8, 9, 2, 4, 6, 6, 7, 7, 9, 5, 8, 9, 2, 5, 6, 6, 8, 8, 9, 9, 6, 2, 6, 7, 6, 6, 7, 7, 9, 9, 8, 7, 2, 7, 6, 6, 8, 8, 9, 9, 8, 2, 8, 7, 6, 6, 7, 7, 9, 9, 8, 9, 2, 9],
  demands := [(0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 7), (4, 8), (5, 8), (6, 9)],
  weights := [49, 49, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(280, ((24 : ℚ) / (1 : ℚ))), (344, ((1 : ℚ) / (1 : ℚ))), (478, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1245_valid : lpqSparseCertificateCheck lpqOrder10Cert1245 = true := by
  decide +kernel

theorem lpqOrder10Cert1245_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1245 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1245_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1245.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1245 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1245 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1245 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1245 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1245 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1245 lpqOrder10Cert1245_semantic_valid) s

theorem lpqOrder10Cert1245_real_primal_bound (x : Fin lpqOrder10Cert1245.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1245 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1245 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1245 lpqOrder10Cert1245_valid x h

def lpqOrder10Cert1246 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3480,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 3, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 1, 1, 0, 8, 8, 2, 8, 9, 9, 0, 0, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 6, 8, 8, 4, 9, 0, 0, 0, 4, 9, 6, 8, 8, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 8, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1246_valid : lpqSparseCertificateCheck lpqOrder10Cert1246 = true := by
  decide +kernel

theorem lpqOrder10Cert1246_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1246 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1246_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1246.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1246 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1246 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1246 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1246 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1246 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1246 lpqOrder10Cert1246_semantic_valid) s

theorem lpqOrder10Cert1246_real_primal_bound (x : Fin lpqOrder10Cert1246.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1246 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1246 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1246 lpqOrder10Cert1246_valid x h

def lpqOrder10Cert1247 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3491,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 5, 5, 2, 2, 1, 4, 1, 3, 3, 5, 0, 2, 3, 3, 4, 1, 4, 2, 3, 5, 2, 0, 3, 3, 4, 1, 4, 2, 2, 2, 3, 3, 0, 2, 3, 2, 1, 1, 2, 2, 3, 3, 2, 0, 3, 2, 1, 1, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 4, 1, 1, 2, 2, 3, 0, 3, 1, 1, 1, 4, 4, 1, 1, 2, 3, 0, 2, 1, 3, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 9, 0, 0, 6, 1, 7, 7, 8, 8, 1, 9, 1, 0, 9, 6, 2, 7, 9, 9, 0, 2, 0, 7, 9, 6, 7, 3, 9, 9, 0, 3, 0, 7, 8, 8, 7, 7, 4, 8, 0, 9, 4, 4, 8, 8, 7, 7, 8, 5, 0, 9, 5, 5, 6, 6, 7, 7, 8, 8, 6, 9, 0, 0, 9, 6, 7, 7, 9, 9, 0, 7, 0, 7, 8, 8, 7, 7, 8, 8, 0, 9, 8, 0, 9, 6, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(1, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1247_valid : lpqSparseCertificateCheck lpqOrder10Cert1247 = true := by
  decide +kernel

theorem lpqOrder10Cert1247_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1247 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1247_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1247.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1247 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1247 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1247 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1247 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1247 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1247 lpqOrder10Cert1247_semantic_valid) s

theorem lpqOrder10Cert1247_real_primal_bound (x : Fin lpqOrder10Cert1247.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1247 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1247 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1247 lpqOrder10Cert1247_valid x h

end Erdos23
