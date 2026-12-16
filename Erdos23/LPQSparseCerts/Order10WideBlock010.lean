module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0480 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1393,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 3, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 0, 0, 0, 0, 7, 1, 8, 8, 8, 8, 0, 1, 0, 0, 8, 7, 2, 8, 8, 8, 0, 0, 2, 2, 8, 7, 8, 3, 8, 8, 0, 0, 3, 3, 8, 7, 8, 8, 4, 8, 0, 0, 4, 4, 8, 7, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 8, 8, 8, 8, 6, 0, 0, 0, 7, 7, 8, 8, 8, 8, 0, 7, 0, 0, 8, 7, 8, 8, 8, 8, 0, 0, 8, 0, 9, 7, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0480_valid : lpqSparseCertificateCheck lpqOrder10Cert0480 = true := by
  decide +kernel

theorem lpqOrder10Cert0480_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0480 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0480_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0480.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0480 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0480 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0480 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0480 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0480 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0480 lpqOrder10Cert0480_semantic_valid) s

theorem lpqOrder10Cert0480_real_primal_bound (x : Fin lpqOrder10Cert0480.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0480 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0480 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0480 lpqOrder10Cert0480_valid x h

def lpqOrder10Cert0481 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1394,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 0, 0, 0, 1, 7, 1, 9, 9, 9, 9, 0, 1, 0, 1, 8, 9, 2, 8, 8, 8, 0, 0, 2, 2, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 8, 8, 8, 8, 6, 0, 0, 1, 7, 7, 8, 8, 8, 8, 0, 7, 0, 1, 8, 7, 8, 8, 8, 8, 0, 0, 8, 2, 7, 9, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0481_valid : lpqSparseCertificateCheck lpqOrder10Cert0481 = true := by
  decide +kernel

theorem lpqOrder10Cert0481_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0481 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0481_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0481.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0481 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0481 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0481 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0481 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0481 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0481 lpqOrder10Cert0481_semantic_valid) s

theorem lpqOrder10Cert0481_real_primal_bound (x : Fin lpqOrder10Cert0481.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0481 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0481 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0481 lpqOrder10Cert0481_valid x h

def lpqOrder10Cert0482 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1395,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 0, 0, 0, 0, 7, 1, 9, 9, 9, 9, 0, 1, 0, 1, 8, 9, 2, 8, 8, 8, 0, 0, 2, 2, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 8, 8, 8, 8, 6, 0, 0, 0, 7, 7, 8, 8, 8, 8, 0, 7, 0, 0, 8, 7, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0482_valid : lpqSparseCertificateCheck lpqOrder10Cert0482 = true := by
  decide +kernel

theorem lpqOrder10Cert0482_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0482 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0482_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0482.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0482 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0482 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0482 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0482 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0482 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0482 lpqOrder10Cert0482_semantic_valid) s

theorem lpqOrder10Cert0482_real_primal_bound (x : Fin lpqOrder10Cert0482.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0482 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0482 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0482 lpqOrder10Cert0482_valid x h

def lpqOrder10Cert0483 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1402,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 1, 7, 1, 8, 8, 8, 9, 0, 1, 1, 1, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 1, 7, 7, 8, 8, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0483_valid : lpqSparseCertificateCheck lpqOrder10Cert0483 = true := by
  decide +kernel

theorem lpqOrder10Cert0483_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0483 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0483_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0483.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0483 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0483 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0483 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0483 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0483 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0483 lpqOrder10Cert0483_semantic_valid) s

theorem lpqOrder10Cert0483_real_primal_bound (x : Fin lpqOrder10Cert0483.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0483 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0483 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0483 lpqOrder10Cert0483_valid x h

def lpqOrder10Cert0484 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1403,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 5, 5, 5, 5, 0, 2, 4, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 0, 0, 1, 1, 7, 1, 8, 8, 8, 8, 0, 1, 1, 1, 7, 8, 2, 8, 8, 8, 0, 1, 2, 2, 7, 8, 8, 3, 8, 8, 0, 1, 3, 3, 7, 8, 8, 8, 4, 8, 0, 1, 4, 4, 7, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 8, 8, 8, 8, 6, 0, 1, 1, 7, 7, 8, 8, 8, 8, 0, 7, 1, 1, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0484_valid : lpqSparseCertificateCheck lpqOrder10Cert0484 = true := by
  decide +kernel

theorem lpqOrder10Cert0484_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0484 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0484_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0484.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0484 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0484 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0484 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0484 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0484 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0484 lpqOrder10Cert0484_semantic_valid) s

theorem lpqOrder10Cert0484_real_primal_bound (x : Fin lpqOrder10Cert0484.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0484 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0484 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0484 lpqOrder10Cert0484_valid x h

def lpqOrder10Cert0485 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1404,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 8, 8, 0, 1, 1, 1, 9, 8, 2, 8, 8, 8, 0, 1, 2, 2, 9, 8, 8, 3, 8, 8, 0, 1, 3, 3, 9, 8, 8, 8, 4, 8, 0, 1, 4, 4, 9, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 9, 9, 9, 9, 6, 0, 1, 0, 7, 7, 9, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0485_valid : lpqSparseCertificateCheck lpqOrder10Cert0485 = true := by
  decide +kernel

theorem lpqOrder10Cert0485_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0485 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0485_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0485.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0485 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0485 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0485 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0485 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0485 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0485 lpqOrder10Cert0485_semantic_valid) s

theorem lpqOrder10Cert0485_real_primal_bound (x : Fin lpqOrder10Cert0485.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0485 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0485 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0485 lpqOrder10Cert0485_valid x h

def lpqOrder10Cert0486 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1410,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 8, 0, 0, 0, 0, 7, 1, 8, 8, 8, 8, 0, 1, 1, 1, 8, 8, 2, 8, 8, 8, 0, 0, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 8, 8, 8, 8, 6, 0, 0, 0, 7, 7, 8, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0486_valid : lpqSparseCertificateCheck lpqOrder10Cert0486 = true := by
  decide +kernel

theorem lpqOrder10Cert0486_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0486 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0486_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0486.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0486 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0486 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0486 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0486 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0486 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0486 lpqOrder10Cert0486_semantic_valid) s

theorem lpqOrder10Cert0486_real_primal_bound (x : Fin lpqOrder10Cert0486.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0486 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0486 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0486 lpqOrder10Cert0486_valid x h

def lpqOrder10Cert0487 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1466,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 3, 3, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 9, 9, 9, 0, 1, 1, 1, 9, 7, 2, 9, 9, 9, 0, 2, 2, 1, 9, 9, 7, 3, 9, 9, 0, 1, 1, 3, 9, 9, 7, 9, 4, 9, 0, 1, 1, 4, 9, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 9, 7, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 9, 9, 9, 0, 7, 1, 1, 9, 8, 8, 9, 9, 9, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0487_valid : lpqSparseCertificateCheck lpqOrder10Cert0487 = true := by
  decide +kernel

theorem lpqOrder10Cert0487_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0487 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0487_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0487.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0487 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0487 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0487 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0487 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0487 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0487 lpqOrder10Cert0487_semantic_valid) s

theorem lpqOrder10Cert0487_real_primal_bound (x : Fin lpqOrder10Cert0487.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0487 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0487 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0487 lpqOrder10Cert0487_valid x h

def lpqOrder10Cert0488 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1468,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 3, 3, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 9, 9, 9, 0, 1, 1, 1, 9, 7, 2, 9, 9, 9, 0, 2, 2, 2, 9, 9, 9, 3, 9, 9, 0, 1, 1, 3, 9, 9, 9, 9, 4, 9, 0, 1, 1, 4, 9, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 9, 9, 9, 0, 7, 1, 1, 9, 8, 8, 9, 9, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0488_valid : lpqSparseCertificateCheck lpqOrder10Cert0488 = true := by
  decide +kernel

theorem lpqOrder10Cert0488_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0488 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0488_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0488.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0488 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0488 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0488 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0488 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0488 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0488 lpqOrder10Cert0488_semantic_valid) s

theorem lpqOrder10Cert0488_real_primal_bound (x : Fin lpqOrder10Cert0488.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0488 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0488 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0488 lpqOrder10Cert0488_valid x h

def lpqOrder10Cert0489 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1474,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 4, 3, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 2, 4, 4, 0, 2, 2, 3, 5, 3, 1, 2, 4, 4, 2, 0, 2, 3, 5, 3, 1, 2, 4, 4, 2, 2, 0, 3, 5, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 5, 5, 5, 4, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 0, 8, 1, 7, 9, 9, 9, 0, 1, 1, 0, 8, 7, 2, 9, 9, 9, 0, 2, 2, 0, 9, 8, 8, 3, 9, 9, 0, 1, 0, 3, 9, 8, 8, 9, 4, 9, 0, 1, 0, 4, 9, 8, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 0, 8, 7, 7, 9, 9, 9, 0, 7, 1, 0, 8, 8, 8, 9, 9, 9, 0, 1, 8, 0, 9, 8, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0489_valid : lpqSparseCertificateCheck lpqOrder10Cert0489 = true := by
  decide +kernel

theorem lpqOrder10Cert0489_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0489 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0489_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0489.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0489 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0489 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0489 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0489 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0489 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0489 lpqOrder10Cert0489_semantic_valid) s

theorem lpqOrder10Cert0489_real_primal_bound (x : Fin lpqOrder10Cert0489.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0489 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0489 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0489 lpqOrder10Cert0489_valid x h

def lpqOrder10Cert0490 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1475,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 4, 2, 4, 0, 2, 2, 5, 3, 3, 1, 4, 2, 4, 2, 0, 2, 5, 3, 3, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 1, 8, 1, 7, 9, 9, 9, 0, 1, 1, 1, 8, 7, 2, 9, 9, 9, 0, 2, 2, 1, 8, 9, 7, 3, 9, 9, 0, 1, 1, 3, 8, 9, 7, 9, 4, 9, 0, 1, 1, 4, 8, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 1, 8, 7, 7, 9, 9, 9, 0, 7, 1, 1, 8, 8, 8, 9, 9, 9, 0, 1, 8, 1, 8, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0490_valid : lpqSparseCertificateCheck lpqOrder10Cert0490 = true := by
  decide +kernel

theorem lpqOrder10Cert0490_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0490 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0490_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0490.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0490 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0490 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0490 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0490 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0490 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0490 lpqOrder10Cert0490_semantic_valid) s

theorem lpqOrder10Cert0490_real_primal_bound (x : Fin lpqOrder10Cert0490.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0490 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0490 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0490 lpqOrder10Cert0490_valid x h

def lpqOrder10Cert0491 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1476,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 0, 8, 1, 7, 9, 9, 9, 0, 1, 1, 1, 8, 7, 2, 9, 9, 9, 0, 2, 2, 1, 9, 9, 8, 3, 9, 9, 0, 1, 0, 3, 9, 9, 8, 9, 4, 9, 0, 1, 0, 4, 9, 9, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 0, 8, 7, 7, 9, 9, 9, 0, 7, 1, 1, 8, 8, 8, 9, 9, 9, 0, 1, 8, 0, 9, 9, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0491_valid : lpqSparseCertificateCheck lpqOrder10Cert0491 = true := by
  decide +kernel

theorem lpqOrder10Cert0491_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0491 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0491_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0491.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0491 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0491 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0491 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0491 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0491 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0491 lpqOrder10Cert0491_semantic_valid) s

theorem lpqOrder10Cert0491_real_primal_bound (x : Fin lpqOrder10Cert0491.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0491 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0491 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0491 lpqOrder10Cert0491_valid x h

def lpqOrder10Cert0492 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1477,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 3, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 5, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 1, 8, 1, 7, 9, 9, 9, 0, 1, 1, 1, 8, 7, 2, 9, 9, 9, 0, 2, 2, 2, 8, 9, 9, 3, 9, 9, 0, 1, 1, 3, 8, 9, 9, 9, 4, 9, 0, 1, 1, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 1, 8, 7, 7, 9, 9, 9, 0, 7, 1, 1, 8, 8, 8, 9, 9, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0492_valid : lpqSparseCertificateCheck lpqOrder10Cert0492 = true := by
  decide +kernel

theorem lpqOrder10Cert0492_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0492 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0492_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0492.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0492 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0492 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0492 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0492 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0492 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0492 lpqOrder10Cert0492_semantic_valid) s

theorem lpqOrder10Cert0492_real_primal_bound (x : Fin lpqOrder10Cert0492.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0492 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0492 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0492 lpqOrder10Cert0492_valid x h

def lpqOrder10Cert0493 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1478,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 0, 8, 1, 7, 9, 9, 9, 0, 1, 1, 1, 8, 7, 2, 9, 9, 9, 0, 2, 2, 2, 9, 9, 9, 3, 9, 9, 0, 1, 0, 3, 9, 9, 9, 9, 4, 9, 0, 1, 0, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 0, 8, 7, 7, 9, 9, 9, 0, 7, 1, 1, 8, 8, 8, 9, 9, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0493_valid : lpqSparseCertificateCheck lpqOrder10Cert0493 = true := by
  decide +kernel

theorem lpqOrder10Cert0493_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0493 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0493_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0493.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0493 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0493 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0493 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0493 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0493 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0493 lpqOrder10Cert0493_semantic_valid) s

theorem lpqOrder10Cert0493_real_primal_bound (x : Fin lpqOrder10Cert0493.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0493 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0493 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0493 lpqOrder10Cert0493_valid x h

def lpqOrder10Cert0494 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1483,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 5, 5, 5, 3, 1, 1, 4, 2, 2, 0, 5, 5, 5, 3, 1, 1, 4, 3, 5, 5, 0, 2, 2, 2, 6, 4, 1, 3, 5, 5, 2, 0, 2, 2, 6, 4, 1, 3, 5, 5, 2, 2, 0, 2, 6, 4, 1, 1, 3, 3, 2, 2, 2, 0, 4, 2, 1, 3, 1, 1, 6, 6, 6, 4, 0, 2, 5, 1, 1, 1, 4, 4, 4, 2, 2, 0, 3, 2, 4, 4, 1, 1, 1, 1, 5, 3, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 6, 8, 1, 7, 9, 9, 9, 0, 1, 1, 6, 8, 7, 2, 9, 9, 9, 0, 2, 2, 6, 6, 8, 8, 3, 9, 9, 9, 1, 0, 3, 6, 8, 8, 9, 4, 9, 9, 1, 0, 4, 6, 8, 8, 9, 9, 5, 9, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 6, 8, 7, 7, 9, 9, 9, 0, 7, 1, 6, 8, 8, 8, 9, 9, 9, 0, 1, 8, 6, 6, 8, 8, 9, 9, 9, 9, 1, 0, 9],
  demands := [(1, 9), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(195, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0494_valid : lpqSparseCertificateCheck lpqOrder10Cert0494 = true := by
  decide +kernel

theorem lpqOrder10Cert0494_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0494 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0494_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0494.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0494 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0494 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0494 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0494 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0494 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0494 lpqOrder10Cert0494_semantic_valid) s

theorem lpqOrder10Cert0494_real_primal_bound (x : Fin lpqOrder10Cert0494.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0494 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0494 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0494 lpqOrder10Cert0494_valid x h

def lpqOrder10Cert0495 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1489,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 5, 5, 5, 1, 3, 1, 4, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 5, 3, 3, 0, 2, 2, 6, 2, 4, 1, 5, 3, 3, 2, 0, 2, 6, 2, 4, 1, 5, 3, 3, 2, 2, 0, 6, 2, 4, 1, 1, 3, 3, 6, 6, 6, 0, 4, 2, 5, 3, 1, 1, 2, 2, 2, 4, 0, 2, 1, 1, 1, 1, 4, 4, 4, 2, 2, 0, 3, 4, 2, 2, 1, 1, 1, 5, 1, 3, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 7, 8, 1, 7, 9, 9, 9, 0, 1, 1, 7, 8, 7, 2, 9, 9, 9, 0, 2, 2, 7, 8, 7, 7, 3, 9, 9, 0, 9, 1, 3, 8, 7, 7, 9, 4, 9, 0, 9, 1, 4, 8, 7, 7, 9, 9, 5, 0, 9, 1, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 7, 8, 7, 7, 9, 9, 9, 0, 7, 1, 7, 8, 8, 8, 9, 9, 9, 0, 1, 8, 7, 8, 7, 7, 9, 9, 9, 0, 9, 1, 9],
  demands := [(0, 9), (3, 6), (3, 8), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0495_valid : lpqSparseCertificateCheck lpqOrder10Cert0495 = true := by
  decide +kernel

theorem lpqOrder10Cert0495_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0495 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0495_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0495.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0495 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0495 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0495 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0495 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0495 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0495 lpqOrder10Cert0495_semantic_valid) s

theorem lpqOrder10Cert0495_real_primal_bound (x : Fin lpqOrder10Cert0495.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0495 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0495 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0495 lpqOrder10Cert0495_valid x h

def lpqOrder10Cert0496 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1493,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 2, 2, 2, 4, 1, 3, 3, 3, 2, 0, 2, 2, 2, 4, 1, 3, 3, 3, 2, 2, 0, 2, 2, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 4, 4, 4, 2, 2, 0, 3, 2, 2, 2, 1, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 9, 0, 6, 8, 1, 7, 9, 9, 9, 9, 1, 1, 7, 8, 7, 2, 9, 9, 9, 9, 2, 2, 7, 6, 7, 7, 3, 9, 9, 9, 9, 0, 3, 6, 7, 7, 9, 4, 9, 9, 9, 0, 4, 6, 7, 7, 9, 9, 5, 9, 9, 0, 5, 6, 8, 8, 9, 9, 9, 6, 9, 0, 6, 8, 7, 7, 9, 9, 9, 9, 7, 1, 7, 8, 8, 8, 9, 9, 9, 0, 1, 8, 6, 6, 7, 7, 9, 9, 9, 9, 9, 0, 9],
  demands := [(3, 8), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0496_valid : lpqSparseCertificateCheck lpqOrder10Cert0496 = true := by
  decide +kernel

theorem lpqOrder10Cert0496_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0496 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0496_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0496.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0496 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0496 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0496 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0496 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0496 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0496 lpqOrder10Cert0496_semantic_valid) s

theorem lpqOrder10Cert0496_real_primal_bound (x : Fin lpqOrder10Cert0496.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0496 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0496 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0496 lpqOrder10Cert0496_valid x h

def lpqOrder10Cert0497 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1494,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 2, 2, 4, 2, 1, 3, 3, 3, 2, 0, 2, 2, 4, 2, 1, 3, 3, 3, 2, 2, 0, 2, 4, 2, 1, 1, 3, 3, 2, 2, 2, 0, 4, 2, 1, 3, 1, 1, 4, 4, 4, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 3, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 6, 8, 1, 7, 9, 9, 9, 0, 1, 1, 8, 8, 7, 2, 9, 9, 9, 0, 2, 2, 8, 6, 8, 8, 3, 9, 9, 9, 1, 9, 3, 6, 8, 8, 9, 4, 9, 9, 1, 9, 4, 6, 8, 8, 9, 9, 5, 9, 1, 9, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 6, 8, 7, 7, 9, 9, 9, 0, 7, 1, 8, 8, 8, 8, 9, 9, 9, 0, 1, 8, 8, 6, 8, 8, 9, 9, 9, 9, 1, 9, 9],
  demands := [(3, 7), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0497_valid : lpqSparseCertificateCheck lpqOrder10Cert0497 = true := by
  decide +kernel

theorem lpqOrder10Cert0497_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0497 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0497_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0497.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0497 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0497 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0497 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0497 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0497 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0497 lpqOrder10Cert0497_semantic_valid) s

theorem lpqOrder10Cert0497_real_primal_bound (x : Fin lpqOrder10Cert0497.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0497 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0497 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0497 lpqOrder10Cert0497_valid x h

def lpqOrder10Cert0498 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1495,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 2, 4, 2, 2, 1, 3, 3, 3, 2, 0, 2, 4, 2, 2, 1, 3, 3, 3, 2, 2, 0, 4, 2, 2, 1, 1, 3, 3, 4, 4, 4, 0, 4, 2, 3, 3, 1, 1, 2, 2, 2, 4, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 3, 1, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 8, 8, 1, 7, 9, 9, 9, 0, 1, 1, 7, 8, 7, 2, 9, 9, 9, 0, 2, 2, 7, 8, 7, 7, 3, 9, 9, 0, 9, 9, 3, 8, 7, 7, 9, 4, 9, 0, 9, 9, 4, 8, 7, 7, 9, 9, 5, 0, 9, 9, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 8, 8, 7, 7, 9, 9, 9, 0, 7, 1, 7, 8, 8, 8, 9, 9, 9, 0, 1, 8, 8, 8, 7, 7, 9, 9, 9, 0, 9, 9, 9],
  demands := [(3, 6), (4, 6), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0498_valid : lpqSparseCertificateCheck lpqOrder10Cert0498 = true := by
  decide +kernel

theorem lpqOrder10Cert0498_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0498 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0498_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0498.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0498 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0498 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0498 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0498 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0498 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0498 lpqOrder10Cert0498_semantic_valid) s

theorem lpqOrder10Cert0498_real_primal_bound (x : Fin lpqOrder10Cert0498.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0498 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0498 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0498 lpqOrder10Cert0498_valid x h

def lpqOrder10Cert0499 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1497,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 2, 2, 2, 2, 1, 3, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 9, 0, 6, 8, 1, 7, 9, 9, 9, 9, 1, 1, 7, 8, 7, 2, 9, 9, 9, 9, 2, 2, 7, 6, 7, 7, 3, 9, 9, 9, 9, 9, 3, 6, 7, 7, 9, 4, 9, 9, 9, 9, 4, 6, 7, 7, 9, 9, 5, 9, 9, 9, 5, 6, 8, 8, 9, 9, 9, 6, 9, 0, 6, 8, 7, 7, 9, 9, 9, 9, 7, 1, 7, 8, 8, 8, 9, 9, 9, 0, 1, 8, 8, 6, 7, 7, 9, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0499_valid : lpqSparseCertificateCheck lpqOrder10Cert0499 = true := by
  decide +kernel

theorem lpqOrder10Cert0499_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0499 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0499_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0499.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0499 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0499 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0499 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0499 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0499 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0499 lpqOrder10Cert0499_semantic_valid) s

theorem lpqOrder10Cert0499_real_primal_bound (x : Fin lpqOrder10Cert0499.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0499 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0499 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0499 lpqOrder10Cert0499_valid x h

def lpqOrder10Cert0500 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1511,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 2, 4, 4, 4, 0, 5, 3, 3, 1, 1, 3, 5, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 3, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 1, 1, 8, 8, 7, 3, 8, 9, 0, 1, 3, 1, 8, 8, 7, 8, 4, 9, 0, 1, 4, 1, 8, 9, 7, 8, 8, 5, 0, 1, 1, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 7, 8, 8, 9, 0, 1, 8, 1, 8, 9, 7, 8, 8, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 5), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (339, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0500_valid : lpqSparseCertificateCheck lpqOrder10Cert0500 = true := by
  decide +kernel

theorem lpqOrder10Cert0500_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0500 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0500_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0500.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0500 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0500 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0500 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0500 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0500 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0500 lpqOrder10Cert0500_semantic_valid) s

theorem lpqOrder10Cert0500_real_primal_bound (x : Fin lpqOrder10Cert0500.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0500 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0500 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0500 lpqOrder10Cert0500_valid x h

def lpqOrder10Cert0501 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1513,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 6, 1, 3, 1, 5, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 4, 2, 0, 4, 4, 2, 5, 1, 3, 1, 2, 2, 4, 0, 2, 6, 3, 3, 1, 5, 2, 2, 4, 2, 0, 6, 3, 3, 1, 5, 6, 4, 2, 6, 6, 0, 7, 3, 5, 1, 1, 3, 5, 3, 3, 7, 0, 4, 2, 6, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 5, 2, 2, 0, 4, 5, 3, 1, 5, 5, 1, 6, 2, 4, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 2, 8, 1, 7, 8, 8, 9, 0, 1, 1, 2, 8, 7, 2, 8, 8, 9, 0, 2, 1, 2, 8, 8, 7, 3, 8, 9, 0, 1, 3, 2, 8, 8, 7, 8, 4, 9, 0, 1, 4, 2, 8, 7, 9, 8, 8, 5, 0, 2, 1, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 2, 8, 7, 7, 8, 8, 9, 0, 7, 1, 2, 8, 8, 7, 8, 8, 9, 0, 1, 8, 2, 8, 7, 9, 8, 8, 9, 0, 2, 1, 9],
  demands := [(0, 2), (0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 25, 25, 25, 49, 49, 25, 49, 25],
  dualCuts := [(338, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0501_valid : lpqSparseCertificateCheck lpqOrder10Cert0501 = true := by
  decide +kernel

theorem lpqOrder10Cert0501_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0501 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0501_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0501.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0501 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0501 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0501 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0501 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0501 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0501 lpqOrder10Cert0501_semantic_valid) s

theorem lpqOrder10Cert0501_real_primal_bound (x : Fin lpqOrder10Cert0501.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0501 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0501 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0501 lpqOrder10Cert0501_valid x h

def lpqOrder10Cert0502 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1515,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 4, 4, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 3, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 2, 1, 8, 8, 8, 3, 8, 9, 0, 1, 3, 1, 8, 8, 8, 8, 4, 9, 0, 1, 4, 1, 8, 9, 7, 8, 8, 5, 0, 1, 1, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 1, 8, 9, 7, 8, 8, 9, 0, 1, 1, 9],
  demands := [(0, 5), (2, 5), (3, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0502_valid : lpqSparseCertificateCheck lpqOrder10Cert0502 = true := by
  decide +kernel

theorem lpqOrder10Cert0502_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0502 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0502_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0502.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0502 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0502 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0502 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0502 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0502 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0502 lpqOrder10Cert0502_semantic_valid) s

theorem lpqOrder10Cert0502_real_primal_bound (x : Fin lpqOrder10Cert0502.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0502 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0502 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0502 lpqOrder10Cert0502_valid x h

def lpqOrder10Cert0503 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1517,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 4, 2, 0, 2, 4, 4, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 3, 5, 3, 3, 3, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 8, 0, 1, 0, 3, 8, 1, 7, 8, 8, 8, 0, 1, 1, 2, 8, 7, 2, 9, 8, 8, 0, 2, 1, 2, 8, 8, 9, 3, 8, 8, 0, 1, 3, 3, 8, 8, 7, 8, 4, 8, 0, 1, 4, 3, 8, 8, 7, 8, 8, 5, 0, 1, 5, 3, 6, 8, 7, 8, 8, 8, 6, 1, 0, 3, 8, 7, 7, 8, 8, 8, 0, 7, 1, 2, 8, 8, 7, 8, 8, 8, 0, 1, 8, 3, 8, 7, 9, 9, 8, 8, 0, 2, 3, 9],
  demands := [(0, 2), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(322, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0503_valid : lpqSparseCertificateCheck lpqOrder10Cert0503 = true := by
  decide +kernel

theorem lpqOrder10Cert0503_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0503 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0503_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0503.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0503 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0503 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0503 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0503 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0503 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0503 lpqOrder10Cert0503_semantic_valid) s

theorem lpqOrder10Cert0503_real_primal_bound (x : Fin lpqOrder10Cert0503.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0503 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0503 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0503 lpqOrder10Cert0503_valid x h

def lpqOrder10Cert0504 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1519,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 0, 1, 0, 1, 8, 1, 7, 8, 8, 8, 0, 1, 1, 1, 8, 7, 2, 8, 8, 8, 0, 2, 2, 1, 8, 8, 8, 3, 8, 8, 0, 1, 3, 3, 8, 8, 8, 8, 4, 8, 0, 1, 4, 1, 8, 8, 8, 8, 8, 5, 0, 1, 5, 1, 6, 8, 8, 8, 8, 8, 6, 1, 0, 1, 8, 7, 7, 8, 8, 8, 0, 7, 1, 1, 8, 8, 8, 8, 8, 8, 0, 1, 8, 1, 8, 9, 7, 9, 8, 8, 0, 1, 1, 9],
  demands := [(6, 7), (6, 9)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0504_valid : lpqSparseCertificateCheck lpqOrder10Cert0504 = true := by
  decide +kernel

theorem lpqOrder10Cert0504_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0504 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0504_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0504.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0504 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0504 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0504 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0504 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0504 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0504 lpqOrder10Cert0504_semantic_valid) s

theorem lpqOrder10Cert0504_real_primal_bound (x : Fin lpqOrder10Cert0504.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0504 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0504 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0504 lpqOrder10Cert0504_valid x h

def lpqOrder10Cert0505 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1524,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (8, 9)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 5, 2, 2, 3, 1, 4, 1, 2, 3, 0, 2, 3, 3, 2, 4, 1, 2, 1, 5, 2, 0, 5, 5, 4, 6, 1, 4, 3, 2, 3, 5, 0, 2, 3, 3, 4, 1, 2, 2, 3, 5, 2, 0, 3, 3, 4, 1, 2, 3, 2, 4, 3, 3, 0, 4, 3, 2, 1, 1, 4, 6, 3, 3, 4, 0, 5, 2, 3, 4, 1, 1, 4, 4, 3, 5, 0, 3, 2, 1, 2, 4, 1, 1, 2, 2, 3, 0, 1, 2, 1, 3, 2, 2, 1, 3, 2, 1, 0],
  parents := [0, 9, 7, 8, 8, 9, 0, 1, 0, 8, 8, 1, 7, 8, 8, 9, 0, 1, 9, 1, 8, 7, 2, 8, 8, 9, 0, 2, 9, 1, 8, 9, 7, 3, 8, 9, 0, 1, 3, 8, 8, 9, 7, 8, 4, 9, 0, 1, 4, 8, 8, 9, 7, 8, 8, 5, 0, 1, 9, 5, 6, 9, 7, 8, 8, 9, 6, 1, 0, 8, 8, 7, 7, 8, 8, 9, 0, 7, 9, 1, 8, 9, 7, 8, 8, 9, 0, 1, 8, 8, 8, 9, 7, 8, 8, 9, 0, 1, 9, 9],
  demands := [(0, 7), (1, 6), (2, 5), (2, 6), (2, 8), (3, 7), (4, 7), (5, 6)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (66, ((24 : ℚ) / (1 : ℚ))), (67, ((1 : ℚ) / (2 : ℚ))), (339, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0505_valid : lpqSparseCertificateCheck lpqOrder10Cert0505 = true := by
  decide +kernel

theorem lpqOrder10Cert0505_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0505 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0505_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0505.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0505 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0505 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0505 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0505 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0505 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0505 lpqOrder10Cert0505_semantic_valid) s

theorem lpqOrder10Cert0505_real_primal_bound (x : Fin lpqOrder10Cert0505.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0505 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0505 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0505 lpqOrder10Cert0505_valid x h

def lpqOrder10Cert0506 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1531,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (7, 8), (8, 9)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 3, 1, 2, 1, 2, 3, 0, 2, 3, 3, 2, 4, 1, 2, 1, 3, 2, 0, 3, 3, 4, 4, 1, 2, 3, 2, 3, 3, 0, 2, 3, 3, 2, 1, 2, 2, 3, 3, 2, 0, 3, 3, 2, 1, 2, 3, 2, 4, 3, 3, 0, 4, 3, 2, 1, 1, 4, 4, 3, 3, 4, 0, 3, 2, 3, 2, 1, 1, 2, 2, 3, 3, 0, 1, 2, 1, 2, 2, 1, 1, 2, 2, 1, 0, 1, 2, 1, 3, 2, 2, 1, 3, 2, 1, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 8, 0, 8, 8, 1, 7, 8, 8, 9, 0, 1, 7, 1, 8, 7, 2, 8, 8, 9, 0, 2, 7, 1, 8, 7, 7, 3, 8, 9, 0, 8, 3, 8, 8, 7, 7, 8, 4, 9, 0, 8, 4, 8, 8, 9, 7, 8, 8, 5, 0, 1, 9, 5, 6, 7, 7, 8, 8, 9, 6, 8, 0, 8, 8, 7, 7, 8, 8, 9, 0, 7, 7, 1, 8, 7, 7, 8, 8, 9, 0, 8, 8, 8, 8, 9, 7, 8, 8, 9, 0, 1, 9, 9],
  demands := [(1, 6), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0506_valid : lpqSparseCertificateCheck lpqOrder10Cert0506 = true := by
  decide +kernel

theorem lpqOrder10Cert0506_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0506 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0506_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0506.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0506 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0506 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0506 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0506 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0506 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0506 lpqOrder10Cert0506_semantic_valid) s

theorem lpqOrder10Cert0506_real_primal_bound (x : Fin lpqOrder10Cert0506.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0506 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0506 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0506 lpqOrder10Cert0506_valid x h

def lpqOrder10Cert0507 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1539,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 1, 1, 8, 8, 7, 3, 9, 9, 0, 1, 3, 0, 9, 9, 7, 8, 4, 9, 0, 1, 0, 4, 9, 9, 7, 8, 9, 5, 0, 1, 0, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 7, 8, 9, 9, 0, 1, 8, 0, 9, 9, 7, 8, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0507_valid : lpqSparseCertificateCheck lpqOrder10Cert0507 = true := by
  decide +kernel

theorem lpqOrder10Cert0507_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0507 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0507_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0507.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0507 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0507 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0507 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0507 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0507 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0507 lpqOrder10Cert0507_semantic_valid) s

theorem lpqOrder10Cert0507_real_primal_bound (x : Fin lpqOrder10Cert0507.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0507 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0507 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0507 lpqOrder10Cert0507_valid x h

def lpqOrder10Cert0508 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1540,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 4, 2, 2, 3, 1, 3, 1, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 2, 9, 7, 2, 8, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 9, 9, 0, 1, 3, 0, 9, 8, 9, 8, 4, 9, 0, 2, 0, 4, 9, 8, 9, 8, 9, 5, 0, 2, 0, 5, 6, 8, 9, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 2, 8, 8, 9, 8, 9, 9, 0, 1, 8, 0, 9, 8, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(197, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0508_valid : lpqSparseCertificateCheck lpqOrder10Cert0508 = true := by
  decide +kernel

theorem lpqOrder10Cert0508_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0508 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0508_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0508.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0508 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0508 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0508 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0508 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0508 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0508 lpqOrder10Cert0508_semantic_valid) s

theorem lpqOrder10Cert0508_real_primal_bound (x : Fin lpqOrder10Cert0508.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0508 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0508 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0508 lpqOrder10Cert0508_valid x h

def lpqOrder10Cert0509 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1541,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 2, 2, 5, 1, 3, 1, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 4, 2, 2, 4, 0, 2, 5, 3, 3, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 5, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 1, 2, 8, 8, 7, 3, 9, 9, 0, 1, 3, 1, 8, 9, 9, 8, 4, 9, 0, 1, 1, 4, 8, 9, 9, 8, 9, 5, 0, 1, 1, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 7, 8, 9, 9, 0, 1, 8, 1, 8, 9, 9, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 4), (0, 5), (2, 3), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(347, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0509_valid : lpqSparseCertificateCheck lpqOrder10Cert0509 = true := by
  decide +kernel

theorem lpqOrder10Cert0509_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0509 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0509_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0509.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0509 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0509 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0509 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0509 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0509 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0509 lpqOrder10Cert0509_semantic_valid) s

theorem lpqOrder10Cert0509_real_primal_bound (x : Fin lpqOrder10Cert0509.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0509 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0509 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0509 lpqOrder10Cert0509_valid x h

def lpqOrder10Cert0510 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1542,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 2, 2, 3, 1, 3, 1, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 9, 7, 2, 8, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 9, 9, 0, 1, 3, 0, 9, 9, 9, 8, 4, 9, 0, 1, 0, 4, 9, 9, 9, 8, 9, 5, 0, 1, 0, 5, 6, 8, 9, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 9, 8, 9, 9, 0, 1, 8, 0, 9, 9, 9, 8, 9, 9, 0, 1, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0510_valid : lpqSparseCertificateCheck lpqOrder10Cert0510 = true := by
  decide +kernel

theorem lpqOrder10Cert0510_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0510 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0510_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0510.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0510 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0510 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0510 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0510 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0510 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0510 lpqOrder10Cert0510_semantic_valid) s

theorem lpqOrder10Cert0510_real_primal_bound (x : Fin lpqOrder10Cert0510.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0510 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0510 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0510 lpqOrder10Cert0510_valid x h

def lpqOrder10Cert0511 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1543,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 4, 2, 0, 4, 6, 6, 5, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 6, 2, 0, 2, 3, 5, 3, 1, 2, 4, 6, 2, 2, 0, 3, 5, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 5, 5, 4, 0, 2, 4, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 5, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 0, 8, 7, 2, 8, 9, 9, 0, 2, 1, 0, 8, 8, 7, 3, 9, 9, 0, 1, 3, 3, 9, 8, 7, 9, 4, 9, 0, 1, 0, 4, 9, 8, 7, 9, 9, 5, 0, 1, 0, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 0, 8, 8, 7, 8, 9, 9, 0, 1, 8, 0, 9, 8, 7, 9, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(67, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0511_valid : lpqSparseCertificateCheck lpqOrder10Cert0511 = true := by
  decide +kernel

theorem lpqOrder10Cert0511_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0511 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0511_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0511.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0511 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0511 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0511 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0511 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0511 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0511 lpqOrder10Cert0511_semantic_valid) s

theorem lpqOrder10Cert0511_real_primal_bound (x : Fin lpqOrder10Cert0511.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0511 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0511 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0511 lpqOrder10Cert0511_valid x h

def lpqOrder10Cert0512 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1544,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 2, 5, 3, 3, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 1, 1, 8, 8, 7, 3, 9, 9, 0, 1, 3, 3, 8, 9, 7, 9, 4, 9, 0, 1, 1, 4, 8, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 7, 8, 9, 9, 0, 1, 8, 1, 8, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (477, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0512_valid : lpqSparseCertificateCheck lpqOrder10Cert0512 = true := by
  decide +kernel

theorem lpqOrder10Cert0512_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0512 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0512_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0512.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0512 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0512 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0512 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0512 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0512 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0512 lpqOrder10Cert0512_semantic_valid) s

theorem lpqOrder10Cert0512_real_primal_bound (x : Fin lpqOrder10Cert0512.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0512 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0512 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0512 lpqOrder10Cert0512_valid x h

def lpqOrder10Cert0513 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1545,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 1, 1, 8, 8, 7, 3, 9, 9, 0, 1, 3, 3, 9, 9, 7, 9, 4, 9, 0, 1, 0, 4, 9, 9, 7, 9, 9, 5, 0, 1, 0, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 7, 8, 9, 9, 0, 1, 8, 0, 9, 9, 7, 9, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0513_valid : lpqSparseCertificateCheck lpqOrder10Cert0513 = true := by
  decide +kernel

theorem lpqOrder10Cert0513_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0513 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0513_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0513.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0513 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0513 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0513 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0513 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0513 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0513 lpqOrder10Cert0513_semantic_valid) s

theorem lpqOrder10Cert0513_real_primal_bound (x : Fin lpqOrder10Cert0513.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0513 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0513 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0513 lpqOrder10Cert0513_valid x h

def lpqOrder10Cert0514 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1546,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 3, 8, 1, 7, 8, 9, 9, 0, 1, 1, 2, 8, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 9, 9, 0, 1, 3, 3, 8, 7, 9, 9, 4, 9, 0, 2, 3, 4, 8, 7, 9, 9, 9, 5, 0, 2, 3, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 3, 8, 7, 7, 8, 9, 9, 0, 7, 1, 2, 8, 8, 7, 8, 9, 9, 0, 1, 8, 3, 8, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 2), (0, 4), (0, 5), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0514_valid : lpqSparseCertificateCheck lpqOrder10Cert0514 = true := by
  decide +kernel

theorem lpqOrder10Cert0514_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0514 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0514_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0514.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0514 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0514 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0514 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0514 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0514 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0514 lpqOrder10Cert0514_semantic_valid) s

theorem lpqOrder10Cert0514_real_primal_bound (x : Fin lpqOrder10Cert0514.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0514 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0514 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0514 lpqOrder10Cert0514_valid x h

def lpqOrder10Cert0515 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1547,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 2, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 9, 9, 0, 1, 3, 3, 9, 8, 9, 9, 4, 9, 0, 2, 0, 4, 9, 8, 9, 9, 9, 5, 0, 2, 0, 5, 6, 8, 9, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 2, 8, 8, 9, 8, 9, 9, 0, 1, 8, 0, 9, 8, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0515_valid : lpqSparseCertificateCheck lpqOrder10Cert0515 = true := by
  decide +kernel

theorem lpqOrder10Cert0515_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0515 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0515_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0515.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0515 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0515 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0515 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0515 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0515 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0515 lpqOrder10Cert0515_semantic_valid) s

theorem lpqOrder10Cert0515_real_primal_bound (x : Fin lpqOrder10Cert0515.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0515 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0515 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0515 lpqOrder10Cert0515_valid x h

def lpqOrder10Cert0516 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1548,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 9, 9, 0, 1, 3, 3, 8, 9, 9, 9, 4, 9, 0, 1, 1, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 7, 8, 9, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 4), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0516_valid : lpqSparseCertificateCheck lpqOrder10Cert0516 = true := by
  decide +kernel

theorem lpqOrder10Cert0516_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0516 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0516_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0516.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0516 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0516 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0516 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0516 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0516 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0516 lpqOrder10Cert0516_semantic_valid) s

theorem lpqOrder10Cert0516_real_primal_bound (x : Fin lpqOrder10Cert0516.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0516 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0516 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0516 lpqOrder10Cert0516_valid x h

def lpqOrder10Cert0517 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1549,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 9, 9, 0, 1, 3, 3, 9, 9, 9, 9, 4, 9, 0, 1, 0, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 9, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 9, 8, 9, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0517_valid : lpqSparseCertificateCheck lpqOrder10Cert0517 = true := by
  decide +kernel

theorem lpqOrder10Cert0517_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0517 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0517_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0517.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0517 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0517 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0517 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0517 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0517 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0517 lpqOrder10Cert0517_semantic_valid) s

theorem lpqOrder10Cert0517_real_primal_bound (x : Fin lpqOrder10Cert0517.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0517 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0517 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0517 lpqOrder10Cert0517_valid x h

def lpqOrder10Cert0518 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1568,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 5, 5, 1, 3, 1, 4, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 4, 3, 3, 5, 1, 3, 2, 2, 2, 4, 0, 5, 5, 3, 3, 1, 4, 5, 3, 3, 5, 0, 2, 6, 2, 4, 1, 5, 3, 3, 5, 2, 0, 6, 2, 4, 1, 1, 3, 5, 3, 6, 6, 0, 4, 2, 5, 3, 1, 1, 3, 2, 2, 4, 0, 2, 1, 1, 1, 3, 1, 4, 4, 2, 2, 0, 3, 4, 2, 2, 4, 1, 1, 5, 1, 3, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 7, 8, 1, 7, 8, 9, 9, 0, 1, 1, 7, 8, 7, 2, 8, 9, 9, 0, 2, 1, 7, 8, 8, 7, 3, 9, 9, 0, 1, 3, 7, 8, 7, 7, 8, 4, 9, 0, 9, 1, 4, 8, 7, 7, 8, 9, 5, 0, 9, 1, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 7, 8, 7, 7, 8, 9, 9, 0, 7, 1, 7, 8, 8, 7, 8, 9, 9, 0, 1, 8, 7, 8, 7, 7, 8, 9, 9, 0, 9, 1, 9],
  demands := [(0, 2), (0, 9), (2, 3), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(346, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0518_valid : lpqSparseCertificateCheck lpqOrder10Cert0518 = true := by
  decide +kernel

theorem lpqOrder10Cert0518_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0518 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0518_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0518.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0518 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0518 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0518 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0518 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0518 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0518 lpqOrder10Cert0518_semantic_valid) s

theorem lpqOrder10Cert0518_real_primal_bound (x : Fin lpqOrder10Cert0518.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0518 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0518 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0518 lpqOrder10Cert0518_valid x h

def lpqOrder10Cert0519 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1575,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 5, 5, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 9, 0, 6, 8, 1, 7, 8, 9, 9, 9, 1, 1, 7, 8, 7, 2, 8, 9, 9, 9, 2, 1, 7, 8, 8, 7, 3, 9, 9, 0, 1, 3, 6, 6, 7, 7, 8, 4, 9, 9, 9, 0, 4, 6, 7, 7, 8, 9, 5, 9, 9, 0, 5, 6, 8, 7, 8, 9, 9, 6, 9, 0, 6, 8, 7, 7, 8, 9, 9, 9, 7, 1, 7, 8, 8, 7, 8, 9, 9, 0, 1, 8, 6, 6, 7, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(0, 2), (2, 3), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0519_valid : lpqSparseCertificateCheck lpqOrder10Cert0519 = true := by
  decide +kernel

theorem lpqOrder10Cert0519_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0519 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0519_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0519.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0519 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0519 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0519 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0519 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0519 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0519 lpqOrder10Cert0519_semantic_valid) s

theorem lpqOrder10Cert0519_real_primal_bound (x : Fin lpqOrder10Cert0519.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0519 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0519 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0519 lpqOrder10Cert0519_valid x h

def lpqOrder10Cert0520 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1579,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 9, 0, 6, 8, 1, 7, 8, 9, 9, 9, 1, 1, 7, 8, 7, 2, 8, 9, 9, 9, 2, 1, 7, 8, 8, 7, 3, 9, 9, 0, 1, 3, 8, 6, 7, 7, 8, 4, 9, 9, 9, 9, 4, 6, 7, 7, 8, 9, 5, 9, 9, 9, 5, 6, 8, 7, 8, 9, 9, 6, 9, 0, 6, 8, 7, 7, 8, 9, 9, 9, 7, 1, 7, 8, 8, 7, 8, 9, 9, 0, 1, 8, 8, 6, 7, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [(0, 2), (2, 3)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0520_valid : lpqSparseCertificateCheck lpqOrder10Cert0520 = true := by
  decide +kernel

theorem lpqOrder10Cert0520_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0520 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0520_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0520.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0520 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0520 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0520 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0520 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0520 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0520 lpqOrder10Cert0520_semantic_valid) s

theorem lpqOrder10Cert0520_real_primal_bound (x : Fin lpqOrder10Cert0520.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0520 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0520 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0520 lpqOrder10Cert0520_valid x h

def lpqOrder10Cert0521 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1588,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 4, 5, 1, 1, 3, 4, 2, 2, 0, 4, 4, 5, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 5, 5, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 9, 9, 0, 1, 1, 1, 9, 7, 2, 8, 9, 9, 0, 2, 2, 1, 9, 8, 8, 3, 9, 9, 0, 1, 3, 1, 9, 9, 7, 8, 4, 9, 0, 1, 1, 4, 9, 9, 7, 8, 9, 5, 0, 1, 1, 5, 6, 9, 7, 8, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 9, 9, 0, 7, 1, 1, 9, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 7, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0521_valid : lpqSparseCertificateCheck lpqOrder10Cert0521 = true := by
  decide +kernel

theorem lpqOrder10Cert0521_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0521 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0521_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0521.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0521 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0521 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0521 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0521 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0521 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0521 lpqOrder10Cert0521_semantic_valid) s

theorem lpqOrder10Cert0521_real_primal_bound (x : Fin lpqOrder10Cert0521.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0521 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0521 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0521 lpqOrder10Cert0521_valid x h

def lpqOrder10Cert0522 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1590,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 5, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 9, 9, 0, 1, 1, 1, 9, 7, 2, 8, 9, 9, 0, 2, 2, 2, 9, 8, 8, 3, 9, 9, 0, 1, 3, 1, 9, 9, 9, 8, 4, 9, 0, 1, 1, 4, 9, 9, 9, 8, 9, 5, 0, 1, 1, 5, 6, 9, 9, 8, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 9, 9, 0, 7, 1, 1, 9, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 9, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0522_valid : lpqSparseCertificateCheck lpqOrder10Cert0522 = true := by
  decide +kernel

theorem lpqOrder10Cert0522_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0522 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0522_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0522.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0522 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0522 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0522 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0522 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0522 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0522 lpqOrder10Cert0522_semantic_valid) s

theorem lpqOrder10Cert0522_real_primal_bound (x : Fin lpqOrder10Cert0522.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0522 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0522 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0522 lpqOrder10Cert0522_valid x h

def lpqOrder10Cert0523 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1591,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 2, 1, 5, 3, 1, 4, 0, 2, 2, 4, 4, 5, 1, 1, 3, 4, 2, 0, 2, 4, 4, 5, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 5, 3, 1, 2, 4, 4, 2, 2, 0, 3, 5, 3, 1, 1, 5, 5, 3, 3, 3, 0, 6, 4, 2, 5, 1, 1, 3, 5, 5, 6, 0, 2, 4, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 3, 0, 9, 1, 7, 8, 9, 9, 0, 1, 1, 3, 9, 7, 2, 8, 9, 9, 0, 2, 2, 3, 9, 8, 8, 3, 9, 9, 0, 1, 3, 3, 9, 8, 8, 9, 4, 9, 0, 1, 3, 4, 9, 8, 8, 9, 9, 5, 0, 1, 3, 5, 6, 8, 8, 9, 9, 9, 6, 1, 3, 0, 9, 7, 7, 8, 9, 9, 0, 7, 1, 3, 9, 8, 8, 8, 9, 9, 0, 1, 8, 3, 9, 8, 8, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0523_valid : lpqSparseCertificateCheck lpqOrder10Cert0523 = true := by
  decide +kernel

theorem lpqOrder10Cert0523_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0523 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0523_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0523.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0523 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0523 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0523 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0523 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0523 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0523 lpqOrder10Cert0523_semantic_valid) s

theorem lpqOrder10Cert0523_real_primal_bound (x : Fin lpqOrder10Cert0523.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0523 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0523 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0523 lpqOrder10Cert0523_valid x h

def lpqOrder10Cert0524 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1593,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 4, 5, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 9, 9, 0, 1, 1, 1, 9, 7, 2, 8, 9, 9, 0, 2, 2, 1, 9, 8, 8, 3, 9, 9, 0, 1, 3, 3, 9, 9, 7, 9, 4, 9, 0, 1, 1, 4, 9, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 9, 7, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 9, 9, 0, 7, 1, 1, 9, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (2, 4), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0524_valid : lpqSparseCertificateCheck lpqOrder10Cert0524 = true := by
  decide +kernel

theorem lpqOrder10Cert0524_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0524 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0524_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0524.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0524 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0524 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0524 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0524 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0524 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0524 lpqOrder10Cert0524_semantic_valid) s

theorem lpqOrder10Cert0524_real_primal_bound (x : Fin lpqOrder10Cert0524.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0524 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0524 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0524 lpqOrder10Cert0524_valid x h

def lpqOrder10Cert0525 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1595,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 9, 9, 0, 1, 1, 1, 9, 7, 2, 8, 9, 9, 0, 2, 2, 2, 9, 8, 8, 3, 9, 9, 0, 1, 3, 3, 9, 9, 9, 9, 4, 9, 0, 1, 1, 4, 9, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 9, 9, 0, 7, 1, 1, 9, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0525_valid : lpqSparseCertificateCheck lpqOrder10Cert0525 = true := by
  decide +kernel

theorem lpqOrder10Cert0525_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0525 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0525_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0525.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0525 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0525 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0525 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0525 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0525 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0525 lpqOrder10Cert0525_semantic_valid) s

theorem lpqOrder10Cert0525_real_primal_bound (x : Fin lpqOrder10Cert0525.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0525 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0525 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0525 lpqOrder10Cert0525_valid x h

def lpqOrder10Cert0526 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1601,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 5, 2, 2, 1, 2, 4, 1, 3, 0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 3, 4, 1, 1, 2, 5, 2, 2, 0, 5, 5, 6, 3, 1, 4, 2, 3, 3, 5, 0, 2, 3, 2, 4, 1, 2, 3, 3, 5, 2, 0, 3, 2, 4, 1, 1, 4, 4, 6, 3, 3, 0, 3, 5, 2, 2, 1, 1, 3, 2, 2, 3, 0, 2, 1, 4, 1, 1, 1, 4, 4, 5, 2, 0, 3, 1, 2, 2, 4, 1, 1, 2, 1, 3, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 9, 1, 0, 9, 1, 7, 8, 9, 9, 0, 1, 1, 7, 9, 7, 2, 8, 9, 9, 0, 2, 2, 7, 9, 8, 8, 3, 9, 9, 0, 1, 3, 7, 9, 7, 7, 8, 4, 9, 0, 9, 1, 4, 9, 7, 7, 8, 9, 5, 0, 9, 1, 5, 6, 7, 7, 8, 9, 9, 6, 9, 1, 0, 9, 7, 7, 8, 9, 9, 0, 7, 1, 7, 9, 8, 8, 8, 9, 9, 0, 1, 8, 7, 9, 7, 7, 8, 9, 9, 0, 9, 1, 9],
  demands := [(0, 8), (1, 6), (2, 6), (3, 6), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0526_valid : lpqSparseCertificateCheck lpqOrder10Cert0526 = true := by
  decide +kernel

theorem lpqOrder10Cert0526_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0526 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0526_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0526.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0526 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0526 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0526 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0526 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0526 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0526 lpqOrder10Cert0526_semantic_valid) s

theorem lpqOrder10Cert0526_real_primal_bound (x : Fin lpqOrder10Cert0526.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0526 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0526 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0526 lpqOrder10Cert0526_valid x h

def lpqOrder10Cert0527 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1604,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 2, 1, 3, 0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 3, 3, 4, 3, 1, 2, 2, 3, 3, 3, 0, 2, 3, 2, 2, 1, 2, 3, 3, 3, 2, 0, 3, 2, 2, 1, 1, 4, 4, 4, 3, 3, 0, 3, 3, 2, 2, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 2, 2, 3, 2, 0, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 9, 9, 0, 9, 1, 7, 8, 9, 9, 0, 1, 1, 7, 9, 7, 2, 8, 9, 9, 0, 2, 2, 7, 9, 8, 8, 3, 9, 9, 0, 1, 3, 8, 9, 7, 7, 8, 4, 9, 0, 9, 9, 4, 9, 7, 7, 8, 9, 5, 0, 9, 9, 5, 6, 7, 7, 8, 9, 9, 6, 9, 9, 0, 9, 7, 7, 8, 9, 9, 0, 7, 1, 7, 9, 8, 8, 8, 9, 9, 0, 1, 8, 8, 9, 7, 7, 8, 9, 9, 0, 9, 9, 9],
  demands := [(1, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0527_valid : lpqSparseCertificateCheck lpqOrder10Cert0527 = true := by
  decide +kernel

theorem lpqOrder10Cert0527_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0527 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0527_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0527.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0527 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0527 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0527 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0527 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0527 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0527 lpqOrder10Cert0527_semantic_valid) s

theorem lpqOrder10Cert0527_real_primal_bound (x : Fin lpqOrder10Cert0527.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0527 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0527 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0527 lpqOrder10Cert0527_valid x h

end Erdos23
