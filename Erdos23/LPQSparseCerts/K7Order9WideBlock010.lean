module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0480 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1234,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 8), (6, 7)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 2, 4, 3, 1, 2, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 3, 3, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 3, 1, 4, 2, 1, 2, 1, 2, 0, 1, 3, 3, 1, 2, 1, 2, 3, 1, 0, 2, 1, 1, 2, 1, 2, 1, 3, 2, 0],
  parents := [0, 8, 5, 8, 3, 8, 7, 1, 0, 8, 1, 6, 7, 3, 8, 7, 1, 1, 8, 8, 2, 4, 5, 2, 2, 6, 5, 8, 7, 5, 3, 3, 4, 4, 3, 3, 8, 7, 5, 4, 4, 4, 4, 3, 3, 8, 8, 5, 4, 5, 5, 2, 6, 5, 8, 7, 6, 4, 6, 2, 6, 6, 5, 8, 7, 6, 7, 3, 8, 7, 7, 1, 8, 8, 5, 8, 3, 8, 7, 1, 8],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0480_valid : lpqSparseCertificateCheck lpqK7Order9Cert0480 = true := by
  decide +kernel

theorem lpqK7Order9Cert0480_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0480 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0480_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0480.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0480 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0480 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0480 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0480 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0480 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0480 lpqK7Order9Cert0480_semantic_valid) s

theorem lpqK7Order9Cert0480_real_primal_bound (x : Fin lpqK7Order9Cert0480.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0480 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0480 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0480 lpqK7Order9Cert0480_valid x h

def lpqK7Order9Cert0481 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1235,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (4, 5), (4, 7), (5, 8), (6, 7), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 2, 3, 2, 1, 2, 0, 3, 2, 3, 2, 1, 2, 1, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 1, 2, 1, 3, 3, 2, 1, 0, 1, 2, 1, 2, 2, 2, 1, 2, 1, 0, 3, 2, 1, 3, 1, 2, 1, 2, 3, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0],
  parents := [0, 8, 5, 8, 3, 8, 1, 8, 0, 8, 1, 7, 6, 3, 8, 1, 6, 1, 8, 8, 2, 4, 5, 2, 7, 2, 5, 8, 6, 5, 3, 3, 4, 3, 4, 3, 8, 6, 5, 4, 4, 4, 3, 4, 3, 8, 8, 5, 4, 5, 5, 7, 2, 5, 8, 6, 7, 6, 3, 8, 6, 6, 1, 8, 6, 7, 4, 7, 2, 7, 7, 7, 8, 8, 5, 8, 3, 8, 1, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0481_valid : lpqSparseCertificateCheck lpqK7Order9Cert0481 = true := by
  decide +kernel

theorem lpqK7Order9Cert0481_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0481 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0481_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0481.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0481 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0481 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0481 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0481 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0481 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0481 lpqK7Order9Cert0481_semantic_valid) s

theorem lpqK7Order9Cert0481_real_primal_bound (x : Fin lpqK7Order9Cert0481.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0481 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0481 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0481 lpqK7Order9Cert0481_valid x h

def lpqK7Order9Cert0482 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1237,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 4, 2, 3, 3, 2, 1, 3, 0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 4, 3, 2, 0, 2, 1, 1, 2, 3, 2, 3, 2, 2, 0, 1, 1, 2, 1, 3, 2, 3, 1, 1, 0, 2, 1, 2, 3, 2, 1, 1, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 1, 3, 1, 2, 2, 1, 0],
  parents := [0, 7, 8, 6, 8, 4, 2, 8, 0, 8, 1, 6, 5, 5, 7, 7, 1, 7, 8, 7, 2, 6, 6, 3, 2, 6, 2, 8, 7, 6, 3, 5, 3, 3, 5, 4, 8, 7, 6, 5, 4, 4, 4, 5, 4, 8, 7, 6, 5, 5, 5, 3, 5, 4, 8, 7, 6, 6, 6, 3, 6, 6, 2, 8, 7, 6, 5, 5, 7, 7, 7, 7, 8, 7, 8, 6, 8, 4, 2, 8, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0482_valid : lpqSparseCertificateCheck lpqK7Order9Cert0482 = true := by
  decide +kernel

theorem lpqK7Order9Cert0482_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0482 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0482_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0482.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0482 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0482 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0482 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0482 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0482 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0482 lpqK7Order9Cert0482_semantic_valid) s

theorem lpqK7Order9Cert0482_real_primal_bound (x : Fin lpqK7Order9Cert0482.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0482 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0482 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0482 lpqK7Order9Cert0482_valid x h

def lpqK7Order9Cert0483 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1239,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 2, 2, 3, 3, 4, 0, 2, 1, 3, 2, 2, 1, 1, 2, 2, 0, 1, 1, 2, 2, 3, 3, 3, 1, 1, 0, 2, 3, 3, 2, 2, 1, 3, 1, 2, 0, 1, 1, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 2, 2, 2, 3, 1, 2, 0, 1, 1, 3, 1, 3, 2, 2, 1, 1, 0, 2, 3, 1, 3, 2, 2, 1, 1, 2, 0],
  parents := [0, 3, 4, 2, 0, 4, 4, 5, 5, 4, 1, 3, 1, 2, 7, 7, 1, 1, 4, 3, 2, 2, 2, 4, 4, 1, 1, 4, 3, 3, 3, 2, 7, 7, 1, 1, 4, 3, 4, 2, 4, 4, 4, 5, 5, 4, 7, 4, 2, 5, 5, 4, 5, 5, 4, 7, 4, 2, 6, 4, 6, 6, 6, 4, 7, 3, 1, 5, 7, 7, 7, 1, 4, 8, 3, 1, 5, 8, 8, 1, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0483_valid : lpqSparseCertificateCheck lpqK7Order9Cert0483 = true := by
  decide +kernel

theorem lpqK7Order9Cert0483_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0483 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0483_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0483.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0483 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0483 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0483 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0483 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0483 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0483 lpqK7Order9Cert0483_semantic_valid) s

theorem lpqK7Order9Cert0483_real_primal_bound (x : Fin lpqK7Order9Cert0483.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0483 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0483 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0483 lpqK7Order9Cert0483_valid x h

def lpqK7Order9Cert0484 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1240,
  edges := [(0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 2, 2, 3, 3, 2, 0, 1, 2, 1, 2, 2, 3, 3, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3, 2, 1, 2, 0, 1, 1, 3, 3, 2, 1, 2, 1, 1, 0, 2, 3, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 4, 1, 4, 0, 4, 4, 3, 3, 4, 1, 1, 2, 1, 4, 4, 3, 3, 4, 2, 2, 2, 1, 4, 4, 3, 3, 4, 2, 3, 3, 3, 4, 4, 3, 3, 4, 4, 1, 4, 4, 4, 4, 3, 3, 4, 4, 1, 4, 5, 5, 4, 5, 5, 4, 4, 1, 4, 6, 4, 6, 6, 6, 4, 2, 3, 7, 3, 7, 7, 7, 3, 4, 2, 3, 8, 3, 8, 8, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0484_valid : lpqSparseCertificateCheck lpqK7Order9Cert0484 = true := by
  decide +kernel

theorem lpqK7Order9Cert0484_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0484 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0484_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0484.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0484 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0484 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0484 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0484 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0484 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0484 lpqK7Order9Cert0484_semantic_valid) s

theorem lpqK7Order9Cert0484_real_primal_bound (x : Fin lpqK7Order9Cert0484.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0484 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0484 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0484 lpqK7Order9Cert0484_valid x h

def lpqK7Order9Cert0485 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1243,
  edges := [(0, 4), (1, 3), (2, 4), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 4, 4, 3, 3, 3, 0, 3, 1, 2, 3, 3, 2, 2, 2, 3, 0, 2, 1, 2, 2, 1, 1, 2, 1, 2, 0, 1, 2, 2, 1, 1, 1, 2, 1, 1, 0, 3, 3, 2, 2, 4, 3, 2, 2, 3, 0, 2, 1, 1, 4, 3, 2, 2, 3, 2, 0, 1, 1, 3, 2, 1, 1, 2, 1, 1, 0, 2, 3, 2, 1, 1, 2, 1, 1, 2, 0],
  parents := [0, 3, 4, 4, 0, 7, 7, 2, 2, 4, 1, 4, 1, 3, 7, 7, 3, 3, 4, 3, 2, 4, 2, 7, 7, 2, 2, 4, 3, 4, 3, 3, 7, 7, 3, 3, 4, 3, 4, 4, 4, 7, 7, 2, 2, 4, 3, 7, 7, 2, 5, 7, 5, 5, 4, 3, 7, 7, 2, 7, 6, 6, 6, 4, 3, 7, 7, 2, 7, 7, 7, 2, 4, 3, 8, 8, 2, 8, 8, 2, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0485_valid : lpqSparseCertificateCheck lpqK7Order9Cert0485 = true := by
  decide +kernel

theorem lpqK7Order9Cert0485_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0485 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0485_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0485.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0485 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0485 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0485 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0485 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0485 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0485 lpqK7Order9Cert0485_semantic_valid) s

theorem lpqK7Order9Cert0485_real_primal_bound (x : Fin lpqK7Order9Cert0485.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0485 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0485 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0485 lpqK7Order9Cert0485_valid x h

def lpqK7Order9Cert0486 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1247,
  edges := [(0, 8), (1, 6), (1, 7), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8)],
  sideColors := [0, 0, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 2, 3, 3, 1, 4, 0, 3, 2, 2, 2, 1, 1, 3, 3, 3, 0, 3, 1, 1, 2, 2, 2, 2, 2, 3, 0, 2, 2, 1, 1, 1, 2, 2, 1, 2, 0, 2, 3, 1, 1, 2, 2, 1, 2, 2, 0, 1, 3, 1, 3, 1, 2, 1, 3, 1, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 3, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 4, 8, 8, 8, 3, 3, 0, 8, 1, 5, 6, 7, 6, 1, 1, 3, 8, 7, 2, 7, 2, 2, 5, 4, 4, 8, 6, 5, 3, 7, 6, 3, 3, 3, 8, 7, 4, 7, 4, 2, 5, 4, 4, 8, 6, 5, 6, 2, 5, 5, 4, 5, 8, 6, 5, 6, 7, 6, 6, 1, 3, 8, 7, 4, 7, 7, 6, 1, 7, 3, 8, 6, 4, 8, 8, 8, 3, 3, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0486_valid : lpqSparseCertificateCheck lpqK7Order9Cert0486 = true := by
  decide +kernel

theorem lpqK7Order9Cert0486_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0486 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0486_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0486.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0486 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0486 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0486 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0486 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0486 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0486 lpqK7Order9Cert0486_semantic_valid) s

theorem lpqK7Order9Cert0486_real_primal_bound (x : Fin lpqK7Order9Cert0486.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0486 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0486 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0486 lpqK7Order9Cert0486_valid x h

def lpqK7Order9Cert0487 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1248,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 4, 2, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 3, 2, 1, 1, 3, 2, 2, 0, 1, 1, 2, 3, 3, 4, 3, 1, 1, 0, 2, 3, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 3, 1, 0, 1, 1, 2, 1, 1, 3, 2, 2, 1, 0, 2, 2, 1, 1, 3, 2, 2, 1, 2, 0],
  parents := [0, 5, 7, 5, 3, 6, 0, 6, 6, 6, 1, 7, 5, 3, 1, 5, 1, 1, 6, 7, 2, 4, 2, 3, 7, 2, 2, 6, 5, 4, 3, 3, 3, 5, 2, 2, 6, 7, 4, 4, 4, 3, 7, 2, 2, 6, 5, 7, 5, 3, 5, 5, 1, 1, 6, 5, 7, 5, 3, 6, 6, 6, 6, 6, 7, 7, 5, 2, 1, 7, 7, 1, 6, 8, 8, 5, 2, 1, 8, 1, 8],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0487_valid : lpqSparseCertificateCheck lpqK7Order9Cert0487 = true := by
  decide +kernel

theorem lpqK7Order9Cert0487_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0487 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0487_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0487.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0487 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0487 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0487 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0487 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0487 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0487 lpqK7Order9Cert0487_semantic_valid) s

theorem lpqK7Order9Cert0487_real_primal_bound (x : Fin lpqK7Order9Cert0487.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0487 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0487 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0487 lpqK7Order9Cert0487_valid x h

def lpqK7Order9Cert0488 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1249,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 3, 2, 1, 1, 3, 2, 2, 0, 1, 1, 2, 3, 3, 2, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 1, 1, 3, 2, 2, 1, 0, 2, 2, 1, 1, 3, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 4, 6, 6, 0, 6, 6, 6, 1, 7, 5, 3, 1, 5, 1, 1, 6, 7, 2, 4, 2, 3, 4, 2, 2, 6, 5, 4, 3, 3, 3, 4, 2, 2, 6, 7, 4, 4, 4, 3, 4, 2, 2, 6, 5, 7, 5, 3, 5, 5, 1, 1, 6, 5, 4, 4, 6, 6, 6, 6, 6, 6, 7, 7, 5, 2, 1, 7, 7, 1, 6, 8, 8, 5, 2, 1, 8, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0488_valid : lpqSparseCertificateCheck lpqK7Order9Cert0488 = true := by
  decide +kernel

theorem lpqK7Order9Cert0488_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0488 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0488_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0488.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0488 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0488 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0488 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0488 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0488 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0488 lpqK7Order9Cert0488_semantic_valid) s

theorem lpqK7Order9Cert0488_real_primal_bound (x : Fin lpqK7Order9Cert0488.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0488 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0488 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0488 lpqK7Order9Cert0488_valid x h

def lpqK7Order9Cert0489 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1251,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 3, 3, 3, 0, 2, 3, 1, 1, 2, 2, 2, 3, 2, 0, 1, 3, 1, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 1, 2, 1, 3, 2, 0, 2, 1, 1, 1, 2, 1, 1, 2, 2, 0, 1, 3, 3, 1, 2, 2, 1, 1, 1, 0, 2, 2, 3, 2, 2, 1, 1, 3, 2, 0, 2, 3, 2, 2, 1, 1, 3, 2, 2, 0],
  parents := [0, 4, 3, 6, 6, 6, 0, 3, 3, 6, 1, 5, 6, 1, 1, 4, 4, 4, 6, 5, 2, 2, 6, 2, 3, 3, 3, 6, 5, 3, 3, 6, 2, 3, 3, 3, 6, 4, 5, 6, 4, 1, 4, 4, 4, 6, 5, 5, 2, 1, 5, 5, 4, 4, 6, 4, 3, 6, 6, 6, 6, 3, 3, 6, 4, 3, 7, 7, 2, 3, 7, 3, 6, 4, 3, 8, 8, 2, 3, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0489_valid : lpqSparseCertificateCheck lpqK7Order9Cert0489 = true := by
  decide +kernel

theorem lpqK7Order9Cert0489_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0489 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0489_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0489.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0489 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0489 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0489 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0489 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0489 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0489 lpqK7Order9Cert0489_semantic_valid) s

theorem lpqK7Order9Cert0489_real_primal_bound (x : Fin lpqK7Order9Cert0489.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0489 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0489 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0489 lpqK7Order9Cert0489_valid x h

def lpqK7Order9Cert0490 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1252,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 4, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 1, 2, 3, 3, 3, 2, 2, 0, 1, 1, 2, 1, 1, 2, 3, 1, 1, 0, 2, 1, 2, 2, 4, 1, 1, 1, 2, 0, 3, 2, 2, 1, 2, 2, 2, 1, 3, 0, 1, 1, 2, 1, 3, 1, 2, 2, 1, 0, 2, 2, 1, 3, 1, 2, 2, 1, 2, 0],
  parents := [0, 7, 4, 4, 6, 2, 0, 6, 6, 6, 1, 5, 5, 2, 1, 7, 1, 1, 6, 5, 2, 4, 2, 2, 4, 3, 3, 6, 5, 4, 3, 3, 3, 4, 3, 3, 6, 5, 4, 4, 4, 2, 4, 3, 3, 6, 5, 5, 5, 2, 5, 7, 1, 1, 6, 7, 4, 4, 6, 2, 6, 6, 6, 6, 7, 5, 7, 3, 1, 7, 7, 1, 6, 8, 5, 8, 3, 1, 8, 1, 8],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0490_valid : lpqSparseCertificateCheck lpqK7Order9Cert0490 = true := by
  decide +kernel

theorem lpqK7Order9Cert0490_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0490 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0490_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0490.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0490 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0490 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0490 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0490 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0490 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0490 lpqK7Order9Cert0490_semantic_valid) s

theorem lpqK7Order9Cert0490_real_primal_bound (x : Fin lpqK7Order9Cert0490.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0490 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0490 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0490 lpqK7Order9Cert0490_valid x h

def lpqK7Order9Cert0491 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1253,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 1, 2, 3, 3, 3, 2, 2, 0, 1, 1, 2, 1, 1, 2, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 1, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 1, 3, 1, 2, 2, 1, 0, 2, 2, 1, 3, 1, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 4, 6, 6, 0, 6, 6, 6, 1, 5, 5, 2, 1, 5, 1, 1, 6, 5, 2, 4, 2, 2, 4, 3, 3, 6, 5, 4, 3, 3, 3, 4, 3, 3, 6, 5, 4, 4, 4, 2, 4, 3, 3, 6, 5, 5, 5, 2, 5, 5, 1, 1, 6, 5, 4, 4, 6, 6, 6, 6, 6, 6, 7, 5, 7, 3, 1, 7, 7, 1, 6, 8, 5, 8, 3, 1, 8, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0491_valid : lpqSparseCertificateCheck lpqK7Order9Cert0491 = true := by
  decide +kernel

theorem lpqK7Order9Cert0491_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0491 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0491_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0491.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0491 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0491 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0491 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0491 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0491 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0491 lpqK7Order9Cert0491_semantic_valid) s

theorem lpqK7Order9Cert0491_real_primal_bound (x : Fin lpqK7Order9Cert0491.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0491 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0491 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0491 lpqK7Order9Cert0491_valid x h

def lpqK7Order9Cert0492 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1254,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 2, 3, 1, 1, 1, 2, 0, 3, 2, 2, 1, 1, 3, 3, 3, 3, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 3, 1, 1, 2, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 1, 1, 2, 3, 1, 2, 0, 2, 2, 1, 3, 2, 1, 3, 2, 2, 0, 2, 1, 3, 2, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 4, 7, 6, 1, 0, 0, 0, 6, 1, 3, 5, 5, 1, 1, 3, 3, 7, 5, 2, 2, 2, 3, 4, 3, 3, 7, 5, 3, 3, 2, 3, 4, 3, 3, 6, 5, 4, 2, 4, 4, 4, 3, 3, 6, 5, 3, 5, 5, 5, 1, 3, 3, 6, 6, 4, 7, 6, 1, 6, 0, 0, 7, 6, 3, 7, 6, 3, 0, 7, 0, 8, 6, 3, 8, 6, 3, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0492_valid : lpqSparseCertificateCheck lpqK7Order9Cert0492 = true := by
  decide +kernel

theorem lpqK7Order9Cert0492_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0492 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0492_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0492.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0492 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0492 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0492 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0492 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0492 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0492 lpqK7Order9Cert0492_semantic_valid) s

theorem lpqK7Order9Cert0492_real_primal_bound (x : Fin lpqK7Order9Cert0492.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0492 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0492 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0492 lpqK7Order9Cert0492_valid x h

def lpqK7Order9Cert0493 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1255,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 2, 1, 1, 1, 2, 0, 3, 2, 1, 2, 1, 3, 3, 3, 3, 0, 1, 2, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 1, 3, 3, 3, 1, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 0, 2, 2, 1, 3, 2, 3, 2, 1, 2, 0, 2, 1, 3, 2, 3, 2, 1, 2, 2, 0],
  parents := [0, 6, 3, 6, 1, 6, 0, 0, 0, 6, 1, 3, 4, 1, 4, 1, 5, 5, 6, 4, 2, 2, 3, 2, 3, 5, 5, 6, 4, 3, 3, 3, 2, 3, 5, 5, 6, 4, 3, 4, 4, 4, 1, 5, 5, 6, 4, 5, 2, 5, 5, 5, 5, 5, 6, 6, 3, 6, 1, 6, 6, 0, 0, 7, 6, 5, 6, 5, 7, 0, 7, 0, 8, 6, 5, 6, 5, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0493_valid : lpqSparseCertificateCheck lpqK7Order9Cert0493 = true := by
  decide +kernel

theorem lpqK7Order9Cert0493_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0493 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0493_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0493.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0493 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0493 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0493 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0493 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0493 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0493 lpqK7Order9Cert0493_semantic_valid) s

theorem lpqK7Order9Cert0493_real_primal_bound (x : Fin lpqK7Order9Cert0493.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0493 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0493 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0493 lpqK7Order9Cert0493_valid x h

def lpqK7Order9Cert0494 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1258,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 3), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 2, 3, 1, 1, 2, 0, 2, 3, 2, 2, 1, 3, 1, 2, 2, 0, 1, 2, 2, 3, 3, 1, 3, 3, 1, 0, 3, 1, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 0, 1, 1, 3, 3, 1, 3, 2, 1, 1, 0, 2, 2, 1, 3, 3, 2, 1, 1, 2, 0, 2, 1, 1, 1, 2, 1, 3, 2, 2, 0],
  parents := [0, 8, 8, 5, 7, 7, 4, 0, 0, 8, 1, 8, 5, 6, 6, 1, 4, 1, 8, 8, 2, 2, 8, 3, 5, 5, 2, 8, 8, 3, 3, 8, 3, 5, 5, 2, 7, 6, 8, 5, 4, 6, 4, 4, 4, 7, 6, 3, 5, 6, 5, 5, 5, 2, 8, 6, 8, 5, 6, 6, 6, 4, 1, 7, 8, 8, 5, 7, 7, 4, 7, 0, 8, 8, 8, 2, 8, 7, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0494_valid : lpqSparseCertificateCheck lpqK7Order9Cert0494 = true := by
  decide +kernel

theorem lpqK7Order9Cert0494_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0494 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0494_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0494.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0494 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0494 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0494 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0494 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0494 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0494 lpqK7Order9Cert0494_semantic_valid) s

theorem lpqK7Order9Cert0494_real_primal_bound (x : Fin lpqK7Order9Cert0494.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0494 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0494 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0494 lpqK7Order9Cert0494_valid x h

def lpqK7Order9Cert0495 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1259,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 3), (2, 8), (3, 7), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 3, 1, 2, 1, 2, 0, 2, 3, 2, 1, 3, 2, 1, 2, 2, 0, 1, 2, 3, 3, 2, 1, 3, 3, 1, 0, 3, 2, 2, 1, 2, 2, 2, 2, 3, 0, 1, 1, 2, 1, 3, 1, 3, 2, 1, 0, 2, 1, 2, 1, 3, 3, 2, 1, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 1, 1, 1, 2, 1, 2, 2, 1, 0],
  parents := [0, 8, 8, 7, 6, 4, 0, 6, 0, 8, 1, 8, 7, 5, 1, 4, 5, 1, 8, 8, 2, 2, 8, 7, 7, 3, 2, 8, 8, 3, 3, 8, 7, 7, 3, 2, 6, 5, 8, 7, 4, 4, 4, 5, 4, 8, 5, 8, 7, 5, 5, 4, 5, 1, 6, 8, 8, 7, 6, 4, 6, 6, 0, 6, 5, 3, 7, 5, 7, 7, 7, 7, 8, 8, 8, 2, 8, 1, 0, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0495_valid : lpqSparseCertificateCheck lpqK7Order9Cert0495 = true := by
  decide +kernel

theorem lpqK7Order9Cert0495_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0495 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0495_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0495.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0495 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0495 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0495 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0495 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0495 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0495 lpqK7Order9Cert0495_semantic_valid) s

theorem lpqK7Order9Cert0495_real_primal_bound (x : Fin lpqK7Order9Cert0495.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0495 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0495 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0495 lpqK7Order9Cert0495_valid x h

def lpqK7Order9Cert0496 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1261,
  edges := [(0, 7), (1, 6), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8)],
  sideColors := [0, 0, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 4, 3, 1, 3, 4, 0, 3, 2, 2, 2, 1, 3, 1, 3, 3, 0, 3, 1, 1, 2, 2, 2, 2, 2, 3, 0, 2, 2, 1, 1, 1, 2, 2, 1, 2, 0, 2, 3, 1, 1, 4, 2, 1, 2, 2, 0, 1, 3, 1, 3, 1, 2, 1, 3, 1, 0, 2, 2, 1, 3, 2, 1, 1, 3, 2, 0, 2, 3, 1, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 4, 7, 7, 6, 3, 0, 3, 7, 1, 5, 6, 8, 6, 1, 3, 1, 7, 8, 2, 7, 2, 2, 5, 4, 4, 7, 6, 5, 3, 7, 6, 3, 3, 3, 7, 8, 4, 7, 4, 2, 5, 4, 4, 7, 6, 5, 6, 2, 5, 5, 4, 5, 7, 6, 5, 6, 8, 6, 6, 3, 1, 7, 6, 4, 7, 7, 6, 3, 7, 3, 7, 8, 4, 8, 8, 8, 1, 3, 8],
  demands := [(0, 1), (0, 5)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0496_valid : lpqSparseCertificateCheck lpqK7Order9Cert0496 = true := by
  decide +kernel

theorem lpqK7Order9Cert0496_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0496 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0496_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0496.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0496 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0496 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0496 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0496 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0496 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0496 lpqK7Order9Cert0496_semantic_valid) s

theorem lpqK7Order9Cert0496_real_primal_bound (x : Fin lpqK7Order9Cert0496.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0496 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0496 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0496 lpqK7Order9Cert0496_valid x h

def lpqK7Order9Cert0497 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1262,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 7), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6), (5, 8)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 2, 3, 1, 1, 2, 0, 2, 3, 2, 2, 1, 3, 1, 2, 2, 0, 3, 2, 2, 1, 1, 3, 3, 3, 3, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 3, 1, 1, 2, 2, 2, 1, 2, 0, 1, 3, 1, 3, 1, 1, 2, 3, 1, 0, 2, 2, 1, 3, 1, 2, 1, 3, 2, 0, 2, 1, 1, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 8, 7, 4, 7, 8, 2, 0, 0, 8, 1, 6, 5, 8, 6, 1, 2, 1, 7, 6, 2, 5, 7, 6, 2, 2, 1, 7, 8, 7, 3, 3, 3, 5, 4, 4, 7, 8, 7, 4, 4, 3, 5, 4, 4, 8, 6, 6, 5, 3, 5, 5, 4, 5, 8, 6, 6, 5, 8, 6, 6, 2, 1, 7, 8, 7, 4, 7, 8, 2, 7, 0, 8, 8, 7, 4, 8, 8, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0497_valid : lpqSparseCertificateCheck lpqK7Order9Cert0497 = true := by
  decide +kernel

theorem lpqK7Order9Cert0497_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0497 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0497_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0497.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0497 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0497 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0497 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0497 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0497 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0497 lpqK7Order9Cert0497_semantic_valid) s

theorem lpqK7Order9Cert0497_real_primal_bound (x : Fin lpqK7Order9Cert0497.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0497 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0497 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0497 lpqK7Order9Cert0497_valid x h

def lpqK7Order9Cert0498 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1263,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 3), (2, 7), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 2, 3, 1, 1, 2, 0, 4, 3, 2, 2, 1, 3, 1, 2, 4, 0, 1, 2, 2, 3, 1, 3, 3, 3, 1, 0, 3, 1, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 0, 1, 3, 1, 3, 1, 3, 2, 1, 1, 0, 2, 2, 1, 3, 1, 2, 1, 3, 2, 0, 2, 1, 1, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 8, 7, 2, 7, 8, 4, 0, 0, 8, 1, 7, 5, 6, 6, 1, 4, 1, 7, 6, 2, 2, 7, 3, 5, 2, 5, 7, 6, 3, 3, 7, 3, 5, 2, 5, 7, 6, 7, 5, 4, 6, 4, 4, 4, 8, 6, 3, 5, 6, 5, 5, 2, 5, 8, 6, 7, 5, 6, 6, 6, 4, 1, 7, 8, 7, 2, 7, 8, 4, 7, 0, 8, 8, 7, 5, 8, 8, 1, 0, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0498_valid : lpqSparseCertificateCheck lpqK7Order9Cert0498 = true := by
  decide +kernel

theorem lpqK7Order9Cert0498_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0498 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0498_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0498.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0498 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0498 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0498 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0498 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0498 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0498 lpqK7Order9Cert0498_semantic_valid) s

theorem lpqK7Order9Cert0498_real_primal_bound (x : Fin lpqK7Order9Cert0498.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0498 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0498 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0498 lpqK7Order9Cert0498_valid x h

def lpqK7Order9Cert0499 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1264,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 8)],
  sideColors := [0, 0, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 2, 2, 3, 1, 1, 2, 0, 3, 2, 2, 2, 1, 3, 1, 3, 3, 0, 3, 1, 1, 2, 2, 2, 2, 2, 3, 0, 2, 2, 1, 1, 1, 2, 2, 1, 2, 0, 2, 3, 1, 1, 2, 2, 1, 2, 2, 0, 1, 3, 1, 3, 1, 2, 1, 3, 1, 0, 2, 2, 1, 3, 2, 1, 1, 3, 2, 0, 2, 1, 1, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 8, 4, 7, 7, 8, 3, 0, 0, 8, 1, 5, 6, 8, 6, 1, 3, 1, 7, 8, 2, 7, 2, 2, 5, 4, 4, 7, 6, 5, 3, 7, 6, 3, 3, 3, 7, 8, 4, 7, 4, 2, 5, 4, 4, 8, 6, 5, 6, 2, 5, 5, 4, 5, 8, 6, 5, 6, 8, 6, 6, 3, 1, 7, 8, 4, 7, 7, 8, 3, 7, 0, 8, 8, 4, 8, 8, 8, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0499_valid : lpqSparseCertificateCheck lpqK7Order9Cert0499 = true := by
  decide +kernel

theorem lpqK7Order9Cert0499_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0499 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0499_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0499.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0499 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0499 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0499 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0499 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0499 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0499 lpqK7Order9Cert0499_semantic_valid) s

theorem lpqK7Order9Cert0499_real_primal_bound (x : Fin lpqK7Order9Cert0499.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0499 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0499 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0499 lpqK7Order9Cert0499_valid x h

def lpqK7Order9Cert0500 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1267,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7)],
  sideColors := [0, 0, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 2, 2, 3, 1, 1, 2, 0, 3, 2, 2, 2, 1, 3, 1, 3, 3, 0, 3, 1, 1, 2, 2, 2, 2, 2, 3, 0, 2, 2, 1, 1, 1, 2, 2, 1, 2, 0, 2, 3, 1, 1, 2, 2, 1, 2, 2, 0, 1, 1, 3, 3, 1, 2, 1, 3, 1, 0, 2, 2, 1, 3, 2, 1, 1, 1, 2, 0, 2, 1, 1, 2, 1, 1, 3, 2, 2, 0],
  parents := [0, 8, 4, 7, 7, 7, 3, 0, 0, 8, 1, 5, 6, 8, 6, 1, 3, 1, 7, 8, 2, 7, 2, 2, 5, 4, 4, 7, 6, 5, 3, 7, 6, 3, 3, 3, 7, 8, 4, 7, 4, 2, 5, 4, 4, 7, 6, 5, 6, 2, 5, 5, 5, 4, 8, 6, 5, 6, 8, 6, 6, 3, 1, 7, 8, 4, 7, 7, 7, 3, 7, 0, 8, 8, 4, 8, 8, 7, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0500_valid : lpqSparseCertificateCheck lpqK7Order9Cert0500 = true := by
  decide +kernel

theorem lpqK7Order9Cert0500_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0500 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0500_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0500.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0500 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0500 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0500 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0500 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0500 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0500 lpqK7Order9Cert0500_semantic_valid) s

theorem lpqK7Order9Cert0500_real_primal_bound (x : Fin lpqK7Order9Cert0500.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0500 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0500 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0500 lpqK7Order9Cert0500_valid x h

def lpqK7Order9Cert0501 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1268,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 4), (2, 6), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 2, 3, 2, 1, 1, 2, 0, 3, 2, 2, 1, 2, 3, 1, 3, 3, 0, 3, 1, 2, 1, 2, 2, 2, 2, 3, 0, 2, 1, 2, 1, 1, 2, 2, 1, 2, 0, 3, 2, 1, 1, 3, 1, 2, 1, 3, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 1, 1, 3, 2, 1, 1, 2, 1, 0, 2, 1, 1, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 8, 4, 7, 7, 3, 7, 0, 0, 8, 1, 6, 5, 8, 1, 5, 3, 1, 7, 8, 2, 7, 2, 6, 2, 4, 4, 7, 5, 6, 3, 7, 3, 5, 3, 3, 7, 8, 4, 7, 4, 6, 2, 4, 4, 8, 5, 6, 5, 8, 5, 5, 3, 1, 7, 5, 6, 5, 2, 6, 6, 6, 6, 7, 8, 4, 7, 7, 3, 7, 7, 0, 8, 8, 4, 8, 8, 1, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0501_valid : lpqSparseCertificateCheck lpqK7Order9Cert0501 = true := by
  decide +kernel

theorem lpqK7Order9Cert0501_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0501 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0501_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0501.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0501 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0501 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0501 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0501 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0501 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0501 lpqK7Order9Cert0501_semantic_valid) s

theorem lpqK7Order9Cert0501_real_primal_bound (x : Fin lpqK7Order9Cert0501.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0501 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0501 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0501 lpqK7Order9Cert0501_valid x h

def lpqK7Order9Cert0502 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1270,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 1, 1, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 3, 3, 3, 2, 1, 0, 3, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 3, 1, 1, 1, 2, 1, 2, 1, 3, 0, 2, 2, 1, 2, 3, 2, 1, 1, 2, 0, 2, 1, 2, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 4, 6, 2, 6, 7, 0, 0, 0, 6, 1, 6, 5, 1, 1, 4, 4, 4, 6, 5, 2, 2, 6, 3, 2, 5, 5, 6, 5, 3, 3, 6, 3, 2, 5, 5, 6, 4, 6, 5, 4, 1, 4, 4, 4, 7, 5, 3, 5, 1, 5, 4, 5, 5, 6, 4, 6, 2, 6, 7, 6, 0, 0, 7, 4, 6, 5, 7, 7, 0, 7, 0, 8, 4, 6, 5, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0502_valid : lpqSparseCertificateCheck lpqK7Order9Cert0502 = true := by
  decide +kernel

theorem lpqK7Order9Cert0502_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0502 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0502_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0502.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0502 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0502 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0502 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0502 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0502 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0502 lpqK7Order9Cert0502_semantic_valid) s

theorem lpqK7Order9Cert0502_real_primal_bound (x : Fin lpqK7Order9Cert0502.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0502 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0502 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0502 lpqK7Order9Cert0502_valid x h

def lpqK7Order9Cert0503 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1271,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 1, 1, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 3, 3, 3, 2, 1, 0, 3, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 1, 2, 3, 2, 1, 1, 2, 0, 2, 1, 2, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 4, 6, 2, 6, 6, 0, 0, 0, 6, 1, 6, 5, 1, 1, 4, 4, 4, 6, 5, 2, 2, 6, 3, 2, 5, 5, 6, 5, 3, 3, 6, 3, 2, 5, 5, 6, 4, 6, 5, 4, 1, 4, 4, 4, 6, 5, 3, 5, 1, 5, 5, 5, 5, 6, 4, 6, 2, 6, 6, 6, 0, 0, 7, 4, 6, 5, 7, 7, 0, 7, 0, 8, 4, 6, 5, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0503_valid : lpqSparseCertificateCheck lpqK7Order9Cert0503 = true := by
  decide +kernel

theorem lpqK7Order9Cert0503_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0503 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0503_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0503.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0503 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0503 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0503 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0503 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0503 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0503 lpqK7Order9Cert0503_semantic_valid) s

theorem lpqK7Order9Cert0503_real_primal_bound (x : Fin lpqK7Order9Cert0503.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0503 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0503 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0503 lpqK7Order9Cert0503_valid x h

def lpqK7Order9Cert0504 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1273,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 2, 2, 1, 1, 2, 0, 3, 2, 1, 2, 2, 1, 1, 3, 3, 0, 1, 2, 1, 1, 2, 2, 4, 2, 1, 0, 1, 2, 2, 3, 3, 3, 1, 2, 1, 0, 3, 3, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 2, 2, 1, 2, 3, 2, 0, 1, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 1, 1, 2, 3, 2, 1, 1, 2, 0],
  parents := [0, 7, 5, 4, 1, 7, 7, 0, 0, 7, 1, 3, 4, 1, 7, 7, 1, 1, 7, 4, 2, 2, 3, 2, 2, 5, 5, 7, 4, 3, 3, 3, 2, 2, 5, 5, 7, 4, 3, 4, 4, 7, 7, 1, 1, 7, 7, 5, 2, 3, 5, 2, 5, 5, 7, 7, 6, 2, 3, 2, 6, 6, 6, 7, 7, 5, 4, 1, 7, 7, 7, 0, 8, 8, 5, 4, 1, 8, 8, 0, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0504_valid : lpqSparseCertificateCheck lpqK7Order9Cert0504 = true := by
  decide +kernel

theorem lpqK7Order9Cert0504_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0504 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0504_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0504.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0504 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0504 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0504 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0504 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0504 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0504 lpqK7Order9Cert0504_semantic_valid) s

theorem lpqK7Order9Cert0504_real_primal_bound (x : Fin lpqK7Order9Cert0504.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0504 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0504 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0504 lpqK7Order9Cert0504_valid x h

def lpqK7Order9Cert0505 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1274,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (3, 6), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 2, 1, 1, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 1, 2, 3, 3, 3, 2, 1, 0, 1, 2, 1, 2, 2, 2, 1, 2, 1, 0, 3, 2, 1, 1, 1, 2, 1, 2, 3, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 3, 2, 1, 2, 1, 0, 2, 1, 2, 3, 2, 1, 2, 1, 2, 0],
  parents := [0, 6, 5, 2, 7, 0, 5, 0, 0, 7, 1, 3, 4, 1, 6, 1, 4, 4, 5, 4, 2, 2, 3, 2, 3, 4, 4, 5, 4, 3, 3, 3, 2, 3, 4, 4, 7, 4, 3, 4, 4, 6, 1, 4, 4, 5, 6, 5, 2, 7, 5, 5, 0, 0, 5, 6, 3, 6, 1, 6, 6, 6, 6, 7, 4, 5, 4, 7, 0, 7, 7, 0, 8, 4, 5, 4, 8, 0, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0505_valid : lpqSparseCertificateCheck lpqK7Order9Cert0505 = true := by
  decide +kernel

theorem lpqK7Order9Cert0505_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0505 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0505_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0505.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0505 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0505 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0505 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0505 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0505 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0505 lpqK7Order9Cert0505_semantic_valid) s

theorem lpqK7Order9Cert0505_real_primal_bound (x : Fin lpqK7Order9Cert0505.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0505 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0505 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0505 lpqK7Order9Cert0505_valid x h

def lpqK7Order9Cert0506 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1275,
  edges := [(0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 2, 1, 1, 3, 0, 3, 2, 1, 1, 1, 2, 2, 2, 3, 0, 1, 2, 2, 2, 1, 1, 3, 2, 1, 0, 1, 3, 3, 2, 2, 2, 1, 2, 1, 0, 2, 2, 1, 1, 2, 1, 2, 3, 2, 0, 2, 1, 1, 2, 1, 2, 3, 2, 2, 0, 1, 1, 1, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2, 1, 2, 1, 1, 1, 2, 0],
  parents := [0, 4, 7, 2, 7, 7, 7, 0, 0, 7, 1, 3, 4, 1, 1, 1, 4, 4, 7, 4, 2, 2, 3, 7, 7, 2, 2, 7, 4, 3, 3, 3, 7, 7, 2, 2, 7, 4, 3, 4, 4, 1, 1, 4, 4, 7, 5, 7, 4, 1, 5, 1, 5, 5, 7, 6, 7, 4, 1, 1, 6, 6, 6, 7, 4, 7, 2, 7, 7, 7, 7, 0, 8, 4, 8, 2, 8, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0506_valid : lpqSparseCertificateCheck lpqK7Order9Cert0506 = true := by
  decide +kernel

theorem lpqK7Order9Cert0506_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0506 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0506_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0506.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0506 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0506 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0506 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0506 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0506 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0506 lpqK7Order9Cert0506_semantic_valid) s

theorem lpqK7Order9Cert0506_real_primal_bound (x : Fin lpqK7Order9Cert0506.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0506 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0506 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0506 lpqK7Order9Cert0506_valid x h

def lpqK7Order9Cert0507 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1279,
  edges := [(0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 2, 3, 3, 1, 1, 3, 0, 1, 3, 3, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 1, 2, 3, 2, 0, 2, 1, 1, 1, 1, 2, 3, 2, 2, 0, 1, 1, 1, 1, 3, 2, 1, 1, 1, 0, 2, 2, 2, 3, 2, 1, 1, 1, 2, 0, 2, 2, 1, 2, 1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 2, 7, 7, 7, 2, 2, 0, 0, 7, 1, 1, 5, 5, 2, 2, 2, 2, 7, 2, 2, 5, 5, 2, 2, 2, 2, 7, 2, 5, 3, 5, 3, 3, 3, 3, 7, 2, 5, 5, 4, 4, 4, 4, 4, 7, 2, 5, 5, 5, 5, 2, 2, 2, 7, 2, 6, 6, 6, 2, 6, 2, 2, 7, 2, 7, 7, 7, 2, 2, 7, 0, 8, 2, 8, 8, 8, 2, 2, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0507_valid : lpqSparseCertificateCheck lpqK7Order9Cert0507 = true := by
  decide +kernel

theorem lpqK7Order9Cert0507_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0507 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0507_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0507.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0507 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0507 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0507 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0507 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0507 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0507 lpqK7Order9Cert0507_semantic_valid) s

theorem lpqK7Order9Cert0507_real_primal_bound (x : Fin lpqK7Order9Cert0507.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0507 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0507 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0507 lpqK7Order9Cert0507_valid x h

def lpqK7Order9Cert0508 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1280,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 2, 1, 1, 3, 0, 2, 2, 3, 1, 1, 2, 2, 3, 2, 0, 2, 1, 3, 1, 2, 2, 3, 2, 2, 0, 1, 1, 1, 2, 2, 2, 3, 1, 1, 0, 2, 2, 1, 1, 2, 1, 3, 1, 2, 0, 2, 1, 1, 2, 1, 1, 1, 2, 2, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 2, 1, 2, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 5, 4, 4, 7, 7, 7, 0, 0, 7, 1, 6, 5, 3, 1, 1, 5, 5, 7, 6, 2, 4, 2, 3, 2, 4, 4, 7, 5, 4, 3, 3, 3, 3, 4, 4, 7, 6, 4, 4, 4, 3, 2, 4, 4, 7, 5, 6, 5, 3, 5, 1, 5, 5, 7, 6, 6, 6, 2, 1, 6, 6, 6, 7, 5, 4, 4, 7, 7, 7, 7, 0, 8, 5, 4, 4, 8, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0508_valid : lpqSparseCertificateCheck lpqK7Order9Cert0508 = true := by
  decide +kernel

theorem lpqK7Order9Cert0508_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0508 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0508_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0508.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0508 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0508 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0508 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0508 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0508 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0508 lpqK7Order9Cert0508_semantic_valid) s

theorem lpqK7Order9Cert0508_real_primal_bound (x : Fin lpqK7Order9Cert0508.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0508 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0508 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0508 lpqK7Order9Cert0508_valid x h

def lpqK7Order9Cert0509 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1281,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 3, 2, 2, 1, 1, 3, 0, 3, 2, 2, 1, 1, 2, 2, 2, 3, 0, 1, 1, 2, 2, 1, 1, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3, 2, 1, 2, 0, 1, 1, 2, 2, 2, 1, 2, 1, 1, 0, 2, 1, 1, 2, 1, 2, 1, 1, 2, 0, 1, 1, 1, 2, 1, 2, 2, 1, 1, 0, 2, 1, 2, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 5, 7, 2, 2, 7, 7, 0, 0, 7, 1, 3, 5, 5, 1, 1, 5, 5, 7, 5, 2, 2, 2, 3, 3, 2, 2, 7, 5, 3, 3, 2, 3, 3, 2, 2, 7, 5, 4, 2, 4, 4, 4, 2, 2, 7, 5, 3, 5, 5, 5, 1, 5, 5, 7, 6, 3, 6, 6, 1, 6, 6, 6, 7, 5, 7, 2, 2, 7, 7, 7, 0, 8, 5, 8, 2, 2, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0509_valid : lpqSparseCertificateCheck lpqK7Order9Cert0509 = true := by
  decide +kernel

theorem lpqK7Order9Cert0509_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0509 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0509_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0509.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0509 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0509 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0509 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0509 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0509 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0509 lpqK7Order9Cert0509_semantic_valid) s

theorem lpqK7Order9Cert0509_real_primal_bound (x : Fin lpqK7Order9Cert0509.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0509 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0509 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0509 lpqK7Order9Cert0509_valid x h

def lpqK7Order9Cert0510 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1282,
  edges := [(0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (2, 3), (2, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 5, 5, 2, 2, 1, 1, 3, 0, 1, 2, 2, 1, 1, 2, 2, 4, 1, 0, 1, 1, 2, 2, 3, 3, 5, 2, 1, 0, 2, 3, 3, 4, 4, 5, 2, 1, 2, 0, 3, 3, 4, 4, 2, 1, 2, 3, 3, 0, 2, 1, 1, 2, 1, 2, 3, 3, 2, 0, 1, 1, 1, 2, 3, 4, 4, 1, 1, 0, 2, 1, 2, 3, 4, 4, 1, 1, 2, 0],
  parents := [0, 5, 1, 2, 2, 7, 7, 0, 0, 7, 1, 1, 2, 2, 1, 1, 5, 5, 7, 2, 2, 2, 2, 1, 1, 5, 5, 7, 2, 3, 3, 2, 1, 1, 5, 5, 7, 2, 4, 2, 4, 1, 1, 5, 5, 7, 5, 1, 2, 2, 5, 1, 5, 5, 7, 6, 1, 2, 2, 1, 6, 6, 6, 7, 5, 1, 2, 2, 7, 7, 7, 0, 8, 5, 1, 2, 2, 8, 8, 0, 8],
  demands := [(0, 2), (3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(14, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0510_valid : lpqSparseCertificateCheck lpqK7Order9Cert0510 = true := by
  decide +kernel

theorem lpqK7Order9Cert0510_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0510 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0510_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0510.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0510 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0510 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0510 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0510 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0510 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0510 lpqK7Order9Cert0510_semantic_valid) s

theorem lpqK7Order9Cert0510_real_primal_bound (x : Fin lpqK7Order9Cert0510.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0510 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0510 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0510 lpqK7Order9Cert0510_valid x h

def lpqK7Order9Cert0511 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1283,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 2, 3, 3, 4, 1, 1, 5, 0, 3, 3, 2, 2, 1, 4, 4, 2, 3, 0, 2, 3, 1, 2, 1, 1, 2, 3, 2, 0, 1, 3, 2, 1, 1, 3, 2, 3, 1, 0, 2, 1, 2, 2, 3, 2, 1, 3, 2, 0, 1, 2, 2, 4, 1, 2, 2, 1, 1, 0, 3, 3, 1, 4, 1, 1, 2, 2, 3, 0, 2, 1, 4, 1, 1, 2, 2, 3, 2, 0],
  parents := [0, 6, 7, 7, 3, 2, 5, 0, 0, 7, 1, 5, 4, 6, 6, 1, 3, 3, 7, 6, 2, 7, 6, 2, 5, 2, 2, 7, 6, 7, 3, 3, 6, 4, 3, 3, 7, 6, 7, 4, 4, 6, 4, 3, 3, 7, 6, 5, 7, 6, 5, 5, 2, 2, 7, 6, 5, 4, 6, 6, 6, 3, 3, 7, 6, 7, 7, 3, 2, 5, 7, 0, 8, 6, 8, 8, 3, 2, 5, 0, 8],
  demands := [(0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0511_valid : lpqSparseCertificateCheck lpqK7Order9Cert0511 = true := by
  decide +kernel

theorem lpqK7Order9Cert0511_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0511 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0511_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0511.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0511 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0511 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0511 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0511 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0511 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0511 lpqK7Order9Cert0511_semantic_valid) s

theorem lpqK7Order9Cert0511_real_primal_bound (x : Fin lpqK7Order9Cert0511.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0511 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0511 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0511 lpqK7Order9Cert0511_valid x h

def lpqK7Order9Cert0512 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1284,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 3, 2, 3, 4, 1, 1, 5, 0, 3, 2, 3, 2, 1, 4, 4, 2, 3, 0, 3, 2, 1, 2, 1, 1, 3, 2, 3, 0, 1, 2, 1, 2, 2, 2, 3, 2, 1, 0, 1, 2, 1, 1, 3, 2, 1, 2, 1, 0, 1, 2, 2, 4, 1, 2, 1, 2, 1, 0, 3, 3, 1, 4, 1, 2, 1, 2, 3, 0, 2, 1, 4, 1, 2, 1, 2, 3, 2, 0],
  parents := [0, 6, 7, 4, 7, 2, 5, 0, 0, 7, 1, 5, 6, 3, 6, 1, 4, 4, 7, 6, 2, 4, 5, 2, 5, 2, 2, 7, 6, 5, 3, 3, 4, 3, 4, 4, 7, 6, 5, 4, 4, 4, 3, 4, 4, 7, 6, 5, 4, 5, 5, 5, 2, 2, 7, 6, 5, 6, 3, 6, 6, 4, 4, 7, 6, 7, 4, 7, 2, 5, 7, 0, 8, 6, 8, 4, 8, 2, 5, 0, 8],
  demands := [(0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0512_valid : lpqSparseCertificateCheck lpqK7Order9Cert0512 = true := by
  decide +kernel

theorem lpqK7Order9Cert0512_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0512 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0512_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0512.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0512 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0512 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0512 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0512 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0512 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0512 lpqK7Order9Cert0512_semantic_valid) s

theorem lpqK7Order9Cert0512_real_primal_bound (x : Fin lpqK7Order9Cert0512.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0512 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0512 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0512 lpqK7Order9Cert0512_valid x h

def lpqK7Order9Cert0513 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1285,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 3, 1, 1, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 4, 2, 2, 0, 1, 1, 1, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 5, 2, 1, 1, 0, 0, 7, 1, 7, 5, 3, 1, 1, 1, 1, 7, 7, 2, 4, 2, 3, 3, 2, 2, 7, 5, 4, 3, 3, 3, 3, 2, 2, 7, 7, 4, 4, 4, 3, 3, 2, 2, 7, 5, 7, 5, 3, 5, 1, 1, 1, 7, 6, 7, 6, 3, 1, 6, 1, 1, 7, 7, 7, 5, 2, 1, 1, 7, 0, 8, 8, 8, 5, 2, 1, 1, 0, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0513_valid : lpqSparseCertificateCheck lpqK7Order9Cert0513 = true := by
  decide +kernel

theorem lpqK7Order9Cert0513_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0513 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0513_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0513.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0513 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0513 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0513 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0513 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0513 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0513 lpqK7Order9Cert0513_semantic_valid) s

theorem lpqK7Order9Cert0513_real_primal_bound (x : Fin lpqK7Order9Cert0513.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0513 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0513 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0513 lpqK7Order9Cert0513_valid x h

def lpqK7Order9Cert0514 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1286,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 3, 1, 1, 1, 4, 0, 1, 2, 2, 1, 3, 3, 3, 3, 1, 0, 3, 1, 2, 2, 4, 4, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 2, 1, 3, 4, 1, 3, 2, 2, 0, 2, 1, 3, 4, 1, 3, 2, 2, 2, 0],
  parents := [0, 5, 4, 6, 6, 3, 0, 0, 0, 6, 1, 1, 5, 2, 1, 4, 3, 3, 6, 2, 2, 5, 2, 1, 4, 3, 3, 6, 5, 1, 3, 5, 3, 3, 3, 3, 6, 2, 4, 5, 4, 4, 4, 3, 3, 6, 5, 1, 5, 5, 5, 3, 3, 3, 6, 5, 4, 6, 6, 3, 6, 0, 0, 7, 5, 4, 7, 6, 3, 0, 7, 0, 8, 5, 4, 8, 6, 3, 0, 0, 8],
  demands := [(0, 1), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(27, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0514_valid : lpqSparseCertificateCheck lpqK7Order9Cert0514 = true := by
  decide +kernel

theorem lpqK7Order9Cert0514_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0514 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0514_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0514.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0514 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0514 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0514 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0514 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0514 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0514 lpqK7Order9Cert0514_semantic_valid) s

theorem lpqK7Order9Cert0514_real_primal_bound (x : Fin lpqK7Order9Cert0514.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0514 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0514 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0514 lpqK7Order9Cert0514_valid x h

def lpqK7Order9Cert0515 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1287,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 3, 3, 1, 1, 2, 0, 2, 2, 1, 3, 3, 1, 1, 4, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 4, 7, 1, 3, 3, 0, 0, 7, 1, 4, 4, 1, 2, 2, 1, 1, 7, 4, 2, 4, 2, 2, 2, 1, 1, 7, 4, 4, 3, 3, 3, 3, 3, 3, 7, 4, 4, 4, 4, 2, 2, 1, 1, 7, 4, 5, 5, 2, 5, 2, 3, 3, 7, 4, 6, 6, 2, 2, 6, 3, 3, 7, 7, 4, 7, 1, 3, 3, 7, 0, 8, 8, 4, 8, 1, 3, 3, 0, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0515_valid : lpqSparseCertificateCheck lpqK7Order9Cert0515 = true := by
  decide +kernel

theorem lpqK7Order9Cert0515_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0515 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0515_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0515.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0515 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0515 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0515 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0515 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0515 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0515 lpqK7Order9Cert0515_semantic_valid) s

theorem lpqK7Order9Cert0515_real_primal_bound (x : Fin lpqK7Order9Cert0515.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0515 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0515 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0515 lpqK7Order9Cert0515_valid x h

def lpqK7Order9Cert0516 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1290,
  edges := [(0, 4), (1, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 5, 1, 4, 4, 3, 3, 6, 0, 4, 1, 5, 2, 2, 3, 3, 2, 4, 0, 3, 1, 2, 2, 1, 1, 5, 1, 3, 0, 4, 1, 1, 2, 2, 1, 5, 1, 4, 0, 3, 3, 2, 2, 4, 2, 2, 1, 3, 0, 2, 1, 1, 4, 2, 2, 1, 3, 2, 0, 1, 1, 3, 3, 1, 2, 2, 1, 1, 0, 2, 3, 3, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 3, 4, 5, 0, 7, 7, 2, 2, 4, 1, 7, 1, 2, 3, 3, 5, 5, 4, 3, 2, 5, 2, 7, 7, 2, 2, 4, 3, 7, 3, 2, 3, 3, 5, 5, 4, 3, 4, 5, 4, 7, 7, 2, 2, 4, 3, 7, 5, 2, 5, 3, 5, 5, 4, 3, 7, 6, 2, 3, 6, 6, 6, 4, 3, 7, 5, 2, 7, 7, 7, 2, 4, 3, 8, 5, 2, 8, 8, 2, 8],
  demands := [(0, 1), (0, 5), (0, 6), (1, 2), (3, 4)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (245, ((1 : ℚ) / (1 : ℚ))), (247, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0516_valid : lpqSparseCertificateCheck lpqK7Order9Cert0516 = true := by
  decide +kernel

theorem lpqK7Order9Cert0516_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0516 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0516_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0516.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0516 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0516 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0516 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0516 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0516 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0516 lpqK7Order9Cert0516_semantic_valid) s

theorem lpqK7Order9Cert0516_real_primal_bound (x : Fin lpqK7Order9Cert0516.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0516 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0516 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0516 lpqK7Order9Cert0516_valid x h

def lpqK7Order9Cert0517 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1291,
  edges := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 5, 4, 1, 3, 4, 2, 2, 3, 0, 2, 3, 2, 2, 1, 1, 1, 5, 2, 0, 1, 4, 2, 1, 3, 3, 4, 3, 1, 0, 3, 1, 2, 2, 2, 1, 2, 4, 3, 0, 2, 3, 1, 1, 3, 2, 2, 1, 2, 0, 1, 1, 1, 4, 1, 1, 2, 3, 1, 0, 2, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 2, 1, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 7, 6, 5, 0, 7, 1, 4, 4, 4, 1, 6, 2, 7, 6, 1, 1, 1, 4, 6, 2, 2, 7, 3, 2, 5, 5, 4, 6, 3, 3, 7, 3, 2, 5, 5, 4, 7, 6, 5, 4, 7, 1, 4, 4, 4, 6, 3, 5, 7, 5, 5, 5, 5, 4, 6, 6, 2, 7, 6, 6, 1, 1, 4, 7, 6, 5, 7, 7, 1, 7, 1, 4, 8, 6, 5, 8, 8, 1, 1, 8],
  demands := [(0, 3), (0, 6), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0517_valid : lpqSparseCertificateCheck lpqK7Order9Cert0517 = true := by
  decide +kernel

theorem lpqK7Order9Cert0517_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0517 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0517_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0517.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0517 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0517 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0517 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0517 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0517 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0517 lpqK7Order9Cert0517_semantic_valid) s

theorem lpqK7Order9Cert0517_real_primal_bound (x : Fin lpqK7Order9Cert0517.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0517 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0517 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0517 lpqK7Order9Cert0517_valid x h

def lpqK7Order9Cert0518 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1292,
  edges := [(0, 7), (0, 8), (1, 6), (1, 7), (2, 3), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 8)],
  sideColors := [0, 0, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 2, 3, 1, 1, 2, 0, 4, 3, 2, 2, 1, 1, 3, 2, 4, 0, 1, 2, 2, 3, 3, 1, 3, 3, 1, 0, 3, 1, 2, 4, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 0, 1, 3, 1, 3, 1, 3, 2, 1, 1, 0, 2, 2, 1, 1, 3, 4, 1, 3, 2, 0, 2, 1, 3, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 2, 7, 8, 1, 0, 0, 7, 1, 8, 5, 6, 6, 1, 1, 4, 8, 6, 2, 2, 8, 3, 5, 0, 2, 8, 6, 3, 3, 8, 3, 5, 0, 2, 7, 6, 8, 5, 4, 6, 4, 4, 4, 8, 6, 3, 5, 6, 5, 5, 1, 5, 7, 6, 8, 5, 6, 6, 6, 1, 4, 7, 7, 8, 2, 7, 8, 1, 7, 0, 8, 7, 8, 2, 8, 8, 4, 0, 8],
  demands := [(1, 2), (3, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0518_valid : lpqSparseCertificateCheck lpqK7Order9Cert0518 = true := by
  decide +kernel

theorem lpqK7Order9Cert0518_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0518 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0518_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0518.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0518 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0518 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0518 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0518 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0518 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0518 lpqK7Order9Cert0518_semantic_valid) s

theorem lpqK7Order9Cert0518_real_primal_bound (x : Fin lpqK7Order9Cert0518.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0518 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0518 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0518 lpqK7Order9Cert0518_valid x h

def lpqK7Order9Cert0519 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1293,
  edges := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 5, 4, 1, 3, 2, 4, 4, 3, 0, 2, 3, 2, 2, 1, 1, 1, 5, 2, 0, 1, 4, 2, 3, 1, 1, 4, 3, 1, 0, 3, 1, 2, 2, 2, 1, 2, 4, 3, 0, 2, 1, 3, 3, 3, 2, 2, 1, 2, 0, 1, 1, 1, 2, 1, 3, 2, 1, 1, 0, 2, 2, 4, 1, 1, 2, 3, 1, 2, 0, 2, 4, 1, 1, 2, 3, 1, 2, 2, 0],
  parents := [0, 6, 7, 5, 0, 6, 4, 1, 1, 4, 1, 7, 5, 6, 6, 1, 1, 1, 4, 7, 2, 2, 6, 3, 5, 2, 2, 4, 7, 3, 3, 6, 3, 5, 2, 2, 4, 6, 7, 5, 4, 6, 4, 1, 1, 4, 6, 3, 5, 6, 5, 5, 5, 5, 4, 6, 7, 5, 6, 6, 6, 1, 1, 4, 7, 7, 2, 6, 7, 1, 7, 1, 4, 8, 8, 2, 6, 8, 1, 1, 8],
  demands := [(0, 3), (0, 7), (0, 8), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0519_valid : lpqSparseCertificateCheck lpqK7Order9Cert0519 = true := by
  decide +kernel

theorem lpqK7Order9Cert0519_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0519 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0519_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0519.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0519 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0519 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0519 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0519 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0519 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0519 lpqK7Order9Cert0519_semantic_valid) s

theorem lpqK7Order9Cert0519_real_primal_bound (x : Fin lpqK7Order9Cert0519.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0519 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0519 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0519 lpqK7Order9Cert0519_valid x h

def lpqK7Order9Cert0520 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1294,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 2, 1, 1, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 4, 3, 2, 1, 1, 3, 2, 1, 0, 3, 4, 1, 2, 2, 2, 1, 4, 3, 0, 1, 2, 3, 3, 1, 2, 3, 4, 1, 0, 3, 2, 2, 2, 1, 2, 1, 2, 3, 0, 1, 1, 1, 2, 1, 2, 3, 2, 1, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 0],
  parents := [0, 4, 7, 2, 5, 0, 7, 0, 0, 5, 1, 3, 6, 1, 4, 1, 6, 6, 7, 6, 2, 2, 1, 0, 3, 2, 2, 7, 6, 3, 3, 1, 0, 3, 2, 2, 5, 4, 3, 6, 4, 4, 1, 6, 6, 5, 4, 7, 2, 5, 5, 7, 0, 0, 7, 6, 3, 6, 1, 4, 6, 6, 6, 7, 6, 7, 2, 5, 0, 7, 7, 0, 8, 6, 8, 2, 5, 0, 8, 0, 8],
  demands := [(2, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0520_valid : lpqSparseCertificateCheck lpqK7Order9Cert0520 = true := by
  decide +kernel

theorem lpqK7Order9Cert0520_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0520 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0520_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0520.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0520 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0520 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0520 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0520 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0520 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0520 lpqK7Order9Cert0520_semantic_valid) s

theorem lpqK7Order9Cert0520_real_primal_bound (x : Fin lpqK7Order9Cert0520.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0520 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0520 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0520 lpqK7Order9Cert0520_valid x h

def lpqK7Order9Cert0521 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1295,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 2, 1, 1, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 4, 3, 2, 1, 1, 3, 2, 1, 0, 3, 2, 1, 2, 2, 2, 1, 4, 3, 0, 1, 2, 3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 2, 3, 2, 1, 0, 2, 1, 2, 1, 2, 3, 2, 1, 2, 0],
  parents := [0, 4, 7, 6, 5, 0, 5, 0, 0, 5, 1, 3, 6, 1, 4, 1, 6, 6, 7, 6, 2, 2, 1, 6, 3, 2, 2, 7, 6, 3, 3, 1, 6, 3, 2, 2, 5, 4, 3, 6, 4, 4, 1, 6, 6, 5, 4, 7, 6, 5, 5, 5, 0, 0, 5, 6, 3, 6, 1, 6, 6, 6, 6, 7, 6, 7, 2, 5, 0, 7, 7, 0, 8, 6, 8, 2, 5, 0, 8, 0, 8],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0521_valid : lpqSparseCertificateCheck lpqK7Order9Cert0521 = true := by
  decide +kernel

theorem lpqK7Order9Cert0521_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0521 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0521_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0521.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0521 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0521 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0521 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0521 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0521 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0521 lpqK7Order9Cert0521_semantic_valid) s

theorem lpqK7Order9Cert0521_real_primal_bound (x : Fin lpqK7Order9Cert0521.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0521 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0521 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0521 lpqK7Order9Cert0521_valid x h

def lpqK7Order9Cert0522 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1297,
  edges := [(0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 4, 2, 2, 3, 3, 1, 1, 5, 0, 1, 3, 3, 2, 2, 4, 4, 4, 1, 0, 2, 2, 1, 1, 3, 3, 2, 3, 2, 0, 2, 1, 1, 1, 1, 2, 3, 2, 2, 0, 1, 1, 1, 1, 3, 2, 1, 1, 1, 0, 2, 2, 2, 3, 2, 1, 1, 1, 2, 0, 2, 2, 1, 4, 3, 1, 1, 2, 2, 0, 2, 1, 4, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 2, 5, 7, 7, 3, 3, 0, 0, 7, 1, 1, 5, 5, 2, 2, 3, 3, 7, 2, 2, 5, 5, 2, 2, 3, 3, 7, 2, 5, 3, 5, 3, 3, 3, 3, 7, 2, 5, 5, 4, 4, 4, 4, 4, 7, 2, 5, 5, 5, 5, 2, 3, 3, 7, 2, 6, 6, 6, 2, 6, 3, 3, 7, 2, 5, 7, 7, 3, 3, 7, 0, 8, 2, 5, 8, 8, 3, 3, 0, 8],
  demands := [(0, 2), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0522_valid : lpqSparseCertificateCheck lpqK7Order9Cert0522 = true := by
  decide +kernel

theorem lpqK7Order9Cert0522_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0522 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0522_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0522.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0522 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0522 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0522 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0522 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0522 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0522 lpqK7Order9Cert0522_semantic_valid) s

theorem lpqK7Order9Cert0522_real_primal_bound (x : Fin lpqK7Order9Cert0522.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0522 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0522 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0522 lpqK7Order9Cert0522_valid x h

def lpqK7Order9Cert0523 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1298,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 4, 1, 1, 3, 0, 2, 2, 3, 1, 1, 2, 2, 3, 2, 0, 2, 1, 3, 1, 2, 2, 3, 2, 2, 0, 1, 1, 1, 2, 2, 2, 3, 1, 1, 0, 2, 2, 1, 1, 2, 1, 3, 1, 2, 0, 2, 1, 1, 4, 1, 1, 1, 2, 2, 0, 3, 3, 1, 2, 2, 2, 1, 1, 3, 0, 2, 1, 2, 2, 2, 1, 1, 3, 2, 0],
  parents := [0, 5, 4, 4, 7, 7, 2, 0, 0, 7, 1, 6, 5, 3, 1, 1, 5, 5, 7, 6, 2, 4, 2, 3, 2, 4, 4, 7, 5, 4, 3, 3, 3, 3, 4, 4, 7, 6, 4, 4, 4, 3, 2, 4, 4, 7, 5, 6, 5, 3, 5, 1, 5, 5, 7, 6, 6, 6, 2, 1, 6, 5, 5, 7, 5, 4, 4, 7, 7, 2, 7, 0, 8, 5, 4, 4, 8, 8, 2, 0, 8],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0523_valid : lpqSparseCertificateCheck lpqK7Order9Cert0523 = true := by
  decide +kernel

theorem lpqK7Order9Cert0523_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0523 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0523_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0523.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0523 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0523 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0523 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0523 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0523 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0523 lpqK7Order9Cert0523_semantic_valid) s

theorem lpqK7Order9Cert0523_real_primal_bound (x : Fin lpqK7Order9Cert0523.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0523 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0523 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0523 lpqK7Order9Cert0523_valid x h

def lpqK7Order9Cert0524 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1299,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 2, 2, 3, 1, 1, 4, 0, 1, 3, 2, 2, 1, 3, 3, 3, 1, 0, 4, 3, 1, 2, 2, 2, 1, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 1, 2, 2, 1, 3, 2, 0, 1, 1, 1, 3, 1, 2, 2, 1, 1, 0, 2, 2, 1, 3, 2, 2, 1, 1, 2, 0, 2, 1, 3, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 6, 5, 0, 3, 7, 4, 0, 0, 7, 1, 1, 4, 6, 2, 1, 5, 5, 7, 2, 2, 4, 6, 2, 1, 5, 5, 3, 6, 5, 3, 3, 7, 4, 0, 0, 3, 6, 1, 4, 4, 6, 4, 4, 4, 7, 2, 5, 4, 6, 5, 5, 5, 5, 3, 6, 1, 4, 6, 6, 6, 4, 4, 7, 6, 5, 0, 7, 7, 4, 7, 0, 8, 6, 5, 0, 8, 8, 4, 0, 8],
  demands := [(0, 1), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0524_valid : lpqSparseCertificateCheck lpqK7Order9Cert0524 = true := by
  decide +kernel

theorem lpqK7Order9Cert0524_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0524 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0524_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0524.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0524 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0524 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0524 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0524 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0524 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0524 lpqK7Order9Cert0524_semantic_valid) s

theorem lpqK7Order9Cert0524_real_primal_bound (x : Fin lpqK7Order9Cert0524.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0524 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0524 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0524 lpqK7Order9Cert0524_valid x h

def lpqK7Order9Cert0525 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1300,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 2, 3, 3, 1, 1, 2, 0, 2, 3, 2, 1, 1, 1, 1, 4, 2, 0, 1, 2, 1, 1, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 3, 1, 1, 2, 1, 0, 2, 2, 2, 3, 1, 1, 2, 1, 2, 0, 2, 2, 1, 1, 3, 2, 1, 2, 2, 0, 2, 1, 1, 3, 2, 1, 2, 2, 2, 0],
  parents := [0, 7, 5, 4, 7, 1, 1, 0, 0, 7, 1, 5, 2, 5, 1, 1, 1, 1, 7, 5, 2, 2, 3, 2, 2, 4, 4, 7, 5, 3, 3, 3, 2, 2, 4, 4, 7, 5, 3, 4, 4, 4, 4, 4, 4, 7, 5, 5, 2, 5, 5, 1, 1, 1, 7, 6, 6, 2, 6, 1, 6, 1, 1, 7, 7, 5, 4, 7, 1, 1, 7, 0, 8, 8, 5, 4, 8, 1, 1, 0, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0525_valid : lpqSparseCertificateCheck lpqK7Order9Cert0525 = true := by
  decide +kernel

theorem lpqK7Order9Cert0525_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0525 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0525_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0525.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0525 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0525 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0525 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0525 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0525 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0525 lpqK7Order9Cert0525_semantic_valid) s

theorem lpqK7Order9Cert0525_real_primal_bound (x : Fin lpqK7Order9Cert0525.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0525 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0525 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0525 lpqK7Order9Cert0525_valid x h

def lpqK7Order9Cert0526 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1301,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 3, 3, 4, 4, 1, 1, 5, 0, 3, 2, 2, 1, 1, 4, 4, 2, 3, 0, 1, 1, 2, 2, 1, 1, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3, 2, 1, 2, 0, 1, 1, 2, 2, 4, 1, 2, 1, 1, 0, 2, 3, 3, 4, 1, 2, 1, 1, 2, 0, 3, 3, 1, 4, 1, 2, 2, 3, 3, 0, 2, 1, 4, 1, 2, 2, 3, 3, 2, 0],
  parents := [0, 5, 7, 2, 2, 3, 3, 0, 0, 7, 1, 3, 5, 5, 1, 1, 2, 2, 7, 5, 2, 2, 2, 3, 3, 2, 2, 7, 5, 3, 3, 2, 3, 3, 2, 2, 7, 5, 4, 2, 4, 4, 4, 2, 2, 7, 5, 3, 5, 5, 5, 1, 2, 2, 7, 6, 3, 6, 6, 1, 6, 2, 2, 7, 5, 7, 2, 2, 3, 3, 7, 0, 8, 5, 8, 2, 2, 3, 3, 0, 8],
  demands := [(0, 5), (0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0526_valid : lpqSparseCertificateCheck lpqK7Order9Cert0526 = true := by
  decide +kernel

theorem lpqK7Order9Cert0526_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0526 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0526_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0526.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0526 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0526 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0526 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0526 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0526 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0526 lpqK7Order9Cert0526_semantic_valid) s

theorem lpqK7Order9Cert0526_real_primal_bound (x : Fin lpqK7Order9Cert0526.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0526 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0526 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0526 lpqK7Order9Cert0526_valid x h

def lpqK7Order9Cert0527 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1303,
  edges := [(0, 3), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 5, 5, 4, 4, 4, 3, 0, 1, 2, 2, 2, 1, 1, 1, 2, 1, 0, 1, 3, 3, 2, 2, 2, 1, 2, 1, 0, 4, 4, 3, 3, 3, 5, 2, 3, 4, 0, 2, 1, 1, 1, 5, 2, 3, 4, 2, 0, 1, 1, 1, 4, 1, 2, 3, 1, 1, 0, 2, 2, 4, 1, 2, 3, 1, 1, 2, 0, 2, 4, 1, 2, 3, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 0, 6, 6, 1, 1, 1, 3, 1, 1, 2, 6, 6, 1, 1, 1, 3, 2, 2, 2, 6, 6, 1, 1, 1, 3, 2, 3, 3, 6, 6, 1, 1, 1, 3, 6, 1, 2, 4, 6, 4, 4, 4, 3, 6, 1, 2, 6, 5, 5, 5, 5, 3, 6, 1, 2, 6, 6, 6, 1, 1, 3, 7, 1, 2, 7, 7, 1, 7, 1, 3, 8, 1, 2, 8, 8, 1, 1, 8],
  demands := [(0, 6), (0, 7), (0, 8), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0527_valid : lpqSparseCertificateCheck lpqK7Order9Cert0527 = true := by
  decide +kernel

theorem lpqK7Order9Cert0527_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0527 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0527_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0527.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0527 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0527 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0527 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0527 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0527 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0527 lpqK7Order9Cert0527_semantic_valid) s

theorem lpqK7Order9Cert0527_real_primal_bound (x : Fin lpqK7Order9Cert0527.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0527 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0527 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0527 lpqK7Order9Cert0527_valid x h

end Erdos23
