module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0384 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1033,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 2, 2, 1, 1, 1, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 3, 3, 3, 2, 1, 2, 1, 2, 0, 3, 3, 3, 1, 2, 1, 2, 3, 3, 0, 2, 2, 1, 2, 1, 2, 3, 3, 2, 0, 2, 1, 2, 1, 2, 3, 3, 2, 2, 0],
  parents := [0, 2, 3, 0, 3, 3, 0, 0, 0, 3, 1, 1, 2, 1, 1, 2, 2, 2, 3, 2, 2, 2, 1, 1, 2, 2, 2, 3, 2, 3, 3, 3, 3, 0, 0, 0, 3, 4, 1, 4, 4, 1, 2, 2, 2, 3, 5, 1, 5, 1, 5, 2, 2, 2, 6, 2, 6, 0, 3, 3, 6, 0, 0, 7, 2, 7, 0, 3, 3, 0, 7, 0, 8, 2, 8, 0, 3, 3, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0384_valid : lpqSparseCertificateCheck lpqK7Order9Cert0384 = true := by
  decide +kernel

theorem lpqK7Order9Cert0384_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0384 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0384_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0384.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0384 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0384 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0384 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0384 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0384 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0384 lpqK7Order9Cert0384_semantic_valid) s

theorem lpqK7Order9Cert0384_real_primal_bound (x : Fin lpqK7Order9Cert0384.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0384 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0384 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0384 lpqK7Order9Cert0384_valid x h

def lpqK7Order9Cert0385 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1037,
  edges := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 4, 4, 0, 0, 2, 2, 2, 4, 1, 4, 4, 1, 1, 2, 2, 2, 4, 4, 2, 4, 2, 2, 2, 2, 2, 4, 4, 4, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 0, 2, 2, 2, 5, 5, 5, 5, 0, 5, 2, 2, 2, 4, 4, 6, 6, 2, 2, 6, 2, 2, 4, 4, 7, 7, 2, 2, 2, 7, 2, 4, 4, 8, 8, 2, 2, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0385_valid : lpqSparseCertificateCheck lpqK7Order9Cert0385 = true := by
  decide +kernel

theorem lpqK7Order9Cert0385_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0385 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0385_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0385.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0385 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0385 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0385 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0385 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0385 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0385 lpqK7Order9Cert0385_semantic_valid) s

theorem lpqK7Order9Cert0385_real_primal_bound (x : Fin lpqK7Order9Cert0385.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0385 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0385 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0385 lpqK7Order9Cert0385_valid x h

def lpqK7Order9Cert0386 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1042,
  edges := [(0, 5), (0, 6), (1, 3), (1, 6), (2, 3), (2, 5), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 2, 1, 1, 3, 3, 2, 0, 2, 1, 2, 3, 1, 3, 3, 2, 2, 0, 1, 2, 1, 3, 3, 3, 3, 1, 1, 0, 3, 2, 2, 4, 4, 2, 2, 2, 3, 0, 1, 1, 1, 1, 1, 3, 1, 2, 1, 0, 2, 2, 2, 1, 1, 3, 2, 1, 2, 0, 2, 2, 3, 3, 3, 4, 1, 2, 2, 0, 2, 3, 3, 3, 4, 1, 2, 2, 2, 0],
  parents := [0, 6, 5, 2, 5, 0, 0, 4, 4, 6, 1, 3, 1, 6, 2, 1, 4, 4, 5, 3, 2, 2, 5, 2, 1, 4, 4, 6, 3, 3, 3, 6, 2, 1, 4, 4, 5, 6, 5, 2, 4, 4, 4, 4, 4, 5, 6, 5, 2, 5, 5, 0, 4, 4, 6, 6, 5, 1, 6, 0, 6, 4, 4, 5, 6, 5, 2, 7, 4, 4, 7, 4, 5, 6, 5, 2, 8, 4, 4, 4, 8],
  demands := [(3, 7), (3, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0386_valid : lpqSparseCertificateCheck lpqK7Order9Cert0386 = true := by
  decide +kernel

theorem lpqK7Order9Cert0386_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0386 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0386_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0386.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0386 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0386 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0386 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0386 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0386 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0386 lpqK7Order9Cert0386_semantic_valid) s

theorem lpqK7Order9Cert0386_real_primal_bound (x : Fin lpqK7Order9Cert0386.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0386 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0386 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0386 lpqK7Order9Cert0386_valid x h

def lpqK7Order9Cert0387 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1043,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 1, 2, 3, 3, 2, 0, 2, 1, 3, 1, 2, 3, 3, 2, 2, 0, 1, 1, 3, 2, 3, 3, 3, 1, 1, 0, 2, 2, 1, 2, 2, 1, 3, 1, 2, 0, 2, 1, 2, 2, 1, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 3, 3, 3, 2, 2, 2, 1, 0, 2, 3, 3, 3, 2, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 2, 0, 0, 4, 6, 6, 5, 1, 3, 1, 2, 1, 3, 6, 6, 4, 3, 2, 2, 2, 1, 3, 6, 6, 5, 3, 3, 3, 2, 1, 3, 6, 6, 4, 5, 4, 2, 4, 0, 4, 6, 6, 5, 5, 4, 1, 0, 5, 5, 6, 6, 4, 3, 3, 6, 6, 6, 6, 6, 6, 4, 3, 3, 6, 6, 6, 7, 7, 6, 4, 3, 3, 6, 6, 6, 8, 6, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0387_valid : lpqSparseCertificateCheck lpqK7Order9Cert0387 = true := by
  decide +kernel

theorem lpqK7Order9Cert0387_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0387 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0387_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0387.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0387 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0387 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0387 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0387 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0387 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0387 lpqK7Order9Cert0387_semantic_valid) s

theorem lpqK7Order9Cert0387_real_primal_bound (x : Fin lpqK7Order9Cert0387.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0387 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0387 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0387 lpqK7Order9Cert0387_valid x h

def lpqK7Order9Cert0388 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1046,
  edges := [(0, 5), (0, 6), (1, 4), (1, 6), (2, 4), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 0],
  parents := [0, 6, 5, 5, 2, 0, 0, 2, 2, 6, 1, 4, 4, 1, 2, 1, 2, 2, 5, 4, 2, 4, 2, 2, 1, 2, 2, 5, 4, 4, 3, 3, 3, 3, 2, 2, 6, 4, 4, 4, 4, 2, 1, 2, 2, 5, 6, 5, 5, 2, 5, 0, 2, 2, 6, 6, 5, 6, 1, 0, 6, 2, 2, 5, 4, 7, 4, 2, 2, 1, 7, 2, 5, 4, 8, 4, 2, 2, 1, 2, 8],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0388_valid : lpqSparseCertificateCheck lpqK7Order9Cert0388 = true := by
  decide +kernel

theorem lpqK7Order9Cert0388_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0388 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0388_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0388.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0388 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0388 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0388 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0388 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0388 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0388 lpqK7Order9Cert0388_semantic_valid) s

theorem lpqK7Order9Cert0388_real_primal_bound (x : Fin lpqK7Order9Cert0388.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0388 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0388 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0388 lpqK7Order9Cert0388_valid x h

def lpqK7Order9Cert0389 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1047,
  edges := [(0, 4), (0, 6), (1, 3), (1, 6), (2, 3), (2, 4), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 2, 1, 3, 3, 2, 0, 2, 1, 3, 2, 1, 3, 3, 2, 2, 0, 1, 1, 2, 1, 3, 3, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 0, 2, 2, 3, 3, 3, 2, 2, 1, 2, 0, 2, 3, 3, 3, 2, 2, 1, 2, 2, 0],
  parents := [0, 6, 4, 2, 0, 4, 0, 5, 5, 6, 1, 3, 1, 2, 3, 1, 5, 5, 4, 3, 2, 2, 2, 3, 2, 5, 5, 6, 3, 3, 3, 2, 3, 1, 5, 5, 4, 6, 4, 2, 4, 4, 0, 5, 5, 4, 3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 1, 0, 6, 6, 5, 5, 4, 3, 3, 5, 5, 7, 5, 7, 5, 4, 3, 3, 5, 5, 8, 5, 5, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0389_valid : lpqSparseCertificateCheck lpqK7Order9Cert0389 = true := by
  decide +kernel

theorem lpqK7Order9Cert0389_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0389 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0389_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0389.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0389 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0389 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0389 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0389 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0389 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0389 lpqK7Order9Cert0389_semantic_valid) s

theorem lpqK7Order9Cert0389_real_primal_bound (x : Fin lpqK7Order9Cert0389.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0389 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0389 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0389 lpqK7Order9Cert0389_valid x h

def lpqK7Order9Cert0390 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1053,
  edges := [(0, 8), (1, 5), (2, 4), (3, 6), (3, 7), (4, 7), (5, 6), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 3, 2, 2, 1, 4, 0, 6, 3, 5, 1, 2, 4, 3, 4, 6, 0, 3, 1, 5, 4, 2, 3, 3, 3, 3, 0, 2, 2, 1, 1, 2, 3, 5, 1, 2, 0, 4, 3, 1, 2, 3, 1, 5, 2, 4, 0, 1, 3, 2, 2, 2, 4, 1, 3, 1, 0, 2, 1, 2, 4, 2, 1, 1, 3, 2, 0, 1, 1, 3, 3, 2, 2, 2, 1, 1, 0],
  parents := [0, 5, 4, 6, 7, 6, 8, 8, 0, 8, 1, 4, 6, 7, 1, 5, 3, 6, 8, 5, 2, 7, 2, 6, 3, 4, 7, 8, 5, 4, 3, 7, 6, 3, 3, 6, 8, 5, 4, 7, 4, 6, 3, 4, 7, 8, 5, 4, 6, 7, 5, 5, 3, 6, 8, 5, 4, 6, 7, 6, 6, 3, 6, 8, 5, 4, 7, 7, 6, 3, 7, 7, 8, 5, 4, 6, 7, 6, 8, 8, 8],
  demands := [(0, 1), (0, 2), (1, 2), (1, 7), (2, 6), (4, 5)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0390_valid : lpqSparseCertificateCheck lpqK7Order9Cert0390 = true := by
  decide +kernel

theorem lpqK7Order9Cert0390_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0390 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0390_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0390.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0390 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0390 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0390 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0390 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0390 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0390 lpqK7Order9Cert0390_semantic_valid) s

theorem lpqK7Order9Cert0390_real_primal_bound (x : Fin lpqK7Order9Cert0390.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0390 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0390 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0390 lpqK7Order9Cert0390_valid x h

def lpqK7Order9Cert0391 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1054,
  edges := [(0, 8), (1, 5), (2, 6), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 3, 2, 2, 1, 4, 0, 3, 4, 5, 1, 2, 4, 3, 3, 3, 0, 3, 2, 2, 1, 1, 2, 2, 4, 3, 0, 1, 3, 2, 2, 1, 3, 5, 2, 1, 0, 4, 3, 1, 2, 3, 1, 2, 3, 4, 0, 1, 3, 2, 2, 2, 1, 2, 3, 1, 0, 2, 1, 2, 4, 1, 2, 1, 3, 2, 0, 1, 1, 3, 2, 1, 2, 2, 1, 1, 0],
  parents := [0, 5, 6, 8, 3, 6, 8, 8, 0, 8, 1, 6, 8, 7, 1, 5, 2, 6, 8, 5, 2, 8, 7, 6, 2, 2, 6, 8, 5, 7, 3, 3, 6, 8, 4, 3, 8, 5, 7, 4, 4, 6, 8, 4, 3, 8, 5, 6, 8, 7, 5, 5, 2, 6, 8, 5, 6, 8, 7, 6, 6, 2, 6, 8, 5, 7, 4, 7, 6, 2, 7, 7, 8, 5, 6, 8, 3, 6, 8, 8, 8],
  demands := [(0, 1), (1, 3), (1, 7), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0391_valid : lpqSparseCertificateCheck lpqK7Order9Cert0391 = true := by
  decide +kernel

theorem lpqK7Order9Cert0391_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0391 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0391_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0391.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0391 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0391 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0391 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0391 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0391 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0391 lpqK7Order9Cert0391_semantic_valid) s

theorem lpqK7Order9Cert0391_real_primal_bound (x : Fin lpqK7Order9Cert0391.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0391 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0391 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0391 lpqK7Order9Cert0391_valid x h

def lpqK7Order9Cert0392 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1055,
  edges := [(0, 8), (1, 7), (1, 8), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 5, 3, 3, 1, 2, 0, 2, 2, 4, 3, 3, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 4, 0, 2, 1, 3, 1, 3, 4, 4, 2, 2, 0, 1, 1, 3, 3, 5, 3, 3, 1, 1, 0, 2, 2, 4, 3, 3, 1, 3, 1, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 1, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 6, 3, 2, 1, 0, 8, 1, 8, 7, 5, 3, 2, 1, 1, 8, 8, 2, 5, 6, 4, 2, 1, 2, 8, 7, 6, 3, 5, 3, 4, 3, 1, 8, 7, 6, 5, 4, 4, 4, 3, 2, 8, 7, 6, 5, 5, 5, 4, 3, 1, 8, 8, 6, 5, 6, 4, 6, 1, 2, 8, 7, 8, 7, 5, 3, 2, 7, 1, 8, 8, 8, 7, 6, 3, 2, 1, 8],
  demands := [(0, 3), (0, 4), (1, 4), (2, 3), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(60, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0392_valid : lpqSparseCertificateCheck lpqK7Order9Cert0392 = true := by
  decide +kernel

theorem lpqK7Order9Cert0392_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0392 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0392_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0392.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0392 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0392 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0392 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0392 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0392 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0392 lpqK7Order9Cert0392_semantic_valid) s

theorem lpqK7Order9Cert0392_real_primal_bound (x : Fin lpqK7Order9Cert0392.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0392 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0392 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0392 lpqK7Order9Cert0392_valid x h

def lpqK7Order9Cert0393 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1056,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (7, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 4, 3, 2, 1, 2, 0, 3, 2, 3, 2, 1, 2, 1, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 4, 3, 2, 1, 3, 3, 2, 1, 0, 3, 4, 1, 2, 4, 2, 1, 4, 3, 0, 1, 2, 3, 3, 1, 2, 3, 4, 1, 0, 3, 2, 2, 2, 1, 2, 1, 2, 3, 0, 1, 1, 1, 2, 1, 2, 3, 2, 1, 0],
  parents := [0, 8, 7, 8, 3, 6, 1, 8, 0, 8, 1, 5, 8, 3, 6, 1, 8, 1, 8, 6, 2, 4, 7, 2, 5, 2, 7, 8, 8, 7, 3, 3, 2, 1, 4, 3, 8, 8, 7, 4, 4, 2, 1, 4, 3, 8, 6, 5, 4, 7, 5, 5, 2, 7, 8, 6, 5, 8, 3, 6, 6, 8, 1, 8, 8, 7, 4, 7, 2, 5, 7, 7, 8, 8, 7, 8, 3, 6, 1, 8, 8],
  demands := [(0, 5), (3, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(51, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0393_valid : lpqSparseCertificateCheck lpqK7Order9Cert0393 = true := by
  decide +kernel

theorem lpqK7Order9Cert0393_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0393 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0393_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0393.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0393 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0393 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0393 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0393 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0393 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0393 lpqK7Order9Cert0393_semantic_valid) s

theorem lpqK7Order9Cert0393_real_primal_bound (x : Fin lpqK7Order9Cert0393.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0393 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0393 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0393 lpqK7Order9Cert0393_valid x h

def lpqK7Order9Cert0394 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1057,
  edges := [(0, 8), (1, 6), (1, 7), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 3, 2, 2, 1, 3, 0, 3, 3, 2, 2, 1, 1, 2, 2, 3, 0, 2, 3, 1, 2, 2, 1, 2, 3, 2, 0, 1, 3, 2, 2, 1, 3, 2, 3, 1, 0, 4, 3, 1, 2, 3, 2, 1, 3, 4, 0, 1, 3, 2, 2, 1, 2, 2, 3, 1, 0, 2, 1, 2, 1, 2, 2, 1, 3, 2, 0, 1, 1, 2, 1, 1, 2, 2, 1, 1, 0],
  parents := [0, 6, 8, 8, 3, 2, 8, 8, 0, 8, 1, 5, 8, 7, 6, 1, 1, 6, 8, 6, 2, 8, 3, 2, 5, 8, 2, 8, 7, 8, 3, 3, 2, 8, 4, 3, 8, 7, 8, 4, 4, 2, 8, 4, 3, 8, 6, 5, 8, 3, 5, 5, 8, 2, 8, 6, 5, 8, 7, 6, 6, 1, 6, 8, 7, 8, 4, 7, 6, 1, 7, 7, 8, 6, 8, 8, 3, 2, 8, 8, 8],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0394_valid : lpqSparseCertificateCheck lpqK7Order9Cert0394 = true := by
  decide +kernel

theorem lpqK7Order9Cert0394_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0394 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0394_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0394.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0394 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0394 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0394 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0394 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0394 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0394 lpqK7Order9Cert0394_semantic_valid) s

theorem lpqK7Order9Cert0394_real_primal_bound (x : Fin lpqK7Order9Cert0394.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0394 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0394 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0394 lpqK7Order9Cert0394_valid x h

def lpqK7Order9Cert0395 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1065,
  edges := [(0, 8), (1, 7), (2, 5), (3, 6), (3, 8), (4, 5), (4, 6), (6, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 6, 2, 4, 5, 3, 2, 1, 3, 0, 5, 3, 3, 4, 2, 1, 2, 6, 5, 0, 4, 2, 1, 3, 4, 5, 2, 3, 4, 0, 2, 3, 1, 2, 1, 4, 3, 2, 2, 0, 1, 1, 2, 3, 5, 4, 1, 3, 1, 0, 2, 3, 4, 3, 2, 3, 1, 1, 2, 0, 1, 2, 2, 1, 4, 2, 2, 3, 1, 0, 1, 1, 2, 5, 1, 3, 4, 2, 1, 0],
  parents := [0, 7, 5, 8, 6, 4, 3, 8, 0, 8, 1, 5, 6, 6, 4, 7, 1, 7, 8, 7, 2, 6, 5, 2, 4, 6, 3, 8, 7, 5, 3, 6, 4, 3, 6, 3, 8, 7, 5, 6, 4, 4, 4, 6, 3, 8, 7, 5, 6, 5, 5, 4, 6, 3, 8, 7, 5, 6, 6, 4, 6, 6, 3, 8, 7, 5, 6, 6, 4, 7, 7, 7, 8, 7, 5, 8, 6, 4, 3, 8, 8],
  demands := [(0, 2), (0, 4), (1, 5), (2, 3), (2, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0395_valid : lpqSparseCertificateCheck lpqK7Order9Cert0395 = true := by
  decide +kernel

theorem lpqK7Order9Cert0395_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0395 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0395_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0395.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0395 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0395 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0395 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0395 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0395 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0395 lpqK7Order9Cert0395_semantic_valid) s

theorem lpqK7Order9Cert0395_real_primal_bound (x : Fin lpqK7Order9Cert0395.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0395 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0395 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0395 lpqK7Order9Cert0395_valid x h

def lpqK7Order9Cert0396 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1067,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 8), (4, 5), (4, 7), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 4, 3, 2, 3, 1, 4, 0, 3, 4, 2, 3, 2, 1, 3, 3, 3, 0, 3, 3, 4, 1, 2, 2, 2, 4, 3, 0, 2, 1, 2, 3, 1, 4, 2, 3, 2, 0, 1, 2, 1, 3, 3, 3, 4, 1, 1, 0, 3, 2, 2, 2, 2, 1, 2, 2, 3, 0, 1, 1, 3, 1, 2, 3, 1, 2, 1, 0, 2, 1, 3, 2, 1, 3, 2, 1, 2, 0],
  parents := [0, 7, 6, 8, 5, 3, 8, 6, 0, 8, 1, 6, 5, 7, 4, 7, 1, 6, 8, 7, 2, 8, 7, 4, 2, 6, 6, 8, 7, 6, 3, 5, 3, 8, 4, 3, 8, 7, 6, 5, 4, 4, 7, 4, 3, 8, 7, 6, 5, 5, 5, 8, 4, 3, 8, 7, 6, 8, 7, 4, 6, 6, 6, 8, 7, 6, 5, 7, 4, 7, 7, 6, 8, 7, 6, 8, 5, 3, 8, 6, 8],
  demands := [(0, 1), (0, 4), (1, 3), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(89, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0396_valid : lpqSparseCertificateCheck lpqK7Order9Cert0396 = true := by
  decide +kernel

theorem lpqK7Order9Cert0396_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0396 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0396_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0396.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0396 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0396 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0396 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0396 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0396 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0396 lpqK7Order9Cert0396_semantic_valid) s

theorem lpqK7Order9Cert0396_real_primal_bound (x : Fin lpqK7Order9Cert0396.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0396 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0396 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0396 lpqK7Order9Cert0396_valid x h

def lpqK7Order9Cert0397 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1069,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 7), (4, 5), (4, 6), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 3, 2, 2, 2, 1, 3, 0, 4, 2, 4, 3, 3, 1, 2, 3, 4, 0, 4, 2, 3, 1, 3, 2, 3, 2, 4, 0, 2, 1, 3, 1, 2, 3, 4, 2, 2, 0, 1, 1, 3, 2, 2, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 1, 3, 1, 2, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0],
  parents := [0, 7, 6, 5, 5, 8, 8, 8, 0, 8, 1, 6, 7, 5, 3, 8, 1, 7, 8, 7, 2, 5, 6, 4, 2, 8, 6, 8, 7, 6, 3, 5, 3, 4, 3, 5, 8, 7, 6, 5, 4, 4, 4, 3, 5, 8, 7, 6, 5, 5, 5, 4, 3, 5, 8, 7, 6, 5, 6, 4, 6, 8, 6, 8, 7, 6, 7, 5, 3, 8, 7, 7, 8, 7, 6, 5, 5, 8, 8, 8, 8],
  demands := [(1, 2), (1, 4), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(42, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0397_valid : lpqSparseCertificateCheck lpqK7Order9Cert0397 = true := by
  decide +kernel

theorem lpqK7Order9Cert0397_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0397 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0397_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0397.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0397 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0397 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0397 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0397 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0397 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0397 lpqK7Order9Cert0397_semantic_valid) s

theorem lpqK7Order9Cert0397_real_primal_bound (x : Fin lpqK7Order9Cert0397.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0397 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0397 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0397 lpqK7Order9Cert0397_valid x h

def lpqK7Order9Cert0398 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1073,
  edges := [(0, 8), (1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 2, 2, 2, 3, 1, 4, 0, 3, 3, 2, 2, 4, 1, 3, 3, 3, 0, 2, 3, 1, 1, 2, 2, 3, 3, 2, 0, 1, 3, 1, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 2, 2, 1, 3, 2, 0, 2, 1, 1, 2, 4, 1, 1, 2, 2, 0, 3, 1, 3, 1, 2, 2, 1, 1, 3, 0, 2, 1, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 7, 5, 4, 8, 8, 8, 4, 0, 8, 1, 5, 4, 7, 7, 3, 1, 4, 8, 7, 2, 6, 7, 2, 2, 5, 5, 8, 7, 6, 3, 3, 7, 3, 4, 4, 8, 7, 6, 4, 4, 7, 3, 4, 4, 8, 7, 5, 6, 7, 5, 2, 5, 5, 8, 7, 6, 6, 3, 2, 6, 5, 6, 8, 7, 5, 4, 7, 7, 3, 7, 4, 8, 7, 5, 4, 8, 8, 8, 4, 8],
  demands := [(0, 1), (1, 6)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0398_valid : lpqSparseCertificateCheck lpqK7Order9Cert0398 = true := by
  decide +kernel

theorem lpqK7Order9Cert0398_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0398 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0398_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0398.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0398 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0398 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0398 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0398 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0398 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0398 lpqK7Order9Cert0398_semantic_valid) s

theorem lpqK7Order9Cert0398_real_primal_bound (x : Fin lpqK7Order9Cert0398.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0398 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0398 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0398 lpqK7Order9Cert0398_valid x h

def lpqK7Order9Cert0399 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1074,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (4, 6), (5, 7), (5, 8), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 2, 2, 3, 1, 2, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 0, 3, 2, 1, 1, 2, 2, 4, 2, 3, 0, 1, 2, 2, 1, 3, 3, 3, 2, 1, 0, 3, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 2, 2, 1, 2, 1, 2, 0, 3, 1, 3, 1, 2, 1, 2, 1, 3, 0, 2, 1, 1, 2, 3, 2, 1, 1, 2, 0],
  parents := [0, 8, 5, 7, 6, 8, 8, 1, 0, 8, 1, 5, 7, 3, 7, 8, 1, 1, 8, 7, 2, 7, 6, 2, 2, 5, 5, 8, 7, 6, 3, 3, 7, 4, 3, 6, 8, 7, 6, 4, 4, 7, 4, 3, 6, 8, 7, 5, 7, 6, 5, 2, 5, 5, 8, 8, 6, 4, 6, 2, 6, 5, 6, 8, 7, 5, 7, 3, 7, 8, 7, 1, 8, 8, 5, 7, 6, 8, 8, 1, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0399_valid : lpqSparseCertificateCheck lpqK7Order9Cert0399 = true := by
  decide +kernel

theorem lpqK7Order9Cert0399_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0399 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0399_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0399.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0399 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0399 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0399 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0399 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0399 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0399 lpqK7Order9Cert0399_semantic_valid) s

theorem lpqK7Order9Cert0399_real_primal_bound (x : Fin lpqK7Order9Cert0399.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0399 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0399 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0399 lpqK7Order9Cert0399_valid x h

def lpqK7Order9Cert0400 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1075,
  edges := [(0, 8), (1, 7), (1, 8), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 4, 2, 2, 3, 1, 2, 0, 3, 3, 4, 2, 2, 1, 1, 3, 3, 0, 2, 1, 3, 1, 2, 2, 3, 3, 2, 0, 1, 1, 3, 2, 2, 4, 4, 1, 1, 0, 2, 2, 3, 3, 2, 2, 3, 1, 2, 0, 2, 1, 1, 2, 2, 1, 3, 2, 2, 0, 1, 1, 3, 1, 2, 2, 3, 1, 1, 0, 2, 1, 1, 2, 2, 3, 1, 1, 2, 0],
  parents := [0, 8, 6, 5, 3, 8, 8, 1, 0, 8, 1, 6, 5, 3, 7, 7, 1, 1, 8, 7, 2, 4, 2, 3, 2, 6, 6, 8, 7, 4, 3, 3, 3, 2, 5, 5, 8, 7, 4, 4, 4, 3, 2, 6, 6, 8, 7, 4, 5, 3, 5, 7, 5, 5, 8, 7, 6, 4, 2, 7, 6, 6, 6, 8, 7, 6, 5, 3, 7, 7, 7, 1, 8, 8, 6, 5, 3, 8, 8, 1, 8],
  demands := [(0, 4), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0400_valid : lpqSparseCertificateCheck lpqK7Order9Cert0400 = true := by
  decide +kernel

theorem lpqK7Order9Cert0400_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0400 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0400_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0400.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0400 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0400 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0400 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0400 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0400 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0400 lpqK7Order9Cert0400_semantic_valid) s

theorem lpqK7Order9Cert0400_real_primal_bound (x : Fin lpqK7Order9Cert0400.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0400 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0400 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0400 lpqK7Order9Cert0400_valid x h

def lpqK7Order9Cert0401 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1076,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (4, 8), (5, 6), (5, 8), (7, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 3, 2, 1, 2, 0, 3, 3, 2, 2, 1, 2, 1, 3, 3, 0, 2, 3, 1, 2, 1, 2, 3, 3, 2, 0, 1, 3, 2, 1, 2, 2, 2, 3, 1, 0, 2, 1, 2, 1, 2, 2, 1, 3, 2, 0, 1, 2, 1, 3, 1, 2, 2, 1, 1, 0, 3, 2, 2, 2, 1, 1, 2, 2, 3, 0, 1, 1, 1, 2, 2, 1, 1, 2, 1, 0],
  parents := [0, 8, 5, 4, 8, 8, 1, 8, 0, 8, 1, 5, 4, 6, 6, 1, 8, 1, 8, 6, 2, 7, 6, 2, 5, 2, 5, 8, 6, 7, 3, 3, 6, 4, 3, 4, 8, 6, 7, 4, 4, 6, 4, 3, 4, 8, 6, 5, 7, 6, 5, 5, 2, 5, 8, 6, 5, 4, 6, 6, 6, 8, 1, 8, 8, 7, 7, 3, 2, 5, 7, 7, 8, 8, 5, 4, 8, 8, 1, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0401_valid : lpqSparseCertificateCheck lpqK7Order9Cert0401 = true := by
  decide +kernel

theorem lpqK7Order9Cert0401_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0401 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0401_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0401.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0401 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0401 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0401 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0401 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0401 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0401 lpqK7Order9Cert0401_semantic_valid) s

theorem lpqK7Order9Cert0401_real_primal_bound (x : Fin lpqK7Order9Cert0401.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0401 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0401 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0401 lpqK7Order9Cert0401_valid x h

def lpqK7Order9Cert0402 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1079,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 2, 4, 3, 3, 4, 1, 5, 0, 3, 3, 3, 2, 2, 1, 4, 2, 3, 0, 2, 2, 3, 1, 2, 1, 2, 3, 2, 0, 2, 1, 3, 2, 1, 4, 3, 2, 2, 0, 1, 1, 2, 3, 3, 2, 3, 1, 1, 0, 2, 1, 2, 3, 2, 1, 3, 1, 2, 0, 1, 2, 4, 1, 2, 2, 2, 1, 1, 0, 3, 1, 4, 1, 1, 3, 2, 2, 3, 0],
  parents := [0, 7, 8, 8, 6, 3, 2, 6, 0, 8, 1, 6, 5, 5, 7, 7, 1, 3, 8, 7, 2, 8, 6, 4, 2, 6, 2, 8, 7, 8, 3, 5, 3, 4, 5, 3, 8, 7, 6, 5, 4, 4, 4, 5, 3, 8, 7, 8, 5, 5, 5, 4, 5, 3, 8, 7, 6, 8, 6, 4, 6, 6, 2, 8, 7, 6, 5, 5, 7, 7, 7, 3, 8, 7, 8, 8, 6, 3, 2, 6, 8],
  demands := [(0, 4), (0, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0402_valid : lpqSparseCertificateCheck lpqK7Order9Cert0402 = true := by
  decide +kernel

theorem lpqK7Order9Cert0402_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0402 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0402_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0402.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0402 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0402 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0402 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0402 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0402 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0402 lpqK7Order9Cert0402_semantic_valid) s

theorem lpqK7Order9Cert0402_real_primal_bound (x : Fin lpqK7Order9Cert0402.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0402 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0402 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0402 lpqK7Order9Cert0402_valid x h

def lpqK7Order9Cert0403 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1081,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 4, 3, 1, 2, 0, 3, 3, 2, 2, 2, 1, 1, 3, 3, 0, 2, 3, 1, 1, 2, 2, 3, 3, 2, 0, 1, 3, 1, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 2, 2, 1, 3, 2, 0, 2, 1, 1, 4, 2, 1, 1, 2, 2, 0, 1, 3, 3, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 2, 2, 1, 1, 3, 2, 0],
  parents := [0, 8, 5, 4, 8, 8, 7, 1, 0, 8, 1, 5, 4, 7, 7, 7, 1, 1, 8, 7, 2, 6, 7, 2, 2, 5, 5, 8, 7, 6, 3, 3, 7, 3, 4, 4, 8, 7, 6, 4, 4, 7, 3, 4, 4, 8, 7, 5, 6, 7, 5, 2, 5, 5, 8, 7, 6, 6, 3, 2, 6, 6, 5, 8, 7, 5, 4, 7, 7, 7, 7, 1, 8, 8, 5, 4, 8, 8, 7, 1, 8],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0403_valid : lpqSparseCertificateCheck lpqK7Order9Cert0403 = true := by
  decide +kernel

theorem lpqK7Order9Cert0403_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0403 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0403_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0403.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0403 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0403 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0403 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0403 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0403 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0403 lpqK7Order9Cert0403_semantic_valid) s

theorem lpqK7Order9Cert0403_real_primal_bound (x : Fin lpqK7Order9Cert0403.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0403 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0403 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0403 lpqK7Order9Cert0403_valid x h

def lpqK7Order9Cert0404 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1082,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (7, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 3, 2, 1, 2, 0, 3, 3, 2, 2, 1, 2, 1, 3, 3, 0, 2, 3, 1, 2, 1, 2, 3, 3, 2, 0, 1, 3, 2, 1, 2, 2, 2, 3, 1, 0, 2, 1, 2, 1, 2, 2, 1, 3, 2, 0, 1, 2, 1, 3, 1, 2, 2, 1, 1, 0, 1, 2, 2, 2, 1, 1, 2, 2, 1, 0, 1, 1, 1, 2, 2, 1, 1, 2, 1, 0],
  parents := [0, 8, 5, 4, 8, 8, 1, 8, 0, 8, 1, 5, 4, 6, 6, 1, 6, 1, 8, 6, 2, 7, 6, 2, 5, 2, 5, 8, 6, 7, 3, 3, 6, 4, 3, 4, 8, 6, 7, 4, 4, 6, 4, 3, 4, 8, 6, 5, 7, 6, 5, 5, 2, 5, 8, 6, 5, 4, 6, 6, 6, 6, 1, 8, 6, 7, 7, 3, 2, 7, 7, 7, 8, 8, 5, 4, 8, 8, 1, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0404_valid : lpqSparseCertificateCheck lpqK7Order9Cert0404 = true := by
  decide +kernel

theorem lpqK7Order9Cert0404_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0404 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0404_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0404.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0404 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0404 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0404 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0404 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0404 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0404 lpqK7Order9Cert0404_semantic_valid) s

theorem lpqK7Order9Cert0404_real_primal_bound (x : Fin lpqK7Order9Cert0404.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0404 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0404 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0404 lpqK7Order9Cert0404_valid x h

def lpqK7Order9Cert0405 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1085,
  edges := [(0, 7), (1, 7), (1, 8), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 5, 5, 1, 3, 2, 0, 2, 2, 4, 3, 3, 1, 1, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 6, 4, 2, 2, 0, 1, 1, 5, 3, 5, 3, 3, 1, 1, 0, 2, 4, 2, 5, 3, 1, 3, 1, 2, 0, 4, 2, 1, 1, 3, 3, 5, 4, 4, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 6, 3, 2, 0, 1, 7, 1, 8, 8, 6, 3, 2, 1, 1, 7, 8, 2, 8, 6, 4, 2, 1, 2, 7, 8, 8, 3, 5, 3, 4, 1, 3, 7, 8, 6, 5, 4, 4, 4, 1, 3, 7, 8, 8, 5, 5, 5, 4, 1, 3, 7, 8, 6, 8, 6, 4, 6, 1, 2, 7, 7, 8, 8, 6, 3, 2, 7, 1, 7, 8, 8, 8, 6, 3, 2, 1, 8],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(190, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0405_valid : lpqSparseCertificateCheck lpqK7Order9Cert0405 = true := by
  decide +kernel

theorem lpqK7Order9Cert0405_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0405 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0405_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0405.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0405 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0405 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0405 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0405 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0405 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0405 lpqK7Order9Cert0405_semantic_valid) s

theorem lpqK7Order9Cert0405_real_primal_bound (x : Fin lpqK7Order9Cert0405.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0405 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0405 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0405 lpqK7Order9Cert0405_valid x h

def lpqK7Order9Cert0406 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1086,
  edges := [(0, 6), (1, 6), (1, 8), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 5, 5, 1, 4, 3, 2, 0, 2, 2, 3, 3, 1, 2, 1, 4, 2, 0, 2, 3, 1, 3, 2, 1, 4, 2, 2, 0, 1, 3, 3, 2, 1, 5, 3, 3, 1, 0, 2, 4, 1, 2, 5, 3, 1, 3, 2, 0, 4, 1, 2, 1, 1, 3, 3, 4, 4, 0, 3, 2, 4, 2, 2, 2, 1, 1, 3, 0, 1, 3, 1, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 6, 8, 8, 3, 2, 0, 8, 1, 6, 1, 8, 8, 3, 2, 1, 8, 1, 6, 8, 2, 8, 7, 2, 1, 5, 2, 6, 8, 8, 3, 3, 7, 1, 4, 3, 6, 8, 8, 4, 4, 7, 1, 4, 3, 6, 8, 5, 8, 7, 5, 1, 5, 2, 6, 6, 8, 8, 3, 2, 6, 8, 1, 6, 8, 5, 4, 7, 7, 1, 7, 7, 6, 8, 8, 8, 3, 2, 1, 8, 8],
  demands := [(0, 2), (0, 3), (0, 7), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(222, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0406_valid : lpqSparseCertificateCheck lpqK7Order9Cert0406 = true := by
  decide +kernel

theorem lpqK7Order9Cert0406_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0406 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0406_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0406.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0406 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0406 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0406 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0406 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0406 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0406 lpqK7Order9Cert0406_semantic_valid) s

theorem lpqK7Order9Cert0406_real_primal_bound (x : Fin lpqK7Order9Cert0406.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0406 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0406 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0406 lpqK7Order9Cert0406_valid x h

def lpqK7Order9Cert0407 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1087,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 7, 2, 5, 4, 3, 6, 1, 1, 7, 0, 5, 2, 3, 4, 1, 6, 6, 2, 5, 0, 3, 2, 1, 4, 1, 1, 5, 2, 3, 0, 1, 2, 1, 4, 4, 4, 3, 2, 1, 0, 1, 2, 3, 3, 3, 4, 1, 2, 1, 0, 3, 2, 2, 6, 1, 4, 1, 2, 3, 0, 5, 5, 1, 6, 1, 4, 3, 2, 5, 0, 2, 1, 6, 1, 4, 3, 2, 5, 2, 0],
  parents := [0, 6, 7, 4, 5, 2, 3, 0, 0, 7, 1, 5, 6, 3, 4, 1, 2, 2, 7, 6, 2, 4, 5, 2, 3, 2, 2, 7, 6, 5, 3, 3, 4, 3, 2, 2, 7, 6, 5, 4, 4, 4, 3, 2, 2, 7, 6, 5, 4, 5, 5, 3, 2, 2, 7, 6, 5, 6, 3, 4, 6, 2, 2, 7, 6, 7, 4, 5, 2, 3, 7, 0, 8, 6, 8, 4, 5, 2, 3, 0, 8],
  demands := [(0, 4), (0, 6), (1, 5), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8)],
  weights := [25, 49, 25, 49, 49, 25, 25, 25],
  dualCuts := [(45, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0407_valid : lpqSparseCertificateCheck lpqK7Order9Cert0407 = true := by
  decide +kernel

theorem lpqK7Order9Cert0407_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0407 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0407_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0407.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0407 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0407 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0407 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0407 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0407 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0407 lpqK7Order9Cert0407_semantic_valid) s

theorem lpqK7Order9Cert0407_real_primal_bound (x : Fin lpqK7Order9Cert0407.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0407 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0407 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0407 lpqK7Order9Cert0407_valid x h

def lpqK7Order9Cert0408 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1088,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 4, 3, 4, 2, 3, 1, 1, 5, 0, 3, 4, 1, 3, 2, 4, 4, 4, 3, 0, 1, 2, 2, 1, 3, 3, 3, 4, 1, 0, 3, 1, 2, 2, 2, 4, 1, 2, 3, 0, 2, 1, 3, 3, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 2, 1, 2, 1, 1, 0, 2, 2, 1, 4, 3, 2, 3, 1, 2, 0, 2, 1, 4, 3, 2, 3, 1, 2, 2, 0],
  parents := [0, 4, 3, 5, 6, 7, 5, 0, 0, 7, 1, 6, 2, 1, 6, 4, 5, 5, 7, 4, 2, 2, 6, 3, 2, 5, 5, 7, 4, 3, 3, 6, 3, 2, 5, 5, 7, 4, 6, 2, 4, 6, 4, 5, 5, 7, 4, 3, 5, 6, 5, 5, 5, 5, 7, 4, 6, 2, 6, 6, 6, 5, 5, 7, 4, 3, 5, 6, 7, 5, 7, 0, 8, 4, 3, 5, 6, 8, 5, 0, 8],
  demands := [(0, 2), (0, 4), (1, 3), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0408_valid : lpqSparseCertificateCheck lpqK7Order9Cert0408 = true := by
  decide +kernel

theorem lpqK7Order9Cert0408_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0408 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0408_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0408.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0408 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0408 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0408 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0408 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0408 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0408 lpqK7Order9Cert0408_semantic_valid) s

theorem lpqK7Order9Cert0408_real_primal_bound (x : Fin lpqK7Order9Cert0408.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0408 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0408 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0408 lpqK7Order9Cert0408_valid x h

def lpqK7Order9Cert0409 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1089,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 5, 4, 4, 2, 1, 1, 3, 0, 2, 2, 3, 1, 1, 2, 2, 3, 2, 0, 2, 1, 3, 1, 2, 2, 5, 2, 2, 0, 1, 1, 3, 4, 4, 4, 3, 1, 1, 0, 2, 2, 3, 3, 4, 1, 3, 1, 2, 0, 2, 3, 3, 2, 1, 1, 3, 2, 2, 0, 1, 1, 1, 2, 2, 4, 3, 3, 1, 0, 2, 1, 2, 2, 4, 3, 3, 1, 2, 0],
  parents := [0, 6, 6, 5, 2, 1, 7, 0, 0, 7, 1, 6, 5, 3, 1, 1, 6, 6, 7, 6, 2, 4, 2, 3, 2, 6, 6, 7, 5, 4, 3, 3, 3, 2, 6, 6, 7, 6, 4, 4, 4, 3, 2, 6, 6, 7, 5, 6, 5, 3, 5, 1, 6, 6, 7, 6, 6, 5, 2, 1, 6, 6, 6, 7, 6, 6, 5, 2, 1, 7, 7, 0, 8, 6, 6, 5, 2, 1, 8, 0, 8],
  demands := [(0, 4), (0, 5), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(28, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0409_valid : lpqSparseCertificateCheck lpqK7Order9Cert0409 = true := by
  decide +kernel

theorem lpqK7Order9Cert0409_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0409 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0409_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0409.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0409 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0409 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0409 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0409 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0409 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0409 lpqK7Order9Cert0409_semantic_valid) s

theorem lpqK7Order9Cert0409_real_primal_bound (x : Fin lpqK7Order9Cert0409.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0409 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0409 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0409 lpqK7Order9Cert0409_valid x h

def lpqK7Order9Cert0410 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1090,
  edges := [(0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 4, 3, 2, 1, 1, 3, 0, 2, 3, 1, 2, 1, 2, 2, 3, 2, 0, 1, 3, 2, 1, 2, 2, 4, 3, 1, 0, 2, 1, 2, 3, 3, 4, 1, 3, 2, 0, 1, 2, 3, 3, 3, 2, 2, 1, 1, 0, 1, 2, 2, 2, 1, 1, 2, 2, 1, 0, 1, 1, 1, 2, 2, 3, 3, 2, 1, 0, 2, 1, 2, 2, 3, 3, 2, 1, 2, 0],
  parents := [0, 6, 6, 2, 1, 6, 7, 0, 0, 7, 1, 6, 5, 1, 4, 1, 6, 6, 7, 6, 2, 2, 5, 3, 2, 6, 6, 7, 6, 3, 3, 5, 3, 2, 6, 6, 7, 4, 6, 5, 4, 4, 1, 6, 6, 7, 4, 3, 5, 5, 5, 5, 6, 6, 7, 6, 6, 2, 1, 6, 6, 6, 6, 7, 6, 6, 2, 1, 6, 7, 7, 0, 8, 6, 6, 2, 1, 6, 8, 0, 8],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0410_valid : lpqSparseCertificateCheck lpqK7Order9Cert0410 = true := by
  decide +kernel

theorem lpqK7Order9Cert0410_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0410 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0410_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0410.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0410 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0410 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0410 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0410 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0410 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0410 lpqK7Order9Cert0410_semantic_valid) s

theorem lpqK7Order9Cert0410_real_primal_bound (x : Fin lpqK7Order9Cert0410.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0410 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0410 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0410 lpqK7Order9Cert0410_valid x h

def lpqK7Order9Cert0411 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1092,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 6, 2, 4, 5, 3, 1, 1, 4, 0, 4, 2, 2, 3, 1, 3, 3, 6, 4, 0, 4, 2, 1, 3, 5, 5, 2, 2, 4, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 1, 1, 3, 3, 5, 3, 1, 3, 1, 0, 2, 4, 4, 3, 1, 3, 1, 1, 2, 0, 2, 2, 1, 3, 5, 1, 3, 4, 2, 0, 2, 1, 3, 5, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 5, 7, 6, 4, 3, 0, 0, 7, 1, 5, 6, 6, 4, 1, 3, 3, 7, 6, 2, 6, 5, 2, 4, 3, 3, 7, 6, 5, 3, 6, 4, 3, 3, 3, 7, 6, 5, 6, 4, 4, 4, 3, 3, 7, 6, 5, 6, 5, 5, 4, 3, 3, 7, 6, 5, 6, 6, 4, 6, 3, 3, 7, 6, 5, 7, 6, 4, 3, 7, 0, 8, 6, 5, 8, 6, 4, 3, 0, 8],
  demands := [(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (5, 7), (5, 8)],
  weights := [25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((1 : ℚ) / (2 : ℚ))), (26, ((49 : ℚ) / (2 : ℚ))), (59, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0411_valid : lpqSparseCertificateCheck lpqK7Order9Cert0411 = true := by
  decide +kernel

theorem lpqK7Order9Cert0411_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0411 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0411_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0411.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0411 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0411 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0411 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0411 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0411 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0411 lpqK7Order9Cert0411_semantic_valid) s

theorem lpqK7Order9Cert0411_real_primal_bound (x : Fin lpqK7Order9Cert0411.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0411 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0411 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0411 lpqK7Order9Cert0411_valid x h

def lpqK7Order9Cert0412 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1094,
  edges := [(0, 8), (1, 7), (2, 5), (3, 7), (3, 8), (4, 5), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 2, 3, 4, 2, 3, 1, 4, 0, 5, 2, 3, 4, 2, 1, 3, 5, 5, 0, 5, 2, 1, 3, 4, 4, 2, 2, 5, 0, 3, 4, 2, 1, 1, 3, 3, 2, 3, 0, 1, 1, 2, 2, 4, 4, 1, 4, 1, 0, 2, 3, 3, 2, 2, 3, 2, 1, 2, 0, 1, 1, 3, 1, 4, 1, 2, 3, 1, 0, 2, 1, 3, 4, 1, 2, 3, 1, 2, 0],
  parents := [0, 7, 5, 8, 6, 4, 8, 3, 0, 8, 1, 5, 7, 6, 4, 7, 1, 3, 8, 7, 2, 7, 5, 2, 4, 6, 6, 8, 7, 5, 3, 6, 4, 7, 3, 3, 8, 7, 5, 7, 4, 4, 4, 6, 6, 8, 7, 5, 7, 5, 5, 4, 6, 6, 8, 7, 5, 7, 6, 4, 6, 6, 6, 8, 7, 5, 7, 6, 4, 7, 7, 3, 8, 7, 5, 8, 6, 4, 8, 3, 8],
  demands := [(0, 1), (0, 5), (1, 5), (2, 7), (2, 8), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0412_valid : lpqSparseCertificateCheck lpqK7Order9Cert0412 = true := by
  decide +kernel

theorem lpqK7Order9Cert0412_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0412 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0412_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0412.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0412 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0412 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0412 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0412 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0412 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0412 lpqK7Order9Cert0412_semantic_valid) s

theorem lpqK7Order9Cert0412_real_primal_bound (x : Fin lpqK7Order9Cert0412.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0412 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0412 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0412 lpqK7Order9Cert0412_valid x h

def lpqK7Order9Cert0413 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1095,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 4, 2, 3, 3, 1, 1, 4, 0, 4, 2, 2, 3, 1, 3, 3, 4, 4, 0, 2, 2, 1, 3, 3, 3, 4, 2, 2, 0, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 0, 2, 2, 1, 3, 3, 3, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 5, 5, 7, 4, 4, 0, 0, 7, 1, 5, 6, 6, 3, 1, 4, 4, 7, 6, 2, 5, 5, 2, 3, 4, 4, 7, 6, 5, 3, 5, 3, 3, 4, 4, 7, 6, 5, 5, 4, 4, 4, 4, 4, 7, 6, 5, 5, 5, 5, 3, 4, 4, 7, 6, 5, 6, 6, 3, 6, 4, 4, 7, 6, 5, 5, 7, 4, 4, 7, 0, 8, 6, 5, 5, 8, 4, 4, 0, 8],
  demands := [(0, 1), (0, 2), (0, 3), (1, 2)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (22, ((25 : ℚ) / (2 : ℚ))), (55, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0413_valid : lpqSparseCertificateCheck lpqK7Order9Cert0413 = true := by
  decide +kernel

theorem lpqK7Order9Cert0413_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0413 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0413_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0413.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0413 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0413 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0413 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0413 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0413 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0413 lpqK7Order9Cert0413_semantic_valid) s

theorem lpqK7Order9Cert0413_real_primal_bound (x : Fin lpqK7Order9Cert0413.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0413 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0413 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0413 lpqK7Order9Cert0413_valid x h

def lpqK7Order9Cert0414 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1096,
  edges := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 1, 2, 3, 5, 5, 4, 0, 2, 3, 3, 2, 1, 1, 1, 4, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 1, 2, 4, 4, 1, 3, 3, 2, 0, 1, 2, 4, 4, 2, 2, 2, 1, 1, 0, 1, 3, 3, 3, 1, 1, 2, 2, 1, 0, 2, 2, 5, 1, 3, 4, 4, 3, 2, 0, 2, 5, 1, 3, 4, 4, 3, 2, 2, 0],
  parents := [0, 6, 3, 5, 0, 4, 5, 1, 1, 4, 1, 6, 2, 5, 6, 1, 1, 1, 4, 6, 2, 2, 5, 3, 2, 1, 1, 4, 6, 3, 3, 5, 3, 2, 1, 1, 4, 6, 3, 5, 4, 4, 5, 1, 1, 4, 6, 3, 5, 5, 5, 5, 1, 1, 4, 6, 6, 2, 5, 6, 6, 1, 1, 4, 7, 6, 2, 5, 6, 1, 7, 1, 4, 8, 6, 2, 5, 6, 1, 1, 8],
  demands := [(0, 1), (0, 2), (3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(193, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0414_valid : lpqSparseCertificateCheck lpqK7Order9Cert0414 = true := by
  decide +kernel

theorem lpqK7Order9Cert0414_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0414 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0414_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0414.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0414 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0414 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0414 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0414 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0414 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0414 lpqK7Order9Cert0414_semantic_valid) s

theorem lpqK7Order9Cert0414_real_primal_bound (x : Fin lpqK7Order9Cert0414.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0414 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0414 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0414 lpqK7Order9Cert0414_valid x h

def lpqK7Order9Cert0415 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1097,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 4, 2, 2, 0, 1, 1, 3, 5, 5, 3, 3, 1, 1, 0, 2, 2, 4, 4, 3, 1, 3, 1, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 5, 4, 4, 2, 0, 2, 1, 3, 3, 5, 4, 4, 2, 2, 0],
  parents := [0, 6, 6, 5, 2, 1, 0, 0, 0, 6, 1, 6, 5, 3, 1, 1, 0, 0, 6, 6, 2, 4, 2, 3, 2, 0, 0, 6, 5, 4, 3, 3, 3, 2, 0, 0, 6, 6, 4, 4, 4, 3, 2, 0, 0, 6, 5, 6, 5, 3, 5, 1, 0, 0, 6, 6, 6, 5, 2, 1, 6, 0, 0, 7, 6, 6, 5, 2, 1, 0, 7, 0, 8, 6, 6, 5, 2, 1, 0, 0, 8],
  demands := [(0, 3), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(63, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0415_valid : lpqSparseCertificateCheck lpqK7Order9Cert0415 = true := by
  decide +kernel

theorem lpqK7Order9Cert0415_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0415 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0415_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0415.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0415 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0415 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0415 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0415 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0415 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0415 lpqK7Order9Cert0415_semantic_valid) s

theorem lpqK7Order9Cert0415_real_primal_bound (x : Fin lpqK7Order9Cert0415.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0415 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0415 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0415 lpqK7Order9Cert0415_valid x h

def lpqK7Order9Cert0416 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1098,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 1, 2, 0, 2, 3, 1, 2, 1, 3, 3, 2, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 1, 2, 4, 4, 3, 1, 3, 2, 0, 1, 2, 4, 4, 2, 2, 2, 1, 1, 0, 1, 3, 3, 1, 1, 1, 2, 2, 1, 0, 2, 2, 1, 3, 3, 4, 4, 3, 2, 0, 2, 1, 3, 3, 4, 4, 3, 2, 2, 0],
  parents := [0, 6, 6, 2, 1, 6, 0, 0, 0, 6, 1, 6, 5, 1, 4, 1, 0, 0, 6, 6, 2, 2, 5, 3, 2, 0, 0, 6, 6, 3, 3, 5, 3, 2, 0, 0, 6, 4, 6, 5, 4, 4, 1, 0, 0, 6, 4, 3, 5, 5, 5, 5, 0, 0, 6, 6, 6, 2, 1, 6, 6, 0, 0, 7, 6, 6, 2, 1, 6, 0, 7, 0, 8, 6, 6, 2, 1, 6, 0, 0, 8],
  demands := [(3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(63, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0416_valid : lpqSparseCertificateCheck lpqK7Order9Cert0416 = true := by
  decide +kernel

theorem lpqK7Order9Cert0416_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0416 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0416_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0416.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0416 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0416 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0416 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0416 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0416 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0416 lpqK7Order9Cert0416_semantic_valid) s

theorem lpqK7Order9Cert0416_real_primal_bound (x : Fin lpqK7Order9Cert0416.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0416 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0416 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0416 lpqK7Order9Cert0416_valid x h

def lpqK7Order9Cert0417 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1100,
  edges := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 2, 3, 1, 4, 4, 4, 0, 2, 3, 2, 1, 3, 4, 4, 2, 2, 0, 3, 2, 1, 1, 4, 4, 3, 3, 3, 0, 1, 2, 2, 1, 1, 2, 2, 2, 1, 0, 1, 1, 2, 2, 3, 1, 1, 2, 1, 0, 2, 3, 3, 1, 3, 1, 2, 1, 2, 0, 3, 3, 4, 4, 4, 1, 2, 3, 3, 0, 2, 4, 4, 4, 1, 2, 3, 3, 2, 0],
  parents := [0, 5, 6, 4, 6, 2, 0, 3, 3, 6, 1, 5, 4, 5, 1, 2, 3, 3, 6, 5, 2, 4, 5, 2, 2, 3, 3, 6, 5, 5, 3, 3, 4, 4, 3, 3, 6, 5, 5, 4, 4, 4, 4, 3, 3, 6, 5, 5, 4, 5, 5, 2, 3, 3, 6, 5, 6, 4, 6, 2, 6, 3, 3, 6, 5, 5, 7, 3, 4, 4, 7, 3, 6, 5, 5, 8, 3, 4, 4, 3, 8],
  demands := [(0, 1), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(196, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0417_valid : lpqSparseCertificateCheck lpqK7Order9Cert0417 = true := by
  decide +kernel

theorem lpqK7Order9Cert0417_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0417 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0417_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0417.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0417 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0417 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0417 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0417 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0417 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0417 lpqK7Order9Cert0417_semantic_valid) s

theorem lpqK7Order9Cert0417_real_primal_bound (x : Fin lpqK7Order9Cert0417.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0417 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0417 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0417 lpqK7Order9Cert0417_valid x h

def lpqK7Order9Cert0418 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1101,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 2, 3, 1, 1, 1, 2, 0, 2, 3, 2, 1, 1, 3, 3, 4, 2, 0, 1, 2, 1, 3, 5, 5, 3, 3, 1, 0, 1, 2, 2, 4, 4, 2, 2, 2, 1, 0, 1, 1, 3, 3, 3, 1, 1, 2, 1, 0, 2, 4, 4, 1, 1, 3, 2, 1, 2, 0, 2, 2, 1, 3, 5, 4, 3, 4, 2, 0, 2, 1, 3, 5, 4, 3, 4, 2, 2, 0],
  parents := [0, 6, 5, 4, 6, 1, 0, 0, 0, 6, 1, 5, 2, 5, 1, 1, 0, 0, 6, 5, 2, 2, 3, 2, 4, 0, 0, 6, 5, 3, 3, 3, 2, 4, 0, 0, 6, 5, 3, 4, 4, 4, 4, 0, 0, 6, 5, 5, 2, 5, 5, 1, 0, 0, 6, 6, 5, 4, 6, 1, 6, 0, 0, 7, 6, 5, 4, 6, 1, 0, 7, 0, 8, 6, 5, 4, 6, 1, 0, 0, 8],
  demands := [(0, 2), (3, 7), (3, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(63, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0418_valid : lpqSparseCertificateCheck lpqK7Order9Cert0418 = true := by
  decide +kernel

theorem lpqK7Order9Cert0418_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0418 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0418_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0418.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0418 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0418 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0418 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0418 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0418 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0418 lpqK7Order9Cert0418_semantic_valid) s

theorem lpqK7Order9Cert0418_real_primal_bound (x : Fin lpqK7Order9Cert0418.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0418 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0418 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0418 lpqK7Order9Cert0418_valid x h

def lpqK7Order9Cert0419 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1102,
  edges := [(0, 8), (1, 4), (2, 6), (2, 8), (3, 5), (3, 7), (4, 7), (5, 6), (5, 8), (6, 7)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 3, 5, 2, 3, 4, 1, 6, 0, 4, 3, 1, 4, 3, 2, 5, 2, 4, 0, 3, 3, 2, 1, 2, 1, 3, 3, 3, 0, 2, 1, 2, 1, 2, 5, 1, 3, 2, 0, 3, 2, 1, 4, 2, 4, 2, 1, 3, 0, 1, 2, 1, 3, 3, 1, 2, 2, 1, 0, 1, 2, 4, 2, 2, 1, 1, 2, 1, 0, 3, 1, 5, 1, 2, 4, 1, 2, 3, 0],
  parents := [0, 4, 8, 5, 7, 8, 2, 6, 0, 8, 1, 6, 7, 1, 3, 7, 4, 5, 8, 4, 2, 5, 7, 6, 2, 6, 2, 8, 4, 6, 3, 7, 3, 5, 3, 5, 8, 4, 6, 7, 4, 3, 7, 4, 5, 8, 4, 6, 5, 7, 5, 5, 3, 5, 8, 4, 6, 5, 7, 6, 6, 6, 2, 8, 4, 6, 7, 7, 3, 7, 7, 5, 8, 4, 8, 5, 7, 8, 2, 6, 8],
  demands := [(0, 1), (0, 7), (1, 2), (1, 5), (4, 8)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(9, ((24 : ℚ) / (1 : ℚ))), (73, ((1 : ℚ) / (1 : ℚ))), (255, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0419_valid : lpqSparseCertificateCheck lpqK7Order9Cert0419 = true := by
  decide +kernel

theorem lpqK7Order9Cert0419_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0419 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0419_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0419.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0419 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0419 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0419 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0419 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0419 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0419 lpqK7Order9Cert0419_semantic_valid) s

theorem lpqK7Order9Cert0419_real_primal_bound (x : Fin lpqK7Order9Cert0419.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0419 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0419 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0419 lpqK7Order9Cert0419_valid x h

def lpqK7Order9Cert0420 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1103,
  edges := [(0, 7), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 8), (4, 6), (5, 7), (5, 8), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 5, 2, 4, 1, 3, 2, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 0, 3, 2, 1, 1, 2, 2, 4, 2, 3, 0, 1, 2, 2, 3, 1, 5, 3, 2, 1, 0, 3, 1, 4, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 4, 2, 1, 2, 1, 2, 0, 3, 1, 1, 1, 2, 3, 4, 1, 3, 0, 2, 3, 1, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 7, 5, 8, 3, 7, 8, 0, 1, 7, 1, 5, 8, 3, 7, 8, 1, 1, 7, 7, 2, 8, 6, 2, 2, 5, 5, 7, 8, 6, 3, 3, 8, 4, 1, 3, 7, 8, 6, 4, 4, 8, 4, 1, 3, 7, 7, 5, 8, 6, 5, 2, 5, 5, 7, 8, 6, 4, 6, 2, 6, 5, 6, 7, 7, 5, 8, 3, 7, 8, 7, 1, 7, 8, 5, 8, 3, 8, 8, 1, 8],
  demands := [(0, 3), (0, 6), (4, 7)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0420_valid : lpqSparseCertificateCheck lpqK7Order9Cert0420 = true := by
  decide +kernel

theorem lpqK7Order9Cert0420_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0420 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0420_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0420.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0420 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0420 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0420 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0420 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0420 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0420 lpqK7Order9Cert0420_semantic_valid) s

theorem lpqK7Order9Cert0420_real_primal_bound (x : Fin lpqK7Order9Cert0420.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0420 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0420 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0420 lpqK7Order9Cert0420_valid x h

def lpqK7Order9Cert0421 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1104,
  edges := [(0, 3), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (3, 5), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 5, 3, 1, 3, 2, 4, 4, 4, 5, 0, 2, 4, 2, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 4, 2, 0, 2, 1, 3, 3, 3, 3, 2, 2, 2, 0, 1, 1, 1, 1, 2, 3, 1, 1, 1, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 2, 4, 1, 3, 3, 1, 2, 2, 0, 2, 4, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 5, 0, 5, 3, 2, 4, 4, 3, 1, 6, 5, 6, 2, 1, 1, 1, 3, 6, 2, 5, 5, 2, 2, 4, 4, 3, 6, 5, 3, 5, 3, 2, 4, 4, 3, 6, 5, 5, 4, 4, 4, 4, 4, 3, 6, 5, 5, 5, 5, 2, 4, 4, 3, 6, 6, 5, 6, 2, 6, 1, 1, 3, 7, 6, 5, 7, 4, 1, 7, 1, 3, 8, 6, 5, 8, 4, 1, 1, 8],
  demands := [(0, 6), (0, 7), (0, 8), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0421_valid : lpqSparseCertificateCheck lpqK7Order9Cert0421 = true := by
  decide +kernel

theorem lpqK7Order9Cert0421_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0421 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0421_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0421.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0421 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0421 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0421 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0421 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0421 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0421 lpqK7Order9Cert0421_semantic_valid) s

theorem lpqK7Order9Cert0421_real_primal_bound (x : Fin lpqK7Order9Cert0421.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0421 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0421 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0421 lpqK7Order9Cert0421_valid x h

def lpqK7Order9Cert0422 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1105,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 4), (2, 6), (3, 4), (3, 5)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 1, 1, 2, 0, 4, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 1, 3, 1, 3, 3, 4, 2, 2, 0, 1, 1, 3, 3, 3, 3, 3, 1, 1, 0, 2, 2, 4, 4, 3, 1, 3, 1, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 1, 1, 3, 3, 4, 2, 2, 0, 2, 1, 1, 3, 3, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 4, 2, 1, 0, 0, 0, 7, 1, 4, 5, 3, 1, 0, 1, 1, 6, 5, 2, 4, 2, 3, 2, 0, 0, 6, 5, 4, 3, 3, 3, 2, 1, 1, 6, 5, 4, 4, 4, 3, 2, 0, 0, 7, 5, 4, 5, 3, 5, 0, 1, 1, 6, 7, 6, 4, 2, 1, 6, 0, 0, 7, 7, 6, 5, 2, 1, 0, 7, 0, 8, 8, 6, 5, 2, 1, 0, 0, 8],
  demands := [(0, 3), (1, 2), (4, 7), (4, 8), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(30, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0422_valid : lpqSparseCertificateCheck lpqK7Order9Cert0422 = true := by
  decide +kernel

theorem lpqK7Order9Cert0422_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0422 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0422_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0422.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0422 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0422 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0422 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0422 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0422 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0422 lpqK7Order9Cert0422_semantic_valid) s

theorem lpqK7Order9Cert0422_real_primal_bound (x : Fin lpqK7Order9Cert0422.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0422 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0422 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0422 lpqK7Order9Cert0422_valid x h

def lpqK7Order9Cert0423 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1106,
  edges := [(0, 4), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 1, 2, 3, 1, 1, 2, 0, 2, 3, 1, 2, 1, 3, 3, 4, 2, 0, 1, 3, 2, 1, 3, 3, 3, 3, 1, 0, 4, 1, 2, 2, 2, 1, 1, 3, 4, 0, 3, 2, 2, 2, 2, 2, 2, 1, 3, 0, 1, 1, 1, 3, 1, 1, 2, 2, 1, 0, 2, 2, 1, 3, 3, 2, 2, 1, 2, 0, 2, 1, 3, 3, 2, 2, 1, 2, 2, 0],
  parents := [0, 4, 6, 5, 0, 7, 1, 0, 0, 4, 1, 6, 2, 1, 6, 1, 0, 0, 7, 6, 2, 2, 1, 3, 2, 5, 5, 7, 6, 3, 3, 1, 3, 2, 5, 5, 4, 4, 6, 5, 4, 7, 1, 0, 0, 7, 6, 3, 5, 1, 5, 5, 5, 5, 4, 6, 6, 2, 1, 6, 6, 5, 5, 7, 4, 3, 5, 0, 7, 5, 7, 0, 8, 4, 3, 5, 0, 8, 5, 0, 8],
  demands := [(0, 2), (3, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0423_valid : lpqSparseCertificateCheck lpqK7Order9Cert0423 = true := by
  decide +kernel

theorem lpqK7Order9Cert0423_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0423 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0423_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0423.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0423 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0423 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0423 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0423 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0423 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0423 lpqK7Order9Cert0423_semantic_valid) s

theorem lpqK7Order9Cert0423_real_primal_bound (x : Fin lpqK7Order9Cert0423.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0423 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0423 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0423 lpqK7Order9Cert0423_valid x h

def lpqK7Order9Cert0424 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1107,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 2, 1, 1, 1, 2, 0, 3, 2, 1, 2, 1, 3, 3, 3, 3, 0, 1, 2, 1, 2, 2, 2, 4, 2, 1, 0, 1, 2, 3, 3, 3, 3, 1, 2, 1, 0, 3, 2, 4, 4, 2, 2, 1, 2, 3, 0, 1, 1, 1, 1, 1, 2, 3, 2, 1, 0, 2, 2, 1, 3, 2, 3, 4, 1, 2, 0, 2, 1, 3, 2, 3, 4, 1, 2, 2, 0],
  parents := [0, 6, 5, 4, 1, 6, 0, 0, 0, 6, 1, 3, 4, 1, 6, 1, 0, 0, 6, 4, 2, 2, 3, 2, 5, 5, 5, 6, 4, 3, 3, 3, 2, 5, 5, 5, 6, 4, 3, 4, 4, 6, 1, 0, 0, 6, 6, 5, 2, 3, 5, 5, 5, 5, 6, 6, 5, 4, 1, 6, 6, 0, 0, 7, 6, 5, 2, 1, 7, 0, 7, 0, 8, 6, 5, 2, 1, 8, 0, 0, 8],
  demands := [(0, 3), (4, 7), (4, 8)],
  weights := [25, 25, 25],
  dualCuts := [(15, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0424_valid : lpqSparseCertificateCheck lpqK7Order9Cert0424 = true := by
  decide +kernel

theorem lpqK7Order9Cert0424_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0424 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0424_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0424.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0424 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0424 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0424 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0424 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0424 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0424 lpqK7Order9Cert0424_semantic_valid) s

theorem lpqK7Order9Cert0424_real_primal_bound (x : Fin lpqK7Order9Cert0424.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0424 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0424 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0424 lpqK7Order9Cert0424_valid x h

def lpqK7Order9Cert0425 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1108,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (3, 4), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 1, 2, 1, 1, 2, 0, 3, 2, 1, 1, 2, 3, 3, 3, 3, 0, 1, 2, 2, 1, 2, 2, 4, 2, 1, 0, 1, 3, 2, 3, 3, 3, 1, 2, 1, 0, 2, 1, 2, 2, 1, 1, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 1, 1, 3, 2, 3, 2, 2, 1, 0, 2, 1, 3, 2, 3, 2, 2, 1, 2, 0],
  parents := [0, 5, 6, 4, 1, 0, 5, 0, 0, 5, 1, 3, 4, 1, 1, 4, 6, 6, 5, 4, 2, 2, 3, 6, 2, 6, 6, 5, 4, 3, 3, 3, 6, 2, 6, 6, 5, 4, 3, 4, 4, 1, 4, 6, 6, 5, 5, 6, 4, 1, 5, 5, 0, 0, 5, 4, 6, 2, 6, 6, 6, 6, 6, 7, 5, 6, 2, 6, 0, 7, 7, 0, 8, 5, 6, 2, 6, 0, 8, 0, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0425_valid : lpqSparseCertificateCheck lpqK7Order9Cert0425 = true := by
  decide +kernel

theorem lpqK7Order9Cert0425_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0425 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0425_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0425.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0425 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0425 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0425 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0425 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0425 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0425 lpqK7Order9Cert0425_semantic_valid) s

theorem lpqK7Order9Cert0425_real_primal_bound (x : Fin lpqK7Order9Cert0425.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0425 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0425 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0425 lpqK7Order9Cert0425_valid x h

def lpqK7Order9Cert0426 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1114,
  edges := [(0, 5), (0, 6), (1, 2), (1, 6), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 2, 1, 1, 3, 3, 2, 0, 1, 2, 2, 3, 1, 3, 3, 3, 1, 0, 3, 1, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0, 1, 3, 1, 1, 1, 3, 2, 1, 1, 0, 2, 2, 2, 1, 1, 2, 1, 3, 2, 0, 2, 2, 3, 3, 2, 1, 1, 2, 2, 0, 2, 3, 3, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 4, 5, 5, 0, 0, 3, 3, 6, 1, 1, 6, 2, 4, 1, 4, 4, 6, 2, 2, 6, 2, 4, 1, 4, 4, 5, 6, 4, 3, 5, 3, 3, 3, 3, 5, 2, 4, 5, 4, 4, 1, 4, 4, 5, 6, 4, 5, 5, 5, 0, 3, 3, 6, 6, 1, 6, 5, 0, 6, 3, 3, 5, 6, 4, 7, 7, 3, 3, 7, 3, 5, 6, 4, 8, 8, 3, 3, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0426_valid : lpqSparseCertificateCheck lpqK7Order9Cert0426 = true := by
  decide +kernel

theorem lpqK7Order9Cert0426_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0426 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0426_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0426.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0426 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0426 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0426 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0426 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0426 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0426 lpqK7Order9Cert0426_semantic_valid) s

theorem lpqK7Order9Cert0426_real_primal_bound (x : Fin lpqK7Order9Cert0426.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0426 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0426 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0426 lpqK7Order9Cert0426_valid x h

def lpqK7Order9Cert0427 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1115,
  edges := [(0, 4), (0, 6), (1, 2), (1, 6), (2, 5), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 2, 1, 3, 3, 2, 0, 1, 2, 3, 2, 1, 3, 3, 3, 1, 0, 3, 2, 1, 2, 2, 2, 2, 2, 3, 0, 1, 2, 1, 1, 1, 1, 3, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 0, 2, 2, 3, 3, 2, 1, 2, 1, 2, 0, 2, 3, 3, 2, 1, 2, 1, 2, 2, 0],
  parents := [0, 6, 5, 4, 0, 4, 0, 3, 3, 6, 1, 1, 6, 5, 2, 1, 5, 5, 6, 2, 2, 6, 5, 2, 1, 5, 5, 4, 6, 5, 3, 3, 4, 3, 3, 3, 4, 6, 5, 4, 4, 4, 0, 3, 3, 4, 2, 5, 4, 5, 5, 5, 5, 5, 6, 6, 1, 6, 0, 6, 6, 3, 3, 4, 6, 5, 7, 3, 7, 3, 7, 3, 4, 6, 5, 8, 3, 8, 3, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0427_valid : lpqSparseCertificateCheck lpqK7Order9Cert0427 = true := by
  decide +kernel

theorem lpqK7Order9Cert0427_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0427 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0427_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0427.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0427 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0427 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0427 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0427 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0427 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0427 lpqK7Order9Cert0427_semantic_valid) s

theorem lpqK7Order9Cert0427_real_primal_bound (x : Fin lpqK7Order9Cert0427.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0427 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0427 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0427 lpqK7Order9Cert0427_valid x h

def lpqK7Order9Cert0428 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1118,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 2, 2, 1, 1, 2, 0, 2, 1, 3, 2, 2, 1, 1, 2, 2, 0, 1, 1, 4, 4, 3, 3, 3, 1, 1, 0, 2, 3, 3, 2, 2, 1, 3, 1, 2, 0, 3, 3, 2, 2, 2, 2, 4, 3, 3, 0, 2, 1, 1, 2, 2, 4, 3, 3, 2, 0, 1, 1, 1, 1, 3, 2, 2, 1, 1, 0, 2, 1, 1, 3, 2, 2, 1, 1, 2, 0],
  parents := [0, 7, 4, 2, 0, 7, 7, 0, 0, 7, 1, 3, 1, 2, 7, 7, 1, 1, 4, 3, 2, 2, 2, 7, 7, 1, 1, 7, 3, 3, 3, 2, 7, 7, 1, 1, 4, 7, 4, 2, 4, 7, 7, 0, 0, 7, 7, 4, 1, 0, 5, 7, 5, 5, 7, 7, 4, 1, 0, 7, 6, 6, 6, 7, 7, 4, 1, 0, 7, 7, 7, 0, 8, 8, 4, 1, 0, 8, 8, 0, 8],
  demands := [(2, 5), (2, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0428_valid : lpqSparseCertificateCheck lpqK7Order9Cert0428 = true := by
  decide +kernel

theorem lpqK7Order9Cert0428_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0428 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0428_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0428.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0428 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0428 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0428 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0428 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0428 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0428 lpqK7Order9Cert0428_semantic_valid) s

theorem lpqK7Order9Cert0428_real_primal_bound (x : Fin lpqK7Order9Cert0428.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0428 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0428 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0428 lpqK7Order9Cert0428_valid x h

def lpqK7Order9Cert0429 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1119,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 1, 2, 3, 3, 2, 0, 2, 1, 3, 1, 2, 3, 3, 2, 2, 0, 1, 1, 3, 2, 1, 1, 3, 1, 1, 0, 2, 2, 1, 2, 2, 1, 3, 1, 2, 0, 2, 1, 2, 2, 1, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 3, 3, 1, 2, 2, 2, 1, 0, 2, 3, 3, 1, 2, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 2, 0, 0, 4, 2, 2, 5, 1, 3, 1, 2, 1, 3, 2, 2, 4, 3, 2, 2, 2, 1, 3, 2, 2, 5, 3, 3, 3, 2, 1, 3, 2, 2, 4, 5, 4, 2, 4, 0, 4, 2, 2, 5, 5, 4, 1, 0, 5, 5, 6, 6, 4, 3, 3, 6, 6, 6, 6, 6, 6, 4, 3, 7, 2, 2, 6, 7, 7, 2, 4, 3, 8, 2, 2, 6, 8, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0429_valid : lpqSparseCertificateCheck lpqK7Order9Cert0429 = true := by
  decide +kernel

theorem lpqK7Order9Cert0429_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0429 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0429_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0429.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0429 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0429 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0429 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0429 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0429 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0429 lpqK7Order9Cert0429_semantic_valid) s

theorem lpqK7Order9Cert0429_real_primal_bound (x : Fin lpqK7Order9Cert0429.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0429 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0429 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0429 lpqK7Order9Cert0429_valid x h

def lpqK7Order9Cert0430 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1120,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 4), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 1, 2, 2, 2, 1, 1, 2, 0, 1, 3, 2, 2, 2, 1, 1, 3, 1, 0, 2, 1, 3, 3, 2, 2, 1, 3, 2, 0, 1, 3, 3, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 2, 2, 3, 3, 2, 0, 2, 1, 1, 2, 2, 3, 3, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 7, 4, 0, 3, 7, 7, 0, 0, 7, 1, 1, 4, 2, 7, 7, 1, 1, 7, 2, 2, 4, 2, 7, 7, 1, 1, 3, 7, 4, 3, 3, 7, 7, 0, 0, 3, 2, 4, 4, 4, 7, 7, 4, 4, 7, 7, 1, 0, 7, 5, 7, 5, 5, 7, 7, 1, 0, 7, 7, 6, 6, 6, 7, 7, 1, 0, 7, 7, 7, 7, 0, 8, 8, 1, 0, 8, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0430_valid : lpqSparseCertificateCheck lpqK7Order9Cert0430 = true := by
  decide +kernel

theorem lpqK7Order9Cert0430_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0430 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0430_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0430.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0430 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0430 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0430 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0430 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0430 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0430 lpqK7Order9Cert0430_semantic_valid) s

theorem lpqK7Order9Cert0430_real_primal_bound (x : Fin lpqK7Order9Cert0430.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0430 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0430 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0430 lpqK7Order9Cert0430_valid x h

def lpqK7Order9Cert0431 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1137,
  edges := [(0, 4), (1, 3), (2, 3), (2, 4), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 3, 3, 2, 2, 4, 0, 2, 1, 3, 3, 3, 2, 2, 2, 2, 0, 1, 1, 3, 3, 2, 2, 3, 1, 1, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 3, 4, 2, 0, 7, 7, 4, 4, 4, 1, 3, 1, 2, 7, 7, 3, 3, 4, 3, 2, 2, 2, 7, 7, 3, 3, 4, 3, 3, 3, 2, 7, 7, 3, 3, 4, 3, 4, 2, 4, 7, 7, 4, 4, 4, 3, 3, 7, 7, 5, 7, 5, 5, 4, 3, 3, 7, 7, 7, 6, 6, 6, 4, 3, 3, 7, 7, 7, 7, 7, 3, 4, 3, 3, 8, 8, 8, 8, 3, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0431_valid : lpqSparseCertificateCheck lpqK7Order9Cert0431 = true := by
  decide +kernel

theorem lpqK7Order9Cert0431_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0431 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0431_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0431.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0431 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0431 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0431 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0431 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0431 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0431 lpqK7Order9Cert0431_semantic_valid) s

theorem lpqK7Order9Cert0431_real_primal_bound (x : Fin lpqK7Order9Cert0431.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0431 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0431 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0431 lpqK7Order9Cert0431_valid x h

end Erdos23
