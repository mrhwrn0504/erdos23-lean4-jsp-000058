module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0288 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 789,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 6, 2, 3, 5, 4, 1, 1, 5, 0, 3, 3, 2, 2, 1, 4, 4, 6, 3, 0, 4, 3, 1, 2, 5, 5, 2, 3, 4, 0, 1, 3, 2, 1, 1, 3, 2, 3, 1, 0, 2, 1, 2, 2, 5, 2, 1, 3, 2, 0, 1, 4, 4, 4, 1, 2, 2, 1, 1, 0, 3, 3, 1, 4, 5, 1, 2, 4, 3, 0, 2, 1, 4, 5, 1, 2, 4, 3, 2, 0],
  parents := [0, 6, 5, 7, 3, 6, 4, 0, 0, 7, 1, 5, 4, 6, 6, 1, 3, 3, 7, 6, 2, 4, 6, 2, 5, 3, 3, 7, 6, 5, 3, 3, 6, 4, 3, 3, 7, 6, 5, 4, 4, 6, 4, 3, 3, 7, 6, 5, 4, 6, 5, 5, 3, 3, 7, 6, 5, 4, 6, 6, 6, 3, 3, 7, 6, 5, 7, 3, 6, 4, 7, 0, 8, 6, 5, 8, 3, 6, 4, 0, 8],
  demands := [(0, 2), (0, 6), (1, 7), (1, 8), (2, 3), (5, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(51, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0288_valid : lpqSparseCertificateCheck lpqK7Order9Cert0288 = true := by
  decide +kernel

theorem lpqK7Order9Cert0288_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0288 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0288_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0288.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0288 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0288 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0288 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0288 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0288 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0288 lpqK7Order9Cert0288_semantic_valid) s

theorem lpqK7Order9Cert0288_real_primal_bound (x : Fin lpqK7Order9Cert0288.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0288 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0288 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0288 lpqK7Order9Cert0288_valid x h

def lpqK7Order9Cert0289 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 790,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 4, 3, 2, 3, 4, 1, 1, 5, 0, 3, 2, 3, 2, 1, 4, 4, 4, 3, 0, 3, 2, 1, 2, 3, 3, 3, 2, 3, 0, 1, 2, 1, 2, 2, 2, 3, 2, 1, 0, 1, 2, 1, 1, 3, 2, 1, 2, 1, 0, 1, 2, 2, 4, 1, 2, 1, 2, 1, 0, 3, 3, 1, 4, 3, 2, 1, 2, 3, 0, 2, 1, 4, 3, 2, 1, 2, 3, 2, 0],
  parents := [0, 6, 5, 4, 7, 4, 3, 0, 0, 7, 1, 5, 6, 3, 6, 1, 4, 4, 7, 6, 2, 4, 5, 2, 5, 4, 4, 7, 6, 5, 3, 3, 4, 3, 4, 4, 7, 6, 5, 4, 4, 4, 3, 4, 4, 7, 6, 5, 4, 5, 5, 5, 4, 4, 7, 6, 5, 6, 3, 6, 6, 4, 4, 7, 6, 5, 4, 7, 4, 3, 7, 0, 8, 6, 5, 4, 8, 4, 3, 0, 8],
  demands := [(0, 2), (0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(51, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0289_valid : lpqSparseCertificateCheck lpqK7Order9Cert0289 = true := by
  decide +kernel

theorem lpqK7Order9Cert0289_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0289 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0289_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0289.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0289 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0289 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0289 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0289 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0289 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0289 lpqK7Order9Cert0289_semantic_valid) s

theorem lpqK7Order9Cert0289_real_primal_bound (x : Fin lpqK7Order9Cert0289.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0289 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0289 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0289 lpqK7Order9Cert0289_valid x h

def lpqK7Order9Cert0290 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 791,
  edges := [(0, 6), (1, 4), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 3, 4, 2, 1, 3, 3, 5, 0, 5, 2, 1, 3, 4, 4, 4, 2, 5, 0, 3, 4, 2, 1, 1, 1, 3, 2, 3, 0, 1, 1, 2, 2, 2, 4, 1, 4, 1, 0, 2, 3, 3, 3, 2, 3, 2, 1, 2, 0, 1, 1, 1, 1, 4, 1, 2, 3, 1, 0, 2, 2, 3, 4, 1, 2, 3, 1, 2, 0, 2, 3, 4, 1, 2, 3, 1, 2, 2, 0],
  parents := [0, 4, 6, 5, 3, 6, 0, 2, 2, 6, 1, 6, 4, 1, 3, 5, 5, 5, 6, 4, 2, 5, 3, 6, 2, 2, 2, 6, 4, 6, 3, 3, 3, 5, 5, 5, 6, 4, 6, 4, 4, 3, 5, 5, 5, 6, 4, 6, 5, 3, 5, 5, 5, 5, 6, 4, 6, 5, 3, 6, 6, 2, 2, 6, 4, 7, 5, 3, 7, 2, 7, 2, 6, 4, 8, 5, 3, 8, 2, 2, 8],
  demands := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0290_valid : lpqSparseCertificateCheck lpqK7Order9Cert0290 = true := by
  decide +kernel

theorem lpqK7Order9Cert0290_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0290 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0290_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0290.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0290 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0290 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0290 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0290 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0290 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0290 lpqK7Order9Cert0290_semantic_valid) s

theorem lpqK7Order9Cert0290_real_primal_bound (x : Fin lpqK7Order9Cert0290.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0290 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0290 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0290 lpqK7Order9Cert0290_valid x h

def lpqK7Order9Cert0291 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 792,
  edges := [(0, 7), (0, 8), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 4, 5, 3, 3, 1, 1, 6, 0, 4, 2, 1, 3, 3, 5, 5, 2, 4, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 1, 1, 1, 3, 3, 5, 1, 3, 1, 0, 2, 2, 4, 4, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 5, 1, 3, 4, 2, 2, 0, 2, 1, 5, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 4, 7, 5, 3, 2, 2, 0, 0, 7, 1, 5, 4, 1, 3, 3, 2, 2, 7, 4, 2, 5, 3, 2, 2, 2, 2, 7, 4, 5, 3, 3, 3, 3, 2, 2, 7, 4, 5, 4, 4, 3, 3, 2, 2, 7, 4, 5, 5, 3, 5, 2, 2, 2, 7, 4, 6, 6, 3, 2, 6, 2, 2, 7, 4, 7, 5, 3, 2, 2, 7, 0, 8, 4, 8, 5, 3, 2, 2, 0, 8],
  demands := [(0, 1), (0, 3), (1, 2), (4, 7), (4, 8)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(13, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0291_valid : lpqSparseCertificateCheck lpqK7Order9Cert0291 = true := by
  decide +kernel

theorem lpqK7Order9Cert0291_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0291 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0291_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0291.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0291 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0291 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0291 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0291 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0291 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0291 lpqK7Order9Cert0291_semantic_valid) s

theorem lpqK7Order9Cert0291_real_primal_bound (x : Fin lpqK7Order9Cert0291.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0291 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0291 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0291 lpqK7Order9Cert0291_valid x h

def lpqK7Order9Cert0292 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 793,
  edges := [(0, 7), (0, 8), (1, 4), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 3, 3, 3, 1, 1, 4, 0, 2, 2, 1, 3, 3, 3, 3, 4, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 4, 7, 3, 3, 3, 0, 0, 7, 1, 4, 4, 1, 2, 2, 3, 3, 7, 4, 2, 4, 2, 2, 2, 3, 3, 7, 4, 4, 3, 3, 3, 3, 3, 3, 7, 4, 4, 4, 4, 2, 2, 3, 3, 7, 4, 5, 5, 2, 5, 2, 3, 3, 7, 4, 6, 6, 2, 2, 6, 3, 3, 7, 4, 4, 7, 3, 3, 3, 7, 0, 8, 4, 4, 8, 3, 3, 3, 0, 8],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0292_valid : lpqSparseCertificateCheck lpqK7Order9Cert0292 = true := by
  decide +kernel

theorem lpqK7Order9Cert0292_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0292 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0292_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0292.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0292 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0292 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0292 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0292 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0292 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0292 lpqK7Order9Cert0292_semantic_valid) s

theorem lpqK7Order9Cert0292_real_primal_bound (x : Fin lpqK7Order9Cert0292.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0292 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0292 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0292 lpqK7Order9Cert0292_valid x h

def lpqK7Order9Cert0293 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 794,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 5, 4, 3, 6, 6, 1, 1, 2, 0, 3, 2, 1, 4, 4, 1, 1, 5, 3, 0, 1, 2, 1, 1, 4, 4, 4, 2, 1, 0, 1, 2, 2, 3, 3, 3, 1, 2, 1, 0, 3, 3, 2, 2, 6, 4, 1, 2, 3, 0, 2, 5, 5, 6, 4, 1, 2, 3, 2, 0, 5, 5, 1, 1, 4, 3, 2, 5, 5, 0, 2, 1, 1, 4, 3, 2, 5, 5, 2, 0],
  parents := [0, 7, 3, 4, 1, 2, 2, 0, 0, 7, 1, 3, 4, 1, 2, 2, 1, 1, 7, 4, 2, 2, 3, 2, 2, 1, 1, 7, 4, 3, 3, 3, 2, 2, 1, 1, 7, 4, 3, 4, 4, 2, 2, 1, 1, 7, 4, 5, 2, 3, 5, 2, 1, 1, 7, 4, 6, 2, 3, 2, 6, 1, 1, 7, 7, 3, 4, 1, 2, 2, 7, 0, 8, 8, 3, 4, 1, 2, 2, 0, 8],
  demands := [(0, 3), (0, 5), (0, 6), (1, 5), (1, 6), (2, 7), (2, 8)],
  weights := [25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(54, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0293_valid : lpqSparseCertificateCheck lpqK7Order9Cert0293 = true := by
  decide +kernel

theorem lpqK7Order9Cert0293_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0293 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0293_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0293.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0293 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0293 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0293 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0293 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0293 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0293 lpqK7Order9Cert0293_semantic_valid) s

theorem lpqK7Order9Cert0293_real_primal_bound (x : Fin lpqK7Order9Cert0293.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0293 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0293 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0293 lpqK7Order9Cert0293_valid x h

def lpqK7Order9Cert0294 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 800,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 3, 2, 1, 5, 5, 3, 0, 3, 3, 2, 1, 2, 4, 4, 4, 3, 0, 2, 1, 2, 3, 1, 1, 2, 3, 2, 0, 1, 2, 1, 3, 3, 3, 2, 1, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 3, 3, 1, 2, 3, 1, 2, 1, 0, 4, 4, 5, 4, 1, 3, 2, 3, 4, 0, 2, 5, 4, 1, 3, 2, 3, 4, 2, 0],
  parents := [0, 5, 4, 6, 3, 6, 0, 2, 2, 6, 1, 4, 4, 5, 1, 5, 2, 2, 6, 5, 2, 4, 2, 4, 3, 2, 2, 6, 5, 4, 3, 3, 4, 3, 2, 2, 6, 5, 4, 4, 4, 4, 3, 2, 2, 6, 5, 4, 4, 5, 5, 5, 2, 2, 6, 5, 4, 6, 3, 6, 6, 2, 2, 6, 5, 7, 4, 2, 4, 3, 7, 2, 6, 5, 8, 4, 2, 4, 3, 2, 8],
  demands := [(0, 2), (1, 7), (1, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(194, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0294_valid : lpqSparseCertificateCheck lpqK7Order9Cert0294 = true := by
  decide +kernel

theorem lpqK7Order9Cert0294_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0294 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0294_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0294.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0294 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0294 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0294 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0294 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0294 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0294 lpqK7Order9Cert0294_semantic_valid) s

theorem lpqK7Order9Cert0294_real_primal_bound (x : Fin lpqK7Order9Cert0294.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0294 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0294 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0294 lpqK7Order9Cert0294_valid x h

def lpqK7Order9Cert0295 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 801,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 4, 4, 3, 3, 2, 0, 3, 2, 1, 4, 4, 1, 1, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 3, 3, 2, 2, 4, 4, 1, 2, 3, 0, 2, 3, 3, 4, 4, 1, 2, 3, 2, 0, 3, 3, 3, 1, 2, 1, 2, 3, 3, 0, 2, 3, 1, 2, 1, 2, 3, 3, 2, 0],
  parents := [0, 4, 3, 4, 0, 2, 2, 1, 1, 4, 1, 3, 4, 1, 2, 2, 1, 1, 4, 4, 2, 2, 3, 2, 2, 3, 3, 4, 4, 3, 3, 3, 2, 2, 3, 3, 4, 4, 3, 4, 4, 2, 2, 1, 1, 4, 4, 5, 2, 3, 5, 2, 3, 3, 4, 4, 6, 2, 3, 2, 6, 3, 3, 4, 7, 3, 7, 1, 2, 2, 7, 1, 4, 8, 3, 8, 1, 2, 2, 1, 8],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(50, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0295_valid : lpqSparseCertificateCheck lpqK7Order9Cert0295 = true := by
  decide +kernel

theorem lpqK7Order9Cert0295_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0295 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0295_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0295.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0295 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0295 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0295 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0295 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0295 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0295 lpqK7Order9Cert0295_semantic_valid) s

theorem lpqK7Order9Cert0295_real_primal_bound (x : Fin lpqK7Order9Cert0295.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0295 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0295 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0295 lpqK7Order9Cert0295_valid x h

def lpqK7Order9Cert0296 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 804,
  edges := [(0, 7), (0, 8), (1, 2), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 4, 4, 1, 1, 4, 0, 1, 2, 1, 2, 2, 3, 3, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 2, 1, 0, 1, 1, 2, 2, 4, 2, 3, 2, 1, 0, 2, 3, 3, 4, 2, 3, 2, 1, 2, 0, 3, 3, 1, 3, 2, 1, 2, 3, 3, 0, 2, 1, 3, 2, 1, 2, 3, 3, 2, 0],
  parents := [0, 2, 3, 7, 3, 4, 4, 0, 0, 7, 1, 1, 2, 1, 4, 4, 3, 3, 7, 2, 2, 2, 1, 4, 4, 3, 3, 7, 2, 3, 3, 3, 4, 4, 3, 3, 7, 4, 1, 4, 4, 4, 4, 3, 3, 7, 4, 1, 4, 5, 5, 4, 3, 3, 7, 4, 1, 4, 6, 4, 6, 3, 3, 7, 2, 3, 7, 3, 4, 4, 7, 0, 8, 2, 3, 8, 3, 4, 4, 0, 8],
  demands := [(0, 1), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0296_valid : lpqSparseCertificateCheck lpqK7Order9Cert0296 = true := by
  decide +kernel

theorem lpqK7Order9Cert0296_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0296 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0296_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0296.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0296 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0296 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0296 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0296 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0296 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0296 lpqK7Order9Cert0296_semantic_valid) s

theorem lpqK7Order9Cert0296_real_primal_bound (x : Fin lpqK7Order9Cert0296.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0296 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0296 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0296 lpqK7Order9Cert0296_valid x h

def lpqK7Order9Cert0297 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 805,
  edges := [(0, 8), (1, 6), (2, 7), (2, 8), (3, 5), (3, 8), (4, 5), (4, 7), (6, 7)],
  sideColors := [0, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 2, 4, 3, 4, 3, 1, 5, 0, 3, 5, 3, 4, 1, 2, 4, 2, 3, 0, 2, 2, 3, 2, 1, 1, 2, 5, 2, 0, 2, 1, 4, 3, 1, 4, 3, 2, 2, 0, 1, 2, 1, 3, 3, 4, 3, 1, 1, 0, 3, 2, 2, 4, 1, 2, 4, 2, 3, 0, 1, 3, 3, 2, 1, 3, 1, 2, 1, 0, 2, 1, 4, 1, 1, 3, 2, 3, 2, 0],
  parents := [0, 6, 8, 8, 7, 3, 7, 2, 0, 8, 1, 7, 8, 7, 4, 1, 6, 2, 8, 6, 2, 8, 7, 4, 7, 2, 2, 8, 6, 8, 3, 5, 3, 7, 4, 3, 8, 6, 7, 5, 4, 4, 7, 4, 3, 8, 6, 8, 5, 5, 5, 7, 4, 3, 8, 6, 7, 8, 7, 4, 6, 6, 2, 8, 6, 7, 8, 7, 4, 7, 7, 2, 8, 6, 8, 8, 7, 3, 7, 2, 8],
  demands := [(0, 4), (0, 6), (1, 5), (1, 8), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0297_valid : lpqSparseCertificateCheck lpqK7Order9Cert0297 = true := by
  decide +kernel

theorem lpqK7Order9Cert0297_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0297 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0297_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0297.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0297 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0297 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0297 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0297 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0297 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0297 lpqK7Order9Cert0297_semantic_valid) s

theorem lpqK7Order9Cert0297_real_primal_bound (x : Fin lpqK7Order9Cert0297.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0297 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0297 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0297 lpqK7Order9Cert0297_valid x h

def lpqK7Order9Cert0298 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 806,
  edges := [(0, 7), (1, 5), (2, 7), (2, 8), (3, 4), (3, 8), (4, 6), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 4, 3, 4, 2, 1, 3, 5, 0, 3, 3, 4, 1, 3, 4, 2, 2, 3, 0, 2, 3, 2, 2, 1, 1, 4, 3, 2, 0, 1, 2, 2, 3, 1, 3, 4, 3, 1, 0, 3, 1, 2, 2, 4, 1, 2, 2, 3, 0, 2, 3, 1, 2, 3, 2, 2, 1, 2, 0, 1, 1, 1, 4, 1, 3, 2, 3, 1, 0, 2, 3, 2, 1, 1, 2, 1, 1, 2, 0],
  parents := [0, 5, 7, 8, 6, 8, 7, 0, 2, 7, 1, 8, 8, 3, 1, 8, 2, 5, 7, 5, 2, 8, 6, 8, 7, 2, 2, 7, 5, 8, 3, 3, 8, 4, 6, 3, 7, 5, 8, 4, 4, 8, 4, 6, 3, 7, 5, 8, 8, 3, 5, 8, 2, 5, 7, 5, 7, 4, 6, 8, 6, 6, 6, 7, 5, 7, 8, 6, 8, 7, 7, 2, 7, 5, 8, 8, 3, 8, 8, 2, 8],
  demands := [(0, 3), (0, 5), (1, 4), (1, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0298_valid : lpqSparseCertificateCheck lpqK7Order9Cert0298 = true := by
  decide +kernel

theorem lpqK7Order9Cert0298_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0298 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0298_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0298.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0298 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0298 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0298 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0298 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0298 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0298 lpqK7Order9Cert0298_semantic_valid) s

theorem lpqK7Order9Cert0298_real_primal_bound (x : Fin lpqK7Order9Cert0298.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0298 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0298 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0298 lpqK7Order9Cert0298_valid x h

def lpqK7Order9Cert0299 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 807,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 5)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 7, 2, 4, 5, 6, 1, 3, 3, 7, 0, 5, 3, 2, 1, 6, 4, 4, 2, 5, 0, 2, 3, 4, 1, 1, 1, 4, 3, 2, 0, 1, 2, 3, 1, 1, 5, 2, 3, 1, 0, 1, 4, 2, 2, 6, 1, 4, 2, 1, 0, 5, 3, 3, 1, 6, 1, 3, 4, 5, 0, 2, 2, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 4, 1, 1, 2, 3, 2, 2, 0],
  parents := [0, 5, 6, 7, 3, 4, 0, 2, 2, 6, 1, 7, 4, 5, 1, 2, 3, 3, 6, 5, 2, 7, 3, 4, 2, 2, 2, 6, 5, 7, 3, 3, 4, 2, 3, 3, 6, 5, 7, 4, 4, 4, 2, 3, 3, 6, 5, 7, 4, 5, 5, 2, 3, 3, 6, 5, 6, 7, 3, 4, 6, 2, 2, 6, 5, 7, 7, 3, 4, 2, 7, 2, 6, 5, 8, 8, 3, 4, 2, 2, 8],
  demands := [(0, 3), (0, 5), (1, 6), (1, 7), (1, 8), (2, 5), (4, 6)],
  weights := [25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(25, ((25 : ℚ) / (1 : ℚ))), (223, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0299_valid : lpqSparseCertificateCheck lpqK7Order9Cert0299 = true := by
  decide +kernel

theorem lpqK7Order9Cert0299_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0299 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0299_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0299.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0299 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0299 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0299 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0299 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0299 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0299 lpqK7Order9Cert0299_semantic_valid) s

theorem lpqK7Order9Cert0299_real_primal_bound (x : Fin lpqK7Order9Cert0299.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0299 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0299 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0299 lpqK7Order9Cert0299_valid x h

def lpqK7Order9Cert0300 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 808,
  edges := [(0, 4), (1, 3), (2, 6), (2, 7), (2, 8), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 4, 4, 1, 2, 3, 3, 3, 5, 0, 3, 1, 4, 3, 2, 4, 4, 4, 3, 0, 2, 3, 2, 1, 1, 1, 4, 1, 2, 0, 3, 2, 1, 3, 3, 1, 4, 3, 3, 0, 1, 2, 2, 2, 2, 3, 2, 2, 1, 0, 1, 1, 1, 3, 2, 1, 1, 2, 1, 0, 2, 2, 3, 4, 1, 3, 2, 1, 2, 0, 2, 3, 4, 1, 3, 2, 1, 2, 2, 0],
  parents := [0, 3, 6, 6, 0, 4, 5, 5, 5, 4, 1, 6, 1, 5, 6, 3, 2, 2, 4, 3, 2, 6, 5, 6, 2, 2, 2, 4, 3, 6, 3, 5, 6, 3, 2, 2, 4, 3, 6, 6, 4, 4, 5, 5, 5, 4, 3, 6, 6, 5, 5, 5, 5, 5, 4, 3, 6, 6, 5, 6, 6, 2, 2, 4, 3, 7, 6, 5, 7, 2, 7, 2, 4, 3, 8, 6, 5, 8, 2, 2, 8],
  demands := [(0, 2), (0, 3), (1, 4), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0300_valid : lpqSparseCertificateCheck lpqK7Order9Cert0300 = true := by
  decide +kernel

theorem lpqK7Order9Cert0300_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0300 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0300_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0300.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0300 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0300 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0300 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0300 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0300 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0300 lpqK7Order9Cert0300_semantic_valid) s

theorem lpqK7Order9Cert0300_real_primal_bound (x : Fin lpqK7Order9Cert0300.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0300 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0300 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0300 lpqK7Order9Cert0300_valid x h

def lpqK7Order9Cert0301 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 810,
  edges := [(0, 5), (1, 4), (1, 7), (1, 8), (2, 3), (2, 6), (3, 4), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 4, 5, 1, 2, 3, 3, 4, 0, 3, 2, 1, 3, 2, 1, 1, 3, 3, 0, 1, 2, 2, 1, 2, 2, 4, 2, 1, 0, 1, 3, 2, 3, 3, 5, 1, 2, 1, 0, 4, 3, 2, 2, 1, 3, 2, 3, 4, 0, 1, 2, 2, 2, 2, 1, 2, 3, 1, 0, 1, 1, 3, 1, 2, 3, 2, 2, 1, 0, 2, 3, 1, 2, 3, 2, 2, 1, 2, 0],
  parents := [0, 7, 6, 2, 3, 0, 5, 6, 6, 5, 1, 3, 4, 1, 6, 7, 1, 1, 5, 4, 2, 2, 3, 6, 2, 6, 6, 5, 4, 3, 3, 3, 6, 2, 6, 6, 5, 4, 3, 4, 4, 6, 7, 1, 1, 5, 7, 6, 2, 3, 5, 5, 6, 6, 5, 7, 6, 2, 3, 6, 6, 6, 6, 5, 7, 6, 4, 1, 6, 7, 7, 1, 5, 8, 6, 4, 1, 6, 8, 1, 8],
  demands := [(0, 1), (0, 3), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0301_valid : lpqSparseCertificateCheck lpqK7Order9Cert0301 = true := by
  decide +kernel

theorem lpqK7Order9Cert0301_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0301 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0301_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0301.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0301 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0301 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0301 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0301 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0301 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0301 lpqK7Order9Cert0301_semantic_valid) s

theorem lpqK7Order9Cert0301_real_primal_bound (x : Fin lpqK7Order9Cert0301.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0301 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0301 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0301 lpqK7Order9Cert0301_valid x h

def lpqK7Order9Cert0302 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 812,
  edges := [(0, 4), (1, 5), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 4, 1, 3, 2, 3, 3, 4, 0, 3, 2, 3, 1, 2, 1, 1, 3, 3, 0, 1, 2, 2, 1, 2, 2, 4, 2, 1, 0, 3, 1, 2, 3, 3, 1, 3, 2, 3, 0, 2, 1, 2, 2, 3, 1, 2, 1, 2, 0, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 1, 3, 1, 2, 3, 2, 2, 1, 0, 2, 3, 1, 2, 3, 2, 2, 1, 2, 0],
  parents := [0, 5, 6, 2, 0, 6, 4, 6, 6, 4, 1, 3, 5, 6, 1, 5, 1, 1, 4, 5, 2, 2, 6, 3, 2, 6, 6, 4, 5, 3, 3, 6, 3, 2, 6, 6, 4, 5, 6, 2, 4, 6, 4, 6, 6, 4, 5, 3, 5, 6, 5, 5, 1, 1, 4, 5, 6, 2, 6, 6, 6, 6, 6, 4, 7, 6, 5, 6, 1, 7, 7, 1, 4, 8, 6, 5, 6, 1, 8, 1, 8],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0302_valid : lpqSparseCertificateCheck lpqK7Order9Cert0302 = true := by
  decide +kernel

theorem lpqK7Order9Cert0302_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0302 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0302_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0302.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0302 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0302 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0302 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0302 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0302 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0302 lpqK7Order9Cert0302_semantic_valid) s

theorem lpqK7Order9Cert0302_real_primal_bound (x : Fin lpqK7Order9Cert0302.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0302 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0302 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0302 lpqK7Order9Cert0302_valid x h

def lpqK7Order9Cert0303 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 816,
  edges := [(0, 8), (1, 6), (2, 7), (2, 8), (3, 4), (3, 7), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 4, 3, 2, 2, 3, 1, 3, 0, 3, 3, 4, 3, 1, 2, 2, 2, 3, 0, 2, 3, 2, 2, 1, 1, 4, 3, 2, 0, 1, 2, 2, 1, 3, 3, 4, 3, 1, 0, 1, 3, 2, 2, 2, 3, 2, 2, 1, 0, 2, 1, 1, 2, 1, 2, 2, 3, 2, 0, 1, 1, 3, 2, 1, 1, 2, 1, 1, 0, 2, 1, 2, 1, 3, 2, 1, 1, 2, 0],
  parents := [0, 6, 8, 7, 5, 8, 8, 2, 0, 8, 1, 7, 7, 3, 7, 1, 6, 6, 8, 6, 2, 7, 3, 7, 7, 2, 2, 8, 6, 7, 3, 3, 4, 7, 3, 5, 8, 6, 7, 4, 4, 4, 7, 3, 5, 8, 6, 7, 4, 5, 5, 7, 5, 5, 8, 6, 7, 7, 3, 7, 6, 6, 6, 8, 6, 7, 7, 3, 7, 7, 7, 2, 8, 6, 8, 7, 5, 8, 8, 2, 8],
  demands := [(0, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0303_valid : lpqSparseCertificateCheck lpqK7Order9Cert0303 = true := by
  decide +kernel

theorem lpqK7Order9Cert0303_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0303 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0303_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0303.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0303 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0303 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0303 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0303 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0303 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0303 lpqK7Order9Cert0303_semantic_valid) s

theorem lpqK7Order9Cert0303_real_primal_bound (x : Fin lpqK7Order9Cert0303.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0303 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0303 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0303 lpqK7Order9Cert0303_valid x h

def lpqK7Order9Cert0304 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 817,
  edges := [(0, 4), (1, 3), (2, 4), (2, 7), (2, 8), (3, 7), (3, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 4, 1, 4, 4, 3, 3, 5, 0, 3, 1, 4, 3, 3, 2, 2, 2, 3, 0, 2, 1, 2, 2, 1, 1, 4, 1, 2, 0, 3, 2, 2, 1, 1, 1, 4, 1, 3, 0, 3, 3, 2, 2, 4, 3, 2, 2, 3, 0, 2, 1, 1, 4, 3, 2, 2, 3, 2, 0, 1, 1, 3, 2, 1, 1, 2, 1, 1, 0, 2, 3, 2, 1, 1, 2, 1, 1, 2, 0],
  parents := [0, 3, 4, 7, 0, 7, 7, 2, 2, 4, 1, 7, 1, 2, 7, 7, 3, 3, 4, 3, 2, 7, 2, 7, 7, 2, 2, 4, 3, 7, 3, 2, 7, 7, 3, 3, 4, 3, 4, 7, 4, 7, 7, 2, 2, 4, 3, 7, 7, 2, 5, 7, 5, 5, 4, 3, 7, 7, 2, 7, 6, 6, 6, 4, 3, 7, 7, 2, 7, 7, 7, 2, 4, 3, 8, 8, 2, 8, 8, 2, 8],
  demands := [(0, 3), (0, 5), (0, 6), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0304_valid : lpqSparseCertificateCheck lpqK7Order9Cert0304 = true := by
  decide +kernel

theorem lpqK7Order9Cert0304_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0304 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0304_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0304.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0304 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0304 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0304 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0304 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0304 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0304 lpqK7Order9Cert0304_semantic_valid) s

theorem lpqK7Order9Cert0304_real_primal_bound (x : Fin lpqK7Order9Cert0304.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0304 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0304 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0304 lpqK7Order9Cert0304_valid x h

def lpqK7Order9Cert0305 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 818,
  edges := [(0, 6), (1, 3), (1, 5), (2, 3), (2, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 2, 2, 1, 3, 3, 3, 0, 2, 1, 3, 1, 2, 2, 2, 3, 2, 0, 1, 1, 3, 2, 2, 2, 4, 1, 1, 0, 2, 2, 3, 3, 3, 2, 3, 1, 2, 0, 2, 1, 1, 1, 2, 1, 3, 2, 2, 0, 1, 1, 1, 1, 2, 2, 3, 1, 1, 0, 2, 2, 3, 2, 2, 3, 1, 1, 2, 0, 2, 3, 2, 2, 3, 1, 1, 2, 2, 0],
  parents := [0, 5, 4, 2, 6, 6, 0, 4, 4, 6, 1, 3, 1, 2, 1, 5, 5, 5, 6, 3, 2, 2, 2, 1, 4, 4, 4, 6, 3, 3, 3, 2, 1, 5, 5, 5, 6, 3, 4, 2, 4, 6, 4, 4, 4, 6, 5, 3, 1, 6, 5, 5, 5, 5, 6, 5, 4, 2, 6, 6, 6, 4, 4, 6, 5, 4, 2, 7, 7, 4, 7, 4, 6, 5, 4, 2, 8, 8, 4, 4, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0305_valid : lpqSparseCertificateCheck lpqK7Order9Cert0305 = true := by
  decide +kernel

theorem lpqK7Order9Cert0305_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0305 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0305_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0305.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0305 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0305 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0305 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0305 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0305 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0305 lpqK7Order9Cert0305_semantic_valid) s

theorem lpqK7Order9Cert0305_real_primal_bound (x : Fin lpqK7Order9Cert0305.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0305 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0305 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0305 lpqK7Order9Cert0305_valid x h

def lpqK7Order9Cert0306 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 819,
  edges := [(0, 5), (1, 2), (1, 6), (2, 4), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 3, 1, 2, 3, 3, 3, 0, 1, 3, 2, 2, 1, 2, 2, 4, 1, 0, 2, 1, 3, 2, 3, 3, 2, 3, 2, 0, 1, 1, 2, 1, 1, 3, 2, 1, 1, 0, 2, 1, 2, 2, 1, 2, 3, 1, 2, 0, 1, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 1, 3, 2, 3, 1, 2, 2, 1, 0, 2, 3, 2, 3, 1, 2, 2, 1, 2, 0],
  parents := [0, 6, 4, 5, 3, 0, 5, 3, 3, 5, 1, 1, 4, 2, 6, 1, 6, 6, 5, 2, 2, 4, 2, 6, 1, 6, 6, 5, 2, 4, 3, 3, 3, 4, 3, 3, 5, 2, 4, 4, 4, 3, 4, 3, 3, 5, 6, 4, 5, 3, 5, 5, 3, 3, 5, 6, 1, 4, 6, 6, 6, 6, 6, 5, 6, 4, 7, 3, 3, 7, 7, 3, 5, 6, 4, 8, 3, 3, 8, 3, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0306_valid : lpqSparseCertificateCheck lpqK7Order9Cert0306 = true := by
  decide +kernel

theorem lpqK7Order9Cert0306_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0306 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0306_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0306.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0306 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0306 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0306 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0306 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0306 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0306 lpqK7Order9Cert0306_semantic_valid) s

theorem lpqK7Order9Cert0306_real_primal_bound (x : Fin lpqK7Order9Cert0306.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0306 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0306 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0306 lpqK7Order9Cert0306_valid x h

def lpqK7Order9Cert0307 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 824,
  edges := [(0, 7), (0, 8), (1, 6), (2, 4), (3, 5), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 3, 2, 2, 1, 1, 3, 0, 5, 2, 4, 3, 1, 2, 2, 4, 5, 0, 3, 1, 2, 4, 3, 3, 3, 2, 3, 0, 2, 1, 1, 2, 2, 3, 4, 1, 2, 0, 1, 3, 2, 2, 2, 3, 2, 1, 1, 0, 2, 1, 1, 2, 1, 4, 1, 3, 2, 0, 1, 1, 1, 2, 3, 2, 2, 1, 1, 0, 2, 1, 2, 3, 2, 2, 1, 1, 2, 0],
  parents := [0, 6, 4, 5, 5, 7, 7, 0, 0, 7, 1, 4, 6, 5, 3, 1, 6, 6, 7, 6, 2, 5, 2, 4, 3, 5, 5, 7, 6, 4, 3, 5, 3, 3, 5, 5, 7, 6, 4, 5, 4, 4, 3, 5, 5, 7, 6, 4, 5, 5, 5, 3, 5, 5, 7, 6, 4, 6, 5, 3, 6, 6, 6, 7, 6, 4, 5, 5, 7, 7, 7, 0, 8, 6, 4, 5, 5, 8, 8, 0, 8],
  demands := [(0, 2), (1, 4), (2, 6)],
  weights := [25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0307_valid : lpqSparseCertificateCheck lpqK7Order9Cert0307 = true := by
  decide +kernel

theorem lpqK7Order9Cert0307_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0307 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0307_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0307.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0307 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0307 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0307 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0307 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0307 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0307 lpqK7Order9Cert0307_semantic_valid) s

theorem lpqK7Order9Cert0307_real_primal_bound (x : Fin lpqK7Order9Cert0307.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0307 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0307 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0307 lpqK7Order9Cert0307_valid x h

def lpqK7Order9Cert0308 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 825,
  edges := [(0, 3), (1, 2), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 1, 2, 4, 3, 3, 3, 4, 0, 1, 3, 2, 2, 1, 3, 3, 5, 1, 0, 4, 3, 1, 2, 2, 2, 1, 3, 4, 0, 1, 3, 2, 2, 2, 2, 2, 3, 1, 0, 2, 1, 1, 1, 4, 2, 1, 3, 2, 0, 1, 1, 1, 3, 1, 2, 2, 1, 1, 0, 2, 2, 3, 3, 2, 2, 1, 1, 2, 0, 2, 3, 3, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 6, 1, 0, 3, 6, 4, 4, 4, 3, 1, 1, 4, 6, 2, 1, 5, 5, 3, 2, 2, 4, 6, 2, 1, 5, 5, 3, 6, 1, 3, 3, 6, 4, 4, 4, 3, 6, 1, 4, 4, 6, 4, 4, 4, 3, 2, 5, 4, 6, 5, 5, 5, 5, 3, 6, 1, 4, 6, 6, 6, 4, 4, 3, 6, 5, 4, 7, 7, 4, 7, 4, 3, 6, 5, 4, 8, 8, 4, 4, 8],
  demands := [(0, 1), (0, 5), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0308_valid : lpqSparseCertificateCheck lpqK7Order9Cert0308 = true := by
  decide +kernel

theorem lpqK7Order9Cert0308_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0308 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0308_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0308.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0308 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0308 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0308 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0308 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0308 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0308 lpqK7Order9Cert0308_semantic_valid) s

theorem lpqK7Order9Cert0308_real_primal_bound (x : Fin lpqK7Order9Cert0308.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0308 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0308 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0308 lpqK7Order9Cert0308_valid x h

def lpqK7Order9Cert0309 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 827,
  edges := [(0, 7), (0, 8), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 2, 3, 3, 1, 1, 4, 0, 4, 1, 2, 3, 3, 3, 3, 2, 4, 0, 3, 2, 1, 1, 1, 1, 3, 1, 3, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 3, 3, 1, 2, 1, 0, 2, 2, 2, 3, 3, 1, 2, 1, 2, 0, 2, 2, 1, 3, 1, 2, 1, 2, 2, 0, 2, 1, 3, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 3, 7, 4, 7, 2, 2, 0, 0, 7, 1, 5, 1, 3, 4, 4, 4, 4, 7, 3, 2, 4, 5, 2, 2, 2, 2, 7, 3, 5, 3, 3, 4, 4, 4, 4, 7, 3, 5, 4, 4, 4, 4, 4, 4, 7, 3, 5, 4, 5, 5, 2, 2, 2, 7, 3, 6, 4, 6, 2, 6, 2, 2, 7, 3, 7, 4, 7, 2, 2, 7, 0, 8, 3, 8, 4, 8, 2, 2, 0, 8],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0309_valid : lpqSparseCertificateCheck lpqK7Order9Cert0309 = true := by
  decide +kernel

theorem lpqK7Order9Cert0309_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0309 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0309_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0309.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0309 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0309 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0309 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0309 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0309 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0309 lpqK7Order9Cert0309_semantic_valid) s

theorem lpqK7Order9Cert0309_real_primal_bound (x : Fin lpqK7Order9Cert0309.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0309 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0309 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0309 lpqK7Order9Cert0309_valid x h

def lpqK7Order9Cert0310 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 828,
  edges := [(0, 5), (0, 6), (1, 2), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 3, 1, 1, 2, 2, 4, 0, 1, 3, 3, 3, 3, 2, 2, 3, 1, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 2, 7, 7, 7, 0, 0, 5, 5, 5, 1, 1, 7, 7, 7, 7, 2, 2, 5, 2, 2, 7, 7, 7, 7, 2, 2, 5, 2, 7, 3, 7, 7, 7, 3, 3, 5, 2, 7, 7, 4, 7, 7, 4, 4, 5, 2, 7, 7, 7, 5, 0, 5, 5, 6, 2, 7, 7, 7, 0, 6, 6, 6, 5, 2, 7, 7, 7, 7, 7, 7, 2, 5, 2, 8, 8, 8, 8, 8, 2, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0310_valid : lpqSparseCertificateCheck lpqK7Order9Cert0310 = true := by
  decide +kernel

theorem lpqK7Order9Cert0310_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0310 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0310_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0310.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0310 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0310 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0310 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0310 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0310 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0310 lpqK7Order9Cert0310_semantic_valid) s

theorem lpqK7Order9Cert0310_real_primal_bound (x : Fin lpqK7Order9Cert0310.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0310 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0310 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0310 lpqK7Order9Cert0310_valid x h

def lpqK7Order9Cert0311 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 836,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 2, 3, 4, 1, 3, 3, 5, 0, 3, 3, 2, 1, 4, 2, 2, 2, 3, 0, 2, 3, 2, 1, 1, 1, 2, 3, 2, 0, 1, 2, 1, 3, 3, 3, 2, 3, 1, 0, 1, 2, 2, 2, 4, 1, 2, 2, 1, 0, 3, 1, 1, 1, 4, 1, 1, 2, 3, 0, 2, 2, 3, 2, 1, 3, 2, 1, 2, 0, 2, 3, 2, 1, 3, 2, 1, 2, 2, 0],
  parents := [0, 5, 6, 6, 3, 7, 0, 2, 2, 6, 1, 7, 4, 5, 1, 3, 5, 5, 6, 5, 2, 6, 3, 7, 2, 2, 2, 6, 5, 6, 3, 3, 4, 3, 5, 5, 6, 5, 6, 4, 4, 4, 3, 5, 5, 6, 5, 7, 4, 5, 5, 3, 5, 5, 6, 5, 6, 6, 3, 7, 6, 2, 2, 6, 5, 7, 6, 5, 7, 2, 7, 2, 6, 5, 8, 6, 5, 8, 2, 2, 8],
  demands := [(0, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0311_valid : lpqSparseCertificateCheck lpqK7Order9Cert0311 = true := by
  decide +kernel

theorem lpqK7Order9Cert0311_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0311 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0311_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0311.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0311 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0311 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0311 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0311 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0311 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0311 lpqK7Order9Cert0311_semantic_valid) s

theorem lpqK7Order9Cert0311_real_primal_bound (x : Fin lpqK7Order9Cert0311.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0311 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0311 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0311 lpqK7Order9Cert0311_valid x h

def lpqK7Order9Cert0312 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 839,
  edges := [(0, 6), (1, 5), (2, 4), (2, 6), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 2, 1, 3, 3, 3, 0, 3, 3, 2, 1, 2, 4, 4, 2, 3, 0, 2, 1, 2, 1, 3, 3, 2, 3, 2, 0, 1, 2, 1, 1, 1, 3, 2, 1, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 3, 3, 1, 2, 1, 1, 2, 1, 0, 2, 2, 3, 4, 3, 1, 2, 3, 2, 0, 2, 3, 4, 3, 1, 2, 3, 2, 2, 0],
  parents := [0, 5, 6, 6, 2, 6, 0, 3, 3, 6, 1, 4, 4, 5, 1, 5, 3, 3, 6, 5, 2, 4, 2, 4, 2, 3, 3, 6, 5, 4, 3, 3, 4, 3, 3, 3, 6, 5, 4, 4, 4, 4, 2, 3, 3, 6, 5, 4, 4, 5, 5, 5, 3, 3, 6, 5, 6, 6, 2, 6, 6, 3, 3, 6, 5, 4, 7, 3, 4, 3, 7, 3, 6, 5, 4, 8, 3, 4, 3, 3, 8],
  demands := [(1, 7), (1, 8)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0312_valid : lpqSparseCertificateCheck lpqK7Order9Cert0312 = true := by
  decide +kernel

theorem lpqK7Order9Cert0312_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0312 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0312_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0312.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0312 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0312 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0312 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0312 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0312 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0312 lpqK7Order9Cert0312_semantic_valid) s

theorem lpqK7Order9Cert0312_real_primal_bound (x : Fin lpqK7Order9Cert0312.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0312 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0312 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0312 lpqK7Order9Cert0312_valid x h

def lpqK7Order9Cert0313 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 841,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 3, 3, 3, 0, 4, 3, 3, 1, 2, 2, 2, 3, 4, 0, 3, 1, 3, 2, 4, 4, 2, 3, 3, 0, 2, 2, 1, 1, 1, 2, 3, 1, 2, 0, 2, 1, 3, 3, 2, 1, 3, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 3, 2, 4, 1, 3, 1, 2, 0, 2, 3, 2, 4, 1, 3, 1, 2, 2, 0],
  parents := [0, 5, 4, 6, 6, 6, 0, 3, 3, 6, 1, 4, 6, 6, 1, 5, 5, 5, 6, 5, 2, 6, 2, 6, 4, 3, 3, 6, 5, 4, 3, 6, 6, 3, 3, 3, 6, 5, 4, 6, 4, 6, 4, 3, 3, 6, 5, 4, 6, 6, 5, 5, 5, 5, 6, 5, 4, 6, 6, 6, 6, 3, 3, 6, 5, 4, 7, 6, 7, 3, 7, 3, 6, 5, 4, 8, 6, 8, 3, 3, 8],
  demands := [(1, 2), (2, 7), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(10, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0313_valid : lpqSparseCertificateCheck lpqK7Order9Cert0313 = true := by
  decide +kernel

theorem lpqK7Order9Cert0313_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0313 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0313_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0313.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0313 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0313 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0313 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0313 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0313 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0313 lpqK7Order9Cert0313_semantic_valid) s

theorem lpqK7Order9Cert0313_real_primal_bound (x : Fin lpqK7Order9Cert0313.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0313 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0313 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0313 lpqK7Order9Cert0313_valid x h

def lpqK7Order9Cert0314 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 843,
  edges := [(0, 8), (1, 7), (2, 6), (3, 6), (3, 8), (4, 5), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 2, 3, 3, 2, 1, 3, 0, 3, 3, 3, 2, 2, 1, 2, 4, 3, 0, 2, 4, 3, 1, 2, 3, 2, 3, 2, 0, 2, 3, 1, 2, 1, 2, 3, 4, 2, 0, 1, 3, 2, 1, 3, 2, 3, 3, 1, 0, 2, 1, 2, 3, 2, 1, 1, 3, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 3, 1, 1, 2, 2, 1, 0],
  parents := [0, 7, 6, 8, 8, 4, 3, 8, 0, 8, 1, 6, 6, 5, 7, 7, 1, 7, 8, 7, 2, 6, 8, 7, 2, 6, 3, 8, 7, 6, 3, 8, 7, 3, 6, 3, 8, 7, 6, 8, 4, 4, 7, 5, 4, 8, 7, 6, 8, 5, 5, 7, 5, 4, 8, 7, 6, 6, 8, 7, 6, 6, 3, 8, 7, 6, 6, 5, 7, 7, 7, 7, 8, 7, 6, 8, 8, 4, 3, 8, 8],
  demands := [(0, 2), (2, 4)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0314_valid : lpqSparseCertificateCheck lpqK7Order9Cert0314 = true := by
  decide +kernel

theorem lpqK7Order9Cert0314_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0314 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0314_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0314.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0314 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0314 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0314 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0314 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0314 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0314 lpqK7Order9Cert0314_semantic_valid) s

theorem lpqK7Order9Cert0314_real_primal_bound (x : Fin lpqK7Order9Cert0314.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0314 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0314 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0314 lpqK7Order9Cert0314_valid x h

def lpqK7Order9Cert0315 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 844,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 2, 1, 3, 3, 3, 0, 3, 3, 2, 1, 2, 2, 2, 2, 3, 0, 2, 3, 2, 1, 1, 1, 2, 3, 2, 0, 1, 2, 1, 3, 3, 3, 2, 3, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 1, 1, 1, 2, 1, 1, 2, 1, 0, 2, 2, 3, 2, 1, 3, 2, 1, 2, 0, 2, 3, 2, 1, 3, 2, 1, 2, 2, 0],
  parents := [0, 5, 6, 6, 3, 6, 0, 2, 2, 6, 1, 6, 4, 5, 1, 5, 5, 5, 6, 5, 2, 6, 3, 6, 2, 2, 2, 6, 5, 6, 3, 3, 4, 3, 5, 5, 6, 5, 6, 4, 4, 4, 3, 5, 5, 6, 5, 6, 4, 5, 5, 5, 5, 5, 6, 5, 6, 6, 3, 6, 6, 2, 2, 6, 5, 7, 6, 5, 7, 2, 7, 2, 6, 5, 8, 6, 5, 8, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0315_valid : lpqSparseCertificateCheck lpqK7Order9Cert0315 = true := by
  decide +kernel

theorem lpqK7Order9Cert0315_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0315 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0315_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0315.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0315 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0315 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0315 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0315 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0315 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0315 lpqK7Order9Cert0315_semantic_valid) s

theorem lpqK7Order9Cert0315_real_primal_bound (x : Fin lpqK7Order9Cert0315.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0315 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0315 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0315 lpqK7Order9Cert0315_valid x h

def lpqK7Order9Cert0316 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 848,
  edges := [(0, 2), (1, 4), (1, 7), (1, 8), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 1, 2, 3, 4, 4, 3, 3, 4, 0, 3, 2, 1, 2, 2, 1, 1, 1, 3, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 2, 1, 0, 1, 1, 2, 2, 4, 2, 3, 2, 1, 0, 2, 3, 3, 4, 2, 3, 2, 1, 2, 0, 3, 3, 3, 1, 2, 1, 2, 3, 3, 0, 2, 3, 1, 2, 1, 2, 3, 3, 2, 0],
  parents := [0, 4, 0, 2, 3, 4, 4, 3, 3, 2, 1, 3, 4, 1, 4, 4, 1, 1, 2, 4, 2, 2, 3, 4, 4, 3, 3, 2, 4, 3, 3, 3, 4, 4, 3, 3, 2, 4, 3, 4, 4, 4, 4, 1, 1, 2, 4, 3, 4, 5, 5, 4, 1, 1, 2, 4, 3, 4, 6, 4, 6, 1, 1, 2, 7, 3, 7, 1, 4, 4, 7, 1, 2, 8, 3, 8, 1, 4, 4, 1, 8],
  demands := [(0, 1), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0316_valid : lpqSparseCertificateCheck lpqK7Order9Cert0316 = true := by
  decide +kernel

theorem lpqK7Order9Cert0316_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0316 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0316_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0316.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0316 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0316 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0316 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0316 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0316 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0316 lpqK7Order9Cert0316_semantic_valid) s

theorem lpqK7Order9Cert0316_real_primal_bound (x : Fin lpqK7Order9Cert0316.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0316 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0316 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0316 lpqK7Order9Cert0316_valid x h

def lpqK7Order9Cert0317 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 857,
  edges := [(0, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 1, 5, 5, 2, 2, 3, 3, 4, 0, 3, 1, 1, 2, 2, 1, 1, 1, 3, 0, 4, 4, 1, 1, 2, 2, 5, 1, 4, 0, 2, 3, 3, 2, 2, 5, 1, 4, 2, 0, 3, 3, 2, 2, 2, 2, 1, 3, 3, 0, 2, 1, 1, 2, 2, 1, 3, 3, 2, 0, 1, 1, 3, 1, 2, 2, 2, 1, 1, 0, 2, 3, 1, 2, 2, 2, 1, 1, 2, 0],
  parents := [0, 7, 0, 1, 1, 2, 2, 5, 5, 2, 1, 5, 1, 1, 7, 7, 1, 1, 2, 7, 2, 1, 1, 2, 2, 5, 5, 2, 3, 5, 3, 1, 7, 7, 1, 1, 2, 4, 5, 1, 4, 7, 7, 1, 1, 2, 7, 5, 1, 1, 5, 2, 5, 5, 2, 7, 6, 1, 1, 2, 6, 6, 6, 2, 7, 5, 1, 1, 7, 7, 7, 1, 2, 8, 5, 1, 1, 8, 8, 1, 8],
  demands := [(0, 1), (2, 3), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(253, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0317_valid : lpqSparseCertificateCheck lpqK7Order9Cert0317 = true := by
  decide +kernel

theorem lpqK7Order9Cert0317_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0317 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0317_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0317.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0317 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0317 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0317 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0317 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0317 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0317 lpqK7Order9Cert0317_semantic_valid) s

theorem lpqK7Order9Cert0317_real_primal_bound (x : Fin lpqK7Order9Cert0317.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0317 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0317 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0317 lpqK7Order9Cert0317_valid x h

def lpqK7Order9Cert0318 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 858,
  edges := [(0, 2), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 3, 3, 2, 2, 3, 3, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 2, 3, 1, 2, 0, 2, 3, 3, 2, 2, 3, 1, 2, 2, 0, 3, 3, 2, 2, 2, 2, 1, 3, 3, 0, 2, 1, 1, 2, 2, 1, 3, 3, 2, 0, 1, 1, 3, 1, 2, 2, 2, 1, 1, 0, 2, 3, 1, 2, 2, 2, 1, 1, 2, 0],
  parents := [0, 2, 0, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 1, 1, 2, 3, 1, 3, 1, 2, 2, 1, 1, 2, 4, 1, 1, 4, 2, 2, 1, 1, 2, 2, 5, 1, 1, 5, 2, 5, 5, 2, 2, 6, 1, 1, 2, 6, 6, 6, 2, 7, 1, 1, 1, 7, 7, 7, 1, 2, 8, 1, 1, 1, 8, 8, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0318_valid : lpqSparseCertificateCheck lpqK7Order9Cert0318 = true := by
  decide +kernel

theorem lpqK7Order9Cert0318_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0318 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0318_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0318.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0318 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0318 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0318 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0318 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0318 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0318 lpqK7Order9Cert0318_semantic_valid) s

theorem lpqK7Order9Cert0318_real_primal_bound (x : Fin lpqK7Order9Cert0318.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0318 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0318 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0318 lpqK7Order9Cert0318_valid x h

def lpqK7Order9Cert0319 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 862,
  edges := [(0, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 3, 3, 4, 4, 2, 2, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 3, 3, 1, 1, 4, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 0, 7, 7, 1, 1, 2, 2, 2, 1, 7, 7, 7, 1, 1, 1, 1, 2, 7, 2, 7, 7, 1, 1, 2, 2, 2, 7, 7, 3, 7, 1, 1, 3, 3, 2, 7, 7, 7, 4, 1, 1, 4, 4, 2, 5, 7, 7, 7, 5, 1, 1, 1, 2, 6, 7, 7, 7, 1, 6, 1, 1, 2, 7, 7, 7, 7, 1, 1, 7, 1, 2, 8, 8, 8, 8, 1, 1, 1, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0319_valid : lpqSparseCertificateCheck lpqK7Order9Cert0319 = true := by
  decide +kernel

theorem lpqK7Order9Cert0319_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0319 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0319_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0319.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0319 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0319 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0319 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0319 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0319 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0319 lpqK7Order9Cert0319_semantic_valid) s

theorem lpqK7Order9Cert0319_real_primal_bound (x : Fin lpqK7Order9Cert0319.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0319 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0319 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0319 lpqK7Order9Cert0319_valid x h

def lpqK7Order9Cert0320 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 864,
  edges := [(0, 1), (0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 2, 3, 3, 1, 1, 1, 0, 1, 3, 3, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 1, 2, 3, 2, 0, 2, 3, 3, 1, 1, 2, 3, 2, 2, 0, 3, 3, 1, 1, 3, 2, 1, 3, 3, 0, 2, 2, 2, 3, 2, 1, 3, 3, 2, 0, 2, 2, 1, 2, 1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 0, 1, 7, 7, 2, 2, 0, 0, 1, 1, 1, 7, 7, 2, 2, 0, 0, 1, 2, 2, 7, 7, 2, 2, 2, 2, 7, 0, 7, 3, 7, 2, 2, 3, 3, 7, 0, 7, 7, 4, 2, 2, 4, 4, 1, 2, 5, 7, 7, 5, 2, 2, 2, 1, 2, 6, 7, 7, 2, 6, 2, 2, 7, 0, 7, 7, 7, 2, 2, 7, 0, 8, 0, 8, 8, 8, 2, 2, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0320_valid : lpqSparseCertificateCheck lpqK7Order9Cert0320 = true := by
  decide +kernel

theorem lpqK7Order9Cert0320_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0320 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0320_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0320.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0320 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0320 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0320 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0320 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0320 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0320 lpqK7Order9Cert0320_semantic_valid) s

theorem lpqK7Order9Cert0320_real_primal_bound (x : Fin lpqK7Order9Cert0320.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0320 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0320 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0320 lpqK7Order9Cert0320_valid x h

def lpqK7Order9Cert0321 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 866,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 2, 3, 3, 2, 1, 3, 0, 3, 3, 3, 2, 2, 1, 2, 4, 3, 0, 4, 2, 3, 1, 2, 3, 2, 3, 4, 0, 2, 1, 3, 2, 1, 2, 3, 2, 2, 0, 1, 1, 2, 1, 3, 2, 3, 1, 1, 0, 2, 1, 2, 3, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 3, 1, 1, 2, 2, 1, 0],
  parents := [0, 7, 6, 8, 8, 3, 4, 8, 0, 8, 1, 6, 5, 5, 7, 7, 1, 7, 8, 7, 2, 5, 6, 4, 2, 6, 4, 8, 7, 6, 3, 5, 3, 4, 5, 3, 8, 7, 6, 5, 4, 4, 4, 5, 4, 8, 7, 6, 5, 5, 5, 4, 5, 3, 8, 7, 6, 5, 6, 4, 6, 6, 4, 8, 7, 6, 5, 5, 7, 7, 7, 7, 8, 7, 6, 8, 8, 3, 4, 8, 8],
  demands := [(0, 2), (2, 3)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0321_valid : lpqSparseCertificateCheck lpqK7Order9Cert0321 = true := by
  decide +kernel

theorem lpqK7Order9Cert0321_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0321 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0321_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0321.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0321 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0321 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0321 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0321 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0321 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0321 lpqK7Order9Cert0321_semantic_valid) s

theorem lpqK7Order9Cert0321_real_primal_bound (x : Fin lpqK7Order9Cert0321.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0321 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0321 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0321 lpqK7Order9Cert0321_valid x h

def lpqK7Order9Cert0322 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 867,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 4, 3, 3, 2, 1, 3, 0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 2, 3, 2, 0, 2, 1, 3, 2, 1, 4, 3, 2, 2, 0, 1, 1, 2, 3, 3, 2, 3, 1, 1, 0, 2, 1, 2, 3, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 1, 1, 3, 2, 2, 1, 0],
  parents := [0, 7, 8, 8, 6, 3, 2, 8, 0, 8, 1, 6, 5, 5, 7, 7, 1, 7, 8, 7, 2, 8, 6, 4, 2, 6, 2, 8, 7, 8, 3, 5, 3, 4, 5, 3, 8, 7, 6, 5, 4, 4, 4, 5, 3, 8, 7, 8, 5, 5, 5, 4, 5, 3, 8, 7, 6, 8, 6, 4, 6, 6, 2, 8, 7, 6, 5, 5, 7, 7, 7, 7, 8, 7, 8, 8, 6, 3, 2, 8, 8],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0322_valid : lpqSparseCertificateCheck lpqK7Order9Cert0322 = true := by
  decide +kernel

theorem lpqK7Order9Cert0322_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0322 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0322_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0322.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0322 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0322 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0322 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0322 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0322 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0322 lpqK7Order9Cert0322_semantic_valid) s

theorem lpqK7Order9Cert0322_real_primal_bound (x : Fin lpqK7Order9Cert0322.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0322 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0322 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0322 lpqK7Order9Cert0322_valid x h

def lpqK7Order9Cert0323 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 868,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 2, 2, 3, 3, 4, 1, 5, 0, 3, 3, 3, 2, 2, 1, 4, 2, 3, 0, 2, 2, 3, 1, 2, 1, 2, 3, 2, 0, 2, 1, 3, 2, 1, 2, 3, 2, 2, 0, 1, 1, 2, 1, 3, 2, 3, 1, 1, 0, 2, 1, 2, 3, 2, 1, 3, 1, 2, 0, 1, 2, 4, 1, 2, 2, 2, 1, 1, 0, 3, 1, 4, 1, 1, 1, 2, 2, 3, 0],
  parents := [0, 7, 8, 8, 8, 3, 2, 6, 0, 8, 1, 6, 5, 5, 7, 7, 1, 3, 8, 7, 2, 8, 6, 4, 2, 6, 2, 8, 7, 8, 3, 5, 3, 4, 5, 3, 8, 7, 6, 5, 4, 4, 4, 5, 4, 8, 7, 8, 5, 5, 5, 4, 5, 3, 8, 7, 6, 8, 6, 4, 6, 6, 2, 8, 7, 6, 5, 5, 7, 7, 7, 3, 8, 7, 8, 8, 8, 3, 2, 6, 8],
  demands := [(0, 7), (1, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0323_valid : lpqSparseCertificateCheck lpqK7Order9Cert0323 = true := by
  decide +kernel

theorem lpqK7Order9Cert0323_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0323 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0323_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0323.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0323 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0323 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0323 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0323 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0323 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0323 lpqK7Order9Cert0323_semantic_valid) s

theorem lpqK7Order9Cert0323_real_primal_bound (x : Fin lpqK7Order9Cert0323.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0323 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0323 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0323 lpqK7Order9Cert0323_valid x h

def lpqK7Order9Cert0324 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 869,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (4, 8), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 2, 3, 3, 2, 1, 3, 0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 2, 3, 2, 0, 2, 1, 3, 2, 1, 2, 3, 2, 2, 0, 1, 1, 2, 1, 3, 2, 3, 1, 1, 0, 2, 1, 2, 3, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 2, 1, 0],
  parents := [0, 7, 8, 8, 8, 3, 2, 8, 0, 8, 1, 6, 5, 5, 7, 7, 1, 7, 8, 7, 2, 8, 6, 4, 2, 6, 2, 8, 7, 8, 3, 5, 3, 4, 5, 3, 8, 7, 6, 5, 4, 4, 4, 5, 4, 8, 7, 8, 5, 5, 5, 4, 5, 3, 8, 7, 6, 8, 6, 4, 6, 6, 2, 8, 7, 6, 5, 5, 7, 7, 7, 7, 8, 7, 8, 8, 8, 3, 2, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0324_valid : lpqSparseCertificateCheck lpqK7Order9Cert0324 = true := by
  decide +kernel

theorem lpqK7Order9Cert0324_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0324 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0324_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0324.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0324 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0324 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0324 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0324 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0324 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0324 lpqK7Order9Cert0324_semantic_valid) s

theorem lpqK7Order9Cert0324_real_primal_bound (x : Fin lpqK7Order9Cert0324.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0324 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0324 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0324 lpqK7Order9Cert0324_valid x h

def lpqK7Order9Cert0325 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 875,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 2, 3, 1, 4, 0, 3, 2, 3, 2, 2, 1, 3, 3, 3, 0, 3, 2, 3, 1, 2, 2, 2, 2, 3, 0, 3, 2, 2, 1, 1, 3, 3, 2, 3, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 1, 2, 1, 2, 0, 1, 1, 3, 1, 2, 1, 2, 1, 1, 0, 2, 1, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 7, 6, 8, 5, 8, 8, 3, 0, 8, 1, 6, 7, 5, 7, 7, 1, 3, 8, 7, 2, 7, 6, 4, 2, 6, 6, 8, 7, 6, 3, 5, 7, 7, 3, 3, 8, 7, 6, 7, 4, 4, 4, 5, 5, 8, 7, 6, 7, 5, 5, 4, 5, 5, 8, 7, 6, 7, 6, 4, 6, 6, 6, 8, 7, 6, 7, 5, 7, 7, 7, 3, 8, 7, 6, 8, 5, 8, 8, 3, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0325_valid : lpqSparseCertificateCheck lpqK7Order9Cert0325 = true := by
  decide +kernel

theorem lpqK7Order9Cert0325_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0325 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0325_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0325.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0325 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0325 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0325 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0325 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0325 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0325 lpqK7Order9Cert0325_semantic_valid) s

theorem lpqK7Order9Cert0325_real_primal_bound (x : Fin lpqK7Order9Cert0325.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0325 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0325 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0325 lpqK7Order9Cert0325_valid x h

def lpqK7Order9Cert0326 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 876,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 3, 2, 4, 1, 3, 3, 5, 0, 3, 2, 3, 1, 4, 2, 2, 2, 3, 0, 3, 2, 2, 1, 1, 1, 3, 2, 3, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 4, 1, 2, 1, 2, 0, 3, 1, 1, 1, 4, 1, 2, 1, 3, 0, 2, 2, 3, 2, 1, 2, 1, 1, 2, 0, 2, 3, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 5, 6, 4, 6, 7, 0, 2, 2, 6, 1, 7, 5, 3, 1, 4, 5, 5, 6, 5, 2, 4, 6, 7, 2, 2, 2, 6, 5, 6, 3, 3, 3, 4, 4, 4, 6, 5, 6, 4, 4, 3, 4, 4, 4, 6, 5, 7, 5, 3, 5, 4, 5, 5, 6, 5, 6, 4, 6, 7, 6, 2, 2, 6, 5, 7, 4, 7, 7, 2, 7, 2, 6, 5, 8, 4, 8, 8, 2, 2, 8],
  demands := [(0, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0326_valid : lpqSparseCertificateCheck lpqK7Order9Cert0326 = true := by
  decide +kernel

theorem lpqK7Order9Cert0326_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0326 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0326_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0326.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0326 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0326 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0326 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0326 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0326 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0326 lpqK7Order9Cert0326_semantic_valid) s

theorem lpqK7Order9Cert0326_real_primal_bound (x : Fin lpqK7Order9Cert0326.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0326 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0326 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0326 lpqK7Order9Cert0326_valid x h

def lpqK7Order9Cert0327 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 877,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 3, 3, 3, 0, 3, 2, 3, 1, 2, 2, 2, 2, 3, 0, 3, 2, 2, 1, 1, 1, 3, 2, 3, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 3, 2, 1, 2, 1, 1, 2, 0, 2, 3, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 5, 6, 4, 6, 6, 0, 2, 2, 6, 1, 6, 5, 3, 1, 5, 5, 5, 6, 5, 2, 4, 6, 6, 2, 2, 2, 6, 5, 6, 3, 3, 3, 4, 4, 4, 6, 5, 6, 4, 4, 3, 4, 4, 4, 6, 5, 6, 5, 3, 5, 5, 5, 5, 6, 5, 6, 4, 6, 6, 6, 2, 2, 6, 5, 7, 4, 7, 7, 2, 7, 2, 6, 5, 8, 4, 8, 8, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0327_valid : lpqSparseCertificateCheck lpqK7Order9Cert0327 = true := by
  decide +kernel

theorem lpqK7Order9Cert0327_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0327 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0327_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0327.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0327 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0327 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0327 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0327 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0327 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0327 lpqK7Order9Cert0327_semantic_valid) s

theorem lpqK7Order9Cert0327_real_primal_bound (x : Fin lpqK7Order9Cert0327.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0327 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0327 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0327 lpqK7Order9Cert0327_valid x h

def lpqK7Order9Cert0328 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 882,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 3, 3, 3, 0, 3, 2, 3, 1, 2, 4, 4, 2, 3, 0, 3, 2, 2, 1, 1, 1, 3, 2, 3, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 1, 3, 3, 1, 2, 1, 2, 1, 1, 0, 2, 2, 3, 4, 1, 2, 1, 3, 2, 0, 2, 3, 4, 1, 2, 1, 3, 2, 2, 0],
  parents := [0, 5, 6, 4, 6, 6, 0, 2, 2, 6, 1, 6, 5, 3, 1, 5, 4, 4, 6, 5, 2, 4, 6, 6, 2, 2, 2, 6, 5, 6, 3, 3, 3, 4, 4, 4, 6, 5, 6, 4, 4, 3, 4, 4, 4, 6, 5, 6, 5, 3, 5, 5, 4, 4, 6, 5, 6, 4, 6, 6, 6, 2, 2, 6, 5, 7, 4, 7, 6, 2, 7, 2, 6, 5, 8, 4, 8, 6, 2, 2, 8],
  demands := [(1, 7), (1, 8)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0328_valid : lpqSparseCertificateCheck lpqK7Order9Cert0328 = true := by
  decide +kernel

theorem lpqK7Order9Cert0328_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0328 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0328_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0328.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0328 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0328 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0328 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0328 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0328 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0328 lpqK7Order9Cert0328_semantic_valid) s

theorem lpqK7Order9Cert0328_real_primal_bound (x : Fin lpqK7Order9Cert0328.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0328 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0328 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0328 lpqK7Order9Cert0328_valid x h

def lpqK7Order9Cert0329 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 883,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 1, 3, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 1, 1, 1, 3, 3, 1, 3, 1, 1, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 4, 4, 0, 3, 3, 2, 2, 4, 1, 7, 5, 3, 1, 1, 1, 1, 4, 7, 2, 4, 2, 3, 3, 2, 2, 4, 5, 4, 3, 3, 3, 3, 2, 2, 4, 7, 4, 4, 4, 3, 3, 2, 2, 4, 5, 7, 5, 3, 5, 1, 1, 1, 4, 6, 7, 6, 3, 1, 6, 1, 1, 4, 7, 7, 5, 2, 1, 1, 7, 1, 4, 8, 8, 5, 2, 1, 1, 1, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0329_valid : lpqSparseCertificateCheck lpqK7Order9Cert0329 = true := by
  decide +kernel

theorem lpqK7Order9Cert0329_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0329 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0329_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0329.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0329 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0329 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0329 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0329 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0329 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0329 lpqK7Order9Cert0329_semantic_valid) s

theorem lpqK7Order9Cert0329_real_primal_bound (x : Fin lpqK7Order9Cert0329.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0329 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0329 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0329 lpqK7Order9Cert0329_valid x h

def lpqK7Order9Cert0330 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 884,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 4, 4, 0, 2, 2, 1, 1, 4, 1, 4, 4, 1, 2, 2, 1, 1, 4, 4, 2, 4, 2, 2, 2, 1, 1, 4, 4, 4, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 2, 2, 1, 1, 4, 4, 5, 5, 2, 5, 2, 3, 3, 4, 4, 6, 6, 2, 2, 6, 3, 3, 4, 7, 4, 7, 1, 3, 3, 7, 1, 4, 8, 4, 8, 1, 3, 3, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0330_valid : lpqSparseCertificateCheck lpqK7Order9Cert0330 = true := by
  decide +kernel

theorem lpqK7Order9Cert0330_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0330 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0330_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0330.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0330 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0330 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0330 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0330 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0330 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0330 lpqK7Order9Cert0330_semantic_valid) s

theorem lpqK7Order9Cert0330_real_primal_bound (x : Fin lpqK7Order9Cert0330.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0330 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0330 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0330 lpqK7Order9Cert0330_valid x h

def lpqK7Order9Cert0331 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 888,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 4, 2, 1, 3, 3, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 4, 1, 2, 1, 0, 2, 3, 1, 1, 2, 1, 2, 1, 2, 0, 1, 3, 3, 1, 2, 1, 2, 3, 1, 0, 2, 2, 3, 2, 1, 2, 1, 3, 2, 0, 2, 3, 2, 1, 2, 1, 3, 2, 2, 0],
  parents := [0, 5, 6, 2, 3, 6, 0, 2, 2, 6, 1, 3, 4, 1, 1, 5, 4, 4, 6, 4, 2, 2, 3, 3, 2, 2, 2, 6, 4, 3, 3, 3, 3, 2, 2, 2, 6, 4, 3, 4, 4, 1, 5, 4, 4, 6, 5, 3, 5, 1, 5, 5, 4, 4, 6, 5, 6, 2, 3, 6, 6, 2, 2, 6, 4, 7, 2, 7, 3, 2, 7, 2, 6, 4, 8, 2, 8, 3, 2, 2, 8],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0331_valid : lpqSparseCertificateCheck lpqK7Order9Cert0331 = true := by
  decide +kernel

theorem lpqK7Order9Cert0331_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0331 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0331_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0331.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0331 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0331 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0331 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0331 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0331 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0331 lpqK7Order9Cert0331_semantic_valid) s

theorem lpqK7Order9Cert0331_real_primal_bound (x : Fin lpqK7Order9Cert0331.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0331 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0331 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0331 lpqK7Order9Cert0331_valid x h

def lpqK7Order9Cert0332 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 889,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 3, 3, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 1, 3, 3, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 3, 2, 1, 2, 3, 1, 2, 0, 2, 3, 2, 1, 2, 3, 1, 2, 2, 0],
  parents := [0, 4, 6, 2, 6, 6, 0, 2, 2, 6, 1, 3, 4, 1, 1, 4, 5, 5, 6, 4, 2, 2, 3, 3, 2, 2, 2, 6, 4, 3, 3, 3, 3, 2, 2, 2, 6, 4, 3, 4, 4, 1, 4, 5, 5, 6, 5, 3, 5, 1, 5, 5, 5, 5, 6, 4, 6, 2, 6, 6, 6, 2, 2, 6, 5, 7, 2, 3, 7, 2, 7, 2, 6, 5, 8, 2, 3, 8, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0332_valid : lpqSparseCertificateCheck lpqK7Order9Cert0332 = true := by
  decide +kernel

theorem lpqK7Order9Cert0332_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0332 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0332_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0332.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0332 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0332 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0332 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0332 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0332 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0332 lpqK7Order9Cert0332_semantic_valid) s

theorem lpqK7Order9Cert0332_real_primal_bound (x : Fin lpqK7Order9Cert0332.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0332 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0332 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0332 lpqK7Order9Cert0332_valid x h

def lpqK7Order9Cert0333 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 895,
  edges := [(0, 2), (1, 2), (1, 7), (1, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 5, 5, 4, 4, 3, 3, 2, 0, 1, 3, 3, 2, 2, 1, 1, 1, 1, 0, 4, 4, 3, 3, 2, 2, 5, 3, 4, 0, 2, 1, 1, 2, 2, 5, 3, 4, 2, 0, 1, 1, 2, 2, 4, 2, 3, 1, 1, 0, 2, 1, 1, 4, 2, 3, 1, 1, 2, 0, 1, 1, 3, 1, 2, 2, 2, 1, 1, 0, 2, 3, 1, 2, 2, 2, 1, 1, 2, 0],
  parents := [0, 2, 0, 5, 5, 7, 7, 1, 1, 2, 1, 1, 5, 5, 7, 7, 1, 1, 2, 2, 2, 5, 5, 7, 7, 1, 1, 2, 7, 1, 3, 5, 3, 3, 5, 5, 2, 7, 1, 5, 4, 4, 4, 5, 5, 2, 7, 1, 5, 5, 5, 3, 5, 5, 2, 7, 1, 6, 6, 3, 6, 6, 6, 2, 7, 1, 5, 5, 7, 7, 7, 1, 2, 8, 1, 5, 5, 8, 8, 1, 8],
  demands := [(0, 5), (0, 6), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(253, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0333_valid : lpqSparseCertificateCheck lpqK7Order9Cert0333 = true := by
  decide +kernel

theorem lpqK7Order9Cert0333_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0333 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0333_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0333.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0333 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0333 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0333 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0333 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0333 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0333 lpqK7Order9Cert0333_semantic_valid) s

theorem lpqK7Order9Cert0333_real_primal_bound (x : Fin lpqK7Order9Cert0333.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0333 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0333 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0333 lpqK7Order9Cert0333_valid x h

def lpqK7Order9Cert0334 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 896,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 1, 3, 3, 3, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 3, 1, 1, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 4, 4, 0, 3, 3, 2, 2, 4, 1, 7, 5, 3, 1, 1, 1, 1, 4, 7, 2, 4, 2, 3, 3, 2, 2, 4, 5, 4, 3, 3, 3, 3, 3, 3, 4, 7, 4, 4, 4, 3, 3, 2, 2, 4, 5, 7, 5, 3, 5, 1, 1, 1, 4, 6, 7, 6, 3, 1, 6, 1, 1, 4, 7, 7, 7, 2, 1, 1, 7, 1, 4, 8, 8, 8, 2, 1, 1, 1, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0334_valid : lpqSparseCertificateCheck lpqK7Order9Cert0334 = true := by
  decide +kernel

theorem lpqK7Order9Cert0334_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0334 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0334_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0334.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0334 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0334 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0334 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0334 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0334 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0334 lpqK7Order9Cert0334_semantic_valid) s

theorem lpqK7Order9Cert0334_real_primal_bound (x : Fin lpqK7Order9Cert0334.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0334 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0334 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0334 lpqK7Order9Cert0334_valid x h

def lpqK7Order9Cert0335 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 900,
  edges := [(0, 2), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 1, 3, 3, 3, 3, 2, 2, 2, 0, 1, 3, 3, 1, 1, 2, 2, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 2, 0, 7, 7, 1, 1, 2, 2, 2, 1, 1, 7, 7, 1, 1, 2, 2, 2, 2, 2, 7, 7, 1, 1, 2, 2, 2, 2, 7, 3, 7, 7, 7, 3, 3, 2, 2, 7, 7, 4, 7, 7, 4, 4, 2, 5, 1, 7, 7, 5, 1, 5, 5, 2, 6, 1, 7, 7, 1, 6, 6, 6, 2, 2, 7, 7, 7, 7, 7, 7, 2, 2, 2, 8, 8, 8, 8, 8, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0335_valid : lpqSparseCertificateCheck lpqK7Order9Cert0335 = true := by
  decide +kernel

theorem lpqK7Order9Cert0335_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0335 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0335_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0335.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0335 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0335 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0335 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0335 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0335 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0335 lpqK7Order9Cert0335_semantic_valid) s

theorem lpqK7Order9Cert0335_real_primal_bound (x : Fin lpqK7Order9Cert0335.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0335 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0335 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0335 lpqK7Order9Cert0335_valid x h

end Erdos23
