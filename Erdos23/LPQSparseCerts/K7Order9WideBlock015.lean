module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0720 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1872,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 4, 3, 2, 2, 1, 1, 2, 0, 3, 2, 1, 2, 2, 1, 1, 3, 3, 0, 1, 2, 1, 1, 2, 2, 4, 2, 1, 0, 1, 2, 2, 3, 3, 3, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 1, 1, 2, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 1, 1, 2, 3, 2, 1, 1, 2, 0],
  parents := [0, 7, 5, 4, 1, 7, 7, 0, 0, 7, 1, 3, 4, 1, 4, 4, 1, 1, 7, 4, 2, 2, 3, 2, 2, 5, 5, 7, 4, 3, 3, 3, 2, 2, 5, 5, 7, 4, 3, 4, 4, 4, 4, 1, 1, 7, 4, 5, 2, 5, 5, 2, 5, 5, 7, 4, 6, 2, 6, 2, 6, 6, 6, 7, 7, 5, 4, 1, 7, 7, 7, 0, 8, 8, 5, 4, 1, 8, 8, 0, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0720_valid : lpqSparseCertificateCheck lpqK7Order9Cert0720 = true := by
  decide +kernel

theorem lpqK7Order9Cert0720_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0720 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0720_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0720.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0720 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0720 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0720 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0720 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0720 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0720 lpqK7Order9Cert0720_semantic_valid) s

theorem lpqK7Order9Cert0720_real_primal_bound (x : Fin lpqK7Order9Cert0720.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0720 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0720 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0720 lpqK7Order9Cert0720_valid x h

def lpqK7Order9Cert0721 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1873,
  edges := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 1, 1, 2, 2, 2, 4, 0, 1, 1, 3, 3, 2, 2, 2, 3, 1, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 2, 6, 6, 0, 0, 4, 4, 4, 4, 1, 1, 1, 6, 6, 2, 2, 2, 4, 2, 2, 1, 6, 6, 2, 2, 2, 4, 3, 1, 3, 6, 6, 3, 3, 3, 4, 2, 6, 6, 4, 0, 4, 4, 4, 5, 2, 6, 6, 0, 5, 5, 5, 5, 4, 2, 6, 6, 6, 6, 6, 2, 2, 4, 2, 7, 7, 7, 7, 2, 7, 2, 4, 2, 8, 8, 8, 8, 2, 2, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0721_valid : lpqSparseCertificateCheck lpqK7Order9Cert0721 = true := by
  decide +kernel

theorem lpqK7Order9Cert0721_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0721 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0721_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0721.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0721 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0721 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0721 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0721 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0721 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0721 lpqK7Order9Cert0721_semantic_valid) s

theorem lpqK7Order9Cert0721_real_primal_bound (x : Fin lpqK7Order9Cert0721.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0721 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0721 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0721 lpqK7Order9Cert0721_valid x h

def lpqK7Order9Cert0722 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1878,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 2, 2, 1, 1, 2, 0, 2, 1, 3, 2, 2, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 3, 1, 1, 0, 2, 1, 1, 2, 2, 1, 3, 1, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 3, 3, 2, 2, 2, 1, 1, 2, 0, 3, 3, 1, 1, 1, 2, 2, 3, 3, 0, 2, 1, 1, 1, 2, 2, 3, 3, 2, 0],
  parents := [0, 7, 4, 2, 0, 4, 4, 0, 0, 7, 1, 3, 1, 2, 3, 3, 1, 1, 4, 3, 2, 2, 2, 3, 3, 2, 2, 7, 3, 3, 3, 2, 3, 3, 1, 1, 4, 7, 4, 2, 4, 4, 4, 0, 0, 4, 3, 3, 5, 5, 5, 3, 1, 1, 4, 3, 3, 6, 6, 3, 6, 1, 1, 7, 7, 7, 1, 0, 4, 4, 7, 0, 8, 8, 8, 1, 0, 4, 4, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0722_valid : lpqSparseCertificateCheck lpqK7Order9Cert0722 = true := by
  decide +kernel

theorem lpqK7Order9Cert0722_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0722 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0722_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0722.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0722 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0722 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0722 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0722 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0722 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0722 lpqK7Order9Cert0722_semantic_valid) s

theorem lpqK7Order9Cert0722_real_primal_bound (x : Fin lpqK7Order9Cert0722.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0722 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0722 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0722 lpqK7Order9Cert0722_valid x h

def lpqK7Order9Cert0723 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1879,
  edges := [(0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 8), (3, 4), (3, 6), (3, 7), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 2, 3, 1, 1, 2, 0, 2, 2, 3, 2, 1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 3, 1, 2, 2, 2, 0, 1, 2, 1, 1, 3, 3, 3, 1, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 3, 1, 1, 1, 2, 1, 0, 2, 2, 1, 1, 3, 1, 2, 1, 2, 0, 2, 1, 1, 1, 3, 2, 1, 2, 2, 0],
  parents := [0, 7, 8, 7, 3, 7, 1, 0, 0, 7, 1, 6, 6, 2, 6, 1, 1, 1, 8, 6, 2, 4, 2, 4, 2, 3, 2, 7, 6, 4, 3, 3, 4, 3, 3, 2, 8, 6, 4, 4, 4, 4, 2, 3, 2, 7, 6, 4, 4, 5, 5, 5, 5, 5, 7, 6, 6, 6, 2, 6, 6, 1, 1, 7, 7, 8, 7, 3, 7, 1, 7, 0, 8, 8, 8, 7, 2, 8, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0723_valid : lpqSparseCertificateCheck lpqK7Order9Cert0723 = true := by
  decide +kernel

theorem lpqK7Order9Cert0723_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0723 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0723_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0723.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0723 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0723 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0723 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0723 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0723 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0723 lpqK7Order9Cert0723_semantic_valid) s

theorem lpqK7Order9Cert0723_real_primal_bound (x : Fin lpqK7Order9Cert0723.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0723 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0723 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0723 lpqK7Order9Cert0723_valid x h

def lpqK7Order9Cert0724 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1880,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 2, 2, 1, 1, 2, 0, 2, 1, 1, 2, 2, 3, 3, 2, 2, 0, 1, 1, 2, 2, 1, 1, 3, 1, 1, 0, 2, 1, 1, 2, 2, 1, 1, 1, 2, 0, 3, 3, 2, 2, 2, 2, 2, 1, 3, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 1, 3, 1, 2, 2, 1, 1, 0, 2, 1, 3, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 4, 4, 1, 0, 7, 7, 0, 0, 4, 1, 3, 1, 1, 3, 3, 2, 2, 4, 3, 2, 2, 2, 3, 3, 2, 2, 4, 3, 3, 3, 1, 3, 3, 2, 2, 4, 4, 4, 1, 4, 7, 7, 0, 0, 7, 3, 3, 5, 1, 5, 3, 5, 5, 7, 3, 3, 6, 1, 3, 6, 6, 6, 7, 4, 7, 2, 0, 7, 7, 7, 0, 8, 4, 8, 2, 0, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0724_valid : lpqSparseCertificateCheck lpqK7Order9Cert0724 = true := by
  decide +kernel

theorem lpqK7Order9Cert0724_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0724 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0724_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0724.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0724 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0724 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0724 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0724 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0724 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0724 lpqK7Order9Cert0724_semantic_valid) s

theorem lpqK7Order9Cert0724_real_primal_bound (x : Fin lpqK7Order9Cert0724.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0724 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0724 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0724 lpqK7Order9Cert0724_valid x h

def lpqK7Order9Cert0725 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1881,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 2, 2, 1, 1, 2, 0, 2, 1, 3, 2, 2, 1, 1, 2, 2, 0, 1, 1, 2, 2, 3, 3, 3, 1, 1, 0, 2, 1, 1, 2, 2, 1, 3, 1, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0, 1, 1, 1, 1, 3, 2, 2, 1, 1, 0, 2, 1, 1, 3, 2, 2, 1, 1, 2, 0],
  parents := [0, 7, 4, 2, 0, 4, 4, 0, 0, 7, 1, 3, 1, 2, 3, 3, 1, 1, 4, 3, 2, 2, 2, 3, 3, 1, 1, 7, 3, 3, 3, 2, 3, 3, 1, 1, 4, 7, 4, 2, 4, 4, 4, 0, 0, 4, 3, 3, 5, 5, 5, 3, 5, 5, 4, 3, 3, 6, 6, 3, 6, 6, 6, 7, 7, 4, 1, 0, 7, 7, 7, 0, 8, 8, 4, 1, 0, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0725_valid : lpqSparseCertificateCheck lpqK7Order9Cert0725 = true := by
  decide +kernel

theorem lpqK7Order9Cert0725_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0725 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0725_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0725.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0725 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0725 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0725 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0725 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0725 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0725 lpqK7Order9Cert0725_semantic_valid) s

theorem lpqK7Order9Cert0725_real_primal_bound (x : Fin lpqK7Order9Cert0725.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0725 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0725 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0725 lpqK7Order9Cert0725_valid x h

def lpqK7Order9Cert0726 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1886,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 6, 6, 6, 2, 0, 0, 0, 7, 1, 5, 5, 5, 1, 2, 1, 1, 6, 5, 2, 5, 5, 2, 2, 1, 2, 6, 5, 5, 3, 5, 3, 3, 3, 1, 6, 5, 5, 5, 4, 4, 4, 4, 4, 7, 5, 5, 5, 5, 5, 2, 1, 1, 6, 7, 6, 6, 6, 2, 6, 0, 0, 7, 7, 6, 7, 7, 1, 0, 7, 0, 8, 8, 8, 6, 8, 1, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0726_valid : lpqSparseCertificateCheck lpqK7Order9Cert0726 = true := by
  decide +kernel

theorem lpqK7Order9Cert0726_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0726 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0726_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0726.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0726 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0726 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0726 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0726 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0726 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0726 lpqK7Order9Cert0726_semantic_valid) s

theorem lpqK7Order9Cert0726_real_primal_bound (x : Fin lpqK7Order9Cert0726.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0726 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0726 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0726 lpqK7Order9Cert0726_valid x h

def lpqK7Order9Cert0727 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1890,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 2, 1, 1, 2, 0, 2, 3, 1, 3, 2, 1, 1, 2, 2, 0, 1, 3, 3, 2, 1, 1, 3, 3, 1, 0, 2, 2, 1, 2, 2, 3, 1, 3, 2, 0, 2, 1, 2, 2, 1, 3, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 3, 3, 1, 1, 1, 2, 2, 2, 3, 0, 2, 1, 1, 1, 2, 2, 2, 3, 2, 0],
  parents := [0, 7, 7, 6, 6, 0, 5, 0, 0, 7, 1, 7, 6, 1, 6, 4, 1, 1, 7, 7, 2, 2, 6, 6, 3, 2, 2, 7, 7, 3, 3, 6, 6, 3, 2, 2, 7, 4, 7, 6, 4, 6, 4, 1, 1, 5, 7, 7, 6, 6, 5, 5, 0, 0, 5, 4, 3, 6, 6, 6, 6, 2, 2, 7, 7, 7, 2, 1, 0, 5, 7, 0, 8, 8, 8, 2, 1, 0, 5, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0727_valid : lpqSparseCertificateCheck lpqK7Order9Cert0727 = true := by
  decide +kernel

theorem lpqK7Order9Cert0727_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0727 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0727_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0727.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0727 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0727 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0727 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0727 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0727 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0727 lpqK7Order9Cert0727_semantic_valid) s

theorem lpqK7Order9Cert0727_real_primal_bound (x : Fin lpqK7Order9Cert0727.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0727 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0727 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0727 lpqK7Order9Cert0727_valid x h

def lpqK7Order9Cert0728 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1892,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 4), (2, 8), (3, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 2, 1, 2, 0, 2, 2, 3, 1, 3, 2, 1, 2, 2, 0, 2, 1, 3, 3, 2, 1, 2, 2, 2, 0, 1, 1, 1, 2, 3, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 1, 3, 1, 2, 0, 2, 1, 2, 1, 3, 3, 1, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 3, 2, 2, 2, 1, 0],
  parents := [0, 8, 8, 6, 3, 3, 0, 6, 0, 8, 1, 8, 5, 3, 1, 3, 5, 1, 8, 8, 2, 4, 2, 3, 3, 4, 2, 6, 5, 4, 3, 3, 3, 3, 4, 2, 8, 8, 4, 4, 4, 3, 3, 4, 2, 8, 5, 8, 5, 3, 5, 3, 5, 1, 6, 8, 8, 6, 3, 3, 6, 6, 0, 6, 5, 4, 4, 7, 7, 7, 7, 7, 8, 8, 8, 6, 2, 1, 0, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0728_valid : lpqSparseCertificateCheck lpqK7Order9Cert0728 = true := by
  decide +kernel

theorem lpqK7Order9Cert0728_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0728 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0728_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0728.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0728 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0728 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0728 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0728 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0728 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0728 lpqK7Order9Cert0728_semantic_valid) s

theorem lpqK7Order9Cert0728_real_primal_bound (x : Fin lpqK7Order9Cert0728.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0728 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0728 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0728 lpqK7Order9Cert0728_valid x h

def lpqK7Order9Cert0729 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1896,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 2, 1, 1, 2, 0, 2, 2, 3, 1, 2, 3, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 0, 1, 1, 2, 1, 3, 3, 3, 1, 1, 0, 2, 1, 2, 2, 3, 1, 3, 1, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 3, 1, 1, 2, 2, 1, 0, 2, 1, 1, 1, 3, 2, 2, 1, 2, 0],
  parents := [0, 8, 7, 7, 2, 3, 7, 0, 0, 8, 1, 8, 5, 3, 1, 5, 3, 1, 7, 8, 2, 4, 2, 3, 4, 2, 2, 7, 5, 4, 3, 3, 3, 4, 3, 2, 7, 8, 4, 4, 4, 3, 4, 2, 2, 8, 5, 8, 5, 3, 5, 5, 3, 1, 7, 5, 4, 4, 6, 6, 6, 6, 6, 7, 8, 7, 7, 2, 3, 7, 7, 0, 8, 8, 8, 7, 2, 1, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0729_valid : lpqSparseCertificateCheck lpqK7Order9Cert0729 = true := by
  decide +kernel

theorem lpqK7Order9Cert0729_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0729 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0729_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0729.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0729 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0729 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0729 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0729 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0729 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0729 lpqK7Order9Cert0729_semantic_valid) s

theorem lpqK7Order9Cert0729_real_primal_bound (x : Fin lpqK7Order9Cert0729.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0729 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0729 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0729 lpqK7Order9Cert0729_valid x h

end Erdos23
