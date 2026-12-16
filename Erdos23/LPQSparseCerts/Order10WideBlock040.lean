module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1920 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4797,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1920_valid : lpqSparseCertificateCheck lpqOrder10Cert1920 = true := by
  decide +kernel

theorem lpqOrder10Cert1920_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1920 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1920_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1920.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1920 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1920 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1920 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1920 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1920 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1920 lpqOrder10Cert1920_semantic_valid) s

theorem lpqOrder10Cert1920_real_primal_bound (x : Fin lpqOrder10Cert1920.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1920 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1920 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1920 lpqOrder10Cert1920_valid x h

def lpqOrder10Cert1921 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4798,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 6, 9, 9, 9, 9, 5, 1, 1, 2, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 7, 6, 7, 7, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1921_valid : lpqSparseCertificateCheck lpqOrder10Cert1921 = true := by
  decide +kernel

theorem lpqOrder10Cert1921_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1921 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1921_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1921.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1921 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1921 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1921 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1921 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1921 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1921 lpqOrder10Cert1921_semantic_valid) s

theorem lpqOrder10Cert1921_real_primal_bound (x : Fin lpqOrder10Cert1921.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1921 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1921 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1921 lpqOrder10Cert1921_valid x h

def lpqOrder10Cert1922 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4799,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1922_valid : lpqSparseCertificateCheck lpqOrder10Cert1922 = true := by
  decide +kernel

theorem lpqOrder10Cert1922_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1922 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1922_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1922.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1922 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1922 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1922 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1922 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1922 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1922 lpqOrder10Cert1922_semantic_valid) s

theorem lpqOrder10Cert1922_real_primal_bound (x : Fin lpqOrder10Cert1922.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1922 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1922 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1922 lpqOrder10Cert1922_valid x h

def lpqOrder10Cert1923 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4801,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1923_valid : lpqSparseCertificateCheck lpqOrder10Cert1923 = true := by
  decide +kernel

theorem lpqOrder10Cert1923_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1923 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1923_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1923.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1923 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1923 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1923 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1923 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1923 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1923 lpqOrder10Cert1923_semantic_valid) s

theorem lpqOrder10Cert1923_real_primal_bound (x : Fin lpqOrder10Cert1923.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1923 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1923 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1923 lpqOrder10Cert1923_valid x h

def lpqOrder10Cert1924 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4802,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1924_valid : lpqSparseCertificateCheck lpqOrder10Cert1924 = true := by
  decide +kernel

theorem lpqOrder10Cert1924_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1924 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1924_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1924.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1924 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1924 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1924 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1924 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1924 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1924 lpqOrder10Cert1924_semantic_valid) s

theorem lpqOrder10Cert1924_real_primal_bound (x : Fin lpqOrder10Cert1924.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1924 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1924 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1924 lpqOrder10Cert1924_valid x h

def lpqOrder10Cert1925 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4803,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1925_valid : lpqSparseCertificateCheck lpqOrder10Cert1925 = true := by
  decide +kernel

theorem lpqOrder10Cert1925_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1925 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1925_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1925.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1925 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1925 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1925 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1925 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1925 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1925 lpqOrder10Cert1925_semantic_valid) s

theorem lpqOrder10Cert1925_real_primal_bound (x : Fin lpqOrder10Cert1925.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1925 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1925 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1925 lpqOrder10Cert1925_valid x h

def lpqOrder10Cert1926 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4804,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 0, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 0, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1926_valid : lpqSparseCertificateCheck lpqOrder10Cert1926 = true := by
  decide +kernel

theorem lpqOrder10Cert1926_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1926 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1926_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1926.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1926 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1926 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1926 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1926 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1926 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1926 lpqOrder10Cert1926_semantic_valid) s

theorem lpqOrder10Cert1926_real_primal_bound (x : Fin lpqOrder10Cert1926.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1926 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1926 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1926 lpqOrder10Cert1926_valid x h

def lpqOrder10Cert1927 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4805,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 9, 9, 2, 2, 0, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 0, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1927_valid : lpqSparseCertificateCheck lpqOrder10Cert1927 = true := by
  decide +kernel

theorem lpqOrder10Cert1927_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1927 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1927_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1927.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1927 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1927 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1927 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1927 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1927 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1927 lpqOrder10Cert1927_semantic_valid) s

theorem lpqOrder10Cert1927_real_primal_bound (x : Fin lpqOrder10Cert1927.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1927 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1927 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1927 lpqOrder10Cert1927_valid x h

def lpqOrder10Cert1928 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4806,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1928_valid : lpqSparseCertificateCheck lpqOrder10Cert1928 = true := by
  decide +kernel

theorem lpqOrder10Cert1928_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1928 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1928_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1928.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1928 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1928 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1928 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1928 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1928 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1928 lpqOrder10Cert1928_semantic_valid) s

theorem lpqOrder10Cert1928_real_primal_bound (x : Fin lpqOrder10Cert1928.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1928 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1928 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1928 lpqOrder10Cert1928_valid x h

def lpqOrder10Cert1929 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4807,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 6, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1929_valid : lpqSparseCertificateCheck lpqOrder10Cert1929 = true := by
  decide +kernel

theorem lpqOrder10Cert1929_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1929 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1929_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1929.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1929 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1929 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1929 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1929 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1929 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1929 lpqOrder10Cert1929_semantic_valid) s

theorem lpqOrder10Cert1929_real_primal_bound (x : Fin lpqOrder10Cert1929.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1929 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1929 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1929 lpqOrder10Cert1929_valid x h

def lpqOrder10Cert1930 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4808,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 9, 9, 2, 0, 0, 2, 7, 7, 6, 3, 7, 8, 0, 3, 3, 0, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1930_valid : lpqSparseCertificateCheck lpqOrder10Cert1930 = true := by
  decide +kernel

theorem lpqOrder10Cert1930_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1930 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1930_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1930.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1930 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1930 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1930 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1930 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1930 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1930 lpqOrder10Cert1930_semantic_valid) s

theorem lpqOrder10Cert1930_real_primal_bound (x : Fin lpqOrder10Cert1930.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1930 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1930 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1930 lpqOrder10Cert1930_valid x h

def lpqOrder10Cert1931 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4809,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 7, 8, 2, 0, 0, 0, 7, 7, 6, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 6, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1931_valid : lpqSparseCertificateCheck lpqOrder10Cert1931 = true := by
  decide +kernel

theorem lpqOrder10Cert1931_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1931 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1931_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1931.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1931 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1931 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1931 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1931 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1931 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1931 lpqOrder10Cert1931_semantic_valid) s

theorem lpqOrder10Cert1931_real_primal_bound (x : Fin lpqOrder10Cert1931.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1931 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1931 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1931 lpqOrder10Cert1931_valid x h

def lpqOrder10Cert1932 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4810,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1932_valid : lpqSparseCertificateCheck lpqOrder10Cert1932 = true := by
  decide +kernel

theorem lpqOrder10Cert1932_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1932 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1932_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1932.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1932 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1932 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1932 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1932 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1932 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1932 lpqOrder10Cert1932_semantic_valid) s

theorem lpqOrder10Cert1932_real_primal_bound (x : Fin lpqOrder10Cert1932.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1932 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1932 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1932 lpqOrder10Cert1932_valid x h

def lpqOrder10Cert1933 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4811,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1933_valid : lpqSparseCertificateCheck lpqOrder10Cert1933 = true := by
  decide +kernel

theorem lpqOrder10Cert1933_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1933 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1933_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1933.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1933 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1933 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1933 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1933 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1933 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1933 lpqOrder10Cert1933_semantic_valid) s

theorem lpqOrder10Cert1933_real_primal_bound (x : Fin lpqOrder10Cert1933.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1933 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1933 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1933 lpqOrder10Cert1933_valid x h

def lpqOrder10Cert1934 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4813,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 0, 9, 6, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1934_valid : lpqSparseCertificateCheck lpqOrder10Cert1934 = true := by
  decide +kernel

theorem lpqOrder10Cert1934_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1934 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1934_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1934.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1934 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1934 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1934 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1934 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1934 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1934 lpqOrder10Cert1934_semantic_valid) s

theorem lpqOrder10Cert1934_real_primal_bound (x : Fin lpqOrder10Cert1934.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1934 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1934 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1934 lpqOrder10Cert1934_valid x h

def lpqOrder10Cert1935 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4814,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 1, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 7, 6, 7, 7, 8, 0, 7, 0, 1, 8, 6, 8, 8, 7, 8, 0, 0, 8, 2, 6, 9, 9, 7, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1935_valid : lpqSparseCertificateCheck lpqOrder10Cert1935 = true := by
  decide +kernel

theorem lpqOrder10Cert1935_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1935 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1935_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1935.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1935 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1935 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1935 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1935 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1935 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1935 lpqOrder10Cert1935_semantic_valid) s

theorem lpqOrder10Cert1935_real_primal_bound (x : Fin lpqOrder10Cert1935.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1935 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1935 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1935 lpqOrder10Cert1935_valid x h

def lpqOrder10Cert1936 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4815,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 0, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1936_valid : lpqSparseCertificateCheck lpqOrder10Cert1936 = true := by
  decide +kernel

theorem lpqOrder10Cert1936_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1936 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1936_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1936.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1936 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1936 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1936 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1936 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1936 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1936 lpqOrder10Cert1936_semantic_valid) s

theorem lpqOrder10Cert1936_real_primal_bound (x : Fin lpqOrder10Cert1936.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1936 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1936 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1936 lpqOrder10Cert1936_valid x h

def lpqOrder10Cert1937 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4816,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 0, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1937_valid : lpqSparseCertificateCheck lpqOrder10Cert1937 = true := by
  decide +kernel

theorem lpqOrder10Cert1937_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1937 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1937_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1937.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1937 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1937 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1937 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1937 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1937 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1937 lpqOrder10Cert1937_semantic_valid) s

theorem lpqOrder10Cert1937_real_primal_bound (x : Fin lpqOrder10Cert1937.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1937 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1937 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1937 lpqOrder10Cert1937_valid x h

def lpqOrder10Cert1938 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4817,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 7, 6, 7, 7, 8, 0, 7, 0, 1, 8, 6, 8, 8, 7, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1938_valid : lpqSparseCertificateCheck lpqOrder10Cert1938 = true := by
  decide +kernel

theorem lpqOrder10Cert1938_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1938 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1938_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1938.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1938 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1938 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1938 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1938 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1938 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1938 lpqOrder10Cert1938_semantic_valid) s

theorem lpqOrder10Cert1938_real_primal_bound (x : Fin lpqOrder10Cert1938.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1938 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1938 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1938 lpqOrder10Cert1938_valid x h

def lpqOrder10Cert1939 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4818,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1939_valid : lpqSparseCertificateCheck lpqOrder10Cert1939 = true := by
  decide +kernel

theorem lpqOrder10Cert1939_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1939 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1939_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1939.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1939 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1939 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1939 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1939 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1939 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1939 lpqOrder10Cert1939_semantic_valid) s

theorem lpqOrder10Cert1939_real_primal_bound (x : Fin lpqOrder10Cert1939.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1939 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1939 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1939 lpqOrder10Cert1939_valid x h

def lpqOrder10Cert1940 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4820,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1940_valid : lpqSparseCertificateCheck lpqOrder10Cert1940 = true := by
  decide +kernel

theorem lpqOrder10Cert1940_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1940 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1940_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1940.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1940 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1940 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1940 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1940 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1940 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1940 lpqOrder10Cert1940_semantic_valid) s

theorem lpqOrder10Cert1940_real_primal_bound (x : Fin lpqOrder10Cert1940.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1940 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1940 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1940 lpqOrder10Cert1940_valid x h

def lpqOrder10Cert1941 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4821,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 8, 0, 4, 0, 0, 8, 8, 8, 8, 7, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1941_valid : lpqSparseCertificateCheck lpqOrder10Cert1941 = true := by
  decide +kernel

theorem lpqOrder10Cert1941_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1941 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1941_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1941.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1941 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1941 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1941 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1941 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1941 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1941 lpqOrder10Cert1941_semantic_valid) s

theorem lpqOrder10Cert1941_real_primal_bound (x : Fin lpqOrder10Cert1941.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1941 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1941 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1941 lpqOrder10Cert1941_valid x h

def lpqOrder10Cert1942 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4822,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 0, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1942_valid : lpqSparseCertificateCheck lpqOrder10Cert1942 = true := by
  decide +kernel

theorem lpqOrder10Cert1942_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1942 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1942_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1942.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1942 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1942 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1942 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1942 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1942 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1942 lpqOrder10Cert1942_semantic_valid) s

theorem lpqOrder10Cert1942_real_primal_bound (x : Fin lpqOrder10Cert1942.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1942 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1942 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1942 lpqOrder10Cert1942_valid x h

def lpqOrder10Cert1943 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4823,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 0, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1943_valid : lpqSparseCertificateCheck lpqOrder10Cert1943 = true := by
  decide +kernel

theorem lpqOrder10Cert1943_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1943 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1943_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1943.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1943 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1943 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1943 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1943 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1943 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1943 lpqOrder10Cert1943_semantic_valid) s

theorem lpqOrder10Cert1943_real_primal_bound (x : Fin lpqOrder10Cert1943.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1943 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1943 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1943 lpqOrder10Cert1943_valid x h

def lpqOrder10Cert1944 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4824,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1944_valid : lpqSparseCertificateCheck lpqOrder10Cert1944 = true := by
  decide +kernel

theorem lpqOrder10Cert1944_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1944 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1944_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1944.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1944 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1944 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1944 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1944 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1944 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1944 lpqOrder10Cert1944_semantic_valid) s

theorem lpqOrder10Cert1944_real_primal_bound (x : Fin lpqOrder10Cert1944.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1944 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1944 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1944 lpqOrder10Cert1944_valid x h

def lpqOrder10Cert1945 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4825,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1945_valid : lpqSparseCertificateCheck lpqOrder10Cert1945 = true := by
  decide +kernel

theorem lpqOrder10Cert1945_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1945 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1945_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1945.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1945 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1945 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1945 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1945 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1945 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1945 lpqOrder10Cert1945_semantic_valid) s

theorem lpqOrder10Cert1945_real_primal_bound (x : Fin lpqOrder10Cert1945.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1945 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1945 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1945 lpqOrder10Cert1945_valid x h

def lpqOrder10Cert1946 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4826,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1946_valid : lpqSparseCertificateCheck lpqOrder10Cert1946 = true := by
  decide +kernel

theorem lpqOrder10Cert1946_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1946 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1946_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1946.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1946 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1946 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1946 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1946 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1946 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1946 lpqOrder10Cert1946_semantic_valid) s

theorem lpqOrder10Cert1946_real_primal_bound (x : Fin lpqOrder10Cert1946.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1946 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1946 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1946 lpqOrder10Cert1946_valid x h

def lpqOrder10Cert1947 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4827,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 7, 8, 2, 0, 0, 0, 7, 7, 6, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 8, 0, 4, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1947_valid : lpqSparseCertificateCheck lpqOrder10Cert1947 = true := by
  decide +kernel

theorem lpqOrder10Cert1947_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1947 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1947_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1947.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1947 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1947 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1947 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1947 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1947 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1947 lpqOrder10Cert1947_semantic_valid) s

theorem lpqOrder10Cert1947_real_primal_bound (x : Fin lpqOrder10Cert1947.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1947 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1947 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1947 lpqOrder10Cert1947_valid x h

def lpqOrder10Cert1948 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4828,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 8, 0, 4, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1948_valid : lpqSparseCertificateCheck lpqOrder10Cert1948 = true := by
  decide +kernel

theorem lpqOrder10Cert1948_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1948 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1948_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1948.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1948 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1948 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1948 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1948 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1948 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1948 lpqOrder10Cert1948_semantic_valid) s

theorem lpqOrder10Cert1948_real_primal_bound (x : Fin lpqOrder10Cert1948.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1948 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1948 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1948 lpqOrder10Cert1948_valid x h

def lpqOrder10Cert1949 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4829,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 8, 0, 4, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1949_valid : lpqSparseCertificateCheck lpqOrder10Cert1949 = true := by
  decide +kernel

theorem lpqOrder10Cert1949_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1949 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1949_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1949.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1949 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1949 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1949 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1949 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1949 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1949 lpqOrder10Cert1949_semantic_valid) s

theorem lpqOrder10Cert1949_real_primal_bound (x : Fin lpqOrder10Cert1949.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1949 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1949 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1949 lpqOrder10Cert1949_valid x h

def lpqOrder10Cert1950 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4830,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1950_valid : lpqSparseCertificateCheck lpqOrder10Cert1950 = true := by
  decide +kernel

theorem lpqOrder10Cert1950_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1950 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1950_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1950.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1950 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1950 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1950 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1950 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1950 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1950 lpqOrder10Cert1950_semantic_valid) s

theorem lpqOrder10Cert1950_real_primal_bound (x : Fin lpqOrder10Cert1950.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1950 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1950 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1950 lpqOrder10Cert1950_valid x h

def lpqOrder10Cert1951 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4831,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 0, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1951_valid : lpqSparseCertificateCheck lpqOrder10Cert1951 = true := by
  decide +kernel

theorem lpqOrder10Cert1951_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1951 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1951_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1951.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1951 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1951 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1951 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1951 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1951 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1951 lpqOrder10Cert1951_semantic_valid) s

theorem lpqOrder10Cert1951_real_primal_bound (x : Fin lpqOrder10Cert1951.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1951 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1951 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1951 lpqOrder10Cert1951_valid x h

def lpqOrder10Cert1952 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4832,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 7, 6, 7, 7, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1952_valid : lpqSparseCertificateCheck lpqOrder10Cert1952 = true := by
  decide +kernel

theorem lpqOrder10Cert1952_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1952 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1952_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1952.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1952 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1952 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1952 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1952 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1952 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1952 lpqOrder10Cert1952_semantic_valid) s

theorem lpqOrder10Cert1952_real_primal_bound (x : Fin lpqOrder10Cert1952.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1952 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1952 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1952 lpqOrder10Cert1952_valid x h

def lpqOrder10Cert1953 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4833,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1953_valid : lpqSparseCertificateCheck lpqOrder10Cert1953 = true := by
  decide +kernel

theorem lpqOrder10Cert1953_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1953 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1953_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1953.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1953 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1953 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1953 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1953 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1953 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1953 lpqOrder10Cert1953_semantic_valid) s

theorem lpqOrder10Cert1953_real_primal_bound (x : Fin lpqOrder10Cert1953.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1953 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1953 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1953 lpqOrder10Cert1953_valid x h

def lpqOrder10Cert1954 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4834,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1954_valid : lpqSparseCertificateCheck lpqOrder10Cert1954 = true := by
  decide +kernel

theorem lpqOrder10Cert1954_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1954 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1954_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1954.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1954 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1954 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1954 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1954 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1954 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1954 lpqOrder10Cert1954_semantic_valid) s

theorem lpqOrder10Cert1954_real_primal_bound (x : Fin lpqOrder10Cert1954.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1954 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1954 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1954 lpqOrder10Cert1954_valid x h

def lpqOrder10Cert1955 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4836,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 7, 7, 9, 2, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1955_valid : lpqSparseCertificateCheck lpqOrder10Cert1955 = true := by
  decide +kernel

theorem lpqOrder10Cert1955_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1955 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1955_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1955.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1955 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1955 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1955 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1955 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1955 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1955 lpqOrder10Cert1955_semantic_valid) s

theorem lpqOrder10Cert1955_real_primal_bound (x : Fin lpqOrder10Cert1955.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1955 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1955 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1955 lpqOrder10Cert1955_valid x h

def lpqOrder10Cert1956 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4837,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 7, 7, 9, 2, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1956_valid : lpqSparseCertificateCheck lpqOrder10Cert1956 = true := by
  decide +kernel

theorem lpqOrder10Cert1956_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1956 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1956_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1956.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1956 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1956 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1956 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1956 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1956 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1956 lpqOrder10Cert1956_semantic_valid) s

theorem lpqOrder10Cert1956_real_primal_bound (x : Fin lpqOrder10Cert1956.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1956 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1956 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1956 lpqOrder10Cert1956_valid x h

def lpqOrder10Cert1957 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4838,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 7, 8, 2, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 0, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1957_valid : lpqSparseCertificateCheck lpqOrder10Cert1957 = true := by
  decide +kernel

theorem lpqOrder10Cert1957_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1957 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1957_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1957.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1957 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1957 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1957 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1957 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1957 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1957 lpqOrder10Cert1957_semantic_valid) s

theorem lpqOrder10Cert1957_real_primal_bound (x : Fin lpqOrder10Cert1957.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1957 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1957 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1957 lpqOrder10Cert1957_valid x h

def lpqOrder10Cert1958 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4839,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 7, 8, 2, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1958_valid : lpqSparseCertificateCheck lpqOrder10Cert1958 = true := by
  decide +kernel

theorem lpqOrder10Cert1958_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1958 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1958_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1958.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1958 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1958 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1958 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1958 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1958 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1958 lpqOrder10Cert1958_semantic_valid) s

theorem lpqOrder10Cert1958_real_primal_bound (x : Fin lpqOrder10Cert1958.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1958 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1958 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1958 lpqOrder10Cert1958_valid x h

def lpqOrder10Cert1959 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4840,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 7, 8, 2, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1959_valid : lpqSparseCertificateCheck lpqOrder10Cert1959 = true := by
  decide +kernel

theorem lpqOrder10Cert1959_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1959 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1959_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1959.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1959 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1959 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1959 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1959 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1959 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1959 lpqOrder10Cert1959_semantic_valid) s

theorem lpqOrder10Cert1959_real_primal_bound (x : Fin lpqOrder10Cert1959.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1959 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1959 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1959 lpqOrder10Cert1959_valid x h

def lpqOrder10Cert1960 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4842,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 2, 5, 5, 3, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 1, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 0, 0, 3, 6, 1, 6, 8, 9, 9, 1, 1, 1, 3, 6, 6, 2, 8, 9, 9, 2, 2, 2, 3, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 8, 8, 8, 9, 4, 9, 0, 0, 3, 4, 8, 8, 8, 9, 9, 5, 0, 0, 3, 5, 6, 6, 6, 8, 9, 9, 6, 0, 0, 3, 7, 7, 7, 8, 9, 9, 0, 7, 0, 3, 8, 8, 8, 8, 9, 9, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1960_valid : lpqSparseCertificateCheck lpqOrder10Cert1960 = true := by
  decide +kernel

theorem lpqOrder10Cert1960_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1960 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1960_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1960.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1960 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1960 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1960 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1960 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1960 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1960 lpqOrder10Cert1960_semantic_valid) s

theorem lpqOrder10Cert1960_real_primal_bound (x : Fin lpqOrder10Cert1960.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1960 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1960 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1960 lpqOrder10Cert1960_valid x h

def lpqOrder10Cert1961 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4843,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 6, 1, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 4, 6, 2, 2, 0, 5, 5, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 3, 6, 1, 6, 8, 8, 9, 1, 1, 1, 3, 6, 6, 2, 8, 8, 9, 2, 2, 0, 3, 8, 8, 6, 3, 8, 9, 0, 0, 3, 3, 8, 8, 6, 8, 4, 9, 0, 0, 4, 4, 8, 8, 6, 9, 9, 5, 0, 0, 3, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 6, 8, 8, 9, 0, 0, 8, 3, 8, 8, 6, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1961_valid : lpqSparseCertificateCheck lpqOrder10Cert1961 = true := by
  decide +kernel

theorem lpqOrder10Cert1961_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1961 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1961_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1961.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1961 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1961 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1961 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1961 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1961 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1961 lpqOrder10Cert1961_semantic_valid) s

theorem lpqOrder10Cert1961_real_primal_bound (x : Fin lpqOrder10Cert1961.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1961 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1961 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1961 lpqOrder10Cert1961_valid x h

def lpqOrder10Cert1962 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4844,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 3, 6, 1, 6, 8, 8, 9, 1, 1, 1, 3, 6, 6, 2, 8, 8, 9, 2, 2, 2, 3, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 8, 8, 8, 9, 9, 5, 0, 0, 3, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1962_valid : lpqSparseCertificateCheck lpqOrder10Cert1962 = true := by
  decide +kernel

theorem lpqOrder10Cert1962_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1962 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1962_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1962.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1962 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1962 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1962 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1962 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1962 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1962 lpqOrder10Cert1962_semantic_valid) s

theorem lpqOrder10Cert1962_real_primal_bound (x : Fin lpqOrder10Cert1962.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1962 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1962 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1962 lpqOrder10Cert1962_valid x h

def lpqOrder10Cert1963 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4846,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 5, 2, 2, 0, 4, 4, 4, 1, 1, 3, 5, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 5, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 3, 6, 1, 6, 8, 8, 8, 1, 1, 0, 3, 6, 6, 2, 8, 8, 8, 2, 2, 0, 3, 8, 6, 6, 3, 8, 8, 0, 0, 3, 3, 8, 6, 6, 8, 4, 8, 0, 0, 4, 4, 8, 6, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 6, 6, 8, 8, 8, 0, 0, 8, 3, 8, 6, 6, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1963_valid : lpqSparseCertificateCheck lpqOrder10Cert1963 = true := by
  decide +kernel

theorem lpqOrder10Cert1963_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1963 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1963_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1963.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1963 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1963 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1963 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1963 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1963 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1963 lpqOrder10Cert1963_semantic_valid) s

theorem lpqOrder10Cert1963_real_primal_bound (x : Fin lpqOrder10Cert1963.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1963 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1963 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1963 lpqOrder10Cert1963_valid x h

def lpqOrder10Cert1964 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4847,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 3, 6, 1, 6, 8, 8, 8, 1, 1, 1, 3, 6, 6, 2, 8, 8, 8, 2, 2, 0, 3, 8, 8, 6, 3, 8, 8, 0, 0, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 6, 8, 8, 8, 0, 0, 8, 3, 8, 8, 6, 9, 9, 9, 0, 0, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1964_valid : lpqSparseCertificateCheck lpqOrder10Cert1964 = true := by
  decide +kernel

theorem lpqOrder10Cert1964_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1964 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1964_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1964.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1964 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1964 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1964 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1964 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1964 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1964 lpqOrder10Cert1964_semantic_valid) s

theorem lpqOrder10Cert1964_real_primal_bound (x : Fin lpqOrder10Cert1964.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1964 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1964 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1964 lpqOrder10Cert1964_valid x h

def lpqOrder10Cert1965 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4848,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 3, 6, 1, 6, 8, 8, 8, 1, 1, 1, 3, 6, 6, 2, 8, 8, 8, 2, 2, 2, 3, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1965_valid : lpqSparseCertificateCheck lpqOrder10Cert1965 = true := by
  decide +kernel

theorem lpqOrder10Cert1965_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1965 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1965_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1965.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1965 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1965 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1965 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1965 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1965 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1965 lpqOrder10Cert1965_semantic_valid) s

theorem lpqOrder10Cert1965_real_primal_bound (x : Fin lpqOrder10Cert1965.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1965 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1965 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1965 lpqOrder10Cert1965_valid x h

def lpqOrder10Cert1966 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4849,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 4, 1, 2, 2, 0, 2, 3, 3, 3, 1, 4, 1, 2, 2, 2, 0, 3, 3, 3, 1, 4, 1, 2, 3, 3, 3, 0, 2, 2, 2, 1, 4, 1, 3, 3, 3, 2, 0, 2, 2, 1, 4, 1, 3, 3, 3, 2, 2, 0, 2, 1, 4, 1, 1, 1, 1, 2, 2, 2, 0, 3, 2, 1, 4, 4, 4, 1, 1, 1, 3, 0, 5, 2, 1, 1, 1, 4, 4, 4, 2, 5, 0, 3, 2, 2, 2, 1, 1, 1, 1, 2, 3, 0],
  parents := [0, 6, 6, 9, 9, 9, 0, 3, 0, 6, 6, 1, 6, 9, 9, 9, 1, 3, 1, 6, 6, 6, 2, 9, 9, 9, 2, 3, 2, 6, 6, 6, 6, 3, 7, 7, 9, 3, 0, 3, 6, 6, 6, 7, 4, 7, 9, 4, 0, 4, 6, 6, 6, 7, 7, 5, 9, 5, 0, 5, 6, 6, 6, 9, 9, 9, 6, 3, 0, 6, 6, 6, 6, 7, 7, 7, 9, 7, 0, 3, 8, 8, 8, 9, 9, 9, 0, 3, 8, 6, 6, 6, 6, 9, 9, 9, 9, 3, 0, 9],
  demands := [(0, 7), (1, 7), (2, 7), (3, 8), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1966_valid : lpqSparseCertificateCheck lpqOrder10Cert1966 = true := by
  decide +kernel

theorem lpqOrder10Cert1966_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1966 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1966_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1966.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1966 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1966 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1966 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1966 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1966 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1966 lpqOrder10Cert1966_semantic_valid) s

theorem lpqOrder10Cert1966_real_primal_bound (x : Fin lpqOrder10Cert1966.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1966 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1966 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1966 lpqOrder10Cert1966_valid x h

def lpqOrder10Cert1967 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4850,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 1, 1, 3, 2, 4, 4, 0, 2, 2, 3, 3, 3, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 9, 9, 0, 0, 0, 0, 6, 1, 6, 9, 9, 9, 1, 1, 1, 0, 6, 6, 2, 9, 9, 9, 2, 2, 2, 0, 9, 6, 6, 3, 9, 9, 0, 0, 0, 3, 9, 6, 6, 9, 4, 9, 0, 0, 0, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 9, 9, 9, 6, 0, 0, 0, 7, 7, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1967_valid : lpqSparseCertificateCheck lpqOrder10Cert1967 = true := by
  decide +kernel

theorem lpqOrder10Cert1967_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1967 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1967_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1967.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1967 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1967 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1967 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1967 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1967 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1967 lpqOrder10Cert1967_semantic_valid) s

theorem lpqOrder10Cert1967_real_primal_bound (x : Fin lpqOrder10Cert1967.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1967 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1967 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1967 lpqOrder10Cert1967_valid x h

end Erdos23
