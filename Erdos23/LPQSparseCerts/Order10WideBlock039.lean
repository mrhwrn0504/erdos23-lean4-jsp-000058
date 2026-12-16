module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1872 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4733,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 7, 9, 9, 2, 2, 0, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 2, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 6, 8, 8, 8, 0, 0, 8, 4, 6, 6, 9, 7, 9, 9, 2, 2, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1872_valid : lpqSparseCertificateCheck lpqOrder10Cert1872 = true := by
  decide +kernel

theorem lpqOrder10Cert1872_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1872 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1872_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1872.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1872 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1872 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1872 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1872 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1872 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1872 lpqOrder10Cert1872_semantic_valid) s

theorem lpqOrder10Cert1872_real_primal_bound (x : Fin lpqOrder10Cert1872.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1872 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1872 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1872 lpqOrder10Cert1872_valid x h

def lpqOrder10Cert1873 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4734,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1873_valid : lpqSparseCertificateCheck lpqOrder10Cert1873 = true := by
  decide +kernel

theorem lpqOrder10Cert1873_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1873 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1873_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1873.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1873 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1873 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1873 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1873 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1873 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1873 lpqOrder10Cert1873_semantic_valid) s

theorem lpqOrder10Cert1873_real_primal_bound (x : Fin lpqOrder10Cert1873.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1873 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1873 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1873 lpqOrder10Cert1873_valid x h

def lpqOrder10Cert1874 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4737,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 4, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 8, 7, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 1, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 6, 6, 7, 4, 9, 0, 4, 0, 3, 6, 9, 6, 9, 7, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 6, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 7, 9, 0, 0, 8, 1, 6, 9, 6, 9, 7, 9, 1, 3, 1, 9],
  demands := [(0, 5), (1, 4), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1874_valid : lpqSparseCertificateCheck lpqOrder10Cert1874 = true := by
  decide +kernel

theorem lpqOrder10Cert1874_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1874 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1874_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1874.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1874 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1874 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1874 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1874 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1874 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1874 lpqOrder10Cert1874_semantic_valid) s

theorem lpqOrder10Cert1874_real_primal_bound (x : Fin lpqOrder10Cert1874.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1874 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1874 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1874 lpqOrder10Cert1874_valid x h

def lpqOrder10Cert1875 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4738,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 4, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 8, 9, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 1, 7, 8, 8, 3, 7, 9, 0, 3, 3, 4, 7, 9, 6, 7, 4, 9, 0, 4, 0, 4, 6, 9, 6, 8, 9, 5, 1, 4, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 6, 6, 7, 7, 9, 0, 7, 0, 4, 8, 8, 8, 8, 7, 9, 0, 0, 8, 1, 6, 9, 6, 8, 9, 9, 1, 4, 1, 9],
  demands := [(0, 5), (2, 4), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1875_valid : lpqSparseCertificateCheck lpqOrder10Cert1875 = true := by
  decide +kernel

theorem lpqOrder10Cert1875_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1875 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1875_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1875.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1875 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1875 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1875 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1875 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1875 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1875 lpqOrder10Cert1875_semantic_valid) s

theorem lpqOrder10Cert1875_real_primal_bound (x : Fin lpqOrder10Cert1875.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1875 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1875 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1875 lpqOrder10Cert1875_valid x h

def lpqOrder10Cert1876 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4739,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 1, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 3, 6, 9, 6, 9, 8, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 1, 7, 6, 6, 7, 7, 9, 0, 7, 3, 3, 6, 8, 8, 8, 8, 9, 1, 3, 8, 1, 6, 9, 6, 9, 8, 9, 1, 3, 1, 9],
  demands := [(0, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1876_valid : lpqSparseCertificateCheck lpqOrder10Cert1876 = true := by
  decide +kernel

theorem lpqOrder10Cert1876_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1876 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1876_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1876.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1876 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1876 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1876 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1876 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1876 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1876 lpqOrder10Cert1876_semantic_valid) s

theorem lpqOrder10Cert1876_real_primal_bound (x : Fin lpqOrder10Cert1876.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1876 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1876 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1876 lpqOrder10Cert1876_valid x h

def lpqOrder10Cert1877 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4740,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 1, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 3, 6, 9, 6, 9, 8, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 6, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 6, 9, 8, 9, 1, 3, 1, 9],
  demands := [(0, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1877_valid : lpqSparseCertificateCheck lpqOrder10Cert1877 = true := by
  decide +kernel

theorem lpqOrder10Cert1877_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1877 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1877_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1877.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1877 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1877 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1877 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1877 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1877 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1877 lpqOrder10Cert1877_semantic_valid) s

theorem lpqOrder10Cert1877_real_primal_bound (x : Fin lpqOrder10Cert1877.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1877 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1877 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1877 lpqOrder10Cert1877_valid x h

def lpqOrder10Cert1878 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4741,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 2, 6, 1, 6, 8, 7, 8, 1, 0, 1, 2, 6, 6, 2, 7, 9, 9, 2, 0, 1, 2, 7, 8, 6, 3, 7, 8, 0, 3, 3, 4, 7, 6, 9, 7, 4, 9, 0, 4, 3, 4, 6, 8, 9, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 1, 2, 7, 6, 6, 7, 7, 8, 0, 7, 3, 4, 6, 8, 6, 8, 7, 8, 1, 3, 8, 5, 6, 6, 9, 7, 9, 9, 2, 4, 5, 9],
  demands := [(0, 5), (1, 4), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1878_valid : lpqSparseCertificateCheck lpqOrder10Cert1878 = true := by
  decide +kernel

theorem lpqOrder10Cert1878_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1878 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1878_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1878.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1878 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1878 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1878 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1878 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1878 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1878 lpqOrder10Cert1878_semantic_valid) s

theorem lpqOrder10Cert1878_real_primal_bound (x : Fin lpqOrder10Cert1878.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1878 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1878 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1878 lpqOrder10Cert1878_valid x h

def lpqOrder10Cert1879 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4742,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 0, 6, 6, 2, 7, 9, 9, 2, 0, 1, 2, 7, 8, 6, 3, 7, 8, 0, 3, 3, 0, 7, 6, 9, 7, 4, 9, 0, 4, 3, 4, 9, 8, 9, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 6, 8, 7, 8, 1, 3, 8, 5, 9, 6, 9, 7, 9, 9, 0, 0, 5, 9],
  demands := [(1, 4), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1879_valid : lpqSparseCertificateCheck lpqOrder10Cert1879 = true := by
  decide +kernel

theorem lpqOrder10Cert1879_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1879 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1879_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1879.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1879 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1879 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1879 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1879 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1879 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1879 lpqOrder10Cert1879_semantic_valid) s

theorem lpqOrder10Cert1879_real_primal_bound (x : Fin lpqOrder10Cert1879.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1879 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1879 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1879 lpqOrder10Cert1879_valid x h

def lpqOrder10Cert1880 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4743,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 7, 9, 9, 2, 0, 1, 2, 7, 8, 6, 3, 7, 8, 0, 3, 3, 0, 7, 9, 9, 7, 4, 9, 0, 4, 3, 4, 9, 8, 9, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 6, 8, 9, 8, 1, 3, 8, 1, 9, 9, 9, 7, 9, 9, 0, 0, 1, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1880_valid : lpqSparseCertificateCheck lpqOrder10Cert1880 = true := by
  decide +kernel

theorem lpqOrder10Cert1880_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1880 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1880_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1880.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1880 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1880 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1880 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1880 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1880 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1880 lpqOrder10Cert1880_semantic_valid) s

theorem lpqOrder10Cert1880_real_primal_bound (x : Fin lpqOrder10Cert1880.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1880 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1880 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1880 lpqOrder10Cert1880_valid x h

def lpqOrder10Cert1881 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4744,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 1, 2, 7, 8, 9, 3, 7, 8, 0, 3, 3, 3, 7, 9, 9, 7, 4, 9, 0, 4, 3, 4, 9, 8, 9, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 6, 8, 9, 8, 1, 3, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1881_valid : lpqSparseCertificateCheck lpqOrder10Cert1881 = true := by
  decide +kernel

theorem lpqOrder10Cert1881_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1881 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1881_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1881.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1881 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1881 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1881 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1881 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1881 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1881 lpqOrder10Cert1881_semantic_valid) s

theorem lpqOrder10Cert1881_real_primal_bound (x : Fin lpqOrder10Cert1881.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1881 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1881 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1881 lpqOrder10Cert1881_valid x h

def lpqOrder10Cert1882 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4745,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 6, 9, 7, 5, 0, 0, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 8, 9, 1, 3, 8, 1, 9, 9, 6, 9, 7, 9, 0, 0, 1, 9],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1882_valid : lpqSparseCertificateCheck lpqOrder10Cert1882 = true := by
  decide +kernel

theorem lpqOrder10Cert1882_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1882 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1882_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1882.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1882 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1882 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1882 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1882 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1882 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1882 lpqOrder10Cert1882_semantic_valid) s

theorem lpqOrder10Cert1882_real_primal_bound (x : Fin lpqOrder10Cert1882.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1882 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1882 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1882 lpqOrder10Cert1882_valid x h

def lpqOrder10Cert1883 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4746,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 6, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 6, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1883_valid : lpqSparseCertificateCheck lpqOrder10Cert1883 = true := by
  decide +kernel

theorem lpqOrder10Cert1883_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1883 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1883_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1883.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1883 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1883 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1883 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1883 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1883 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1883 lpqOrder10Cert1883_semantic_valid) s

theorem lpqOrder10Cert1883_real_primal_bound (x : Fin lpqOrder10Cert1883.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1883 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1883 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1883 lpqOrder10Cert1883_valid x h

def lpqOrder10Cert1884 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4747,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 8, 7, 8, 1, 0, 1, 1, 6, 6, 2, 9, 7, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 8, 0, 3, 3, 3, 7, 6, 6, 7, 4, 8, 0, 4, 0, 3, 8, 8, 9, 8, 7, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 6, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 6, 8, 7, 8, 0, 0, 8, 1, 6, 9, 9, 9, 7, 9, 1, 3, 1, 9],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1884_valid : lpqSparseCertificateCheck lpqOrder10Cert1884 = true := by
  decide +kernel

theorem lpqOrder10Cert1884_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1884 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1884_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1884.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1884 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1884 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1884 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1884 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1884 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1884 lpqOrder10Cert1884_semantic_valid) s

theorem lpqOrder10Cert1884_real_primal_bound (x : Fin lpqOrder10Cert1884.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1884 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1884 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1884 lpqOrder10Cert1884_valid x h

def lpqOrder10Cert1885 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4748,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 1, 6, 6, 2, 9, 7, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 8, 0, 3, 3, 3, 7, 6, 6, 7, 4, 8, 0, 4, 0, 0, 8, 8, 9, 8, 7, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1885_valid : lpqSparseCertificateCheck lpqOrder10Cert1885 = true := by
  decide +kernel

theorem lpqOrder10Cert1885_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1885 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1885_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1885.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1885 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1885 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1885 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1885 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1885 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1885 lpqOrder10Cert1885_semantic_valid) s

theorem lpqOrder10Cert1885_real_primal_bound (x : Fin lpqOrder10Cert1885.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1885 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1885 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1885 lpqOrder10Cert1885_valid x h

def lpqOrder10Cert1886 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4749,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 7, 9, 9, 2, 0, 0, 2, 7, 8, 6, 3, 7, 8, 0, 3, 3, 4, 7, 9, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 6, 6, 7, 7, 8, 0, 7, 0, 4, 8, 8, 6, 8, 7, 8, 0, 0, 8, 1, 6, 9, 9, 8, 9, 9, 1, 4, 1, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1886_valid : lpqSparseCertificateCheck lpqOrder10Cert1886 = true := by
  decide +kernel

theorem lpqOrder10Cert1886_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1886 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1886_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1886.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1886 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1886 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1886 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1886 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1886 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1886 lpqOrder10Cert1886_semantic_valid) s

theorem lpqOrder10Cert1886_real_primal_bound (x : Fin lpqOrder10Cert1886.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1886 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1886 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1886 lpqOrder10Cert1886_valid x h

def lpqOrder10Cert1887 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4750,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 7, 9, 9, 2, 0, 0, 2, 7, 8, 6, 3, 7, 8, 0, 3, 3, 0, 7, 9, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1887_valid : lpqSparseCertificateCheck lpqOrder10Cert1887 = true := by
  decide +kernel

theorem lpqOrder10Cert1887_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1887 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1887_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1887.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1887 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1887 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1887 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1887 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1887 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1887 lpqOrder10Cert1887_semantic_valid) s

theorem lpqOrder10Cert1887_real_primal_bound (x : Fin lpqOrder10Cert1887.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1887 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1887 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1887 lpqOrder10Cert1887_valid x h

def lpqOrder10Cert1888 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4751,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 8, 0, 3, 3, 3, 7, 9, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 6, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 6, 8, 7, 8, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1888_valid : lpqSparseCertificateCheck lpqOrder10Cert1888 = true := by
  decide +kernel

theorem lpqOrder10Cert1888_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1888 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1888_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1888.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1888 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1888 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1888 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1888 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1888 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1888 lpqOrder10Cert1888_semantic_valid) s

theorem lpqOrder10Cert1888_real_primal_bound (x : Fin lpqOrder10Cert1888.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1888 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1888 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1888 lpqOrder10Cert1888_valid x h

def lpqOrder10Cert1889 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4752,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 8, 0, 3, 3, 3, 7, 9, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1889_valid : lpqSparseCertificateCheck lpqOrder10Cert1889 = true := by
  decide +kernel

theorem lpqOrder10Cert1889_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1889 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1889_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1889.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1889 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1889 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1889 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1889 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1889 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1889 lpqOrder10Cert1889_semantic_valid) s

theorem lpqOrder10Cert1889_real_primal_bound (x : Fin lpqOrder10Cert1889.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1889 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1889 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1889 lpqOrder10Cert1889_valid x h

def lpqOrder10Cert1890 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4754,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 3, 6, 9, 9, 9, 8, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 1, 7, 6, 6, 7, 7, 9, 0, 7, 3, 3, 6, 8, 8, 8, 8, 9, 1, 3, 8, 1, 6, 9, 9, 9, 8, 9, 1, 3, 1, 9],
  demands := [(0, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1890_valid : lpqSparseCertificateCheck lpqOrder10Cert1890 = true := by
  decide +kernel

theorem lpqOrder10Cert1890_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1890 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1890_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1890.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1890 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1890 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1890 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1890 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1890 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1890 lpqOrder10Cert1890_semantic_valid) s

theorem lpqOrder10Cert1890_real_primal_bound (x : Fin lpqOrder10Cert1890.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1890 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1890 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1890 lpqOrder10Cert1890_valid x h

def lpqOrder10Cert1891 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4755,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 3, 6, 9, 9, 9, 8, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 6, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 8, 9, 1, 3, 1, 9],
  demands := [(0, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1891_valid : lpqSparseCertificateCheck lpqOrder10Cert1891 = true := by
  decide +kernel

theorem lpqOrder10Cert1891_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1891 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1891_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1891.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1891 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1891 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1891 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1891 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1891 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1891 lpqOrder10Cert1891_semantic_valid) s

theorem lpqOrder10Cert1891_real_primal_bound (x : Fin lpqOrder10Cert1891.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1891 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1891 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1891 lpqOrder10Cert1891_valid x h

def lpqOrder10Cert1892 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4756,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 4, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 1, 6, 1, 6, 8, 7, 8, 1, 0, 1, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 6, 6, 7, 4, 8, 0, 4, 3, 3, 6, 8, 8, 8, 7, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 1, 1, 7, 6, 6, 7, 7, 8, 0, 7, 3, 3, 6, 8, 8, 8, 7, 8, 1, 3, 8, 1, 6, 9, 9, 9, 7, 9, 1, 3, 1, 9],
  demands := [(0, 5), (1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1892_valid : lpqSparseCertificateCheck lpqOrder10Cert1892 = true := by
  decide +kernel

theorem lpqOrder10Cert1892_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1892 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1892_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1892.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1892 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1892 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1892 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1892 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1892 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1892 lpqOrder10Cert1892_semantic_valid) s

theorem lpqOrder10Cert1892_real_primal_bound (x : Fin lpqOrder10Cert1892.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1892 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1892 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1892 lpqOrder10Cert1892_valid x h

def lpqOrder10Cert1893 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4757,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 6, 6, 7, 4, 9, 0, 4, 3, 0, 9, 8, 8, 8, 7, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 7, 8, 1, 3, 8, 1, 9, 9, 9, 9, 7, 9, 0, 0, 1, 9],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1893_valid : lpqSparseCertificateCheck lpqOrder10Cert1893 = true := by
  decide +kernel

theorem lpqOrder10Cert1893_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1893 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1893_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1893.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1893 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1893 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1893 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1893 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1893 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1893 lpqOrder10Cert1893_semantic_valid) s

theorem lpqOrder10Cert1893_real_primal_bound (x : Fin lpqOrder10Cert1893.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1893 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1893 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1893 lpqOrder10Cert1893_valid x h

def lpqOrder10Cert1894 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4758,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 1, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 4, 7, 9, 9, 7, 4, 9, 0, 4, 3, 4, 6, 8, 8, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 1, 1, 7, 6, 6, 7, 7, 8, 0, 7, 3, 4, 6, 8, 8, 8, 9, 8, 1, 3, 8, 1, 6, 9, 9, 8, 9, 9, 1, 4, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1894_valid : lpqSparseCertificateCheck lpqOrder10Cert1894 = true := by
  decide +kernel

theorem lpqOrder10Cert1894_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1894 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1894_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1894.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1894 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1894 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1894 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1894 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1894 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1894 lpqOrder10Cert1894_semantic_valid) s

theorem lpqOrder10Cert1894_real_primal_bound (x : Fin lpqOrder10Cert1894.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1894 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1894 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1894 lpqOrder10Cert1894_valid x h

def lpqOrder10Cert1895 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4759,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 0, 7, 9, 9, 7, 4, 9, 0, 4, 3, 4, 9, 8, 8, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 9, 8, 1, 3, 8, 1, 9, 9, 9, 7, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1895_valid : lpqSparseCertificateCheck lpqOrder10Cert1895 = true := by
  decide +kernel

theorem lpqOrder10Cert1895_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1895 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1895_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1895.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1895 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1895 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1895 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1895 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1895 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1895 lpqOrder10Cert1895_semantic_valid) s

theorem lpqOrder10Cert1895_real_primal_bound (x : Fin lpqOrder10Cert1895.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1895 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1895 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1895 lpqOrder10Cert1895_valid x h

def lpqOrder10Cert1896 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4760,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 1, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 1, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 9, 6, 7, 4, 9, 0, 4, 3, 4, 6, 8, 8, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 1, 1, 7, 6, 6, 7, 7, 8, 0, 7, 3, 3, 6, 8, 8, 8, 9, 8, 1, 3, 8, 1, 6, 9, 6, 9, 9, 9, 1, 3, 1, 9],
  demands := [(0, 5), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1896_valid : lpqSparseCertificateCheck lpqOrder10Cert1896 = true := by
  decide +kernel

theorem lpqOrder10Cert1896_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1896 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1896_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1896.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1896 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1896 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1896 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1896 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1896 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1896 lpqOrder10Cert1896_semantic_valid) s

theorem lpqOrder10Cert1896_real_primal_bound (x : Fin lpqOrder10Cert1896.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1896 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1896 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1896 lpqOrder10Cert1896_valid x h

def lpqOrder10Cert1897 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4761,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 0, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 9, 6, 7, 4, 9, 0, 4, 3, 4, 9, 8, 8, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 9, 8, 1, 3, 8, 1, 9, 9, 6, 9, 9, 9, 0, 0, 1, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1897_valid : lpqSparseCertificateCheck lpqOrder10Cert1897 = true := by
  decide +kernel

theorem lpqOrder10Cert1897_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1897 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1897_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1897.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1897 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1897 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1897 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1897 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1897 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1897 lpqOrder10Cert1897_semantic_valid) s

theorem lpqOrder10Cert1897_real_primal_bound (x : Fin lpqOrder10Cert1897.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1897 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1897 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1897 lpqOrder10Cert1897_valid x h

def lpqOrder10Cert1898 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4762,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 1, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 9, 9, 7, 4, 9, 0, 4, 3, 4, 6, 8, 8, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 1, 1, 7, 6, 6, 7, 7, 8, 0, 7, 3, 3, 6, 8, 8, 8, 9, 8, 1, 3, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1898_valid : lpqSparseCertificateCheck lpqOrder10Cert1898 = true := by
  decide +kernel

theorem lpqOrder10Cert1898_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1898 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1898_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1898.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1898 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1898 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1898 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1898 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1898 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1898 lpqOrder10Cert1898_semantic_valid) s

theorem lpqOrder10Cert1898_real_primal_bound (x : Fin lpqOrder10Cert1898.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1898 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1898 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1898 lpqOrder10Cert1898_valid x h

def lpqOrder10Cert1899 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4763,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 9, 9, 7, 4, 9, 0, 4, 3, 4, 9, 8, 8, 8, 9, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 9, 8, 1, 3, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1899_valid : lpqSparseCertificateCheck lpqOrder10Cert1899 = true := by
  decide +kernel

theorem lpqOrder10Cert1899_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1899 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1899_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1899.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1899 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1899 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1899 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1899 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1899 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1899 lpqOrder10Cert1899_semantic_valid) s

theorem lpqOrder10Cert1899_real_primal_bound (x : Fin lpqOrder10Cert1899.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1899 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1899 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1899 lpqOrder10Cert1899_valid x h

def lpqOrder10Cert1900 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4766,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 6, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1900_valid : lpqSparseCertificateCheck lpqOrder10Cert1900 = true := by
  decide +kernel

theorem lpqOrder10Cert1900_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1900 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1900_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1900.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1900 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1900 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1900 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1900 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1900 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1900 lpqOrder10Cert1900_semantic_valid) s

theorem lpqOrder10Cert1900_real_primal_bound (x : Fin lpqOrder10Cert1900.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1900 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1900 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1900 lpqOrder10Cert1900_valid x h

def lpqOrder10Cert1901 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4767,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 6, 6, 7, 4, 8, 0, 4, 0, 0, 8, 8, 8, 8, 7, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1901_valid : lpqSparseCertificateCheck lpqOrder10Cert1901 = true := by
  decide +kernel

theorem lpqOrder10Cert1901_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1901 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1901_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1901.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1901 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1901 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1901 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1901 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1901 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1901 lpqOrder10Cert1901_semantic_valid) s

theorem lpqOrder10Cert1901_real_primal_bound (x : Fin lpqOrder10Cert1901.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1901 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1901 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1901 lpqOrder10Cert1901_valid x h

def lpqOrder10Cert1902 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4768,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 0, 7, 9, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1902_valid : lpqSparseCertificateCheck lpqOrder10Cert1902 = true := by
  decide +kernel

theorem lpqOrder10Cert1902_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1902 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1902_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1902.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1902 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1902 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1902 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1902 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1902 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1902 lpqOrder10Cert1902_semantic_valid) s

theorem lpqOrder10Cert1902_real_primal_bound (x : Fin lpqOrder10Cert1902.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1902 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1902 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1902 lpqOrder10Cert1902_valid x h

def lpqOrder10Cert1903 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4769,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 0, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 9, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1903_valid : lpqSparseCertificateCheck lpqOrder10Cert1903 = true := by
  decide +kernel

theorem lpqOrder10Cert1903_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1903 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1903_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1903.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1903 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1903 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1903 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1903 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1903 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1903 lpqOrder10Cert1903_semantic_valid) s

theorem lpqOrder10Cert1903_real_primal_bound (x : Fin lpqOrder10Cert1903.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1903 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1903 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1903 lpqOrder10Cert1903_valid x h

def lpqOrder10Cert1904 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4770,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 9, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 6, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 8, 7, 8, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1904_valid : lpqSparseCertificateCheck lpqOrder10Cert1904 = true := by
  decide +kernel

theorem lpqOrder10Cert1904_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1904 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1904_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1904.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1904 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1904 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1904 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1904 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1904 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1904 lpqOrder10Cert1904_semantic_valid) s

theorem lpqOrder10Cert1904_real_primal_bound (x : Fin lpqOrder10Cert1904.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1904 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1904 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1904 lpqOrder10Cert1904_valid x h

def lpqOrder10Cert1905 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4771,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 9, 8, 1, 0, 1, 1, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 9, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1905_valid : lpqSparseCertificateCheck lpqOrder10Cert1905 = true := by
  decide +kernel

theorem lpqOrder10Cert1905_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1905 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1905_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1905.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1905 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1905 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1905 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1905 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1905 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1905 lpqOrder10Cert1905_semantic_valid) s

theorem lpqOrder10Cert1905_real_primal_bound (x : Fin lpqOrder10Cert1905.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1905 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1905 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1905 lpqOrder10Cert1905_valid x h

def lpqOrder10Cert1906 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4772,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 1, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 8, 8, 7, 4, 8, 0, 4, 4, 4, 6, 8, 8, 8, 8, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 1, 1, 7, 6, 6, 7, 7, 8, 0, 7, 3, 3, 6, 8, 8, 8, 8, 8, 1, 3, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1906_valid : lpqSparseCertificateCheck lpqOrder10Cert1906 = true := by
  decide +kernel

theorem lpqOrder10Cert1906_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1906 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1906_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1906.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1906 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1906 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1906 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1906 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1906 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1906 lpqOrder10Cert1906_semantic_valid) s

theorem lpqOrder10Cert1906_real_primal_bound (x : Fin lpqOrder10Cert1906.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1906 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1906 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1906 lpqOrder10Cert1906_valid x h

def lpqOrder10Cert1907 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4773,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 8, 8, 7, 4, 8, 0, 4, 4, 4, 9, 8, 8, 8, 8, 5, 1, 3, 5, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 8, 8, 1, 3, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1907_valid : lpqSparseCertificateCheck lpqOrder10Cert1907 = true := by
  decide +kernel

theorem lpqOrder10Cert1907_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1907 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1907_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1907.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1907 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1907 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1907 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1907 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1907 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1907 lpqOrder10Cert1907_semantic_valid) s

theorem lpqOrder10Cert1907_real_primal_bound (x : Fin lpqOrder10Cert1907.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1907 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1907 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1907 lpqOrder10Cert1907_valid x h

def lpqOrder10Cert1908 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4774,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 8, 0, 3, 3, 3, 7, 8, 8, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1908_valid : lpqSparseCertificateCheck lpqOrder10Cert1908 = true := by
  decide +kernel

theorem lpqOrder10Cert1908_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1908 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1908_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1908.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1908 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1908 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1908 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1908 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1908 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1908 lpqOrder10Cert1908_semantic_valid) s

theorem lpqOrder10Cert1908_real_primal_bound (x : Fin lpqOrder10Cert1908.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1908 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1908 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1908 lpqOrder10Cert1908_valid x h

def lpqOrder10Cert1909 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4782,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1909_valid : lpqSparseCertificateCheck lpqOrder10Cert1909 = true := by
  decide +kernel

theorem lpqOrder10Cert1909_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1909 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1909_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1909.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1909 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1909 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1909 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1909 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1909 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1909 lpqOrder10Cert1909_semantic_valid) s

theorem lpqOrder10Cert1909_real_primal_bound (x : Fin lpqOrder10Cert1909.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1909 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1909 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1909 lpqOrder10Cert1909_valid x h

def lpqOrder10Cert1910 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4783,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1910_valid : lpqSparseCertificateCheck lpqOrder10Cert1910 = true := by
  decide +kernel

theorem lpqOrder10Cert1910_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1910 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1910_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1910.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1910 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1910 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1910 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1910 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1910 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1910 lpqOrder10Cert1910_semantic_valid) s

theorem lpqOrder10Cert1910_real_primal_bound (x : Fin lpqOrder10Cert1910.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1910 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1910 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1910 lpqOrder10Cert1910_valid x h

def lpqOrder10Cert1911 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4784,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 0, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1911_valid : lpqSparseCertificateCheck lpqOrder10Cert1911 = true := by
  decide +kernel

theorem lpqOrder10Cert1911_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1911 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1911_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1911.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1911 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1911 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1911 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1911 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1911 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1911 lpqOrder10Cert1911_semantic_valid) s

theorem lpqOrder10Cert1911_real_primal_bound (x : Fin lpqOrder10Cert1911.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1911 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1911 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1911 lpqOrder10Cert1911_valid x h

def lpqOrder10Cert1912 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4785,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 9, 8, 2, 2, 0, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 8, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1912_valid : lpqSparseCertificateCheck lpqOrder10Cert1912 = true := by
  decide +kernel

theorem lpqOrder10Cert1912_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1912 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1912_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1912.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1912 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1912 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1912 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1912 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1912 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1912 lpqOrder10Cert1912_semantic_valid) s

theorem lpqOrder10Cert1912_real_primal_bound (x : Fin lpqOrder10Cert1912.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1912 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1912 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1912 lpqOrder10Cert1912_valid x h

def lpqOrder10Cert1913 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4786,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1913_valid : lpqSparseCertificateCheck lpqOrder10Cert1913 = true := by
  decide +kernel

theorem lpqOrder10Cert1913_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1913 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1913_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1913.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1913 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1913 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1913 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1913 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1913 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1913 lpqOrder10Cert1913_semantic_valid) s

theorem lpqOrder10Cert1913_real_primal_bound (x : Fin lpqOrder10Cert1913.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1913 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1913 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1913 lpqOrder10Cert1913_valid x h

def lpqOrder10Cert1914 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4788,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 9, 7, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1914_valid : lpqSparseCertificateCheck lpqOrder10Cert1914 = true := by
  decide +kernel

theorem lpqOrder10Cert1914_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1914 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1914_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1914.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1914 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1914 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1914 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1914 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1914 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1914 lpqOrder10Cert1914_semantic_valid) s

theorem lpqOrder10Cert1914_real_primal_bound (x : Fin lpqOrder10Cert1914.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1914 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1914 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1914 lpqOrder10Cert1914_valid x h

def lpqOrder10Cert1915 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4789,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 7, 7, 9, 2, 0, 0, 0, 7, 7, 6, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1915_valid : lpqSparseCertificateCheck lpqOrder10Cert1915 = true := by
  decide +kernel

theorem lpqOrder10Cert1915_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1915 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1915_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1915.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1915 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1915 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1915 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1915 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1915 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1915 lpqOrder10Cert1915_semantic_valid) s

theorem lpqOrder10Cert1915_real_primal_bound (x : Fin lpqOrder10Cert1915.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1915 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1915 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1915 lpqOrder10Cert1915_valid x h

def lpqOrder10Cert1916 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4790,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 9, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1916_valid : lpqSparseCertificateCheck lpqOrder10Cert1916 = true := by
  decide +kernel

theorem lpqOrder10Cert1916_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1916 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1916_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1916.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1916 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1916 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1916 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1916 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1916 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1916 lpqOrder10Cert1916_semantic_valid) s

theorem lpqOrder10Cert1916_real_primal_bound (x : Fin lpqOrder10Cert1916.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1916 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1916 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1916 lpqOrder10Cert1916_valid x h

def lpqOrder10Cert1917 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4791,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 9, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1917_valid : lpqSparseCertificateCheck lpqOrder10Cert1917 = true := by
  decide +kernel

theorem lpqOrder10Cert1917_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1917 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1917_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1917.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1917 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1917 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1917 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1917 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1917 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1917 lpqOrder10Cert1917_semantic_valid) s

theorem lpqOrder10Cert1917_real_primal_bound (x : Fin lpqOrder10Cert1917.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1917 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1917 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1917 lpqOrder10Cert1917_valid x h

def lpqOrder10Cert1918 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4795,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 1, 6, 9, 9, 9, 7, 5, 1, 1, 2, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 7, 6, 7, 7, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 7, 9, 1, 1, 2, 9],
  demands := [(0, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1918_valid : lpqSparseCertificateCheck lpqOrder10Cert1918 = true := by
  decide +kernel

theorem lpqOrder10Cert1918_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1918 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1918_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1918.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1918 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1918 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1918 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1918 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1918 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1918 lpqOrder10Cert1918_semantic_valid) s

theorem lpqOrder10Cert1918_real_primal_bound (x : Fin lpqOrder10Cert1918.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1918 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1918 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1918 lpqOrder10Cert1918_valid x h

def lpqOrder10Cert1919 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4796,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1919_valid : lpqSparseCertificateCheck lpqOrder10Cert1919 = true := by
  decide +kernel

theorem lpqOrder10Cert1919_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1919 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1919_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1919.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1919 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1919 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1919 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1919 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1919 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1919 lpqOrder10Cert1919_semantic_valid) s

theorem lpqOrder10Cert1919_real_primal_bound (x : Fin lpqOrder10Cert1919.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1919 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1919 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1919 lpqOrder10Cert1919_valid x h

end Erdos23
