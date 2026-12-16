module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1824 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4668,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 1, 6, 6, 2, 7, 9, 9, 2, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 9, 7, 4, 9, 0, 0, 0, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1824_valid : lpqSparseCertificateCheck lpqOrder10Cert1824 = true := by
  decide +kernel

theorem lpqOrder10Cert1824_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1824 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1824_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1824.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1824 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1824 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1824 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1824 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1824 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1824 lpqOrder10Cert1824_semantic_valid) s

theorem lpqOrder10Cert1824_real_primal_bound (x : Fin lpqOrder10Cert1824.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1824 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1824 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1824 lpqOrder10Cert1824_valid x h

def lpqOrder10Cert1825 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4669,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 1, 6, 6, 2, 7, 9, 9, 2, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 6, 9, 4, 9, 0, 0, 0, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1825_valid : lpqSparseCertificateCheck lpqOrder10Cert1825 = true := by
  decide +kernel

theorem lpqOrder10Cert1825_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1825 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1825_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1825.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1825 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1825 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1825 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1825 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1825 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1825 lpqOrder10Cert1825_semantic_valid) s

theorem lpqOrder10Cert1825_real_primal_bound (x : Fin lpqOrder10Cert1825.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1825 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1825 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1825 lpqOrder10Cert1825_valid x h

def lpqOrder10Cert1826 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4670,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 1, 6, 6, 2, 7, 9, 9, 2, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1826_valid : lpqSparseCertificateCheck lpqOrder10Cert1826 = true := by
  decide +kernel

theorem lpqOrder10Cert1826_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1826 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1826_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1826.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1826 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1826 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1826 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1826 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1826 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1826 lpqOrder10Cert1826_semantic_valid) s

theorem lpqOrder10Cert1826_real_primal_bound (x : Fin lpqOrder10Cert1826.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1826 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1826 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1826 lpqOrder10Cert1826_valid x h

def lpqOrder10Cert1827 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4671,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 3, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 6, 6, 6, 6, 1, 7, 7, 7, 8, 1, 6, 6, 6, 6, 6, 2, 7, 7, 8, 7, 2, 2, 2, 6, 6, 7, 3, 7, 8, 7, 3, 3, 3, 6, 6, 7, 7, 4, 8, 7, 4, 4, 4, 6, 6, 8, 8, 8, 5, 8, 2, 5, 5, 6, 6, 7, 7, 7, 8, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 7, 7, 2, 2, 6, 6, 8, 8, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1827_valid : lpqSparseCertificateCheck lpqOrder10Cert1827 = true := by
  decide +kernel

theorem lpqOrder10Cert1827_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1827 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1827_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1827.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1827 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1827 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1827 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1827 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1827 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1827 lpqOrder10Cert1827_semantic_valid) s

theorem lpqOrder10Cert1827_real_primal_bound (x : Fin lpqOrder10Cert1827.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1827 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1827 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1827 lpqOrder10Cert1827_valid x h

def lpqOrder10Cert1828 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4673,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1828_valid : lpqSparseCertificateCheck lpqOrder10Cert1828 = true := by
  decide +kernel

theorem lpqOrder10Cert1828_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1828 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1828_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1828.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1828 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1828 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1828 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1828 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1828 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1828 lpqOrder10Cert1828_semantic_valid) s

theorem lpqOrder10Cert1828_real_primal_bound (x : Fin lpqOrder10Cert1828.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1828 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1828 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1828 lpqOrder10Cert1828_valid x h

def lpqOrder10Cert1829 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4674,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1829_valid : lpqSparseCertificateCheck lpqOrder10Cert1829 = true := by
  decide +kernel

theorem lpqOrder10Cert1829_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1829 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1829_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1829.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1829 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1829 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1829 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1829 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1829 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1829 lpqOrder10Cert1829_semantic_valid) s

theorem lpqOrder10Cert1829_real_primal_bound (x : Fin lpqOrder10Cert1829.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1829 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1829 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1829 lpqOrder10Cert1829_valid x h

def lpqOrder10Cert1830 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4675,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1830_valid : lpqSparseCertificateCheck lpqOrder10Cert1830 = true := by
  decide +kernel

theorem lpqOrder10Cert1830_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1830 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1830_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1830.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1830 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1830 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1830 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1830 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1830 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1830 lpqOrder10Cert1830_semantic_valid) s

theorem lpqOrder10Cert1830_real_primal_bound (x : Fin lpqOrder10Cert1830.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1830 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1830 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1830 lpqOrder10Cert1830_valid x h

def lpqOrder10Cert1831 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4676,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1831_valid : lpqSparseCertificateCheck lpqOrder10Cert1831 = true := by
  decide +kernel

theorem lpqOrder10Cert1831_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1831 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1831_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1831.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1831 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1831 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1831 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1831 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1831 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1831 lpqOrder10Cert1831_semantic_valid) s

theorem lpqOrder10Cert1831_real_primal_bound (x : Fin lpqOrder10Cert1831.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1831 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1831 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1831 lpqOrder10Cert1831_valid x h

def lpqOrder10Cert1832 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4679,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1832_valid : lpqSparseCertificateCheck lpqOrder10Cert1832 = true := by
  decide +kernel

theorem lpqOrder10Cert1832_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1832 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1832_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1832.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1832 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1832 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1832 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1832 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1832 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1832 lpqOrder10Cert1832_semantic_valid) s

theorem lpqOrder10Cert1832_real_primal_bound (x : Fin lpqOrder10Cert1832.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1832 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1832 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1832 lpqOrder10Cert1832_valid x h

def lpqOrder10Cert1833 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4680,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1833_valid : lpqSparseCertificateCheck lpqOrder10Cert1833 = true := by
  decide +kernel

theorem lpqOrder10Cert1833_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1833 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1833_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1833.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1833 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1833 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1833 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1833 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1833 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1833 lpqOrder10Cert1833_semantic_valid) s

theorem lpqOrder10Cert1833_real_primal_bound (x : Fin lpqOrder10Cert1833.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1833 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1833 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1833 lpqOrder10Cert1833_valid x h

def lpqOrder10Cert1834 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4681,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1834_valid : lpqSparseCertificateCheck lpqOrder10Cert1834 = true := by
  decide +kernel

theorem lpqOrder10Cert1834_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1834 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1834_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1834.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1834 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1834 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1834 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1834 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1834 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1834 lpqOrder10Cert1834_semantic_valid) s

theorem lpqOrder10Cert1834_real_primal_bound (x : Fin lpqOrder10Cert1834.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1834 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1834 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1834 lpqOrder10Cert1834_valid x h

def lpqOrder10Cert1835 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4682,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1835_valid : lpqSparseCertificateCheck lpqOrder10Cert1835 = true := by
  decide +kernel

theorem lpqOrder10Cert1835_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1835 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1835_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1835.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1835 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1835 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1835 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1835 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1835 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1835 lpqOrder10Cert1835_semantic_valid) s

theorem lpqOrder10Cert1835_real_primal_bound (x : Fin lpqOrder10Cert1835.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1835 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1835 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1835 lpqOrder10Cert1835_valid x h

def lpqOrder10Cert1836 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4683,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1836_valid : lpqSparseCertificateCheck lpqOrder10Cert1836 = true := by
  decide +kernel

theorem lpqOrder10Cert1836_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1836 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1836_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1836.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1836 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1836 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1836 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1836 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1836 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1836 lpqOrder10Cert1836_semantic_valid) s

theorem lpqOrder10Cert1836_real_primal_bound (x : Fin lpqOrder10Cert1836.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1836 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1836 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1836 lpqOrder10Cert1836_valid x h

def lpqOrder10Cert1837 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4684,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1837_valid : lpqSparseCertificateCheck lpqOrder10Cert1837 = true := by
  decide +kernel

theorem lpqOrder10Cert1837_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1837 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1837_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1837.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1837 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1837 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1837 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1837 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1837 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1837 lpqOrder10Cert1837_semantic_valid) s

theorem lpqOrder10Cert1837_real_primal_bound (x : Fin lpqOrder10Cert1837.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1837 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1837 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1837 lpqOrder10Cert1837_valid x h

def lpqOrder10Cert1838 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4685,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1838_valid : lpqSparseCertificateCheck lpqOrder10Cert1838 = true := by
  decide +kernel

theorem lpqOrder10Cert1838_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1838 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1838_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1838.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1838 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1838 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1838 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1838 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1838 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1838 lpqOrder10Cert1838_semantic_valid) s

theorem lpqOrder10Cert1838_real_primal_bound (x : Fin lpqOrder10Cert1838.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1838 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1838 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1838 lpqOrder10Cert1838_valid x h

def lpqOrder10Cert1839 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4686,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 0, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1839_valid : lpqSparseCertificateCheck lpqOrder10Cert1839 = true := by
  decide +kernel

theorem lpqOrder10Cert1839_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1839 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1839_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1839.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1839 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1839 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1839 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1839 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1839 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1839 lpqOrder10Cert1839_semantic_valid) s

theorem lpqOrder10Cert1839_real_primal_bound (x : Fin lpqOrder10Cert1839.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1839 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1839 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1839 lpqOrder10Cert1839_valid x h

def lpqOrder10Cert1840 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4687,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 9, 9, 2, 2, 0, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1840_valid : lpqSparseCertificateCheck lpqOrder10Cert1840 = true := by
  decide +kernel

theorem lpqOrder10Cert1840_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1840 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1840_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1840.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1840 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1840 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1840 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1840 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1840 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1840 lpqOrder10Cert1840_semantic_valid) s

theorem lpqOrder10Cert1840_real_primal_bound (x : Fin lpqOrder10Cert1840.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1840 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1840 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1840 lpqOrder10Cert1840_valid x h

def lpqOrder10Cert1841 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4688,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 9, 9, 2, 2, 0, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1841_valid : lpqSparseCertificateCheck lpqOrder10Cert1841 = true := by
  decide +kernel

theorem lpqOrder10Cert1841_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1841 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1841_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1841.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1841 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1841 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1841 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1841 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1841 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1841 lpqOrder10Cert1841_semantic_valid) s

theorem lpqOrder10Cert1841_real_primal_bound (x : Fin lpqOrder10Cert1841.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1841 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1841 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1841 lpqOrder10Cert1841_valid x h

def lpqOrder10Cert1842 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4689,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1842_valid : lpqSparseCertificateCheck lpqOrder10Cert1842 = true := by
  decide +kernel

theorem lpqOrder10Cert1842_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1842 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1842_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1842.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1842 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1842 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1842 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1842 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1842 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1842 lpqOrder10Cert1842_semantic_valid) s

theorem lpqOrder10Cert1842_real_primal_bound (x : Fin lpqOrder10Cert1842.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1842 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1842 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1842 lpqOrder10Cert1842_valid x h

def lpqOrder10Cert1843 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4695,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 1, 2, 6, 6, 2, 9, 8, 9, 2, 0, 2, 2, 7, 7, 9, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 2, 6, 6, 9, 9, 8, 5, 2, 3, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 7, 8, 9, 0, 0, 8, 2, 6, 6, 9, 9, 8, 9, 2, 3, 2, 9],
  demands := [(0, 5), (1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1843_valid : lpqSparseCertificateCheck lpqOrder10Cert1843 = true := by
  decide +kernel

theorem lpqOrder10Cert1843_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1843 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1843_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1843.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1843 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1843 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1843 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1843 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1843 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1843 lpqOrder10Cert1843_semantic_valid) s

theorem lpqOrder10Cert1843_real_primal_bound (x : Fin lpqOrder10Cert1843.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1843 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1843 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1843 lpqOrder10Cert1843_valid x h

def lpqOrder10Cert1844 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4696,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 0, 2, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 6, 6, 9, 9, 8, 5, 2, 3, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 3, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 6, 9, 9, 8, 9, 2, 3, 2, 9],
  demands := [(0, 5), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1844_valid : lpqSparseCertificateCheck lpqOrder10Cert1844 = true := by
  decide +kernel

theorem lpqOrder10Cert1844_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1844 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1844_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1844.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1844 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1844 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1844 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1844 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1844 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1844 lpqOrder10Cert1844_semantic_valid) s

theorem lpqOrder10Cert1844_real_primal_bound (x : Fin lpqOrder10Cert1844.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1844 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1844 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1844 lpqOrder10Cert1844_valid x h

def lpqOrder10Cert1845 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4697,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 1, 2, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 2, 6, 6, 9, 9, 8, 5, 2, 3, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 6, 6, 9, 9, 8, 9, 2, 3, 2, 9],
  demands := [(0, 5), (1, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1845_valid : lpqSparseCertificateCheck lpqOrder10Cert1845 = true := by
  decide +kernel

theorem lpqOrder10Cert1845_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1845 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1845_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1845.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1845 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1845 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1845 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1845 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1845 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1845 lpqOrder10Cert1845_semantic_valid) s

theorem lpqOrder10Cert1845_real_primal_bound (x : Fin lpqOrder10Cert1845.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1845 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1845 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1845 lpqOrder10Cert1845_valid x h

def lpqOrder10Cert1846 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4698,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 0, 2, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 8, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 2, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 8, 2, 3, 2, 9],
  demands := [(1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1846_valid : lpqSparseCertificateCheck lpqOrder10Cert1846 = true := by
  decide +kernel

theorem lpqOrder10Cert1846_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1846 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1846_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1846.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1846 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1846 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1846 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1846 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1846 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1846 lpqOrder10Cert1846_semantic_valid) s

theorem lpqOrder10Cert1846_real_primal_bound (x : Fin lpqOrder10Cert1846.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1846 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1846 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1846 lpqOrder10Cert1846_valid x h

def lpqOrder10Cert1847 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4699,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 3, 3, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 9, 9, 8, 2, 0, 0, 2, 7, 7, 9, 3, 9, 8, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 6, 7, 8, 5, 0, 0, 5, 4, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 8, 6, 7, 8, 8, 0, 0, 8, 4, 6, 6, 9, 9, 9, 8, 2, 3, 4, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1847_valid : lpqSparseCertificateCheck lpqOrder10Cert1847 = true := by
  decide +kernel

theorem lpqOrder10Cert1847_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1847 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1847_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1847.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1847 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1847 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1847 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1847 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1847 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1847 lpqOrder10Cert1847_semantic_valid) s

theorem lpqOrder10Cert1847_real_primal_bound (x : Fin lpqOrder10Cert1847.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1847 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1847 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1847 lpqOrder10Cert1847_valid x h

def lpqOrder10Cert1848 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4700,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 2, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 8, 2, 3, 2, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1848_valid : lpqSparseCertificateCheck lpqOrder10Cert1848 = true := by
  decide +kernel

theorem lpqOrder10Cert1848_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1848 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1848_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1848.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1848 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1848 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1848 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1848 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1848 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1848 lpqOrder10Cert1848_semantic_valid) s

theorem lpqOrder10Cert1848_real_primal_bound (x : Fin lpqOrder10Cert1848.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1848 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1848 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1848 lpqOrder10Cert1848_valid x h

def lpqOrder10Cert1849 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4701,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 2, 2, 6, 1, 6, 7, 8, 8, 1, 1, 2, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 6, 6, 8, 8, 4, 8, 2, 3, 4, 4, 6, 6, 8, 8, 8, 5, 2, 3, 5, 2, 6, 6, 6, 7, 8, 8, 6, 0, 2, 2, 7, 7, 6, 7, 8, 8, 0, 7, 3, 3, 6, 6, 8, 8, 8, 8, 2, 3, 8, 2, 6, 6, 9, 9, 9, 8, 2, 3, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1849_valid : lpqSparseCertificateCheck lpqOrder10Cert1849 = true := by
  decide +kernel

theorem lpqOrder10Cert1849_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1849 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1849_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1849.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1849 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1849 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1849 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1849 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1849 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1849 lpqOrder10Cert1849_semantic_valid) s

theorem lpqOrder10Cert1849_real_primal_bound (x : Fin lpqOrder10Cert1849.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1849 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1849 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1849 lpqOrder10Cert1849_valid x h

def lpqOrder10Cert1850 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4702,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 0, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 8, 2, 3, 2, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1850_valid : lpqSparseCertificateCheck lpqOrder10Cert1850 = true := by
  decide +kernel

theorem lpqOrder10Cert1850_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1850 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1850_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1850.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1850 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1850 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1850 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1850 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1850 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1850 lpqOrder10Cert1850_semantic_valid) s

theorem lpqOrder10Cert1850_real_primal_bound (x : Fin lpqOrder10Cert1850.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1850 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1850 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1850 lpqOrder10Cert1850_valid x h

def lpqOrder10Cert1851 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4703,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 8, 2, 3, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1851_valid : lpqSparseCertificateCheck lpqOrder10Cert1851 = true := by
  decide +kernel

theorem lpqOrder10Cert1851_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1851 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1851_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1851.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1851 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1851 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1851 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1851 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1851 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1851 lpqOrder10Cert1851_semantic_valid) s

theorem lpqOrder10Cert1851_real_primal_bound (x : Fin lpqOrder10Cert1851.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1851 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1851 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1851 lpqOrder10Cert1851_valid x h

def lpqOrder10Cert1852 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4705,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 0, 7, 7, 2, 7, 8, 9, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 7, 7, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 7, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1852_valid : lpqSparseCertificateCheck lpqOrder10Cert1852 = true := by
  decide +kernel

theorem lpqOrder10Cert1852_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1852 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1852_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1852.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1852 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1852 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1852 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1852 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1852 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1852 lpqOrder10Cert1852_semantic_valid) s

theorem lpqOrder10Cert1852_real_primal_bound (x : Fin lpqOrder10Cert1852.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1852 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1852 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1852 lpqOrder10Cert1852_valid x h

def lpqOrder10Cert1853 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4708,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 8, 7, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 6, 6, 7, 4, 9, 0, 4, 0, 3, 6, 9, 9, 9, 7, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 6, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 7, 9, 0, 0, 8, 1, 6, 9, 9, 9, 7, 9, 1, 3, 1, 9],
  demands := [(0, 5), (1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1853_valid : lpqSparseCertificateCheck lpqOrder10Cert1853 = true := by
  decide +kernel

theorem lpqOrder10Cert1853_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1853 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1853_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1853.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1853 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1853 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1853 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1853 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1853 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1853 lpqOrder10Cert1853_semantic_valid) s

theorem lpqOrder10Cert1853_real_primal_bound (x : Fin lpqOrder10Cert1853.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1853 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1853 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1853 lpqOrder10Cert1853_valid x h

def lpqOrder10Cert1854 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4709,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1854_valid : lpqSparseCertificateCheck lpqOrder10Cert1854 = true := by
  decide +kernel

theorem lpqOrder10Cert1854_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1854 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1854_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1854.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1854 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1854 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1854 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1854 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1854 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1854 lpqOrder10Cert1854_semantic_valid) s

theorem lpqOrder10Cert1854_real_primal_bound (x : Fin lpqOrder10Cert1854.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1854 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1854 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1854 lpqOrder10Cert1854_valid x h

def lpqOrder10Cert1855 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4710,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 8, 9, 9, 1, 0, 1, 1, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 4, 7, 9, 9, 7, 4, 9, 0, 4, 0, 4, 6, 9, 9, 8, 9, 5, 1, 4, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 6, 6, 7, 7, 9, 0, 7, 0, 4, 8, 8, 8, 8, 7, 9, 0, 0, 8, 1, 6, 9, 9, 8, 9, 9, 1, 4, 1, 9],
  demands := [(0, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1855_valid : lpqSparseCertificateCheck lpqOrder10Cert1855 = true := by
  decide +kernel

theorem lpqOrder10Cert1855_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1855 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1855_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1855.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1855 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1855 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1855 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1855 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1855 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1855 lpqOrder10Cert1855_semantic_valid) s

theorem lpqOrder10Cert1855_real_primal_bound (x : Fin lpqOrder10Cert1855.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1855 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1855 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1855 lpqOrder10Cert1855_valid x h

def lpqOrder10Cert1856 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4711,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1856_valid : lpqSparseCertificateCheck lpqOrder10Cert1856 = true := by
  decide +kernel

theorem lpqOrder10Cert1856_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1856 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1856_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1856.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1856 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1856 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1856 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1856 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1856 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1856 lpqOrder10Cert1856_semantic_valid) s

theorem lpqOrder10Cert1856_real_primal_bound (x : Fin lpqOrder10Cert1856.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1856 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1856 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1856 lpqOrder10Cert1856_valid x h

def lpqOrder10Cert1857 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4712,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 4, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 8, 9, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 1, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 9, 6, 7, 4, 9, 0, 4, 0, 4, 6, 9, 6, 9, 9, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 6, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 7, 9, 0, 0, 8, 1, 6, 9, 6, 9, 9, 9, 1, 3, 1, 9],
  demands := [(0, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1857_valid : lpqSparseCertificateCheck lpqOrder10Cert1857 = true := by
  decide +kernel

theorem lpqOrder10Cert1857_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1857 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1857_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1857.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1857 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1857 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1857 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1857 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1857 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1857 lpqOrder10Cert1857_semantic_valid) s

theorem lpqOrder10Cert1857_real_primal_bound (x : Fin lpqOrder10Cert1857.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1857 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1857 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1857 lpqOrder10Cert1857_valid x h

def lpqOrder10Cert1858 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4713,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 0, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1858_valid : lpqSparseCertificateCheck lpqOrder10Cert1858 = true := by
  decide +kernel

theorem lpqOrder10Cert1858_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1858 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1858_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1858.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1858 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1858 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1858 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1858 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1858 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1858 lpqOrder10Cert1858_semantic_valid) s

theorem lpqOrder10Cert1858_real_primal_bound (x : Fin lpqOrder10Cert1858.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1858 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1858 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1858 lpqOrder10Cert1858_valid x h

def lpqOrder10Cert1859 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4714,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 7, 9, 8, 2, 2, 0, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 3, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 6, 8, 8, 8, 0, 0, 8, 3, 6, 6, 9, 9, 9, 8, 2, 2, 3, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1859_valid : lpqSparseCertificateCheck lpqOrder10Cert1859 = true := by
  decide +kernel

theorem lpqOrder10Cert1859_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1859 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1859_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1859.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1859 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1859 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1859 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1859 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1859 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1859 lpqOrder10Cert1859_semantic_valid) s

theorem lpqOrder10Cert1859_real_primal_bound (x : Fin lpqOrder10Cert1859.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1859 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1859 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1859 lpqOrder10Cert1859_valid x h

def lpqOrder10Cert1860 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4715,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1860_valid : lpqSparseCertificateCheck lpqOrder10Cert1860 = true := by
  decide +kernel

theorem lpqOrder10Cert1860_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1860 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1860_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1860.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1860 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1860 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1860 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1860 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1860 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1860 lpqOrder10Cert1860_semantic_valid) s

theorem lpqOrder10Cert1860_real_primal_bound (x : Fin lpqOrder10Cert1860.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1860 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1860 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1860 lpqOrder10Cert1860_valid x h

def lpqOrder10Cert1861 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4720,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 8, 9, 1, 3, 8, 1, 9, 9, 9, 9, 7, 9, 0, 0, 1, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1861_valid : lpqSparseCertificateCheck lpqOrder10Cert1861 = true := by
  decide +kernel

theorem lpqOrder10Cert1861_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1861 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1861_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1861.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1861 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1861 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1861 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1861 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1861 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1861 lpqOrder10Cert1861_semantic_valid) s

theorem lpqOrder10Cert1861_real_primal_bound (x : Fin lpqOrder10Cert1861.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1861 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1861 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1861 lpqOrder10Cert1861_valid x h

def lpqOrder10Cert1862 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4721,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 4, 6, 9, 9, 9, 9, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 1, 7, 6, 6, 7, 7, 9, 0, 7, 3, 3, 6, 8, 8, 8, 8, 9, 1, 3, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1862_valid : lpqSparseCertificateCheck lpqOrder10Cert1862 = true := by
  decide +kernel

theorem lpqOrder10Cert1862_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1862 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1862_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1862.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1862 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1862 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1862 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1862 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1862 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1862 lpqOrder10Cert1862_semantic_valid) s

theorem lpqOrder10Cert1862_real_primal_bound (x : Fin lpqOrder10Cert1862.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1862 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1862 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1862 lpqOrder10Cert1862_valid x h

def lpqOrder10Cert1863 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4722,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 8, 9, 1, 3, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1863_valid : lpqSparseCertificateCheck lpqOrder10Cert1863 = true := by
  decide +kernel

theorem lpqOrder10Cert1863_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1863 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1863_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1863.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1863 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1863 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1863 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1863 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1863 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1863 lpqOrder10Cert1863_semantic_valid) s

theorem lpqOrder10Cert1863_real_primal_bound (x : Fin lpqOrder10Cert1863.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1863 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1863 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1863 lpqOrder10Cert1863_valid x h

def lpqOrder10Cert1864 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4725,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 4, 6, 9, 9, 9, 9, 5, 1, 3, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 6, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1864_valid : lpqSparseCertificateCheck lpqOrder10Cert1864 = true := by
  decide +kernel

theorem lpqOrder10Cert1864_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1864 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1864_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1864.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1864 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1864 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1864 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1864 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1864 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1864 lpqOrder10Cert1864_semantic_valid) s

theorem lpqOrder10Cert1864_real_primal_bound (x : Fin lpqOrder10Cert1864.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1864 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1864 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1864 lpqOrder10Cert1864_valid x h

def lpqOrder10Cert1865 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4726,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 3, 7, 8, 8, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 6, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1865_valid : lpqSparseCertificateCheck lpqOrder10Cert1865 = true := by
  decide +kernel

theorem lpqOrder10Cert1865_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1865 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1865_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1865.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1865 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1865 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1865 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1865 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1865 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1865 lpqOrder10Cert1865_semantic_valid) s

theorem lpqOrder10Cert1865_real_primal_bound (x : Fin lpqOrder10Cert1865.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1865 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1865 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1865 lpqOrder10Cert1865_valid x h

def lpqOrder10Cert1866 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4727,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 9, 0, 3, 3, 0, 7, 8, 8, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 7, 7, 5, 0, 0, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 8, 9, 1, 3, 8, 1, 9, 9, 9, 7, 7, 9, 0, 0, 1, 9],
  demands := [(3, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1866_valid : lpqSparseCertificateCheck lpqOrder10Cert1866 = true := by
  decide +kernel

theorem lpqOrder10Cert1866_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1866 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1866_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1866.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1866 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1866 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1866 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1866 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1866 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1866 lpqOrder10Cert1866_semantic_valid) s

theorem lpqOrder10Cert1866_real_primal_bound (x : Fin lpqOrder10Cert1866.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1866 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1866 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1866 lpqOrder10Cert1866_valid x h

def lpqOrder10Cert1867 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4728,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1867_valid : lpqSparseCertificateCheck lpqOrder10Cert1867 = true := by
  decide +kernel

theorem lpqOrder10Cert1867_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1867 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1867_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1867.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1867 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1867 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1867 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1867 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1867 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1867 lpqOrder10Cert1867_semantic_valid) s

theorem lpqOrder10Cert1867_real_primal_bound (x : Fin lpqOrder10Cert1867.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1867 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1867 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1867 lpqOrder10Cert1867_valid x h

def lpqOrder10Cert1868 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4729,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 9, 7, 8, 1, 0, 1, 1, 6, 6, 2, 9, 7, 8, 2, 0, 2, 2, 7, 9, 9, 3, 7, 9, 0, 3, 0, 3, 7, 6, 6, 7, 4, 8, 0, 4, 0, 3, 8, 8, 8, 9, 7, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 6, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 7, 7, 8, 0, 0, 8, 1, 6, 9, 9, 9, 7, 9, 1, 3, 1, 9],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1868_valid : lpqSparseCertificateCheck lpqOrder10Cert1868 = true := by
  decide +kernel

theorem lpqOrder10Cert1868_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1868 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1868_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1868.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1868 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1868 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1868 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1868 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1868 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1868 lpqOrder10Cert1868_semantic_valid) s

theorem lpqOrder10Cert1868_real_primal_bound (x : Fin lpqOrder10Cert1868.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1868 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1868 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1868 lpqOrder10Cert1868_valid x h

def lpqOrder10Cert1869 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4730,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1869_valid : lpqSparseCertificateCheck lpqOrder10Cert1869 = true := by
  decide +kernel

theorem lpqOrder10Cert1869_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1869 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1869_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1869.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1869 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1869 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1869 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1869 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1869 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1869 lpqOrder10Cert1869_semantic_valid) s

theorem lpqOrder10Cert1869_real_primal_bound (x : Fin lpqOrder10Cert1869.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1869 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1869 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1869 lpqOrder10Cert1869_valid x h

def lpqOrder10Cert1870 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4731,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 9, 9, 8, 1, 0, 1, 1, 6, 6, 2, 7, 7, 8, 2, 0, 2, 1, 7, 9, 6, 3, 7, 9, 0, 3, 0, 3, 7, 9, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 6, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 7, 7, 8, 0, 0, 8, 1, 6, 9, 6, 9, 9, 9, 1, 3, 1, 9],
  demands := [(2, 3), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1870_valid : lpqSparseCertificateCheck lpqOrder10Cert1870 = true := by
  decide +kernel

theorem lpqOrder10Cert1870_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1870 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1870_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1870.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1870 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1870 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1870 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1870 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1870 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1870 lpqOrder10Cert1870_semantic_valid) s

theorem lpqOrder10Cert1870_real_primal_bound (x : Fin lpqOrder10Cert1870.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1870 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1870 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1870 lpqOrder10Cert1870_valid x h

def lpqOrder10Cert1871 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4732,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 0, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 0, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1871_valid : lpqSparseCertificateCheck lpqOrder10Cert1871 = true := by
  decide +kernel

theorem lpqOrder10Cert1871_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1871 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1871_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1871.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1871 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1871 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1871 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1871 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1871 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1871 lpqOrder10Cert1871_semantic_valid) s

theorem lpqOrder10Cert1871_real_primal_bound (x : Fin lpqOrder10Cert1871.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1871 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1871 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1871 lpqOrder10Cert1871_valid x h

end Erdos23
