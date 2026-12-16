module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4909,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 7, 7, 8, 2, 0, 0, 0, 7, 7, 6, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 8, 0, 4, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2016_valid : lpqSparseCertificateCheck lpqOrder10Cert2016 = true := by
  decide +kernel

theorem lpqOrder10Cert2016_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2016 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2016_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2016.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2016 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2016 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2016 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2016 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2016 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2016 lpqOrder10Cert2016_semantic_valid) s

theorem lpqOrder10Cert2016_real_primal_bound (x : Fin lpqOrder10Cert2016.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2016 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2016 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2016 lpqOrder10Cert2016_valid x h

def lpqOrder10Cert2017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4910,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 0, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 0, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2017_valid : lpqSparseCertificateCheck lpqOrder10Cert2017 = true := by
  decide +kernel

theorem lpqOrder10Cert2017_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2017 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2017_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2017.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2017 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2017 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2017 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2017 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2017 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2017 lpqOrder10Cert2017_semantic_valid) s

theorem lpqOrder10Cert2017_real_primal_bound (x : Fin lpqOrder10Cert2017.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2017 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2017 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2017 lpqOrder10Cert2017_valid x h

def lpqOrder10Cert2018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4911,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 1, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 7, 6, 7, 7, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 3, 6, 9, 6, 9, 9, 9, 1, 1, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2018_valid : lpqSparseCertificateCheck lpqOrder10Cert2018 = true := by
  decide +kernel

theorem lpqOrder10Cert2018_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2018 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2018_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2018.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2018 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2018 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2018 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2018 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2018 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2018 lpqOrder10Cert2018_semantic_valid) s

theorem lpqOrder10Cert2018_real_primal_bound (x : Fin lpqOrder10Cert2018.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2018 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2018 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2018 lpqOrder10Cert2018_valid x h

def lpqOrder10Cert2019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4912,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 0, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2019_valid : lpqSparseCertificateCheck lpqOrder10Cert2019 = true := by
  decide +kernel

theorem lpqOrder10Cert2019_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2019 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2019_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2019.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2019 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2019 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2019 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2019 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2019 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2019 lpqOrder10Cert2019_semantic_valid) s

theorem lpqOrder10Cert2019_real_primal_bound (x : Fin lpqOrder10Cert2019.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2019 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2019 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2019 lpqOrder10Cert2019_valid x h

def lpqOrder10Cert2020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4914,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 2, 6, 1, 6, 7, 7, 9, 1, 1, 1, 2, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 6, 6, 9, 9, 9, 5, 2, 3, 2, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 2, 7, 7, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 7, 9, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2020_valid : lpqSparseCertificateCheck lpqOrder10Cert2020 = true := by
  decide +kernel

theorem lpqOrder10Cert2020_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2020 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2020_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2020.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2020 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2020 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2020 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2020 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2020 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2020 lpqOrder10Cert2020_semantic_valid) s

theorem lpqOrder10Cert2020_real_primal_bound (x : Fin lpqOrder10Cert2020.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2020 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2020 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2020 lpqOrder10Cert2020_valid x h

def lpqOrder10Cert2021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4915,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 2, 6, 1, 6, 7, 7, 9, 1, 1, 1, 2, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 9, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 4, 4, 6, 6, 9, 9, 9, 5, 2, 3, 3, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 2, 7, 7, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 6, 8, 8, 9, 0, 0, 8, 3, 6, 6, 9, 9, 9, 9, 2, 3, 3, 9],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2021_valid : lpqSparseCertificateCheck lpqOrder10Cert2021 = true := by
  decide +kernel

theorem lpqOrder10Cert2021_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2021 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2021_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2021.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2021 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2021 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2021 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2021 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2021 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2021 lpqOrder10Cert2021_semantic_valid) s

theorem lpqOrder10Cert2021_real_primal_bound (x : Fin lpqOrder10Cert2021.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2021 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2021 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2021 lpqOrder10Cert2021_valid x h

def lpqOrder10Cert2022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4916,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 2, 6, 1, 6, 7, 7, 9, 1, 1, 1, 2, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 6, 6, 9, 9, 9, 5, 2, 3, 2, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 2, 7, 7, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2022_valid : lpqSparseCertificateCheck lpqOrder10Cert2022 = true := by
  decide +kernel

theorem lpqOrder10Cert2022_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2022 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2022_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2022.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2022 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2022 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2022 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2022 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2022 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2022 lpqOrder10Cert2022_semantic_valid) s

theorem lpqOrder10Cert2022_real_primal_bound (x : Fin lpqOrder10Cert2022.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2022 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2022 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2022 lpqOrder10Cert2022_valid x h

def lpqOrder10Cert2023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4917,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 2, 6, 1, 6, 7, 7, 8, 1, 1, 1, 2, 6, 6, 2, 9, 9, 8, 2, 0, 2, 2, 7, 7, 9, 3, 7, 9, 0, 3, 0, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 2, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 7, 7, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2023_valid : lpqSparseCertificateCheck lpqOrder10Cert2023 = true := by
  decide +kernel

theorem lpqOrder10Cert2023_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2023 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2023_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2023.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2023 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2023 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2023 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2023 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2023 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2023 lpqOrder10Cert2023_semantic_valid) s

theorem lpqOrder10Cert2023_real_primal_bound (x : Fin lpqOrder10Cert2023.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2023 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2023 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2023 lpqOrder10Cert2023_valid x h

def lpqOrder10Cert2024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4918,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 2, 6, 1, 6, 7, 7, 8, 1, 1, 1, 2, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 2, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 6, 8, 7, 8, 0, 0, 8, 3, 6, 6, 9, 9, 9, 9, 2, 3, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2024_valid : lpqSparseCertificateCheck lpqOrder10Cert2024 = true := by
  decide +kernel

theorem lpqOrder10Cert2024_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2024 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2024_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2024.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2024 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2024 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2024 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2024 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2024 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2024 lpqOrder10Cert2024_semantic_valid) s

theorem lpqOrder10Cert2024_real_primal_bound (x : Fin lpqOrder10Cert2024.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2024 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2024 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2024 lpqOrder10Cert2024_valid x h

def lpqOrder10Cert2025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4919,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 2, 6, 1, 6, 7, 7, 8, 1, 1, 1, 2, 6, 6, 2, 8, 9, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 2, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 8, 7, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2025_valid : lpqSparseCertificateCheck lpqOrder10Cert2025 = true := by
  decide +kernel

theorem lpqOrder10Cert2025_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2025 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2025_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2025.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2025 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2025 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2025 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2025 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2025 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2025 lpqOrder10Cert2025_semantic_valid) s

theorem lpqOrder10Cert2025_real_primal_bound (x : Fin lpqOrder10Cert2025.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2025 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2025 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2025 lpqOrder10Cert2025_valid x h

def lpqOrder10Cert2026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4920,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 2, 6, 1, 6, 7, 7, 8, 1, 1, 0, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 2, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2026_valid : lpqSparseCertificateCheck lpqOrder10Cert2026 = true := by
  decide +kernel

theorem lpqOrder10Cert2026_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2026 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2026_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2026.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2026 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2026 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2026 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2026 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2026 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2026 lpqOrder10Cert2026_semantic_valid) s

theorem lpqOrder10Cert2026_real_primal_bound (x : Fin lpqOrder10Cert2026.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2026 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2026 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2026 lpqOrder10Cert2026_valid x h

def lpqOrder10Cert2027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4921,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 2, 6, 1, 6, 7, 7, 8, 1, 1, 1, 2, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 8, 0, 3, 3, 3, 7, 7, 9, 7, 4, 8, 0, 4, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 2, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 6, 8, 8, 8, 0, 0, 8, 3, 6, 6, 9, 9, 9, 9, 2, 3, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2027_valid : lpqSparseCertificateCheck lpqOrder10Cert2027 = true := by
  decide +kernel

theorem lpqOrder10Cert2027_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2027 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2027_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2027.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2027 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2027 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2027 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2027 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2027 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2027 lpqOrder10Cert2027_semantic_valid) s

theorem lpqOrder10Cert2027_real_primal_bound (x : Fin lpqOrder10Cert2027.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2027 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2027 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2027 lpqOrder10Cert2027_valid x h

def lpqOrder10Cert2028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4922,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 2, 6, 1, 6, 7, 7, 8, 1, 1, 1, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 2, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2028_valid : lpqSparseCertificateCheck lpqOrder10Cert2028 = true := by
  decide +kernel

theorem lpqOrder10Cert2028_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2028 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2028_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2028.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2028 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2028 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2028 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2028 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2028 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2028 lpqOrder10Cert2028_semantic_valid) s

theorem lpqOrder10Cert2028_real_primal_bound (x : Fin lpqOrder10Cert2028.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2028 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2028 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2028 lpqOrder10Cert2028_valid x h

def lpqOrder10Cert2029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4924,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 7, 7, 9, 2, 2, 2, 0, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2029_valid : lpqSparseCertificateCheck lpqOrder10Cert2029 = true := by
  decide +kernel

theorem lpqOrder10Cert2029_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2029 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2029_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2029.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2029 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2029 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2029 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2029 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2029 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2029 lpqOrder10Cert2029_semantic_valid) s

theorem lpqOrder10Cert2029_real_primal_bound (x : Fin lpqOrder10Cert2029.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2029 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2029 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2029 lpqOrder10Cert2029_valid x h

def lpqOrder10Cert2030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4925,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 7, 7, 8, 2, 2, 2, 0, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2030_valid : lpqSparseCertificateCheck lpqOrder10Cert2030 = true := by
  decide +kernel

theorem lpqOrder10Cert2030_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2030 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2030_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2030.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2030 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2030 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2030 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2030 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2030 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2030 lpqOrder10Cert2030_semantic_valid) s

theorem lpqOrder10Cert2030_real_primal_bound (x : Fin lpqOrder10Cert2030.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2030 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2030 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2030 lpqOrder10Cert2030_valid x h

def lpqOrder10Cert2031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4926,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 7, 2, 0, 2, 0, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 8, 8, 7, 4, 7, 0, 4, 4, 4, 7, 9, 6, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2031_valid : lpqSparseCertificateCheck lpqOrder10Cert2031 = true := by
  decide +kernel

theorem lpqOrder10Cert2031_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2031 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2031_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2031.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2031 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2031 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2031 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2031 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2031 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2031 lpqOrder10Cert2031_semantic_valid) s

theorem lpqOrder10Cert2031_real_primal_bound (x : Fin lpqOrder10Cert2031.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2031 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2031 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2031 lpqOrder10Cert2031_valid x h

def lpqOrder10Cert2032 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4927,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 8, 8, 7, 4, 7, 0, 4, 4, 4, 7, 9, 9, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 1, 7, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 8, 8, 8, 8, 7, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2032_valid : lpqSparseCertificateCheck lpqOrder10Cert2032 = true := by
  decide +kernel

theorem lpqOrder10Cert2032_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2032 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2032_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2032.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2032 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2032 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2032 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2032 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2032 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2032 lpqOrder10Cert2032_semantic_valid) s

theorem lpqOrder10Cert2032_real_primal_bound (x : Fin lpqOrder10Cert2032.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2032 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2032 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2032 lpqOrder10Cert2032_valid x h

def lpqOrder10Cert2033 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4928,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 7, 7, 8, 2, 2, 2, 0, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2033_valid : lpqSparseCertificateCheck lpqOrder10Cert2033 = true := by
  decide +kernel

theorem lpqOrder10Cert2033_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2033 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2033_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2033.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2033 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2033 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2033 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2033 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2033 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2033 lpqOrder10Cert2033_semantic_valid) s

theorem lpqOrder10Cert2033_real_primal_bound (x : Fin lpqOrder10Cert2033.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2033 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2033 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2033 lpqOrder10Cert2033_valid x h

def lpqOrder10Cert2034 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4929,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 1, 0, 6, 1, 6, 8, 8, 7, 1, 0, 1, 0, 6, 6, 2, 8, 8, 7, 2, 0, 2, 0, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 8, 8, 7, 4, 7, 0, 4, 4, 4, 7, 6, 6, 7, 7, 5, 0, 5, 3, 5, 6, 6, 6, 7, 7, 7, 6, 0, 1, 0, 7, 6, 6, 7, 7, 7, 0, 7, 3, 0, 6, 8, 8, 8, 8, 7, 1, 3, 8, 3, 9, 6, 6, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2034_valid : lpqSparseCertificateCheck lpqOrder10Cert2034 = true := by
  decide +kernel

theorem lpqOrder10Cert2034_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2034 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2034_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2034.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2034 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2034 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2034 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2034 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2034 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2034 lpqOrder10Cert2034_semantic_valid) s

theorem lpqOrder10Cert2034_real_primal_bound (x : Fin lpqOrder10Cert2034.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2034 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2034 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2034 lpqOrder10Cert2034_valid x h

def lpqOrder10Cert2035 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4930,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 8, 8, 7, 1, 0, 1, 0, 6, 6, 2, 8, 8, 7, 2, 0, 2, 0, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 8, 8, 7, 4, 7, 0, 4, 4, 4, 7, 6, 6, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2035_valid : lpqSparseCertificateCheck lpqOrder10Cert2035 = true := by
  decide +kernel

theorem lpqOrder10Cert2035_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2035 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2035_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2035.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2035 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2035 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2035 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2035 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2035 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2035 lpqOrder10Cert2035_semantic_valid) s

theorem lpqOrder10Cert2035_real_primal_bound (x : Fin lpqOrder10Cert2035.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2035 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2035 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2035 lpqOrder10Cert2035_valid x h

def lpqOrder10Cert2036 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4931,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 9, 9, 9, 1, 0, 0, 1, 6, 6, 2, 7, 7, 7, 2, 0, 0, 0, 7, 9, 6, 3, 7, 7, 0, 3, 3, 3, 7, 9, 6, 7, 4, 7, 0, 4, 4, 4, 7, 9, 6, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 6, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2036_valid : lpqSparseCertificateCheck lpqOrder10Cert2036 = true := by
  decide +kernel

theorem lpqOrder10Cert2036_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2036 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2036_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2036.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2036 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2036 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2036 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2036 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2036 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2036 lpqOrder10Cert2036_semantic_valid) s

theorem lpqOrder10Cert2036_real_primal_bound (x : Fin lpqOrder10Cert2036.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2036 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2036 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2036 lpqOrder10Cert2036_valid x h

def lpqOrder10Cert2037 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4932,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 1, 6, 1, 6, 9, 9, 9, 1, 0, 0, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 9, 9, 3, 7, 7, 0, 3, 3, 3, 7, 9, 9, 7, 4, 7, 0, 4, 4, 4, 7, 9, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 1, 7, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 6, 6, 8, 8, 8, 0, 0, 8, 3, 6, 9, 9, 9, 9, 9, 1, 3, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2037_valid : lpqSparseCertificateCheck lpqOrder10Cert2037 = true := by
  decide +kernel

theorem lpqOrder10Cert2037_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2037 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2037_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2037.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2037 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2037 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2037 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2037 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2037 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2037 lpqOrder10Cert2037_semantic_valid) s

theorem lpqOrder10Cert2037_real_primal_bound (x : Fin lpqOrder10Cert2037.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2037 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2037 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2037 lpqOrder10Cert2037_valid x h

def lpqOrder10Cert2038 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4933,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 9, 9, 9, 1, 0, 0, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 9, 9, 3, 7, 7, 0, 3, 3, 3, 7, 9, 9, 7, 4, 7, 0, 4, 4, 4, 7, 9, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 6, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2038_valid : lpqSparseCertificateCheck lpqOrder10Cert2038 = true := by
  decide +kernel

theorem lpqOrder10Cert2038_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2038 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2038_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2038.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2038 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2038 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2038 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2038 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2038 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2038 lpqOrder10Cert2038_semantic_valid) s

theorem lpqOrder10Cert2038_real_primal_bound (x : Fin lpqOrder10Cert2038.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2038 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2038 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2038 lpqOrder10Cert2038_valid x h

def lpqOrder10Cert2039 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4935,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 1, 6, 1, 6, 8, 9, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 7, 2, 0, 2, 1, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 9, 6, 7, 4, 7, 0, 4, 0, 4, 7, 9, 6, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 1, 7, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 8, 8, 8, 7, 7, 0, 0, 8, 1, 6, 9, 6, 9, 9, 9, 1, 3, 1, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2039_valid : lpqSparseCertificateCheck lpqOrder10Cert2039 = true := by
  decide +kernel

theorem lpqOrder10Cert2039_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2039 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2039_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2039.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2039 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2039 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2039 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2039 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2039 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2039 lpqOrder10Cert2039_semantic_valid) s

theorem lpqOrder10Cert2039_real_primal_bound (x : Fin lpqOrder10Cert2039.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2039 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2039 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2039 lpqOrder10Cert2039_valid x h

def lpqOrder10Cert2040 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4936,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 7, 7, 7, 2, 0, 0, 1, 7, 8, 6, 3, 7, 7, 0, 3, 3, 3, 7, 8, 6, 7, 4, 7, 0, 4, 4, 4, 7, 9, 6, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 1, 7, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 8, 6, 8, 8, 7, 0, 0, 8, 1, 6, 9, 6, 9, 9, 9, 1, 3, 1, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2040_valid : lpqSparseCertificateCheck lpqOrder10Cert2040 = true := by
  decide +kernel

theorem lpqOrder10Cert2040_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2040 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2040_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2040.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2040 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2040 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2040 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2040 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2040 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2040 lpqOrder10Cert2040_semantic_valid) s

theorem lpqOrder10Cert2040_real_primal_bound (x : Fin lpqOrder10Cert2040.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2040 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2040 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2040 lpqOrder10Cert2040_valid x h

def lpqOrder10Cert2041 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4937,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 2, 6, 1, 6, 8, 8, 7, 1, 0, 1, 2, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 7, 0, 3, 3, 3, 7, 8, 9, 7, 4, 7, 0, 4, 4, 4, 7, 6, 9, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 2, 7, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 8, 6, 8, 8, 7, 0, 0, 8, 3, 6, 6, 9, 9, 9, 9, 2, 3, 3, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2041_valid : lpqSparseCertificateCheck lpqOrder10Cert2041 = true := by
  decide +kernel

theorem lpqOrder10Cert2041_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2041 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2041_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2041.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2041 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2041 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2041 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2041 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2041 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2041 lpqOrder10Cert2041_semantic_valid) s

theorem lpqOrder10Cert2041_real_primal_bound (x : Fin lpqOrder10Cert2041.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2041 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2041 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2041 lpqOrder10Cert2041_valid x h

def lpqOrder10Cert2042 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4938,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 1, 6, 1, 6, 8, 8, 9, 1, 0, 1, 1, 6, 6, 2, 8, 8, 7, 2, 0, 2, 1, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 8, 8, 7, 4, 7, 0, 4, 4, 4, 7, 9, 6, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 1, 7, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 8, 8, 8, 8, 7, 0, 0, 8, 1, 6, 9, 6, 9, 9, 9, 1, 3, 1, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2042_valid : lpqSparseCertificateCheck lpqOrder10Cert2042 = true := by
  decide +kernel

theorem lpqOrder10Cert2042_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2042 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2042_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2042.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2042 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2042 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2042 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2042 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2042 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2042 lpqOrder10Cert2042_semantic_valid) s

theorem lpqOrder10Cert2042_real_primal_bound (x : Fin lpqOrder10Cert2042.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2042 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2042 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2042 lpqOrder10Cert2042_valid x h

def lpqOrder10Cert2043 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4939,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 1, 6, 1, 6, 9, 9, 9, 1, 0, 0, 1, 6, 6, 2, 7, 7, 7, 2, 0, 0, 1, 7, 9, 6, 3, 7, 7, 0, 3, 3, 3, 7, 9, 6, 7, 4, 7, 0, 4, 4, 4, 7, 9, 6, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 1, 7, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 6, 6, 8, 8, 8, 0, 0, 8, 3, 6, 9, 6, 9, 9, 9, 1, 3, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2043_valid : lpqSparseCertificateCheck lpqOrder10Cert2043 = true := by
  decide +kernel

theorem lpqOrder10Cert2043_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2043 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2043_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2043.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2043 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2043 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2043 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2043 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2043 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2043 lpqOrder10Cert2043_semantic_valid) s

theorem lpqOrder10Cert2043_real_primal_bound (x : Fin lpqOrder10Cert2043.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2043 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2043 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2043 lpqOrder10Cert2043_valid x h

def lpqOrder10Cert2044 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4940,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 1, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 7, 7, 7, 2, 0, 1, 0, 7, 8, 6, 3, 7, 7, 0, 3, 3, 3, 7, 8, 6, 7, 4, 7, 0, 4, 4, 4, 7, 8, 6, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 1, 0, 7, 6, 6, 7, 7, 7, 0, 7, 3, 0, 6, 8, 6, 8, 8, 8, 1, 3, 8, 1, 9, 9, 6, 9, 9, 9, 0, 0, 1, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2044_valid : lpqSparseCertificateCheck lpqOrder10Cert2044 = true := by
  decide +kernel

theorem lpqOrder10Cert2044_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2044 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2044_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2044.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2044 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2044 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2044 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2044 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2044 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2044 lpqOrder10Cert2044_semantic_valid) s

theorem lpqOrder10Cert2044_real_primal_bound (x : Fin lpqOrder10Cert2044.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2044 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2044 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2044 lpqOrder10Cert2044_valid x h

def lpqOrder10Cert2045 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4941,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 1, 2, 6, 1, 6, 8, 8, 8, 1, 0, 1, 2, 6, 6, 2, 9, 9, 9, 2, 0, 1, 2, 7, 8, 9, 3, 7, 7, 0, 3, 3, 3, 7, 8, 9, 7, 4, 7, 0, 4, 4, 4, 7, 8, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 1, 2, 7, 6, 6, 7, 7, 7, 0, 7, 3, 3, 6, 8, 6, 8, 8, 8, 1, 3, 8, 3, 6, 6, 9, 9, 9, 9, 2, 3, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2045_valid : lpqSparseCertificateCheck lpqOrder10Cert2045 = true := by
  decide +kernel

theorem lpqOrder10Cert2045_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2045 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2045_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2045.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2045 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2045 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2045 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2045 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2045 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2045 lpqOrder10Cert2045_semantic_valid) s

theorem lpqOrder10Cert2045_real_primal_bound (x : Fin lpqOrder10Cert2045.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2045 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2045 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2045 lpqOrder10Cert2045_valid x h

def lpqOrder10Cert2046 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4942,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 1, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 0, 6, 6, 2, 9, 9, 9, 2, 0, 1, 2, 7, 8, 9, 3, 7, 7, 0, 3, 3, 3, 7, 8, 9, 7, 4, 7, 0, 4, 4, 4, 7, 8, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 1, 0, 7, 6, 6, 7, 7, 7, 0, 7, 3, 0, 6, 8, 6, 8, 8, 8, 1, 3, 8, 3, 9, 6, 9, 9, 9, 9, 0, 0, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2046_valid : lpqSparseCertificateCheck lpqOrder10Cert2046 = true := by
  decide +kernel

theorem lpqOrder10Cert2046_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2046 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2046_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2046.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2046 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2046 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2046 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2046 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2046 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2046 lpqOrder10Cert2046_semantic_valid) s

theorem lpqOrder10Cert2046_real_primal_bound (x : Fin lpqOrder10Cert2046.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2046 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2046 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2046 lpqOrder10Cert2046_valid x h

def lpqOrder10Cert2047 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4943,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 1, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 1, 2, 7, 8, 9, 3, 7, 7, 0, 3, 3, 3, 7, 8, 9, 7, 4, 7, 0, 4, 4, 4, 7, 8, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 1, 0, 7, 6, 6, 7, 7, 7, 0, 7, 3, 0, 6, 8, 6, 8, 8, 8, 1, 3, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2047_valid : lpqSparseCertificateCheck lpqOrder10Cert2047 = true := by
  decide +kernel

theorem lpqOrder10Cert2047_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2047 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2047_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2047.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2047 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2047 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2047 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2047 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2047 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2047 lpqOrder10Cert2047_semantic_valid) s

theorem lpqOrder10Cert2047_real_primal_bound (x : Fin lpqOrder10Cert2047.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2047 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2047 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2047 lpqOrder10Cert2047_valid x h

def lpqOrder10Cert2048 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4944,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 7, 7, 7, 2, 0, 0, 0, 7, 8, 6, 3, 7, 7, 0, 3, 3, 3, 7, 8, 6, 7, 4, 7, 0, 4, 4, 4, 7, 8, 6, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2048_valid : lpqSparseCertificateCheck lpqOrder10Cert2048 = true := by
  decide +kernel

theorem lpqOrder10Cert2048_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2048 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2048_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2048.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2048 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2048 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2048 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2048 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2048 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2048 lpqOrder10Cert2048_semantic_valid) s

theorem lpqOrder10Cert2048_real_primal_bound (x : Fin lpqOrder10Cert2048.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2048 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2048 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2048 lpqOrder10Cert2048_valid x h

def lpqOrder10Cert2049 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4945,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 0, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 7, 0, 3, 3, 3, 7, 8, 9, 7, 4, 7, 0, 4, 4, 4, 7, 8, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2049_valid : lpqSparseCertificateCheck lpqOrder10Cert2049 = true := by
  decide +kernel

theorem lpqOrder10Cert2049_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2049 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2049_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2049.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2049 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2049 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2049 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2049 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2049 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2049 lpqOrder10Cert2049_semantic_valid) s

theorem lpqOrder10Cert2049_real_primal_bound (x : Fin lpqOrder10Cert2049.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2049 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2049 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2049 lpqOrder10Cert2049_valid x h

def lpqOrder10Cert2050 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4946,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 1, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 7, 0, 3, 3, 3, 7, 8, 9, 7, 4, 7, 0, 4, 4, 4, 7, 8, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 1, 7, 6, 6, 7, 7, 7, 0, 7, 0, 3, 8, 8, 6, 8, 8, 8, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2050_valid : lpqSparseCertificateCheck lpqOrder10Cert2050 = true := by
  decide +kernel

theorem lpqOrder10Cert2050_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2050 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2050_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2050.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2050 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2050 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2050 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2050 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2050 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2050 lpqOrder10Cert2050_semantic_valid) s

theorem lpqOrder10Cert2050_real_primal_bound (x : Fin lpqOrder10Cert2050.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2050 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2050 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2050 lpqOrder10Cert2050_valid x h

def lpqOrder10Cert2051 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4947,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 7, 0, 3, 3, 3, 7, 8, 9, 7, 4, 7, 0, 4, 4, 4, 7, 8, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2051_valid : lpqSparseCertificateCheck lpqOrder10Cert2051 = true := by
  decide +kernel

theorem lpqOrder10Cert2051_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2051 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2051_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2051.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2051 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2051 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2051 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2051 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2051 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2051 lpqOrder10Cert2051_semantic_valid) s

theorem lpqOrder10Cert2051_real_primal_bound (x : Fin lpqOrder10Cert2051.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2051 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2051 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2051 lpqOrder10Cert2051_valid x h

def lpqOrder10Cert2052 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4948,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 1, 1, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 8, 8, 7, 4, 7, 0, 4, 4, 4, 7, 8, 8, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 1, 1, 7, 6, 6, 7, 7, 7, 0, 7, 3, 3, 6, 8, 8, 8, 8, 8, 1, 3, 8, 1, 6, 9, 9, 9, 9, 9, 1, 3, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2052_valid : lpqSparseCertificateCheck lpqOrder10Cert2052 = true := by
  decide +kernel

theorem lpqOrder10Cert2052_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2052 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2052_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2052.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2052 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2052 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2052 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2052 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2052 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2052 lpqOrder10Cert2052_semantic_valid) s

theorem lpqOrder10Cert2052_real_primal_bound (x : Fin lpqOrder10Cert2052.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2052 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2052 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2052 lpqOrder10Cert2052_valid x h

def lpqOrder10Cert2053 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4949,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 1, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 8, 8, 7, 4, 7, 0, 4, 4, 4, 7, 8, 8, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 1, 0, 7, 6, 6, 7, 7, 7, 0, 7, 3, 0, 6, 8, 8, 8, 8, 8, 1, 3, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2053_valid : lpqSparseCertificateCheck lpqOrder10Cert2053 = true := by
  decide +kernel

theorem lpqOrder10Cert2053_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2053 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2053_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2053.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2053 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2053 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2053 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2053 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2053 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2053 lpqOrder10Cert2053_semantic_valid) s

theorem lpqOrder10Cert2053_real_primal_bound (x : Fin lpqOrder10Cert2053.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2053 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2053 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2053 lpqOrder10Cert2053_valid x h

def lpqOrder10Cert2054 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4950,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 0, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 8, 8, 7, 4, 7, 0, 4, 4, 4, 7, 8, 8, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2054_valid : lpqSparseCertificateCheck lpqOrder10Cert2054 = true := by
  decide +kernel

theorem lpqOrder10Cert2054_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2054 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2054_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2054.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2054 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2054 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2054 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2054 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2054 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2054 lpqOrder10Cert2054_semantic_valid) s

theorem lpqOrder10Cert2054_real_primal_bound (x : Fin lpqOrder10Cert2054.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2054 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2054 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2054 lpqOrder10Cert2054_valid x h

def lpqOrder10Cert2055 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4951,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 7, 7, 9, 2, 2, 2, 0, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2055_valid : lpqSparseCertificateCheck lpqOrder10Cert2055 = true := by
  decide +kernel

theorem lpqOrder10Cert2055_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2055 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2055_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2055.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2055 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2055 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2055 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2055 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2055 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2055 lpqOrder10Cert2055_semantic_valid) s

theorem lpqOrder10Cert2055_real_primal_bound (x : Fin lpqOrder10Cert2055.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2055 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2055 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2055 lpqOrder10Cert2055_valid x h

def lpqOrder10Cert2056 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4952,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 7, 8, 2, 2, 2, 0, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2056_valid : lpqSparseCertificateCheck lpqOrder10Cert2056 = true := by
  decide +kernel

theorem lpqOrder10Cert2056_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2056 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2056_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2056.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2056 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2056 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2056 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2056 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2056 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2056 lpqOrder10Cert2056_semantic_valid) s

theorem lpqOrder10Cert2056_real_primal_bound (x : Fin lpqOrder10Cert2056.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2056 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2056 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2056 lpqOrder10Cert2056_valid x h

def lpqOrder10Cert2057 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4953,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 7, 8, 2, 2, 2, 0, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2057_valid : lpqSparseCertificateCheck lpqOrder10Cert2057 = true := by
  decide +kernel

theorem lpqOrder10Cert2057_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2057 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2057_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2057.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2057 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2057 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2057 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2057 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2057 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2057 lpqOrder10Cert2057_semantic_valid) s

theorem lpqOrder10Cert2057_real_primal_bound (x : Fin lpqOrder10Cert2057.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2057 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2057 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2057 lpqOrder10Cert2057_valid x h

def lpqOrder10Cert2058 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4954,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 1, 1, 1, 6, 6, 2, 8, 8, 7, 2, 0, 2, 0, 7, 7, 8, 3, 7, 7, 0, 3, 3, 3, 7, 7, 8, 7, 4, 7, 0, 4, 4, 4, 7, 7, 6, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 7, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2058_valid : lpqSparseCertificateCheck lpqOrder10Cert2058 = true := by
  decide +kernel

theorem lpqOrder10Cert2058_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2058 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2058_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2058.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2058 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2058 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2058 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2058 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2058 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2058 lpqOrder10Cert2058_semantic_valid) s

theorem lpqOrder10Cert2058_real_primal_bound (x : Fin lpqOrder10Cert2058.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2058 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2058 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2058 lpqOrder10Cert2058_valid x h

def lpqOrder10Cert2059 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4955,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 1, 1, 1, 6, 6, 2, 7, 7, 7, 2, 0, 0, 0, 7, 7, 6, 3, 7, 7, 0, 3, 3, 3, 7, 7, 6, 7, 4, 7, 0, 4, 4, 4, 7, 7, 6, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 7, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2059_valid : lpqSparseCertificateCheck lpqOrder10Cert2059 = true := by
  decide +kernel

theorem lpqOrder10Cert2059_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2059 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2059_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2059.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2059 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2059 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2059 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2059 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2059 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2059 lpqOrder10Cert2059_semantic_valid) s

theorem lpqOrder10Cert2059_real_primal_bound (x : Fin lpqOrder10Cert2059.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2059 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2059 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2059 lpqOrder10Cert2059_valid x h

def lpqOrder10Cert2060 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4956,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 1, 1, 0, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 7, 0, 3, 3, 3, 7, 7, 9, 7, 4, 7, 0, 4, 4, 4, 7, 7, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 7, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2060_valid : lpqSparseCertificateCheck lpqOrder10Cert2060 = true := by
  decide +kernel

theorem lpqOrder10Cert2060_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2060 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2060_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2060.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2060 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2060 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2060 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2060 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2060 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2060 lpqOrder10Cert2060_semantic_valid) s

theorem lpqOrder10Cert2060_real_primal_bound (x : Fin lpqOrder10Cert2060.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2060 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2060 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2060 lpqOrder10Cert2060_valid x h

def lpqOrder10Cert2061 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4957,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 7, 7, 0, 3, 3, 3, 7, 7, 9, 7, 4, 7, 0, 4, 4, 4, 7, 7, 9, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 7, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2061_valid : lpqSparseCertificateCheck lpqOrder10Cert2061 = true := by
  decide +kernel

theorem lpqOrder10Cert2061_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2061 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2061_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2061.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2061 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2061 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2061 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2061 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2061 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2061 lpqOrder10Cert2061_semantic_valid) s

theorem lpqOrder10Cert2061_real_primal_bound (x : Fin lpqOrder10Cert2061.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2061 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2061 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2061 lpqOrder10Cert2061_valid x h

def lpqOrder10Cert2062 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4958,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 7, 7, 0, 3, 3, 3, 7, 7, 8, 7, 4, 7, 0, 4, 4, 4, 7, 7, 9, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 7, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2062_valid : lpqSparseCertificateCheck lpqOrder10Cert2062 = true := by
  decide +kernel

theorem lpqOrder10Cert2062_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2062 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2062_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2062.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2062 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2062 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2062 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2062 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2062 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2062 lpqOrder10Cert2062_semantic_valid) s

theorem lpqOrder10Cert2062_real_primal_bound (x : Fin lpqOrder10Cert2062.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2062 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2062 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2062 lpqOrder10Cert2062_valid x h

def lpqOrder10Cert2063 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4959,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 1, 6, 1, 6, 7, 7, 7, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 7, 7, 0, 3, 3, 3, 7, 7, 8, 7, 4, 7, 0, 4, 4, 4, 7, 7, 8, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 1, 7, 7, 6, 7, 7, 7, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2063_valid : lpqSparseCertificateCheck lpqOrder10Cert2063 = true := by
  decide +kernel

theorem lpqOrder10Cert2063_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2063 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2063_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2063.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2063 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2063 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2063 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2063 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2063 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2063 lpqOrder10Cert2063_semantic_valid) s

theorem lpqOrder10Cert2063_real_primal_bound (x : Fin lpqOrder10Cert2063.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2063 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2063 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2063 lpqOrder10Cert2063_valid x h

end Erdos23
