module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2928 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8244,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 5, 3, 3, 0, 6, 2, 4, 4, 5, 1, 1, 3, 3, 6, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 3, 3, 7, 1, 6, 8, 8, 0, 1, 3, 1, 1, 7, 6, 2, 8, 8, 0, 2, 3, 2, 1, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 7, 7, 5, 1, 0, 3, 3, 7, 6, 6, 8, 8, 0, 6, 3, 1, 1, 7, 8, 8, 7, 7, 0, 1, 7, 3, 3, 7, 8, 8, 8, 8, 0, 1, 3, 8, 1, 7, 9, 6, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2928_valid : lpqSparseCertificateCheck lpqOrder10Cert2928 = true := by
  decide +kernel

theorem lpqOrder10Cert2928_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2928 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2928_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2928.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2928 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2928 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2928 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2928 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2928 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2928 lpqOrder10Cert2928_semantic_valid) s

theorem lpqOrder10Cert2928_real_primal_bound (x : Fin lpqOrder10Cert2928.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2928 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2928 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2928 lpqOrder10Cert2928_valid x h

def lpqOrder10Cert2929 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8245,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 0, 3, 8, 1, 6, 8, 8, 0, 1, 0, 1, 1, 8, 6, 2, 8, 8, 0, 2, 0, 2, 1, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 8, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 7, 7, 5, 1, 0, 0, 3, 8, 6, 6, 8, 8, 0, 6, 0, 1, 1, 7, 8, 8, 7, 7, 0, 1, 7, 0, 3, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 8, 9, 6, 9, 9, 0, 1, 3, 1, 9],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2929_valid : lpqSparseCertificateCheck lpqOrder10Cert2929 = true := by
  decide +kernel

theorem lpqOrder10Cert2929_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2929 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2929_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2929.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2929 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2929 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2929 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2929 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2929 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2929 lpqOrder10Cert2929_semantic_valid) s

theorem lpqOrder10Cert2929_real_primal_bound (x : Fin lpqOrder10Cert2929.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2929 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2929 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2929 lpqOrder10Cert2929_valid x h

def lpqOrder10Cert2930 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8255,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 1, 0, 7, 6, 2, 7, 9, 9, 0, 2, 0, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 9, 7, 4, 8, 0, 0, 4, 4, 8, 8, 9, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2930_valid : lpqSparseCertificateCheck lpqOrder10Cert2930 = true := by
  decide +kernel

theorem lpqOrder10Cert2930_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2930 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2930_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2930.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2930 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2930 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2930 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2930 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2930 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2930 lpqOrder10Cert2930_semantic_valid) s

theorem lpqOrder10Cert2930_real_primal_bound (x : Fin lpqOrder10Cert2930.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2930 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2930 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2930 lpqOrder10Cert2930_valid x h

def lpqOrder10Cert2931 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8256,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 1, 3, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 7, 7, 0, 2, 1, 1, 1, 8, 7, 6, 3, 7, 0, 1, 3, 3, 3, 8, 7, 6, 7, 4, 0, 1, 4, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2931_valid : lpqSparseCertificateCheck lpqOrder10Cert2931 = true := by
  decide +kernel

theorem lpqOrder10Cert2931_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2931 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2931_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2931.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2931 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2931 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2931 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2931 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2931 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2931 lpqOrder10Cert2931_semantic_valid) s

theorem lpqOrder10Cert2931_real_primal_bound (x : Fin lpqOrder10Cert2931.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2931 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2931 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2931 lpqOrder10Cert2931_valid x h

def lpqOrder10Cert2932 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8257,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 2, 3, 0, 3, 8, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 6, 8, 8, 8, 5, 2, 3, 0, 3, 8, 6, 6, 7, 7, 0, 6, 1, 2, 1, 8, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 6, 8, 8, 8, 0, 2, 3, 8, 3, 8, 9, 6, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2932_valid : lpqSparseCertificateCheck lpqOrder10Cert2932 = true := by
  decide +kernel

theorem lpqOrder10Cert2932_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2932 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2932_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2932.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2932 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2932 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2932 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2932 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2932 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2932 lpqOrder10Cert2932_semantic_valid) s

theorem lpqOrder10Cert2932_real_primal_bound (x : Fin lpqOrder10Cert2932.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2932 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2932 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2932 lpqOrder10Cert2932_valid x h

def lpqOrder10Cert2933 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8259,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2933_valid : lpqSparseCertificateCheck lpqOrder10Cert2933 = true := by
  decide +kernel

theorem lpqOrder10Cert2933_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2933 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2933_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2933.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2933 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2933 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2933 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2933 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2933 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2933 lpqOrder10Cert2933_semantic_valid) s

theorem lpqOrder10Cert2933_real_primal_bound (x : Fin lpqOrder10Cert2933.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2933 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2933 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2933 lpqOrder10Cert2933_valid x h

def lpqOrder10Cert2934 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8262,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 0, 8, 6, 8, 7, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2934_valid : lpqSparseCertificateCheck lpqOrder10Cert2934 = true := by
  decide +kernel

theorem lpqOrder10Cert2934_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2934 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2934_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2934.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2934 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2934 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2934 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2934 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2934 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2934 lpqOrder10Cert2934_semantic_valid) s

theorem lpqOrder10Cert2934_real_primal_bound (x : Fin lpqOrder10Cert2934.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2934 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2934 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2934 lpqOrder10Cert2934_valid x h

def lpqOrder10Cert2935 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8263,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 9, 6, 2, 9, 9, 0, 2, 1, 1, 2, 8, 7, 9, 3, 7, 0, 1, 3, 3, 3, 8, 7, 9, 7, 4, 0, 1, 4, 4, 4, 5, 8, 9, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 9, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2935_valid : lpqSparseCertificateCheck lpqOrder10Cert2935 = true := by
  decide +kernel

theorem lpqOrder10Cert2935_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2935 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2935_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2935.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2935 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2935 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2935 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2935 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2935 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2935 lpqOrder10Cert2935_semantic_valid) s

theorem lpqOrder10Cert2935_real_primal_bound (x : Fin lpqOrder10Cert2935.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2935 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2935 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2935 lpqOrder10Cert2935_valid x h

def lpqOrder10Cert2936 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8267,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 1, 1, 3, 1, 3, 3, 5, 5, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 7, 0, 1, 1, 2, 0, 9, 1, 6, 7, 7, 0, 1, 1, 2, 1, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 9, 7, 8, 3, 7, 0, 1, 3, 3, 1, 9, 7, 8, 7, 4, 0, 1, 4, 4, 1, 5, 9, 9, 7, 7, 5, 1, 1, 2, 0, 9, 6, 6, 7, 7, 0, 6, 1, 2, 1, 9, 7, 6, 7, 7, 0, 1, 7, 3, 1, 9, 6, 8, 8, 8, 0, 2, 3, 8, 2, 9, 9, 9, 7, 7, 0, 1, 1, 2, 9],
  demands := [(0, 3), (0, 4), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2936_valid : lpqSparseCertificateCheck lpqOrder10Cert2936 = true := by
  decide +kernel

theorem lpqOrder10Cert2936_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2936 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2936_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2936.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2936 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2936 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2936 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2936 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2936 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2936 lpqOrder10Cert2936_semantic_valid) s

theorem lpqOrder10Cert2936_real_primal_bound (x : Fin lpqOrder10Cert2936.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2936 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2936 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2936 lpqOrder10Cert2936_valid x h

def lpqOrder10Cert2937 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8269,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 0, 1, 1, 0, 2, 8, 1, 6, 7, 7, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 9, 7, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 7, 5, 1, 1, 0, 2, 8, 6, 6, 7, 7, 0, 6, 1, 1, 2, 8, 7, 6, 7, 7, 0, 1, 7, 1, 3, 8, 8, 8, 8, 7, 0, 1, 1, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2937_valid : lpqSparseCertificateCheck lpqOrder10Cert2937 = true := by
  decide +kernel

theorem lpqOrder10Cert2937_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2937 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2937_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2937.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2937 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2937 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2937 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2937 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2937 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2937 lpqOrder10Cert2937_semantic_valid) s

theorem lpqOrder10Cert2937_real_primal_bound (x : Fin lpqOrder10Cert2937.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2937 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2937 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2937 lpqOrder10Cert2937_valid x h

def lpqOrder10Cert2938 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8271,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 7, 7, 0, 1, 1, 1, 2, 8, 6, 2, 9, 9, 0, 2, 1, 1, 2, 8, 7, 9, 3, 7, 0, 1, 3, 3, 3, 8, 7, 9, 7, 4, 0, 1, 4, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 7, 7, 0, 6, 1, 1, 2, 8, 7, 6, 7, 7, 0, 1, 7, 1, 3, 8, 8, 6, 8, 8, 0, 1, 1, 8, 3, 8, 6, 9, 9, 9, 0, 2, 3, 3, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2938_valid : lpqSparseCertificateCheck lpqOrder10Cert2938 = true := by
  decide +kernel

theorem lpqOrder10Cert2938_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2938 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2938_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2938.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2938 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2938 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2938 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2938 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2938 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2938 lpqOrder10Cert2938_semantic_valid) s

theorem lpqOrder10Cert2938_real_primal_bound (x : Fin lpqOrder10Cert2938.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2938 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2938 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2938 lpqOrder10Cert2938_valid x h

def lpqOrder10Cert2939 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8273,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 2, 0, 9, 1, 6, 7, 7, 0, 1, 1, 2, 1, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 9, 7, 8, 3, 7, 0, 1, 3, 3, 3, 9, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 2, 0, 9, 6, 6, 7, 7, 0, 6, 1, 2, 1, 9, 7, 6, 7, 7, 0, 1, 7, 3, 1, 9, 6, 8, 8, 8, 0, 2, 3, 8, 2, 9, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2939_valid : lpqSparseCertificateCheck lpqOrder10Cert2939 = true := by
  decide +kernel

theorem lpqOrder10Cert2939_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2939 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2939_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2939.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2939 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2939 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2939 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2939 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2939 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2939 lpqOrder10Cert2939_semantic_valid) s

theorem lpqOrder10Cert2939_real_primal_bound (x : Fin lpqOrder10Cert2939.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2939 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2939 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2939 lpqOrder10Cert2939_valid x h

def lpqOrder10Cert2940 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8275,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 0, 0, 7, 6, 2, 7, 8, 8, 0, 2, 2, 0, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2940_valid : lpqSparseCertificateCheck lpqOrder10Cert2940 = true := by
  decide +kernel

theorem lpqOrder10Cert2940_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2940 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2940_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2940.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2940 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2940 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2940 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2940 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2940 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2940 lpqOrder10Cert2940_semantic_valid) s

theorem lpqOrder10Cert2940_real_primal_bound (x : Fin lpqOrder10Cert2940.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2940 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2940 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2940 lpqOrder10Cert2940_valid x h

def lpqOrder10Cert2941 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8276,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 9, 7, 9, 7, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 1, 2, 8, 7, 6, 7, 7, 0, 1, 7, 1, 3, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 8, 9, 9, 9, 0, 2, 3, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2941_valid : lpqSparseCertificateCheck lpqOrder10Cert2941 = true := by
  decide +kernel

theorem lpqOrder10Cert2941_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2941 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2941_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2941.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2941 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2941 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2941 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2941 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2941 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2941 lpqOrder10Cert2941_semantic_valid) s

theorem lpqOrder10Cert2941_real_primal_bound (x : Fin lpqOrder10Cert2941.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2941 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2941 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2941 lpqOrder10Cert2941_valid x h

def lpqOrder10Cert2942 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8277,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 1, 2, 9, 6, 2, 9, 9, 0, 2, 1, 1, 2, 8, 7, 9, 3, 7, 0, 1, 3, 3, 3, 8, 7, 9, 7, 4, 0, 1, 4, 4, 4, 5, 8, 9, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 1, 2, 8, 7, 6, 7, 7, 0, 1, 7, 1, 3, 8, 8, 9, 8, 8, 0, 1, 1, 8, 0, 9, 8, 9, 9, 9, 0, 2, 3, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2942_valid : lpqSparseCertificateCheck lpqOrder10Cert2942 = true := by
  decide +kernel

theorem lpqOrder10Cert2942_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2942 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2942_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2942.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2942 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2942 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2942 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2942 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2942 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2942 lpqOrder10Cert2942_semantic_valid) s

theorem lpqOrder10Cert2942_real_primal_bound (x : Fin lpqOrder10Cert2942.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2942 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2942 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2942 lpqOrder10Cert2942_valid x h

def lpqOrder10Cert2943 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8278,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 2, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 2, 3, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 2, 2, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 6, 8, 8, 8, 5, 2, 3, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 2, 2, 8, 7, 6, 7, 7, 0, 1, 7, 3, 3, 8, 6, 8, 8, 8, 0, 2, 3, 8, 0, 9, 6, 9, 9, 9, 0, 2, 3, 0, 9],
  demands := [(0, 1), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2943_valid : lpqSparseCertificateCheck lpqOrder10Cert2943 = true := by
  decide +kernel

theorem lpqOrder10Cert2943_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2943 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2943_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2943.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2943 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2943 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2943 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2943 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2943 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2943 lpqOrder10Cert2943_semantic_valid) s

theorem lpqOrder10Cert2943_real_primal_bound (x : Fin lpqOrder10Cert2943.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2943 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2943 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2943 lpqOrder10Cert2943_valid x h

def lpqOrder10Cert2944 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8279,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 2, 3, 0, 2, 8, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 6, 8, 8, 8, 5, 2, 3, 0, 2, 8, 6, 6, 7, 7, 0, 6, 1, 2, 1, 8, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 6, 8, 8, 8, 0, 2, 3, 8, 2, 8, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2944_valid : lpqSparseCertificateCheck lpqOrder10Cert2944 = true := by
  decide +kernel

theorem lpqOrder10Cert2944_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2944 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2944_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2944.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2944 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2944 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2944 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2944 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2944 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2944 lpqOrder10Cert2944_semantic_valid) s

theorem lpqOrder10Cert2944_real_primal_bound (x : Fin lpqOrder10Cert2944.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2944 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2944 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2944 lpqOrder10Cert2944_valid x h

def lpqOrder10Cert2945 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8280,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 8, 0, 2, 3, 0, 0, 9, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 9, 8, 8, 8, 5, 2, 3, 0, 0, 9, 6, 6, 7, 7, 0, 6, 1, 2, 1, 9, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 9, 8, 8, 8, 0, 2, 3, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2945_valid : lpqSparseCertificateCheck lpqOrder10Cert2945 = true := by
  decide +kernel

theorem lpqOrder10Cert2945_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2945 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2945_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2945.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2945 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2945 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2945 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2945 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2945 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2945 lpqOrder10Cert2945_semantic_valid) s

theorem lpqOrder10Cert2945_real_primal_bound (x : Fin lpqOrder10Cert2945.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2945 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2945 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2945 lpqOrder10Cert2945_valid x h

def lpqOrder10Cert2946 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8287,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 7, 0, 1, 1, 1, 1, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 9, 7, 8, 3, 7, 0, 1, 3, 3, 3, 9, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 7, 0, 6, 1, 1, 1, 9, 7, 6, 7, 7, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2946_valid : lpqSparseCertificateCheck lpqOrder10Cert2946 = true := by
  decide +kernel

theorem lpqOrder10Cert2946_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2946 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2946_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2946.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2946 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2946 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2946 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2946 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2946 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2946 lpqOrder10Cert2946_semantic_valid) s

theorem lpqOrder10Cert2946_real_primal_bound (x : Fin lpqOrder10Cert2946.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2946 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2946 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2946 lpqOrder10Cert2946_valid x h

def lpqOrder10Cert2947 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8289,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2947_valid : lpqSparseCertificateCheck lpqOrder10Cert2947 = true := by
  decide +kernel

theorem lpqOrder10Cert2947_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2947 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2947_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2947.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2947 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2947 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2947 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2947 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2947 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2947 lpqOrder10Cert2947_semantic_valid) s

theorem lpqOrder10Cert2947_real_primal_bound (x : Fin lpqOrder10Cert2947.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2947 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2947 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2947 lpqOrder10Cert2947_valid x h

def lpqOrder10Cert2948 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8293,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 2, 2, 1, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2948_valid : lpqSparseCertificateCheck lpqOrder10Cert2948 = true := by
  decide +kernel

theorem lpqOrder10Cert2948_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2948 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2948_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2948.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2948 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2948 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2948 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2948 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2948 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2948 lpqOrder10Cert2948_semantic_valid) s

theorem lpqOrder10Cert2948_real_primal_bound (x : Fin lpqOrder10Cert2948.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2948 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2948 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2948 lpqOrder10Cert2948_valid x h

def lpqOrder10Cert2949 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8295,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 7, 7, 0, 1, 1, 1, 1, 9, 6, 2, 9, 9, 0, 2, 1, 1, 2, 7, 7, 9, 3, 7, 0, 1, 3, 3, 3, 7, 7, 9, 7, 4, 0, 1, 4, 4, 4, 5, 7, 9, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 7, 7, 0, 6, 1, 1, 1, 7, 7, 9, 7, 7, 0, 1, 7, 0, 0, 8, 8, 9, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2949_valid : lpqSparseCertificateCheck lpqOrder10Cert2949 = true := by
  decide +kernel

theorem lpqOrder10Cert2949_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2949 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2949_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2949.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2949 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2949 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2949 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2949 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2949 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2949 lpqOrder10Cert2949_semantic_valid) s

theorem lpqOrder10Cert2949_real_primal_bound (x : Fin lpqOrder10Cert2949.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2949 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2949 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2949 lpqOrder10Cert2949_valid x h

def lpqOrder10Cert2950 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8298,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 7, 0, 1, 3, 3, 3, 7, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 7, 8, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 7, 7, 0, 6, 1, 2, 1, 7, 7, 8, 7, 7, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2950_valid : lpqSparseCertificateCheck lpqOrder10Cert2950 = true := by
  decide +kernel

theorem lpqOrder10Cert2950_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2950 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2950_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2950.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2950 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2950 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2950 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2950 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2950 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2950 lpqOrder10Cert2950_semantic_valid) s

theorem lpqOrder10Cert2950_real_primal_bound (x : Fin lpqOrder10Cert2950.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2950 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2950 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2950 lpqOrder10Cert2950_valid x h

def lpqOrder10Cert2951 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8301,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 7, 0, 1, 3, 3, 3, 7, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 7, 8, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 7, 7, 0, 6, 1, 1, 1, 7, 7, 8, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2951_valid : lpqSparseCertificateCheck lpqOrder10Cert2951 = true := by
  decide +kernel

theorem lpqOrder10Cert2951_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2951 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2951_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2951.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2951 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2951 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2951 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2951 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2951 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2951 lpqOrder10Cert2951_semantic_valid) s

theorem lpqOrder10Cert2951_real_primal_bound (x : Fin lpqOrder10Cert2951.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2951 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2951 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2951 lpqOrder10Cert2951_valid x h

def lpqOrder10Cert2952 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8310,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2952_valid : lpqSparseCertificateCheck lpqOrder10Cert2952 = true := by
  decide +kernel

theorem lpqOrder10Cert2952_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2952 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2952_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2952.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2952 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2952 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2952 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2952 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2952 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2952 lpqOrder10Cert2952_semantic_valid) s

theorem lpqOrder10Cert2952_real_primal_bound (x : Fin lpqOrder10Cert2952.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2952 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2952 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2952 lpqOrder10Cert2952_valid x h

def lpqOrder10Cert2953 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8312,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 7, 0, 1, 0, 0, 1, 7, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 7, 0, 1, 3, 3, 3, 7, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 7, 8, 7, 7, 5, 1, 0, 0, 1, 7, 6, 6, 7, 7, 0, 6, 1, 2, 1, 7, 7, 8, 7, 7, 0, 1, 7, 0, 1, 8, 7, 8, 8, 8, 0, 2, 0, 8, 2, 7, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2953_valid : lpqSparseCertificateCheck lpqOrder10Cert2953 = true := by
  decide +kernel

theorem lpqOrder10Cert2953_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2953 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2953_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2953.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2953 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2953 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2953 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2953 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2953 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2953 lpqOrder10Cert2953_semantic_valid) s

theorem lpqOrder10Cert2953_real_primal_bound (x : Fin lpqOrder10Cert2953.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2953 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2953 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2953 lpqOrder10Cert2953_valid x h

def lpqOrder10Cert2954 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8313,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 7, 0, 1, 0, 0, 1, 7, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 7, 0, 1, 3, 3, 3, 7, 7, 8, 7, 4, 0, 1, 4, 4, 4, 5, 7, 8, 7, 7, 5, 1, 0, 0, 1, 7, 6, 6, 7, 7, 0, 6, 1, 1, 1, 7, 7, 8, 7, 7, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2954_valid : lpqSparseCertificateCheck lpqOrder10Cert2954 = true := by
  decide +kernel

theorem lpqOrder10Cert2954_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2954 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2954_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2954.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2954 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2954 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2954 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2954 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2954 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2954 lpqOrder10Cert2954_semantic_valid) s

theorem lpqOrder10Cert2954_real_primal_bound (x : Fin lpqOrder10Cert2954.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2954 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2954 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2954 lpqOrder10Cert2954_valid x h

def lpqOrder10Cert2955 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8316,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 7, 0, 1, 1, 1, 1, 9, 6, 2, 7, 7, 0, 2, 2, 2, 2, 9, 7, 7, 3, 7, 0, 1, 3, 3, 3, 9, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 7, 0, 6, 1, 1, 1, 9, 7, 7, 7, 7, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2955_valid : lpqSparseCertificateCheck lpqOrder10Cert2955 = true := by
  decide +kernel

theorem lpqOrder10Cert2955_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2955 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2955_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2955.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2955 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2955 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2955 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2955 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2955 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2955 lpqOrder10Cert2955_semantic_valid) s

theorem lpqOrder10Cert2955_real_primal_bound (x : Fin lpqOrder10Cert2955.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2955 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2955 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2955 lpqOrder10Cert2955_valid x h

def lpqOrder10Cert2956 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8317,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 7, 7, 0, 2, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2956_valid : lpqSparseCertificateCheck lpqOrder10Cert2956 = true := by
  decide +kernel

theorem lpqOrder10Cert2956_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2956 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2956_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2956.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2956 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2956 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2956 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2956 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2956 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2956 lpqOrder10Cert2956_semantic_valid) s

theorem lpqOrder10Cert2956_real_primal_bound (x : Fin lpqOrder10Cert2956.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2956 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2956 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2956 lpqOrder10Cert2956_valid x h

def lpqOrder10Cert2957 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8319,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 7, 7, 0, 1, 1, 1, 1, 7, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 7, 7, 3, 7, 0, 1, 3, 3, 3, 7, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 7, 7, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 7, 7, 0, 6, 1, 1, 1, 7, 7, 7, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2957_valid : lpqSparseCertificateCheck lpqOrder10Cert2957 = true := by
  decide +kernel

theorem lpqOrder10Cert2957_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2957 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2957_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2957.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2957 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2957 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2957 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2957 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2957 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2957 lpqOrder10Cert2957_semantic_valid) s

theorem lpqOrder10Cert2957_real_primal_bound (x : Fin lpqOrder10Cert2957.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2957 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2957 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2957 lpqOrder10Cert2957_valid x h

def lpqOrder10Cert2958 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8396,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 1, 3, 1, 3, 3, 3, 5, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 0, 0, 2, 1, 0, 6, 1, 8, 8, 8, 0, 1, 2, 1, 0, 9, 8, 2, 7, 7, 0, 1, 2, 2, 2, 9, 8, 7, 3, 7, 0, 1, 3, 3, 3, 9, 8, 7, 7, 4, 0, 1, 4, 4, 2, 5, 6, 9, 9, 8, 5, 0, 2, 1, 0, 6, 6, 9, 9, 8, 0, 6, 2, 1, 0, 9, 8, 7, 7, 7, 0, 1, 7, 2, 2, 6, 8, 8, 8, 8, 0, 1, 2, 8, 2, 9, 6, 9, 9, 7, 0, 0, 2, 2, 9],
  demands := [(0, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2958_valid : lpqSparseCertificateCheck lpqOrder10Cert2958 = true := by
  decide +kernel

theorem lpqOrder10Cert2958_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2958 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2958_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2958.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2958 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2958 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2958 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2958 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2958 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2958 lpqOrder10Cert2958_semantic_valid) s

theorem lpqOrder10Cert2958_real_primal_bound (x : Fin lpqOrder10Cert2958.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2958 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2958 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2958 lpqOrder10Cert2958_valid x h

def lpqOrder10Cert2959 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8400,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 3, 1, 3, 3, 3, 5, 0, 2, 4, 2, 2, 1, 1, 3, 3, 5, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 0, 2, 0, 0, 6, 1, 8, 8, 7, 0, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 8, 7, 7, 4, 0, 0, 4, 2, 2, 5, 6, 8, 8, 7, 5, 0, 2, 0, 0, 6, 6, 8, 8, 7, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 7, 0, 0, 2, 8, 0, 9, 6, 9, 9, 7, 0, 0, 2, 0, 9],
  demands := [(0, 4), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2959_valid : lpqSparseCertificateCheck lpqOrder10Cert2959 = true := by
  decide +kernel

theorem lpqOrder10Cert2959_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2959 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2959_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2959.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2959 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2959 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2959 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2959 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2959 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2959 lpqOrder10Cert2959_semantic_valid) s

theorem lpqOrder10Cert2959_real_primal_bound (x : Fin lpqOrder10Cert2959.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2959 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2959 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2959 lpqOrder10Cert2959_valid x h

def lpqOrder10Cert2960 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8401,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 2, 9, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 6, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2960_valid : lpqSparseCertificateCheck lpqOrder10Cert2960 = true := by
  decide +kernel

theorem lpqOrder10Cert2960_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2960 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2960_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2960.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2960 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2960 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2960 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2960 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2960 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2960 lpqOrder10Cert2960_semantic_valid) s

theorem lpqOrder10Cert2960_real_primal_bound (x : Fin lpqOrder10Cert2960.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2960 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2960 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2960 lpqOrder10Cert2960_valid x h

def lpqOrder10Cert2961 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8402,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 8, 8, 8, 0, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 8, 7, 7, 4, 0, 0, 4, 4, 2, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 9, 8, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2961_valid : lpqSparseCertificateCheck lpqOrder10Cert2961 = true := by
  decide +kernel

theorem lpqOrder10Cert2961_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2961 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2961_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2961.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2961 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2961 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2961 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2961 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2961 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2961 lpqOrder10Cert2961_semantic_valid) s

theorem lpqOrder10Cert2961_real_primal_bound (x : Fin lpqOrder10Cert2961.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2961 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2961 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2961 lpqOrder10Cert2961_valid x h

def lpqOrder10Cert2962 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8403,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2962_valid : lpqSparseCertificateCheck lpqOrder10Cert2962 = true := by
  decide +kernel

theorem lpqOrder10Cert2962_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2962 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2962_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2962.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2962 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2962 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2962 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2962 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2962 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2962 lpqOrder10Cert2962_semantic_valid) s

theorem lpqOrder10Cert2962_real_primal_bound (x : Fin lpqOrder10Cert2962.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2962 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2962 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2962 lpqOrder10Cert2962_valid x h

def lpqOrder10Cert2963 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8426,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 0, 7, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 6, 9, 8, 4, 9, 0, 0, 0, 4, 9, 6, 9, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2963_valid : lpqSparseCertificateCheck lpqOrder10Cert2963 = true := by
  decide +kernel

theorem lpqOrder10Cert2963_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2963 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2963_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2963.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2963 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2963 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2963 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2963 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2963 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2963 lpqOrder10Cert2963_semantic_valid) s

theorem lpqOrder10Cert2963_real_primal_bound (x : Fin lpqOrder10Cert2963.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2963 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2963 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2963 lpqOrder10Cert2963_valid x h

def lpqOrder10Cert2964 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8429,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 9, 0, 1, 1, 0, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 1, 8, 7, 7, 3, 8, 0, 1, 3, 3, 1, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 8, 8, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2964_valid : lpqSparseCertificateCheck lpqOrder10Cert2964 = true := by
  decide +kernel

theorem lpqOrder10Cert2964_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2964 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2964_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2964.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2964 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2964 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2964 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2964 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2964 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2964 lpqOrder10Cert2964_semantic_valid) s

theorem lpqOrder10Cert2964_real_primal_bound (x : Fin lpqOrder10Cert2964.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2964 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2964 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2964 lpqOrder10Cert2964_valid x h

def lpqOrder10Cert2965 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8430,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 4, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 7, 9, 0, 1, 1, 1, 1, 8, 7, 2, 7, 9, 0, 1, 2, 2, 1, 8, 7, 7, 3, 9, 0, 1, 3, 3, 1, 9, 9, 8, 8, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 8, 8, 9, 0, 0, 1, 0, 9],
  demands := [(2, 4), (3, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2965_valid : lpqSparseCertificateCheck lpqOrder10Cert2965 = true := by
  decide +kernel

theorem lpqOrder10Cert2965_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2965 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2965_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2965.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2965 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2965 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2965 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2965 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2965 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2965 lpqOrder10Cert2965_semantic_valid) s

theorem lpqOrder10Cert2965_real_primal_bound (x : Fin lpqOrder10Cert2965.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2965 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2965 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2965 lpqOrder10Cert2965_valid x h

def lpqOrder10Cert2966 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8431,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 1, 6, 1, 7, 8, 9, 0, 1, 1, 1, 1, 8, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 6, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 1, 6, 6, 8, 8, 9, 0, 6, 1, 0, 1, 6, 7, 7, 8, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2966_valid : lpqSparseCertificateCheck lpqOrder10Cert2966 = true := by
  decide +kernel

theorem lpqOrder10Cert2966_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2966 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2966_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2966.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2966 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2966 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2966 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2966 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2966 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2966 lpqOrder10Cert2966_semantic_valid) s

theorem lpqOrder10Cert2966_real_primal_bound (x : Fin lpqOrder10Cert2966.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2966 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2966 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2966 lpqOrder10Cert2966_valid x h

def lpqOrder10Cert2967 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8432,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 0, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 0, 2, 2, 1, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 0, 1, 6, 6, 7, 8, 8, 0, 6, 0, 0, 1, 7, 7, 7, 8, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 7, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2967_valid : lpqSparseCertificateCheck lpqOrder10Cert2967 = true := by
  decide +kernel

theorem lpqOrder10Cert2967_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2967 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2967_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2967.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2967 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2967 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2967 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2967 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2967 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2967 lpqOrder10Cert2967_semantic_valid) s

theorem lpqOrder10Cert2967_real_primal_bound (x : Fin lpqOrder10Cert2967.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2967 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2967 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2967 lpqOrder10Cert2967_valid x h

def lpqOrder10Cert2968 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8480,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 3, 1, 3, 3, 3, 5, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 0, 0, 1, 1, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 9, 7, 2, 7, 8, 0, 1, 2, 2, 2, 9, 7, 7, 3, 8, 0, 1, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 2, 5, 6, 9, 9, 8, 5, 0, 1, 1, 0, 6, 6, 9, 9, 8, 0, 6, 1, 1, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 6, 9, 9, 8, 0, 0, 2, 2, 9],
  demands := [(0, 4), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2968_valid : lpqSparseCertificateCheck lpqOrder10Cert2968 = true := by
  decide +kernel

theorem lpqOrder10Cert2968_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2968 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2968_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2968.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2968 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2968 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2968 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2968 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2968 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2968 lpqOrder10Cert2968_semantic_valid) s

theorem lpqOrder10Cert2968_real_primal_bound (x : Fin lpqOrder10Cert2968.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2968 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2968 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2968 lpqOrder10Cert2968_valid x h

def lpqOrder10Cert2969 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8483,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 0, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 0, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 9, 8, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2969_valid : lpqSparseCertificateCheck lpqOrder10Cert2969 = true := by
  decide +kernel

theorem lpqOrder10Cert2969_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2969 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2969_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2969.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2969 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2969 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2969 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2969 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2969 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2969 lpqOrder10Cert2969_semantic_valid) s

theorem lpqOrder10Cert2969_real_primal_bound (x : Fin lpqOrder10Cert2969.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2969 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2969 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2969 lpqOrder10Cert2969_valid x h

def lpqOrder10Cert2970 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8485,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 3, 1, 2, 2, 2, 4, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 9, 7, 7, 3, 8, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 0, 5, 6, 8, 9, 8, 5, 0, 1, 0, 0, 6, 6, 8, 9, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 6, 9, 9, 8, 0, 0, 2, 0, 9],
  demands := [(3, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2970_valid : lpqSparseCertificateCheck lpqOrder10Cert2970 = true := by
  decide +kernel

theorem lpqOrder10Cert2970_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2970 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2970_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2970.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2970 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2970 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2970 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2970 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2970 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2970 lpqOrder10Cert2970_semantic_valid) s

theorem lpqOrder10Cert2970_real_primal_bound (x : Fin lpqOrder10Cert2970.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2970 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2970 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2970 lpqOrder10Cert2970_valid x h

def lpqOrder10Cert2971 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8486,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 0, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 6, 9, 9, 8, 0, 0, 2, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2971_valid : lpqSparseCertificateCheck lpqOrder10Cert2971 = true := by
  decide +kernel

theorem lpqOrder10Cert2971_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2971 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2971_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2971.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2971 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2971 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2971 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2971 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2971 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2971 lpqOrder10Cert2971_semantic_valid) s

theorem lpqOrder10Cert2971_real_primal_bound (x : Fin lpqOrder10Cert2971.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2971 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2971 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2971 lpqOrder10Cert2971_valid x h

def lpqOrder10Cert2972 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8488,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 1, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2972_valid : lpqSparseCertificateCheck lpqOrder10Cert2972 = true := by
  decide +kernel

theorem lpqOrder10Cert2972_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2972 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2972_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2972.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2972 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2972 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2972 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2972 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2972 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2972 lpqOrder10Cert2972_semantic_valid) s

theorem lpqOrder10Cert2972_real_primal_bound (x : Fin lpqOrder10Cert2972.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2972 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2972 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2972 lpqOrder10Cert2972_valid x h

def lpqOrder10Cert2973 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8489,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 0, 9, 7, 2, 9, 9, 0, 1, 2, 1, 2, 8, 8, 9, 3, 8, 0, 0, 1, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 6, 9, 8, 8, 5, 0, 1, 0, 0, 6, 6, 9, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 8, 8, 0, 1, 7, 1, 2, 8, 8, 9, 8, 8, 0, 0, 1, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2973_valid : lpqSparseCertificateCheck lpqOrder10Cert2973 = true := by
  decide +kernel

theorem lpqOrder10Cert2973_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2973 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2973_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2973.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2973 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2973 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2973 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2973 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2973 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2973 lpqOrder10Cert2973_semantic_valid) s

theorem lpqOrder10Cert2973_real_primal_bound (x : Fin lpqOrder10Cert2973.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2973 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2973 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2973 lpqOrder10Cert2973_valid x h

def lpqOrder10Cert2974 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8490,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 2, 1, 2, 0, 2, 2, 3, 3, 1, 1, 2, 3, 2, 2, 0, 2, 3, 3, 3, 1, 2, 1, 2, 2, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 2, 1, 3, 3, 3, 2, 0, 2, 2, 1, 2, 1, 1, 3, 3, 2, 2, 0, 2, 1, 2, 3, 1, 1, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 1, 1, 3, 1, 1, 2, 2, 2, 2, 1, 0],
  parents := [0, 6, 9, 9, 8, 0, 0, 8, 5, 0, 6, 1, 7, 7, 8, 0, 1, 1, 6, 0, 9, 7, 2, 7, 8, 8, 1, 2, 7, 2, 9, 7, 7, 3, 8, 8, 1, 3, 7, 3, 5, 6, 7, 7, 4, 8, 8, 8, 4, 8, 5, 6, 9, 9, 8, 5, 0, 8, 5, 0, 6, 6, 9, 9, 8, 0, 6, 1, 6, 0, 6, 7, 7, 7, 8, 8, 1, 7, 7, 2, 5, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 6, 9, 9, 8, 0, 0, 2, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2974_valid : lpqSparseCertificateCheck lpqOrder10Cert2974 = true := by
  decide +kernel

theorem lpqOrder10Cert2974_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2974 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2974_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2974.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2974 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2974 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2974 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2974 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2974 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2974 lpqOrder10Cert2974_semantic_valid) s

theorem lpqOrder10Cert2974_real_primal_bound (x : Fin lpqOrder10Cert2974.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2974 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2974 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2974 lpqOrder10Cert2974_valid x h

def lpqOrder10Cert2975 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8524,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 0, 0, 1, 1, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 9, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 8, 0, 1, 3, 3, 2, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 9, 7, 9, 5, 0, 1, 1, 0, 6, 6, 9, 7, 9, 0, 6, 1, 1, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 6, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2975_valid : lpqSparseCertificateCheck lpqOrder10Cert2975 = true := by
  decide +kernel

theorem lpqOrder10Cert2975_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2975 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2975_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2975.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2975 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2975 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2975 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2975 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2975 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2975 lpqOrder10Cert2975_semantic_valid) s

theorem lpqOrder10Cert2975_real_primal_bound (x : Fin lpqOrder10Cert2975.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2975 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2975 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2975 lpqOrder10Cert2975_valid x h

end Erdos23
