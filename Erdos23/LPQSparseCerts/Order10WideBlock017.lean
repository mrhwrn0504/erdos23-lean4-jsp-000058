module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0816 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2451,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 8, 0, 1, 0, 0, 8, 1, 7, 7, 8, 8, 0, 1, 1, 1, 8, 7, 2, 7, 8, 8, 0, 2, 2, 2, 8, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 1, 4, 4, 8, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 8, 8, 8, 8, 8, 6, 1, 0, 0, 8, 7, 7, 7, 8, 8, 0, 7, 1, 1, 8, 8, 8, 8, 8, 8, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0816_valid : lpqSparseCertificateCheck lpqOrder10Cert0816 = true := by
  decide +kernel

theorem lpqOrder10Cert0816_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0816 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0816_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0816.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0816 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0816 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0816 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0816 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0816 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0816 lpqOrder10Cert0816_semantic_valid) s

theorem lpqOrder10Cert0816_real_primal_bound (x : Fin lpqOrder10Cert0816.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0816 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0816 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0816 lpqOrder10Cert0816_valid x h

def lpqOrder10Cert0817 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2460,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 6, 7, 7, 1, 7, 8, 8, 8, 0, 1, 7, 7, 7, 7, 2, 8, 8, 8, 0, 2, 7, 7, 6, 7, 7, 3, 8, 8, 8, 8, 3, 3, 6, 7, 7, 8, 4, 8, 8, 8, 4, 4, 6, 7, 7, 8, 8, 5, 8, 8, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 6, 7, 7, 7, 7, 8, 8, 8, 0, 7, 7, 7, 6, 7, 7, 8, 8, 8, 8, 8, 8, 3, 7, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0817_valid : lpqSparseCertificateCheck lpqOrder10Cert0817 = true := by
  decide +kernel

theorem lpqOrder10Cert0817_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0817 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0817_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0817.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0817 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0817 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0817 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0817 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0817 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0817 lpqOrder10Cert0817_semantic_valid) s

theorem lpqOrder10Cert0817_real_primal_bound (x : Fin lpqOrder10Cert0817.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0817 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0817 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0817 lpqOrder10Cert0817_valid x h

def lpqOrder10Cert0818 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2462,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 0, 0, 0, 0, 7, 1, 7, 7, 9, 9, 0, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 9, 7, 4, 9, 0, 0, 0, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0818_valid : lpqSparseCertificateCheck lpqOrder10Cert0818 = true := by
  decide +kernel

theorem lpqOrder10Cert0818_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0818 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0818_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0818.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0818 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0818 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0818 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0818 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0818 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0818 lpqOrder10Cert0818_semantic_valid) s

theorem lpqOrder10Cert0818_real_primal_bound (x : Fin lpqOrder10Cert0818.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0818 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0818 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0818 lpqOrder10Cert0818_valid x h

def lpqOrder10Cert0819 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2463,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 0, 0, 0, 1, 7, 1, 7, 7, 9, 9, 0, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 7, 9, 9, 9, 4, 9, 0, 1, 1, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 7, 9, 9, 6, 0, 0, 1, 7, 7, 7, 7, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0819_valid : lpqSparseCertificateCheck lpqOrder10Cert0819 = true := by
  decide +kernel

theorem lpqOrder10Cert0819_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0819 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0819_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0819.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0819 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0819 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0819 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0819 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0819 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0819 lpqOrder10Cert0819_semantic_valid) s

theorem lpqOrder10Cert0819_real_primal_bound (x : Fin lpqOrder10Cert0819.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0819 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0819 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0819 lpqOrder10Cert0819_valid x h

def lpqOrder10Cert0820 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2464,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 0, 0, 0, 0, 7, 1, 7, 7, 9, 9, 0, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0820_valid : lpqSparseCertificateCheck lpqOrder10Cert0820 = true := by
  decide +kernel

theorem lpqOrder10Cert0820_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0820 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0820_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0820.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0820 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0820 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0820 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0820 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0820 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0820 lpqOrder10Cert0820_semantic_valid) s

theorem lpqOrder10Cert0820_real_primal_bound (x : Fin lpqOrder10Cert0820.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0820 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0820 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0820 lpqOrder10Cert0820_valid x h

def lpqOrder10Cert0821 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2469,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 6, 6, 7, 1, 7, 8, 8, 8, 0, 1, 7, 7, 7, 7, 2, 8, 8, 8, 0, 2, 7, 7, 6, 7, 7, 3, 8, 8, 8, 8, 3, 3, 6, 7, 7, 8, 4, 8, 8, 8, 4, 4, 6, 7, 7, 8, 8, 5, 8, 8, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 0, 7, 7, 7, 6, 7, 7, 8, 8, 8, 8, 8, 8, 3, 6, 7, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0821_valid : lpqSparseCertificateCheck lpqOrder10Cert0821 = true := by
  decide +kernel

theorem lpqOrder10Cert0821_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0821 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0821_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0821.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0821 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0821 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0821 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0821 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0821 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0821 lpqOrder10Cert0821_semantic_valid) s

theorem lpqOrder10Cert0821_real_primal_bound (x : Fin lpqOrder10Cert0821.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0821 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0821 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0821 lpqOrder10Cert0821_valid x h

def lpqOrder10Cert0822 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2471,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0822_valid : lpqSparseCertificateCheck lpqOrder10Cert0822 = true := by
  decide +kernel

theorem lpqOrder10Cert0822_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0822 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0822_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0822.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0822 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0822 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0822 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0822 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0822 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0822 lpqOrder10Cert0822_semantic_valid) s

theorem lpqOrder10Cert0822_real_primal_bound (x : Fin lpqOrder10Cert0822.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0822 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0822 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0822 lpqOrder10Cert0822_valid x h

def lpqOrder10Cert0823 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2472,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0823_valid : lpqSparseCertificateCheck lpqOrder10Cert0823 = true := by
  decide +kernel

theorem lpqOrder10Cert0823_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0823 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0823_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0823.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0823 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0823 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0823 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0823 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0823 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0823 lpqOrder10Cert0823_semantic_valid) s

theorem lpqOrder10Cert0823_real_primal_bound (x : Fin lpqOrder10Cert0823.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0823 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0823 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0823 lpqOrder10Cert0823_valid x h

def lpqOrder10Cert0824 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2473,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 1, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 1, 7, 7, 7, 7, 8, 9, 0, 7, 0, 1, 8, 8, 8, 7, 8, 9, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0824_valid : lpqSparseCertificateCheck lpqOrder10Cert0824 = true := by
  decide +kernel

theorem lpqOrder10Cert0824_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0824 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0824_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0824.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0824 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0824 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0824 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0824 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0824 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0824 lpqOrder10Cert0824_semantic_valid) s

theorem lpqOrder10Cert0824_real_primal_bound (x : Fin lpqOrder10Cert0824.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0824 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0824 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0824 lpqOrder10Cert0824_valid x h

def lpqOrder10Cert0825 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2474,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0825_valid : lpqSparseCertificateCheck lpqOrder10Cert0825 = true := by
  decide +kernel

theorem lpqOrder10Cert0825_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0825 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0825_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0825.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0825 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0825 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0825 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0825 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0825 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0825 lpqOrder10Cert0825_semantic_valid) s

theorem lpqOrder10Cert0825_real_primal_bound (x : Fin lpqOrder10Cert0825.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0825 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0825 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0825 lpqOrder10Cert0825_valid x h

def lpqOrder10Cert0826 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2483,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0826_valid : lpqSparseCertificateCheck lpqOrder10Cert0826 = true := by
  decide +kernel

theorem lpqOrder10Cert0826_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0826 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0826_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0826.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0826 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0826 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0826 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0826 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0826 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0826 lpqOrder10Cert0826_semantic_valid) s

theorem lpqOrder10Cert0826_real_primal_bound (x : Fin lpqOrder10Cert0826.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0826 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0826 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0826 lpqOrder10Cert0826_valid x h

def lpqOrder10Cert0827 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2484,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 1, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 1, 7, 7, 7, 7, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0827_valid : lpqSparseCertificateCheck lpqOrder10Cert0827 = true := by
  decide +kernel

theorem lpqOrder10Cert0827_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0827 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0827_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0827.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0827 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0827 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0827 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0827 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0827 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0827 lpqOrder10Cert0827_semantic_valid) s

theorem lpqOrder10Cert0827_real_primal_bound (x : Fin lpqOrder10Cert0827.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0827 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0827 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0827 lpqOrder10Cert0827_valid x h

def lpqOrder10Cert0828 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2485,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0828_valid : lpqSparseCertificateCheck lpqOrder10Cert0828 = true := by
  decide +kernel

theorem lpqOrder10Cert0828_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0828 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0828_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0828.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0828 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0828 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0828 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0828 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0828 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0828 lpqOrder10Cert0828_semantic_valid) s

theorem lpqOrder10Cert0828_real_primal_bound (x : Fin lpqOrder10Cert0828.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0828 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0828 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0828 lpqOrder10Cert0828_valid x h

def lpqOrder10Cert0829 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2490,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 7, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0829_valid : lpqSparseCertificateCheck lpqOrder10Cert0829 = true := by
  decide +kernel

theorem lpqOrder10Cert0829_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0829 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0829_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0829.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0829 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0829 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0829 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0829 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0829 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0829 lpqOrder10Cert0829_semantic_valid) s

theorem lpqOrder10Cert0829_real_primal_bound (x : Fin lpqOrder10Cert0829.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0829 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0829 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0829 lpqOrder10Cert0829_valid x h

def lpqOrder10Cert0830 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2491,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 0, 7, 1, 7, 7, 8, 8, 0, 1, 1, 0, 7, 7, 2, 7, 9, 9, 0, 2, 0, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 7, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0830_valid : lpqSparseCertificateCheck lpqOrder10Cert0830 = true := by
  decide +kernel

theorem lpqOrder10Cert0830_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0830 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0830_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0830.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0830 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0830 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0830 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0830 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0830 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0830 lpqOrder10Cert0830_semantic_valid) s

theorem lpqOrder10Cert0830_real_primal_bound (x : Fin lpqOrder10Cert0830.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0830 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0830 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0830 lpqOrder10Cert0830_valid x h

def lpqOrder10Cert0831 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2492,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 0, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 8, 7, 7, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0831_valid : lpqSparseCertificateCheck lpqOrder10Cert0831 = true := by
  decide +kernel

theorem lpqOrder10Cert0831_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0831 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0831_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0831.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0831 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0831 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0831 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0831 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0831 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0831 lpqOrder10Cert0831_semantic_valid) s

theorem lpqOrder10Cert0831_real_primal_bound (x : Fin lpqOrder10Cert0831.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0831 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0831 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0831 lpqOrder10Cert0831_valid x h

def lpqOrder10Cert0832 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2493,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 0, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 0, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0832_valid : lpqSparseCertificateCheck lpqOrder10Cert0832 = true := by
  decide +kernel

theorem lpqOrder10Cert0832_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0832 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0832_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0832.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0832 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0832 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0832 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0832 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0832 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0832 lpqOrder10Cert0832_semantic_valid) s

theorem lpqOrder10Cert0832_real_primal_bound (x : Fin lpqOrder10Cert0832.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0832 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0832 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0832 lpqOrder10Cert0832_valid x h

def lpqOrder10Cert0833 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2500,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0833_valid : lpqSparseCertificateCheck lpqOrder10Cert0833 = true := by
  decide +kernel

theorem lpqOrder10Cert0833_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0833 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0833_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0833.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0833 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0833 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0833 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0833 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0833 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0833 lpqOrder10Cert0833_semantic_valid) s

theorem lpqOrder10Cert0833_real_primal_bound (x : Fin lpqOrder10Cert0833.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0833 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0833 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0833 lpqOrder10Cert0833_valid x h

def lpqOrder10Cert0834 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2501,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 0, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0834_valid : lpqSparseCertificateCheck lpqOrder10Cert0834 = true := by
  decide +kernel

theorem lpqOrder10Cert0834_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0834 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0834_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0834.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0834 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0834 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0834 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0834 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0834 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0834 lpqOrder10Cert0834_semantic_valid) s

theorem lpqOrder10Cert0834_real_primal_bound (x : Fin lpqOrder10Cert0834.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0834 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0834 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0834 lpqOrder10Cert0834_valid x h

def lpqOrder10Cert0835 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2502,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 0, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0835_valid : lpqSparseCertificateCheck lpqOrder10Cert0835 = true := by
  decide +kernel

theorem lpqOrder10Cert0835_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0835 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0835_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0835.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0835 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0835 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0835 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0835 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0835 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0835 lpqOrder10Cert0835_semantic_valid) s

theorem lpqOrder10Cert0835_real_primal_bound (x : Fin lpqOrder10Cert0835.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0835 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0835 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0835 lpqOrder10Cert0835_valid x h

def lpqOrder10Cert0836 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2503,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 8, 8, 7, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0836_valid : lpqSparseCertificateCheck lpqOrder10Cert0836 = true := by
  decide +kernel

theorem lpqOrder10Cert0836_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0836 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0836_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0836.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0836 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0836 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0836 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0836 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0836 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0836 lpqOrder10Cert0836_semantic_valid) s

theorem lpqOrder10Cert0836_real_primal_bound (x : Fin lpqOrder10Cert0836.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0836 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0836 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0836 lpqOrder10Cert0836_valid x h

def lpqOrder10Cert0837 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2504,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 0, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0837_valid : lpqSparseCertificateCheck lpqOrder10Cert0837 = true := by
  decide +kernel

theorem lpqOrder10Cert0837_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0837 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0837_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0837.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0837 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0837 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0837 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0837 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0837 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0837 lpqOrder10Cert0837_semantic_valid) s

theorem lpqOrder10Cert0837_real_primal_bound (x : Fin lpqOrder10Cert0837.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0837 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0837 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0837 lpqOrder10Cert0837_valid x h

def lpqOrder10Cert0838 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2509,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 3, 5, 5, 0, 2, 4, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 1, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 7, 8, 8, 8, 4, 8, 0, 1, 4, 4, 7, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 1, 1, 7, 7, 7, 7, 8, 8, 0, 7, 1, 1, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0838_valid : lpqSparseCertificateCheck lpqOrder10Cert0838 = true := by
  decide +kernel

theorem lpqOrder10Cert0838_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0838 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0838_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0838.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0838 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0838 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0838 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0838 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0838 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0838 lpqOrder10Cert0838_semantic_valid) s

theorem lpqOrder10Cert0838_real_primal_bound (x : Fin lpqOrder10Cert0838.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0838 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0838 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0838 lpqOrder10Cert0838_valid x h

def lpqOrder10Cert0839 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2510,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 0, 0, 1, 0, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 9, 8, 8, 8, 4, 8, 0, 1, 4, 4, 9, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 7, 9, 9, 6, 0, 1, 0, 7, 7, 7, 7, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0839_valid : lpqSparseCertificateCheck lpqOrder10Cert0839 = true := by
  decide +kernel

theorem lpqOrder10Cert0839_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0839 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0839_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0839.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0839 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0839 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0839 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0839 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0839 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0839 lpqOrder10Cert0839_semantic_valid) s

theorem lpqOrder10Cert0839_real_primal_bound (x : Fin lpqOrder10Cert0839.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0839 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0839 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0839 lpqOrder10Cert0839_valid x h

def lpqOrder10Cert0840 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2513,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 0, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0840_valid : lpqSparseCertificateCheck lpqOrder10Cert0840 = true := by
  decide +kernel

theorem lpqOrder10Cert0840_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0840 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0840_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0840.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0840 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0840 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0840 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0840 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0840 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0840 lpqOrder10Cert0840_semantic_valid) s

theorem lpqOrder10Cert0840_real_primal_bound (x : Fin lpqOrder10Cert0840.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0840 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0840 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0840 lpqOrder10Cert0840_valid x h

def lpqOrder10Cert0841 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2548,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 1, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 1, 7, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 1, 7, 7, 7, 7, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0841_valid : lpqSparseCertificateCheck lpqOrder10Cert0841 = true := by
  decide +kernel

theorem lpqOrder10Cert0841_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0841 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0841_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0841.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0841 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0841 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0841 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0841 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0841 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0841 lpqOrder10Cert0841_semantic_valid) s

theorem lpqOrder10Cert0841_real_primal_bound (x : Fin lpqOrder10Cert0841.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0841 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0841 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0841 lpqOrder10Cert0841_valid x h

def lpqOrder10Cert0842 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2549,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 1, 6, 7, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 8, 8, 7, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 9, 8, 0, 1, 1, 9],
  demands := [(3, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0842_valid : lpqSparseCertificateCheck lpqOrder10Cert0842 = true := by
  decide +kernel

theorem lpqOrder10Cert0842_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0842 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0842_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0842.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0842 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0842 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0842 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0842 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0842 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0842 lpqOrder10Cert0842_semantic_valid) s

theorem lpqOrder10Cert0842_real_primal_bound (x : Fin lpqOrder10Cert0842.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0842 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0842 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0842 lpqOrder10Cert0842_valid x h

def lpqOrder10Cert0843 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2550,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 3, 1, 3, 3, 3, 5, 5, 0, 2, 4, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 1, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 7, 8, 8, 8, 4, 8, 0, 1, 4, 4, 7, 8, 8, 8, 8, 5, 0, 1, 5, 1, 6, 7, 7, 7, 8, 8, 6, 0, 1, 1, 7, 7, 7, 7, 8, 8, 0, 7, 1, 1, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 7, 9, 9, 9, 9, 8, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0843_valid : lpqSparseCertificateCheck lpqOrder10Cert0843 = true := by
  decide +kernel

theorem lpqOrder10Cert0843_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0843 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0843_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0843.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0843 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0843 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0843 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0843 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0843 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0843 lpqOrder10Cert0843_semantic_valid) s

theorem lpqOrder10Cert0843_real_primal_bound (x : Fin lpqOrder10Cert0843.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0843 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0843 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0843 lpqOrder10Cert0843_valid x h

def lpqOrder10Cert0844 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2551,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 1, 6, 7, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 8, 8, 8, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 9, 8, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0844_valid : lpqSparseCertificateCheck lpqOrder10Cert0844 = true := by
  decide +kernel

theorem lpqOrder10Cert0844_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0844 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0844_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0844.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0844 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0844 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0844 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0844 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0844 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0844 lpqOrder10Cert0844_semantic_valid) s

theorem lpqOrder10Cert0844_real_primal_bound (x : Fin lpqOrder10Cert0844.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0844 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0844 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0844 lpqOrder10Cert0844_valid x h

def lpqOrder10Cert0845 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2561,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 4, 5, 1, 1, 3, 4, 2, 2, 2, 0, 4, 5, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 5, 5, 3, 0, 4, 4, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 7, 9, 0, 1, 1, 0, 9, 1, 7, 7, 7, 9, 0, 1, 1, 1, 9, 7, 2, 7, 7, 9, 0, 2, 2, 2, 9, 7, 7, 3, 7, 9, 0, 3, 3, 1, 9, 7, 7, 7, 4, 9, 0, 4, 4, 1, 9, 9, 9, 7, 7, 5, 0, 1, 1, 5, 6, 9, 9, 7, 7, 9, 6, 1, 1, 0, 9, 7, 7, 7, 7, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 7, 7, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (3, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(207, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0845_valid : lpqSparseCertificateCheck lpqOrder10Cert0845 = true := by
  decide +kernel

theorem lpqOrder10Cert0845_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0845 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0845_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0845.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0845 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0845 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0845 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0845 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0845 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0845 lpqOrder10Cert0845_semantic_valid) s

theorem lpqOrder10Cert0845_real_primal_bound (x : Fin lpqOrder10Cert0845.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0845 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0845 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0845 lpqOrder10Cert0845_valid x h

def lpqOrder10Cert0846 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2563,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 4, 5, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 7, 9, 0, 1, 1, 0, 9, 1, 7, 7, 7, 9, 0, 1, 1, 1, 9, 7, 2, 7, 7, 9, 0, 2, 2, 2, 9, 7, 7, 3, 7, 9, 0, 3, 3, 3, 9, 7, 7, 7, 4, 9, 0, 4, 4, 1, 9, 9, 9, 9, 7, 5, 0, 1, 1, 5, 6, 9, 9, 9, 7, 9, 6, 1, 1, 0, 9, 7, 7, 7, 7, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 7, 9, 0, 1, 1, 9],
  demands := [(0, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0846_valid : lpqSparseCertificateCheck lpqOrder10Cert0846 = true := by
  decide +kernel

theorem lpqOrder10Cert0846_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0846 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0846_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0846.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0846 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0846 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0846 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0846 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0846 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0846 lpqOrder10Cert0846_semantic_valid) s

theorem lpqOrder10Cert0846_real_primal_bound (x : Fin lpqOrder10Cert0846.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0846 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0846 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0846 lpqOrder10Cert0846_valid x h

def lpqOrder10Cert0847 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2565,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 7, 9, 0, 1, 1, 1, 9, 7, 2, 7, 7, 9, 0, 2, 2, 2, 9, 7, 7, 3, 7, 9, 0, 3, 3, 3, 9, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 7, 9, 0, 7, 1, 1, 9, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0847_valid : lpqSparseCertificateCheck lpqOrder10Cert0847 = true := by
  decide +kernel

theorem lpqOrder10Cert0847_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0847 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0847_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0847.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0847 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0847 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0847 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0847 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0847 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0847 lpqOrder10Cert0847_semantic_valid) s

theorem lpqOrder10Cert0847_real_primal_bound (x : Fin lpqOrder10Cert0847.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0847 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0847 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0847 lpqOrder10Cert0847_valid x h

def lpqOrder10Cert0848 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2567,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 7, 9, 0, 1, 1, 1, 8, 7, 2, 7, 7, 9, 0, 2, 2, 2, 8, 7, 7, 3, 7, 9, 0, 3, 3, 3, 8, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 7, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0848_valid : lpqSparseCertificateCheck lpqOrder10Cert0848 = true := by
  decide +kernel

theorem lpqOrder10Cert0848_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0848 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0848_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0848.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0848 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0848 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0848 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0848 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0848 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0848 lpqOrder10Cert0848_semantic_valid) s

theorem lpqOrder10Cert0848_real_primal_bound (x : Fin lpqOrder10Cert0848.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0848 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0848 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0848 lpqOrder10Cert0848_valid x h

def lpqOrder10Cert0849 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2570,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 1, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 1, 7, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 1, 7, 7, 7, 7, 8, 9, 0, 7, 0, 1, 8, 8, 8, 7, 8, 9, 0, 0, 8, 1, 7, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 5), (3, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0849_valid : lpqSparseCertificateCheck lpqOrder10Cert0849 = true := by
  decide +kernel

theorem lpqOrder10Cert0849_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0849 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0849_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0849.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0849 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0849 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0849 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0849 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0849 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0849 lpqOrder10Cert0849_semantic_valid) s

theorem lpqOrder10Cert0849_real_primal_bound (x : Fin lpqOrder10Cert0849.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0849 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0849 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0849 lpqOrder10Cert0849_valid x h

def lpqOrder10Cert0850 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2571,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 9, 8, 0, 2, 0, 2, 7, 7, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 7, 7, 8, 5, 0, 0, 5, 1, 6, 7, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 8, 7, 7, 8, 8, 0, 0, 8, 1, 7, 9, 9, 9, 9, 8, 0, 1, 1, 9],
  demands := [(2, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0850_valid : lpqSparseCertificateCheck lpqOrder10Cert0850 = true := by
  decide +kernel

theorem lpqOrder10Cert0850_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0850 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0850_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0850.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0850 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0850 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0850 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0850 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0850 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0850 lpqOrder10Cert0850_semantic_valid) s

theorem lpqOrder10Cert0850_real_primal_bound (x : Fin lpqOrder10Cert0850.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0850 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0850 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0850 lpqOrder10Cert0850_valid x h

def lpqOrder10Cert0851 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2572,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 0, 1, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 8, 8, 7, 8, 8, 0, 0, 8, 1, 7, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0851_valid : lpqSparseCertificateCheck lpqOrder10Cert0851 = true := by
  decide +kernel

theorem lpqOrder10Cert0851_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0851 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0851_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0851.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0851 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0851 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0851 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0851 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0851 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0851 lpqOrder10Cert0851_semantic_valid) s

theorem lpqOrder10Cert0851_real_primal_bound (x : Fin lpqOrder10Cert0851.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0851 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0851 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0851 lpqOrder10Cert0851_valid x h

def lpqOrder10Cert0852 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2573,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 2, 2, 4, 0, 2, 5, 3, 3, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 0, 0, 0, 1, 7, 1, 7, 7, 9, 9, 0, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 1, 7, 9, 9, 7, 4, 9, 0, 1, 1, 4, 7, 9, 9, 7, 9, 5, 0, 1, 1, 5, 6, 7, 7, 7, 9, 9, 6, 0, 0, 1, 7, 7, 7, 7, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 7, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0852_valid : lpqSparseCertificateCheck lpqOrder10Cert0852 = true := by
  decide +kernel

theorem lpqOrder10Cert0852_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0852 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0852_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0852.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0852 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0852 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0852 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0852 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0852 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0852 lpqOrder10Cert0852_semantic_valid) s

theorem lpqOrder10Cert0852_real_primal_bound (x : Fin lpqOrder10Cert0852.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0852 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0852 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0852 lpqOrder10Cert0852_valid x h

def lpqOrder10Cert0853 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2574,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 1, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 1, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 7, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 1, 7, 7, 7, 7, 8, 9, 0, 7, 0, 1, 8, 8, 8, 7, 8, 9, 0, 0, 8, 1, 7, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0853_valid : lpqSparseCertificateCheck lpqOrder10Cert0853 = true := by
  decide +kernel

theorem lpqOrder10Cert0853_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0853 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0853_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0853.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0853 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0853 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0853 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0853 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0853 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0853 lpqOrder10Cert0853_semantic_valid) s

theorem lpqOrder10Cert0853_real_primal_bound (x : Fin lpqOrder10Cert0853.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0853 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0853 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0853 lpqOrder10Cert0853_valid x h

def lpqOrder10Cert0854 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2575,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 1, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 1, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 9, 9, 7, 9, 5, 0, 1, 1, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 1, 7, 7, 7, 7, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 7, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0854_valid : lpqSparseCertificateCheck lpqOrder10Cert0854 = true := by
  decide +kernel

theorem lpqOrder10Cert0854_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0854 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0854_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0854.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0854 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0854 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0854 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0854 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0854 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0854 lpqOrder10Cert0854_semantic_valid) s

theorem lpqOrder10Cert0854_real_primal_bound (x : Fin lpqOrder10Cert0854.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0854 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0854 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0854 lpqOrder10Cert0854_valid x h

def lpqOrder10Cert0855 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2576,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 2, 7, 1, 7, 7, 8, 8, 0, 1, 1, 2, 7, 7, 2, 7, 9, 9, 0, 2, 0, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 7, 7, 8, 8, 0, 0, 8, 4, 7, 7, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0855_valid : lpqSparseCertificateCheck lpqOrder10Cert0855 = true := by
  decide +kernel

theorem lpqOrder10Cert0855_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0855 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0855_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0855.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0855 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0855 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0855 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0855 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0855 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0855 lpqOrder10Cert0855_semantic_valid) s

theorem lpqOrder10Cert0855_real_primal_bound (x : Fin lpqOrder10Cert0855.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0855 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0855 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0855 lpqOrder10Cert0855_valid x h

def lpqOrder10Cert0856 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2577,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 1, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 8, 8, 7, 8, 8, 0, 0, 8, 1, 7, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0856_valid : lpqSparseCertificateCheck lpqOrder10Cert0856 = true := by
  decide +kernel

theorem lpqOrder10Cert0856_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0856 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0856_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0856.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0856 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0856 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0856 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0856 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0856 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0856 lpqOrder10Cert0856_semantic_valid) s

theorem lpqOrder10Cert0856_real_primal_bound (x : Fin lpqOrder10Cert0856.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0856 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0856 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0856 lpqOrder10Cert0856_valid x h

def lpqOrder10Cert0857 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2578,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 3, 5, 5, 0, 2, 4, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 4, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 1, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 1, 7, 8, 8, 8, 4, 8, 0, 1, 4, 4, 7, 8, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 1, 1, 7, 7, 7, 7, 8, 8, 0, 7, 1, 1, 7, 8, 8, 8, 8, 8, 0, 1, 8, 1, 7, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0857_valid : lpqSparseCertificateCheck lpqOrder10Cert0857 = true := by
  decide +kernel

theorem lpqOrder10Cert0857_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0857 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0857_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0857.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0857 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0857 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0857 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0857 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0857 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0857 lpqOrder10Cert0857_semantic_valid) s

theorem lpqOrder10Cert0857_real_primal_bound (x : Fin lpqOrder10Cert0857.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0857 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0857 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0857 lpqOrder10Cert0857_valid x h

def lpqOrder10Cert0858 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2579,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 0, 0, 0, 1, 7, 1, 7, 7, 8, 8, 0, 1, 1, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 1, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 8, 8, 8, 8, 8, 0, 0, 8, 1, 7, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0858_valid : lpqSparseCertificateCheck lpqOrder10Cert0858 = true := by
  decide +kernel

theorem lpqOrder10Cert0858_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0858 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0858_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0858.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0858 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0858 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0858 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0858 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0858 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0858 lpqOrder10Cert0858_semantic_valid) s

theorem lpqOrder10Cert0858_real_primal_bound (x : Fin lpqOrder10Cert0858.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0858 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0858 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0858 lpqOrder10Cert0858_valid x h

def lpqOrder10Cert0859 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2589,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 4, 5, 1, 3, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 9, 0, 1, 0, 1, 8, 1, 7, 7, 7, 9, 0, 1, 1, 1, 8, 7, 2, 7, 7, 9, 0, 2, 2, 2, 8, 7, 7, 3, 7, 9, 0, 3, 3, 3, 8, 7, 7, 7, 4, 9, 0, 4, 1, 1, 8, 9, 9, 9, 7, 5, 0, 1, 1, 5, 6, 8, 8, 8, 7, 9, 6, 1, 0, 1, 8, 7, 7, 7, 7, 9, 0, 7, 1, 1, 8, 8, 8, 8, 7, 9, 0, 1, 8, 1, 8, 9, 9, 9, 7, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0859_valid : lpqSparseCertificateCheck lpqOrder10Cert0859 = true := by
  decide +kernel

theorem lpqOrder10Cert0859_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0859 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0859_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0859.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0859 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0859 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0859 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0859 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0859 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0859 lpqOrder10Cert0859_semantic_valid) s

theorem lpqOrder10Cert0859_real_primal_bound (x : Fin lpqOrder10Cert0859.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0859 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0859 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0859 lpqOrder10Cert0859_valid x h

def lpqOrder10Cert0860 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2590,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 4, 2, 2, 2, 0, 2, 5, 1, 3, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 9, 0, 1, 0, 1, 8, 1, 7, 7, 7, 9, 0, 1, 1, 1, 8, 7, 2, 7, 7, 9, 0, 2, 2, 2, 8, 7, 7, 3, 7, 9, 0, 3, 3, 1, 8, 7, 7, 7, 4, 9, 0, 4, 1, 4, 8, 9, 9, 7, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 7, 9, 6, 1, 0, 1, 8, 7, 7, 7, 7, 9, 0, 7, 1, 1, 8, 8, 8, 8, 7, 9, 0, 1, 8, 1, 8, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0860_valid : lpqSparseCertificateCheck lpqOrder10Cert0860 = true := by
  decide +kernel

theorem lpqOrder10Cert0860_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0860 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0860_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0860.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0860 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0860 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0860 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0860 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0860 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0860 lpqOrder10Cert0860_semantic_valid) s

theorem lpqOrder10Cert0860_real_primal_bound (x : Fin lpqOrder10Cert0860.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0860 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0860 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0860 lpqOrder10Cert0860_valid x h

def lpqOrder10Cert0861 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2591,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 7, 9, 0, 1, 1, 1, 8, 7, 2, 7, 7, 9, 0, 2, 2, 2, 8, 7, 7, 3, 7, 9, 0, 3, 3, 3, 8, 7, 7, 7, 4, 9, 0, 4, 4, 1, 8, 9, 9, 9, 7, 5, 0, 1, 1, 5, 6, 8, 8, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 7, 9, 0, 7, 1, 1, 8, 8, 8, 8, 8, 9, 0, 1, 8, 1, 8, 9, 9, 9, 7, 9, 0, 1, 1, 9],
  demands := [(0, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0861_valid : lpqSparseCertificateCheck lpqOrder10Cert0861 = true := by
  decide +kernel

theorem lpqOrder10Cert0861_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0861 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0861_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0861.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0861 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0861 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0861 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0861 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0861 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0861 lpqOrder10Cert0861_semantic_valid) s

theorem lpqOrder10Cert0861_real_primal_bound (x : Fin lpqOrder10Cert0861.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0861 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0861 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0861 lpqOrder10Cert0861_valid x h

def lpqOrder10Cert0862 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2592,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 5, 1, 3, 1, 4, 2, 2, 2, 0, 2, 5, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 5, 3, 0, 4, 2, 4, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 8, 0, 1, 0, 1, 8, 1, 7, 7, 7, 8, 0, 1, 1, 1, 8, 7, 2, 7, 7, 8, 0, 2, 2, 1, 8, 7, 7, 3, 7, 9, 0, 3, 1, 3, 8, 7, 7, 7, 4, 9, 0, 4, 1, 4, 8, 8, 8, 9, 9, 5, 0, 1, 5, 5, 6, 8, 8, 7, 7, 8, 6, 1, 0, 1, 8, 7, 7, 7, 7, 8, 0, 7, 1, 1, 8, 8, 8, 7, 7, 8, 0, 1, 8, 1, 8, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0862_valid : lpqSparseCertificateCheck lpqOrder10Cert0862 = true := by
  decide +kernel

theorem lpqOrder10Cert0862_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0862 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0862_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0862.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0862 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0862 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0862 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0862 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0862 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0862 lpqOrder10Cert0862_semantic_valid) s

theorem lpqOrder10Cert0862_real_primal_bound (x : Fin lpqOrder10Cert0862.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0862 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0862 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0862 lpqOrder10Cert0862_valid x h

def lpqOrder10Cert0863 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2594,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 5, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 3, 3, 0, 4, 4, 2, 3, 1, 1, 1, 1, 3, 4, 0, 2, 2, 3, 1, 1, 1, 3, 1, 4, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 9, 9, 0, 1, 1, 0, 9, 1, 7, 7, 7, 8, 0, 1, 1, 1, 9, 7, 2, 7, 7, 8, 0, 2, 2, 2, 9, 7, 7, 3, 7, 8, 0, 3, 3, 1, 9, 7, 7, 7, 4, 9, 0, 4, 1, 4, 9, 8, 8, 8, 9, 5, 0, 1, 5, 5, 6, 9, 9, 7, 9, 9, 6, 1, 1, 0, 9, 7, 7, 7, 7, 8, 0, 7, 1, 1, 9, 8, 8, 8, 7, 8, 0, 1, 8, 1, 9, 9, 9, 7, 9, 9, 0, 1, 1, 9],
  demands := [(0, 3), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0863_valid : lpqSparseCertificateCheck lpqOrder10Cert0863 = true := by
  decide +kernel

theorem lpqOrder10Cert0863_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0863 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0863_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0863.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0863 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0863 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0863 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0863 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0863 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0863 lpqOrder10Cert0863_semantic_valid) s

theorem lpqOrder10Cert0863_real_primal_bound (x : Fin lpqOrder10Cert0863.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0863 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0863 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0863 lpqOrder10Cert0863_valid x h

end Erdos23
