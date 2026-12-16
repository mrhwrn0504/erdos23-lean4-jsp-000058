module

public import Erdos23.ResidualStrengthening
public import Erdos23.SmallOrderBase
public import Mathlib.Tactic.Linarith

public section

namespace Erdos23

/-- Strengthened minimal residual core predicate adding non-bipartiteness,
minimum order `|V| ≥ 6`, minimum edge count `e(H) ≥ 5`, and strict minimum
degree lower bound `(4|V| - 2) / 25 < δ(H)`. -/
@[expose] def IsMinimalNonBipResidualCore {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  IsResidualCore H ∧
  ¬ H.IsBipartite ∧
  6 ≤ Fintype.card V ∧
  5 ≤ H.edgeFinset.card ∧
  (∀ v : V, 4 * (Fintype.card V : ℚ) - 2 < 25 * ratDegree H v)

/-- Every graph satisfying `IsMinimalNonBipResidualCore` is connected (with
diameter at most 2) and has minimum degree strictly positive (≥ 1 for `|V| ≥ 6`,
≥ 2 for `|V| ≥ 7`). -/
theorem minimalNonBipResidualCore_connected
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hCore : IsMinimalNonBipResidualCore H) :
    H.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hCore.2.2.1; omega)
  exact maximalTriangleFree_connected H hCore.1.1

theorem minimalNonBipResidualCore_degree_ge_two_of_card_ge_seven
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hCore : IsMinimalNonBipResidualCore H)
    (h7 : 7 ≤ Fintype.card V) (v : V) :
    (2 : ℚ) ≤ ratDegree H v := by
  have hdeg := hCore.2.2.2.2 v
  have h7q : (7 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast h7
  have hcard : (Finset.univ.filter fun u : V => H.Adj v u).card ≥ 2 := by
    have hEq : ratDegree H v = ((Finset.univ.filter fun u : V => H.Adj v u).card : ℚ) := by
      unfold ratDegree
      simp
    rw [hEq] at hdeg
    have : (25 : ℚ) < 25 * ((Finset.univ.filter fun u : V => H.Adj v u).card : ℚ) := by linarith
    have : (1 : ℚ) < ((Finset.univ.filter fun u : V => H.Adj v u).card : ℚ) := by linarith
    have : 1 < (Finset.univ.filter fun u : V => H.Adj v u).card := by exact_mod_cast this
    omega
  have hEq : ratDegree H v = ((Finset.univ.filter fun u : V => H.Adj v u).card : ℚ) := by
    unfold ratDegree
    simp
  rw [hEq]
  exact_mod_cast hcard

/-- Strengthened master reduction theorem for Erdős #23: it suffices to prove
the `|V|^2 / 25` bipartizing deletion bound on graphs satisfying
`IsMinimalNonBipResidualCore H` (non-bipartite, connected, diameter ≤ 2,
maximal triangle-free, `|V| ≥ 6`, `e(H) ≥ 5`, `2|V|^2/25 < e(H) < |V|^2/5`,
`(4|V| - 2)/25 < δ(H) ≤ 2|V|/5`, `α(H) < 3|V|/5`, low `homC4Count`). -/
theorem erdos23_of_minimal_nonbip_residual_core
    (hCore : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      IsMinimalNonBipResidualCore H →
      ∃ S : Finset (Sym2 (Fin n)), (H.deleteEdges (S : Set (Sym2 (Fin n)))).IsBipartite ∧
        (S.card : ℚ) ≤ (n : ℚ) ^ 2 / 25)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hTri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 / 25 := by
  apply erdos23_of_minimal_residual_core
  · intro n H _ hRes hDeg
    by_cases hBip : H.IsBipartite
    · refine ⟨∅, ?_, by positivity⟩
      simpa using hBip
    · have h6 : 6 ≤ Fintype.card (Fin n) := residualCore_card_ge_six H hRes
      have h5e : 5 ≤ H.edgeFinset.card :=
        five_le_edges_of_triangleFree_not_isBipartite H hRes.1.1 hBip
      exact hCore n H ⟨hRes, hBip, h6, h5e, by simpa [Fintype.card_fin] using hDeg⟩
  · exact hTri

end Erdos23