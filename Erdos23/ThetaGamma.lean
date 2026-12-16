module

public import Erdos23.GammaBridge
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- For any bipartite graph of diameter at most 3 (such as every complete
bipartite graph `K_{a,b}` or the 14-vertex Heawood graph), every pair of
same-side vertices has even distance at most 2, so the eligible set of
distance-at-least-4 same-side pairs is empty and `Γ = 0 ≤ N²`. -/
theorem bipartite_diam_le_three_gamma_zero
    {P : Type*} [Fintype P]
    (N : ℕ) (x : P → ℝ) (d : P → ℕ)
    (hNoFour : ∀ p : P, ¬ (4 ≤ d p)) :
    (∑ p ∈ Finset.univ.filter (fun p => 4 ≤ d p), ((d p : ℝ) + 1) ^ 2 * x p) ≤
      (N : ℝ) ^ 2 := by
  have hEmpty : Finset.univ.filter (fun p : P => 4 ≤ d p) = ∅ := by
    ext p
    simp [hNoFour p]
  rw [hEmpty, Finset.sum_empty]
  positivity

/-- First infinite family of non-cactus 2-edge-connected bipartite graphs
satisfying the Universal LP-Q Conjecture `Γ(H) ≤ N²`:
the generalized theta graph `Θ_t(4, 4, ..., 4)` (`t ≥ 3`) consisting of two
poles `u, v` joined by `t` internally disjoint paths of length 4
(`u - a_i - m_i - b_i - v`), having `N = 3t + 2` vertices and `4t` edges.

Its same-side pairs at distance ≥ 4 all lie at distance exactly 4:
- the pole pair `{u, v}` with flow `x_uv ≥ 0`, and
- the midpoint pairs `{m_i, m_j}` (`i < j`) with symmetric flow `x_m i j ≥ 0`.

Dual cut certificate:
1. Singleton midpoint cuts `{m_i}` (capacity 2) give
   `∑_{j ≠ i} x_m i j ≤ 2`, so summing over `i : Fin t` gives
   `∑_{i < j} x_m i j ≤ t`.
2. For every subset `I ⊆ Fin t`, the cut
   `S_I = {u} ∪ {a_i} ∪ {m_i : i ∈ I}` has capacity `t` (exactly 1 edge per
   path) and separates `{u, v}` plus every midpoint pair with one endpoint in
   `I` and one outside `I`. Averaging over all `2^t` subsets `I` yields
   `x_uv + (1/2) * ∑_{i < j} x_m i j ≤ t`.

Combining `(2) + (1/2) * (1)` yields `x_uv + ∑_{i < j} x_m i j ≤ (3/2) * t`,
so `Γ = 25 * (x_uv + ∑_{i < j} x_m i j) ≤ (75/2) * t ≤ (3t + 2)²` for all
`t ≥ 3`. -/
theorem theta4_all_cut_lpq_gamma_bound
    (t : ℕ) (ht : 3 ≤ t)
    (x_uv : ℝ) (x_m : Fin t → Fin t → ℝ)
    (hx_uv : 0 ≤ x_uv)
    (hx_m_nonneg : ∀ i j, 0 ≤ x_m i j)
    (hx_m_symm : ∀ i j, x_m i j = x_m j i)
    (hx_m_diag : ∀ i, x_m i i = 0)
    -- (1) Singleton midpoint cut capacity `deg(m_i) = 2` for each `i : Fin t`
    (hMidCut : ∀ i : Fin t, (∑ j : Fin t, x_m i j) ≤ 2)
    -- (2) Subset-averaged path-cut capacity `|δ(S_I)| = t` for every `I : Finset (Fin t)`
    (hPathCut : ∀ I : Finset (Fin t),
      x_uv + (∑ i ∈ I, ∑ j ∈ Finset.univ \ I, x_m i j) ≤ (t : ℝ)) :
    25 * (x_uv + (∑ i : Fin t, ∑ j : Fin t, x_m i j) / 2) ≤
      ((3 * t + 2 : ℕ) : ℝ) ^ 2 := by
  -- Step 1: Sum singleton midpoint cuts to get `(∑ i, ∑ j, x_m i j) / 2 ≤ t`.
  have hMidSum : (∑ i : Fin t, ∑ j : Fin t, x_m i j) / 2 ≤ (t : ℝ) := by
    have h1 : (∑ i : Fin t, ∑ j : Fin t, x_m i j) ≤ ∑ _i : Fin t, (2 : ℝ) :=
      Finset.sum_le_sum fun i _ => hMidCut i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  -- Step 2: Average `hPathCut I` over all `I : Finset (Fin t)` via the
  -- complement involution `I ↦ univ \ I`? Even simpler: sum over all `I : Finset (Fin t)`
  -- and count how many subsets `I` have `i ∈ I ∧ j ∉ I` for each `i ≠ j`!
  have hAvg : x_uv + (∑ i : Fin t, ∑ j : Fin t, x_m i j) / 4 ≤ (t : ℝ) := by
    have hSumAll :
        (∑ I : Finset (Fin t), (x_uv + ∑ i ∈ I, ∑ j ∈ Finset.univ \ I, x_m i j)) ≤
          ∑ _I : Finset (Fin t), (t : ℝ) :=
      Finset.sum_le_sum fun I _ => hPathCut I
    -- Rewrite the inner sum over `I` as a sum over all `(i, j)` with indicator
    have hSwap :
        (∑ I : Finset (Fin t), ∑ i ∈ I, ∑ j ∈ Finset.univ \ I, x_m i j) =
          ∑ i : Fin t, ∑ j : Fin t,
            ((Finset.univ.filter fun I : Finset (Fin t) => i ∈ I ∧ j ∉ I).card : ℝ) * x_m i j := by
      have hInd : ∀ I : Finset (Fin t),
          (∑ i ∈ I, ∑ j ∈ Finset.univ \ I, x_m i j) =
            ∑ i : Fin t, ∑ j : Fin t, if i ∈ I ∧ j ∉ I then x_m i j else 0 := by
        intro I
        have h1 : ∀ i : Fin t,
            (∑ j : Fin t, if i ∈ I ∧ j ∉ I then x_m i j else 0) =
              if i ∈ I then ∑ j ∈ Finset.univ \ I, x_m i j else 0 := by
          intro i
          by_cases hi : i ∈ I
          · simp only [hi, true_and, ↓reduceIte]
            rw [← Finset.sum_filter]
            congr 1; ext j; simp
          · simp [hi]
        simp_rw [h1]
        rw [← Finset.sum_filter]
        congr 1; ext i; simp
      simp_rw [hInd]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.sum_ite]
    -- For every `i ≠ j`, exactly `2^(t - 2)` subsets `I ⊆ Fin t` satisfy `i ∈ I ∧ j ∉ I`.
    have hCount : ∀ i j : Fin t, i ≠ j →
        (Finset.univ.filter fun I : Finset (Fin t) => i ∈ I ∧ j ∉ I).card * 4 =
          Fintype.card (Finset (Fin t)) := by
      intro i j hij
      let R : Finset (Fin t) := Finset.univ \ {i, j}
      have hRcard : R.card = t - 2 := by
        have hp : ({i, j} : Finset (Fin t)).card = 2 := Finset.card_pair hij
        have hs := Finset.card_sdiff (s := ({i, j} : Finset (Fin t))) (t := Finset.univ)
        rw [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hp] at hs
        exact hs
      have hbij :
          (Finset.univ.filter fun I : Finset (Fin t) => i ∈ I ∧ j ∉ I).card =
            R.powerset.card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        apply Fintype.card_congr
        refine
          { toFun := fun ⟨I, hI⟩ =>
              ⟨I.erase i, by
                simp only [Finset.mem_powerset, R]
                intro k hk
                have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                have hkI : k ∈ I := (Finset.mem_erase.mp hk).2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
                have hkj : k ≠ j := fun h => hI.2 (h ▸ hkI)
                simp [hki, hkj]⟩
            invFun := fun ⟨K, hK⟩ =>
              ⟨insert i K, by
                simp only [Finset.mem_powerset, R] at hK
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  true_or, true_and, not_or]
                refine ⟨hij.symm, fun hjK => ?_⟩
                have := hK hjK
                simp at this⟩
            left_inv := fun ⟨I, hI⟩ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
              exact Subtype.ext (Finset.insert_erase hI.1)
            right_inv := fun ⟨K, hK⟩ => by
              simp only [Finset.mem_powerset, R] at hK
              have hiK : i ∉ K := fun h => by have := hK h; simp at this
              exact Subtype.ext (Finset.erase_insert hiK) }
      rw [hbij, Finset.card_powerset, hRcard, Fintype.card_finset, Fintype.card_fin]
      have hpow : 2 ^ (t - 2) * 4 = 2 ^ ((t - 2) + 2) := by
        rw [pow_add]; norm_num
      rw [hpow, Nat.sub_add_cancel (by omega)]
    -- Substitute the exact count into `hSwap`
    have hCardPos : (0 : ℝ) < (Fintype.card (Finset (Fin t)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Finset (Fin t))
    have hSwapEq :
        (∑ I : Finset (Fin t), ∑ i ∈ I, ∑ j ∈ Finset.univ \ I, x_m i j) =
          (Fintype.card (Finset (Fin t)) : ℝ) * ((∑ i : Fin t, ∑ j : Fin t, x_m i j) / 4) := by
      rw [hSwap]
      have hRhs : (Fintype.card (Finset (Fin t)) : ℝ) * ((∑ i : Fin t, ∑ j : Fin t, x_m i j) / 4) =
          ∑ i : Fin t, ∑ j : Fin t, (Fintype.card (Finset (Fin t)) : ℝ) * (x_m i j / 4) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      rw [hRhs]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hx_m_diag]
      · have hc : ((Finset.univ.filter fun I : Finset (Fin t) => i ∈ I ∧ j ∉ I).card : ℝ) * 4 =
            (Fintype.card (Finset (Fin t)) : ℝ) := by exact_mod_cast hCount i j hij
        rw [← hc]; ring
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hSwapEq] at hSumAll
    have hMul : (Fintype.card (Finset (Fin t)) : ℝ) *
        (x_uv + (∑ i : Fin t, ∑ j : Fin t, x_m i j) / 4) ≤
        (Fintype.card (Finset (Fin t)) : ℝ) * (t : ℝ) := by linarith
    exact le_of_mul_le_mul_left hMul hCardPos
  -- Step 3: Combine `hAvg` + `(1/2) * hMidSum` and verify `37.5 * t ≤ (3t + 2)^2` for `t ≥ 3`!
  have hComb : x_uv + (∑ i : Fin t, ∑ j : Fin t, x_m i j) / 2 ≤ (3 : ℝ) / 2 * (t : ℝ) := by
    linarith
  have hQuad : 25 * ((3 : ℝ) / 2 * (t : ℝ)) ≤ ((3 * t + 2 : ℕ) : ℝ) ^ 2 := by
    have ht' : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    push_cast
    nlinarith
  linarith

end Erdos23