module

public import Erdos23.GammaBridge
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Pure algebraic Cauchy–Schwarz helper (no `Real.sqrt` needed!):
for any finite index set `I` and positive real numbers `u : I → ℝ`,
`(|I| : ℝ)^2 ≤ (∑ k ∈ I, u k) * (∑ k ∈ I, (u k)⁻¹)`.
Proof: `2 * ((∑ u) * (∑ u⁻¹) - |I|^2) = ∑_{j,k} (u_j - u_k)^2 / (u_j u_k) ≥ 0`. -/
theorem card_sq_le_sum_mul_sum_inv
    {α : Type*} [DecidableEq α] (I : Finset α) (u : α → ℝ)
    (hu : ∀ k ∈ I, 0 < u k) :
    (I.card : ℝ) ^ 2 ≤ (∑ k ∈ I, u k) * (∑ k ∈ I, (u k)⁻¹) := by
  have hnonneg :
      0 ≤ ∑ j ∈ I, ∑ k ∈ I, (u j - u k) ^ 2 / (u j * u k) := by
    refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_
    exact div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (hu j hj)) (le_of_lt (hu k hk)))
  have hexpand :
      (∑ j ∈ I, ∑ k ∈ I, (u j - u k) ^ 2 / (u j * u k)) =
        2 * ((∑ j ∈ I, u j) * (∑ k ∈ I, (u k)⁻¹) - (I.card : ℝ) ^ 2) := by
    have hterm : ∀ j ∈ I, ∀ k ∈ I,
        (u j - u k) ^ 2 / (u j * u k) = u j * (u k)⁻¹ + u k * (u j)⁻¹ - 2 := by
      intro j hj k hk
      have huj : u j ≠ 0 := ne_of_gt (hu j hj)
      have huk : u k ≠ 0 := ne_of_gt (hu k hk)
      field_simp
      ring
    calc
      (∑ j ∈ I, ∑ k ∈ I, (u j - u k) ^ 2 / (u j * u k))
        = ∑ j ∈ I, ∑ k ∈ I, (u j * (u k)⁻¹ + u k * (u j)⁻¹ - 2) := by
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hterm j hj k hk
      _ = (∑ j ∈ I, ∑ k ∈ I, u j * (u k)⁻¹) +
          (∑ j ∈ I, ∑ k ∈ I, u k * (u j)⁻¹) -
          (∑ _j ∈ I, ∑ _k ∈ I, (2 : ℝ)) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ j ∈ I, u j) * (∑ k ∈ I, (u k)⁻¹) +
          (∑ k ∈ I, u k) * (∑ j ∈ I, (u j)⁻¹) -
          2 * (I.card : ℝ) ^ 2 := by
          congr 1
          · congr 1
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
            · rw [Finset.sum_comm, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
          · simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = 2 * ((∑ j ∈ I, u j) * (∑ k ∈ I, (u k)⁻¹) - (I.card : ℝ) ^ 2) := by ring
  linarith

/-- Sum of adjacent layer averages along a path of `L + 1` nonnegative layers:
`∑_{k=0}^{L-1} (a_k + a_{k+1}) / 2 ≤ ∑_{i=0}^{L} a_i`. -/
theorem sum_avg_adj_le_sum_layers
    (L : ℕ) (a : Fin (L + 1) → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ k : Fin L, (a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩) / 2) ≤
      ∑ i : Fin (L + 1), a i := by
  have hsplit :
      (∑ k : Fin L, (a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩) / 2) =
        ((∑ k : Fin L, a ⟨k.val, by omega⟩) + ∑ k : Fin L, a ⟨k.val + 1, by omega⟩) / 2 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [hsplit]
  have hleft : (∑ k : Fin L, a ⟨k.val, by omega⟩) ≤ ∑ i : Fin (L + 1), a i := by
    rw [Fin.sum_univ_castSucc]
    have : 0 ≤ a (Fin.last L) := ha _
    have hEq : (∑ k : Fin L, a ⟨k.val, by omega⟩) = ∑ k : Fin L, a k.castSucc :=
      Finset.sum_congr rfl fun k _ => rfl
    rw [hEq]
    linarith
  have hright : (∑ k : Fin L, a ⟨k.val + 1, by omega⟩) ≤ ∑ i : Fin (L + 1), a i := by
    rw [Fin.sum_univ_succ]
    have : 0 ≤ a 0 := ha _
    have hEq : (∑ k : Fin L, a ⟨k.val + 1, by omega⟩) = ∑ k : Fin L, a k.succ := by
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [hEq]
    linarith
  linarith

/-- General layered blow-up squared-distance moment bound for EVERY `L ≥ 1` and
EVERY positive layer-size vector `a : Fin (L + 1) → ℝ`:
if a nonnegative flow `x` on layer pairs `(i, j)` (`i < j`) respects all `L`
layer-cut capacities `∑_{i ≤ k < j} x(i,j) ≤ a_k * a_{k+1}`, then
`∑ (j - i)^2 * x(i,j) ≤ (∑_{k=0}^{L} a_k)^2`.

Proof: weight each layer cut `k` by `u_k⁻¹` where `u_k = (a_k + a_{k+1}) / 2`
(using AM-GM `a_k * a_{k+1} ≤ u_k^2`), apply pure algebraic Cauchy–Schwarz
along `[i, j)`, and bound `∑ u_k ≤ ∑ a_i`! -/
theorem layered_blowup_sq_distance_moment_le_n_sq
    {P : Type*} [Fintype P]
    (L : ℕ) (a : Fin (L + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (x : P → ℝ) (lo hi : P → ℕ)
    (hx : ∀ p, 0 ≤ x p)
    (_hlo : ∀ p, lo p < hi p)
    (hhi : ∀ p, hi p ≤ L)
    (hLayerCut : ∀ k : Fin L,
      (∑ p ∈ Finset.univ.filter (fun p => lo p ≤ k.val ∧ k.val < hi p), x p) ≤
        a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩) :
    (∑ p : P, ((hi p - lo p : ℕ) : ℝ) ^ 2 * x p) ≤ (∑ i : Fin (L + 1), a i) ^ 2 := by
  let u : Fin L → ℝ := fun k => (a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩) / 2
  have hu_pos : ∀ k : Fin L, 0 < u k := fun k => by
    dsimp [u]; linarith [ha ⟨k.val, by omega⟩, ha ⟨k.val + 1, by omega⟩]
  let U : ℝ := ∑ k : Fin L, u k
  have hU_le : U ≤ ∑ i : Fin (L + 1), a i :=
    sum_avg_adj_le_sum_layers L a (fun i => le_of_lt (ha i))
  have hU_nonneg : 0 ≤ U := Finset.sum_nonneg fun k _ => le_of_lt (hu_pos k)
  -- Weighted sum of layer cuts ≤ U (using `a_k * a_{k+1} ≤ u_k^2`)
  have hWeightedCut :
      (∑ k : Fin L, (u k)⁻¹ *
        (∑ p ∈ Finset.univ.filter (fun p => lo p ≤ k.val ∧ k.val < hi p), x p)) ≤ U := by
    have hstep : ∀ k : Fin L,
        (u k)⁻¹ * (∑ p ∈ Finset.univ.filter (fun p => lo p ≤ k.val ∧ k.val < hi p), x p) ≤ u k := by
      intro k
      have ham : a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩ ≤ u k * u k := by
        dsimp [u]
        nlinarith [sq_nonneg (a ⟨k.val, by omega⟩ - a ⟨k.val + 1, by omega⟩)]
      have h1 := mul_le_mul_of_nonneg_left (le_trans (hLayerCut k) ham)
        (inv_nonneg.mpr (le_of_lt (hu_pos k)))
      have h2 : (u k)⁻¹ * (u k * u k) = u k := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hu_pos k)), one_mul]
      linarith
    exact Finset.sum_le_sum fun k _ => hstep k
  -- Swap sums to get ∑_p (∑_{lo p ≤ k < hi p} (u k)⁻¹) * x p ≤ U
  have hSwap :
      (∑ k : Fin L, (u k)⁻¹ *
        (∑ p ∈ Finset.univ.filter (fun p => lo p ≤ k.val ∧ k.val < hi p), x p)) =
      ∑ p : P, (∑ k ∈ Finset.univ.filter (fun k : Fin L => lo p ≤ k.val ∧ k.val < hi p),
        (u k)⁻¹) * x p := by
    calc
      (∑ k : Fin L, (u k)⁻¹ *
          (∑ p ∈ Finset.univ.filter (fun p => lo p ≤ k.val ∧ k.val < hi p), x p))
        = ∑ k : Fin L, ∑ p : P,
            if lo p ≤ k.val ∧ k.val < hi p then (u k)⁻¹ * x p else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
      _ = ∑ p : P, ∑ k : Fin L,
            if lo p ≤ k.val ∧ k.val < hi p then (u k)⁻¹ * x p else 0 := Finset.sum_comm
      _ = ∑ p : P, (∑ k ∈ Finset.univ.filter (fun k : Fin L => lo p ≤ k.val ∧ k.val < hi p),
            (u k)⁻¹) * x p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
  -- For each p, apply Cauchy-Schwarz on I_p = {k : Fin L | lo p ≤ k < hi p}
  have hPerP : ∀ p : P,
      ((hi p - lo p : ℕ) : ℝ) ^ 2 * x p ≤
        U * ((∑ k ∈ Finset.univ.filter (fun k : Fin L => lo p ≤ k.val ∧ k.val < hi p),
          (u k)⁻¹) * x p) := by
    intro p
    let Ip : Finset (Fin L) := Finset.univ.filter (fun k : Fin L => lo p ≤ k.val ∧ k.val < hi p)
    have hcard : Ip.card = hi p - lo p := by
      have hbij : Ip.card = (Finset.Ico (lo p) (hi p)).card := by
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        apply Fintype.card_congr
        refine
          { toFun := fun ⟨k, hk⟩ => ⟨k.val, by
              simp only [Ip, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Finset.mem_Ico.mpr hk⟩
            invFun := fun ⟨m, hm⟩ => ⟨⟨m, by
              have := (Finset.mem_Ico.mp hm).2; have := hhi p; omega⟩, by
              simp only [Ip, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Finset.mem_Ico.mp hm⟩
            left_inv := fun ⟨k, _⟩ => by ext; rfl
            right_inv := fun ⟨m, _⟩ => by ext; rfl }
      rw [hbij, Nat.card_Ico]
    have hcs := card_sq_le_sum_mul_sum_inv Ip u (fun k _ => hu_pos k)
    rw [hcard] at hcs
    have hsub : (∑ k ∈ Ip, u k) ≤ U :=
      Finset.sum_le_univ_sum_of_nonneg fun k => le_of_lt (hu_pos k)
    have hinv_nonneg : 0 ≤ ∑ k ∈ Ip, (u k)⁻¹ :=
      Finset.sum_nonneg fun k _ => inv_nonneg.mpr (le_of_lt (hu_pos k))
    have hbound : ((hi p - lo p : ℕ) : ℝ) ^ 2 ≤ U * ∑ k ∈ Ip, (u k)⁻¹ :=
      le_trans hcs (mul_le_mul_of_nonneg_right hsub hinv_nonneg)
    have hmul := mul_le_mul_of_nonneg_right hbound (hx p)
    simpa [mul_assoc] using hmul
  have hMain : (∑ p : P, ((hi p - lo p : ℕ) : ℝ) ^ 2 * x p) ≤ U ^ 2 := by
    calc
      (∑ p : P, ((hi p - lo p : ℕ) : ℝ) ^ 2 * x p)
        ≤ ∑ p : P, U * ((∑ k ∈ Finset.univ.filter (fun k : Fin L => lo p ≤ k.val ∧ k.val < hi p),
            (u k)⁻¹) * x p) := Finset.sum_le_sum fun p _ => hPerP p
      _ = U * ∑ p : P, (∑ k ∈ Finset.univ.filter (fun k : Fin L => lo p ≤ k.val ∧ k.val < hi p),
            (u k)⁻¹) * x p := by rw [Finset.mul_sum]
      _ ≤ U * U := by
          rw [← hSwap]
          exact mul_le_mul_of_nonneg_left hWeightedCut hU_nonneg
      _ = U ^ 2 := by ring
  exact le_trans hMain (sq_le_sq' (by linarith) hU_le)

/-- Corollary: for EVERY layered blow-up `P_{L+1}[a_0, ..., a_L]` (`L ≥ 4`),
the unboxed layer-cut LP-Q value satisfies `Γ ≤ (25/16) * N^2` unconditionally. -/
theorem layered_blowup_gamma_le_25_16_n_sq
    {P : Type*} [Fintype P]
    (L : ℕ) (a : Fin (L + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (x : P → ℝ) (lo hi : P → ℕ)
    (hx : ∀ p, 0 ≤ x p)
    (hdlo : ∀ p, 4 ≤ hi p - lo p)
    (hhi : ∀ p, hi p ≤ L)
    (hLayerCut : ∀ k : Fin L,
      (∑ p ∈ Finset.univ.filter (fun p => lo p ≤ k.val ∧ k.val < hi p), x p) ≤
        a ⟨k.val, by omega⟩ * a ⟨k.val + 1, by omega⟩) :
    (∑ p : P, (((hi p - lo p : ℕ) : ℝ) + 1) ^ 2 * x p) ≤
      (25 : ℝ) / 16 * (∑ i : Fin (L + 1), a i) ^ 2 := by
  have hbase := layered_blowup_sq_distance_moment_le_n_sq L a ha x lo hi hx
    (fun p => by have := hdlo p; omega) hhi hLayerCut
  have hterm : ∀ p : P,
      (((hi p - lo p : ℕ) : ℝ) + 1) ^ 2 * x p ≤
        (25 : ℝ) / 16 * (((hi p - lo p : ℕ) : ℝ) ^ 2 * x p) := by
    intro p
    have hd : (4 : ℝ) ≤ ((hi p - lo p : ℕ) : ℝ) := by exact_mod_cast hdlo p
    have hq : (((hi p - lo p : ℕ) : ℝ) + 1) ^ 2 ≤ (25 : ℝ) / 16 * ((hi p - lo p : ℕ) : ℝ) ^ 2 := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hq (hx p)
    linarith
  calc
    (∑ p : P, (((hi p - lo p : ℕ) : ℝ) + 1) ^ 2 * x p)
      ≤ ∑ p : P, (25 : ℝ) / 16 * (((hi p - lo p : ℕ) : ℝ) ^ 2 * x p) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = (25 : ℝ) / 16 * ∑ p : P, ((hi p - lo p : ℕ) : ℝ) ^ 2 * x p := by rw [Finset.mul_sum]
    _ ≤ (25 : ℝ) / 16 * (∑ i : Fin (L + 1), a i) ^ 2 :=
        mul_le_mul_of_nonneg_left hbase (by positivity)

/-- Universal BFS ball-cut LP-Q bound for EVERY finite connected bipartite
graph `H` (zero structural restrictions — arbitrary genus, degree, and
treewidth!):
if for every eligible pair `p` at even distance `d p ≥ 4`, the total BFS
ball-cut separation across all `v_0 ∈ V(H)` is at least `d p * (d p + 2) / 2`
(which always holds by summing `|2k - d|` along a shortest path of length `d`),
and the sum of all BFS ball-cut capacities over all `v_0 ∈ V(H)` is `N * E`,
then `Γ(H) ≤ (25 / 12) * N * E`. -/
theorem general_bipartite_bfs_ball_gamma_bound
    {P : Type*} [Fintype P]
    (N E : ℕ) (x : P → ℝ) (d : P → ℕ)
    (hx : ∀ p, 0 ≤ x p)
    (hdlo : ∀ p, 4 ≤ d p)
    (hBFS : (∑ p : P, ((d p : ℝ) * ((d p : ℝ) + 2) / 2) * x p) ≤ (N : ℝ) * (E : ℝ)) :
    (∑ p : P, ((d p : ℝ) + 1) ^ 2 * x p) ≤ (25 : ℝ) / 12 * ((N : ℝ) * (E : ℝ)) := by
  have hterm : ∀ p : P,
      ((d p : ℝ) + 1) ^ 2 * x p ≤
        (25 : ℝ) / 12 * (((d p : ℝ) * ((d p : ℝ) + 2) / 2) * x p) := by
    intro p
    have hd : (4 : ℝ) ≤ (d p : ℝ) := by exact_mod_cast hdlo p
    have hq : ((d p : ℝ) + 1) ^ 2 ≤ (25 : ℝ) / 12 * ((d p : ℝ) * ((d p : ℝ) + 2) / 2) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hq (hx p)
    linarith
  calc
    (∑ p : P, ((d p : ℝ) + 1) ^ 2 * x p)
      ≤ ∑ p : P, (25 : ℝ) / 12 * (((d p : ℝ) * ((d p : ℝ) + 2) / 2) * x p) :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = (25 : ℝ) / 12 * ∑ p : P, ((d p : ℝ) * ((d p : ℝ) + 2) / 2) * x p := by rw [Finset.mul_sum]
    _ ≤ (25 : ℝ) / 12 * ((N : ℝ) * (E : ℝ)) :=
        mul_le_mul_of_nonneg_left hBFS (by positivity)

end Erdos23