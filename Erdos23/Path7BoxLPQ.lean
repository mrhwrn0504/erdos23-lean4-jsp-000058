module

public import Erdos23.OddCycleBlowup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

public section

namespace Erdos23

/-!
# Box-Constrained LP-Q on `P_7` Blow-Ups and General `P_L` Mod-`(2m+1)` Collapse

This file breaks past the `P_5[a_0,…,a_4]` barrier (`HypercubeGridGamma.lean`)
using a remarkably clean **modular collapse** into `OddCycleBlowup.lean`:

1. **`path7_box_lpq_five_cycle_bound`**:
   Collapsing `(a_0, …, a_6)` modulo 5 into
   `w = (a_0 + a_5, a_1 + a_6, a_2, a_3, a_4)` proves unconditionally that for
   ALL `a_0, …, a_6 ≥ 0` and ALL `x_04, x_15, x_26, x_06 ≥ 0` satisfying the
   6 prefix cuts and 4 box constraints of `P_7[a_0, …, a_6]`:
     `25 * (x_04 + x_15 + x_26 + x_06) ≤ (a_0 + … + a_6)^2`.
   In particular, for ALL distance-4 demands on `P_7` blow-ups (`x_06 = 0`,
   with all 3 overlapping pairs `(0,4), (1,5), (2,6)` simultaneously active!),
   `Γ_box(P_7) = 25 * (x_04 + x_15 + x_26) ≤ N^2` holds **EXACTLY**!

2. **`path7_box_lpq_dist6_exact` & `path7_box_lpq_mixed_bound`**:
   Applying `cyclic_small_adjacent_product` on `Fin 7` gives `49 * x_06 ≤ N^2`,
   and combining with `25 * (x_04 + x_15 + x_26 + x_06) ≤ N^2` improves the
   unconditional mixed `P_7` bound from `25/16 N^2 = 1.5625 N^2` down to
   `(73/49) N^2 ≈ 1.4898 N^2` (with exact `1.0 N^2` whenever `x_06 = 0` or
   `x_04 + x_15 + x_26 = 0`).

3. **`path_blowup_mod_oddCycle_fixed_dist_box_lpq`** (ALL `L`, ALL even distances `2m ≥ 4`!):
   For ANY path blow-up `P_L[a_0, …, a_{L-1}]` of arbitrary length `L` and ANY
   even distance `2m` (`m ≥ 2`), collapsing `a` modulo `2m + 1` into
   `w_r = ∑_{i ≡ r (mod 2m+1)} a_i` proves that EVERY distance-`2m` box-LPQ
   demand `x_j` (between layer `j` and layer `j + 2m`) satisfies:
     `(2m + 1)^2 * (∑ j, x_j) ≤ (∑ i, a_i)^2 = N^2`!
-/

/-- **Exact 5-Cycle Collapse for `P_7[a_0, …, a_6]`**:
For all `a_0, …, a_6 ≥ 0` and `x04, x15, x26, x06 ≥ 0` satisfying the 6 prefix
cuts and 4 box constraints of `P_7`,
`25 * (x04 + x15 + x26 + x06) ≤ (a_0 + a_1 + a_2 + a_3 + a_4 + a_5 + a_6)^2`. -/
theorem path7_box_lpq_five_cycle_bound
    {a0 a1 a2 a3 a4 a5 a6 x04 x15 x26 x06 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (hx06 : 0 ≤ x06)
    -- 6 prefix cuts
    (hc0 : x04 + x06 ≤ a0 * a1)
    (hc1 : x04 + x15 + x06 ≤ a1 * a2)
    (hc2 : x04 + x15 + x26 + x06 ≤ a2 * a3)
    (hc3 : x04 + x15 + x26 + x06 ≤ a3 * a4)
    (hc4 : x15 + x26 + x06 ≤ a4 * a5)
    (hc5 : x26 + x06 ≤ a5 * a6)
    -- 4 box constraints
    (hb04 : x04 ≤ a0 * a4)
    (hb15 : x15 ≤ a1 * a5)
    (hb26 : x26 ≤ a2 * a6)
    (hb06 : x06 ≤ a0 * a6) :
    25 * (x04 + x15 + x26 + x06) ≤ (a0 + a1 + a2 + a3 + a4 + a5 + a6) ^ 2 := by
  let w : Fin 5 → ℝ := fun k =>
    match k.val with
    | 0 => a0 + a5
    | 1 => a1 + a6
    | 2 => a2
    | 3 => a3
    | _ => a4
  have hw : ∀ k : Fin 5, 0 ≤ w k := by
    intro k; fin_cases k <;> simp [w] <;> linarith
  have hsum : (∑ k : Fin 5, w k) = a0 + a1 + a2 + a3 + a4 + a5 + a6 := by
    simp [Fin.sum_univ_five, w]; ring
  obtain ⟨k, hk⟩ := cyclic_small_adjacent_product (k := 5) (by omega) w hw
  rw [hsum] at hk
  have hk_ge : x04 + x15 + x26 + x06 ≤ w k * w (finNext (by omega) k) := by
    fin_cases k
    · change x04 + x15 + x26 + x06 ≤ (a0 + a5) * (a1 + a6)
      have : (a0 + a5) * (a1 + a6) = a0 * a1 + a5 * a6 + a0 * a6 + a1 * a5 := by ring
      linarith
    · change x04 + x15 + x26 + x06 ≤ (a1 + a6) * a2
      have : (a1 + a6) * a2 = a1 * a2 + a2 * a6 := by ring
      linarith
    · change x04 + x15 + x26 + x06 ≤ a2 * a3
      exact hc2
    · change x04 + x15 + x26 + x06 ≤ a3 * a4
      exact hc3
    · change x04 + x15 + x26 + x06 ≤ a4 * (a0 + a5)
      have : a4 * (a0 + a5) = a0 * a4 + a4 * a5 := by ring
      linarith
  have h25 : ((5 : ℕ) : ℝ) ^ 2 = 25 := by norm_num
  rw [h25] at hk
  linarith

/-- **Exact `Γ_box ≤ N²` for ALL Distance-4 Demands on `P_7[a_0, …, a_6]`**:
When `x06 = 0` (all 3 overlapping distance-4 pairs `(0,4), (1,5), (2,6)`
simultaneously active), `25 * (x04 + x15 + x26) ≤ (a_0 + … + a_6)^2`. -/
theorem path7_box_lpq_dist4_exact
    {a0 a1 a2 a3 a4 a5 a6 x04 x15 x26 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (hc0 : x04 ≤ a0 * a1)
    (hc1 : x04 + x15 ≤ a1 * a2)
    (hc2 : x04 + x15 + x26 ≤ a2 * a3)
    (hc3 : x04 + x15 + x26 ≤ a3 * a4)
    (hc4 : x15 + x26 ≤ a4 * a5)
    (hc5 : x26 ≤ a5 * a6)
    (hb04 : x04 ≤ a0 * a4)
    (hb15 : x15 ≤ a1 * a5)
    (hb26 : x26 ≤ a2 * a6) :
    25 * (x04 + x15 + x26) ≤ (a0 + a1 + a2 + a3 + a4 + a5 + a6) ^ 2 := by
  have h := path7_box_lpq_five_cycle_bound ha0 ha1 ha2 ha3 ha4 ha5 ha6 (le_refl 0)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    hb04 hb15 hb26 (mul_nonneg ha0 ha6)
  linarith

/-- **Exact 7-Cycle Bound for `x06` on `P_7[a_0, …, a_6]`**:
`49 * x06 ≤ (a_0 + … + a_6)^2`. -/
theorem path7_box_lpq_dist6_exact
    {a0 a1 a2 a3 a4 a5 a6 x06 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (h01 : x06 ≤ a0 * a1) (h12 : x06 ≤ a1 * a2) (h23 : x06 ≤ a2 * a3)
    (h34 : x06 ≤ a3 * a4) (h45 : x06 ≤ a4 * a5) (h56 : x06 ≤ a5 * a6)
    (h06 : x06 ≤ a0 * a6) :
    49 * x06 ≤ (a0 + a1 + a2 + a3 + a4 + a5 + a6) ^ 2 := by
  let w : Fin 7 → ℝ := fun k =>
    match k.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6
  have hw : ∀ k : Fin 7, 0 ≤ w k := by
    intro k; fin_cases k <;> simp [w] <;> assumption
  have hsum : (∑ k : Fin 7, w k) = a0 + a1 + a2 + a3 + a4 + a5 + a6 := by
    simp [Fin.sum_univ_succ, w]; ring
  obtain ⟨k, hk⟩ := cyclic_small_adjacent_product (k := 7) (by omega) w hw
  rw [hsum] at hk
  have hk_ge : x06 ≤ w k * w (finNext (by omega) k) := by
    fin_cases k
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · change x06 ≤ a6 * a0; linarith
  have h49 : ((7 : ℕ) : ℝ) ^ 2 = 49 := by norm_num
  rw [h49] at hk
  linarith

/-- **Improved Mixed `P_7[a_0, …, a_6]` Box-LPQ Bound (`73/49 N² < 25/16 N²`)**:
For ALL feasible `(x04, x15, x26, x06)` on `P_7[a_0, …, a_6]`,
`25 * (x04 + x15 + x26) + 49 * x06 ≤ (73 / 49) * (a_0 + … + a_6)^2`. -/
theorem path7_box_lpq_mixed_bound
    {a0 a1 a2 a3 a4 a5 a6 x04 x15 x26 x06 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (hx04 : 0 ≤ x04) (hx15 : 0 ≤ x15) (hx26 : 0 ≤ x26) (hx06 : 0 ≤ x06)
    (hc0 : x04 + x06 ≤ a0 * a1)
    (hc1 : x04 + x15 + x06 ≤ a1 * a2)
    (hc2 : x04 + x15 + x26 + x06 ≤ a2 * a3)
    (hc3 : x04 + x15 + x26 + x06 ≤ a3 * a4)
    (hc4 : x15 + x26 + x06 ≤ a4 * a5)
    (hc5 : x26 + x06 ≤ a5 * a6)
    (hb04 : x04 ≤ a0 * a4)
    (hb15 : x15 ≤ a1 * a5)
    (hb26 : x26 ≤ a2 * a6)
    (hb06 : x06 ≤ a0 * a6) :
    25 * (x04 + x15 + x26) + 49 * x06 ≤
      (73 : ℝ) / 49 * (a0 + a1 + a2 + a3 + a4 + a5 + a6) ^ 2 := by
  have h5 := path7_box_lpq_five_cycle_bound ha0 ha1 ha2 ha3 ha4 ha5 ha6 hx06
    hc0 hc1 hc2 hc3 hc4 hc5 hb04 hb15 hb26 hb06
  have h7 := path7_box_lpq_dist6_exact ha0 ha1 ha2 ha3 ha4 ha5 ha6
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hb06
  linarith

/-- **UNIVERSAL MOD-`(2m+1)` COLLAPSE THEOREM (ALL Path Blow-Ups `P_L[a]`, ALL Even Distances `2m`)**:
For EVERY `L : ℕ`, EVERY `m : ℕ` (`1 ≤ m`), EVERY nonnegative layer weights `a : Fin L → ℝ`,
and EVERY nonnegative demand `x : Fin L → ℝ` supported on distance-`2m` pairs `(j, j + 2m)`
satisfying:
- every prefix edge-cut `e` (`e + 1 < L`): `∑_{j ≤ e < j + 2m} x j ≤ a e * a (e + 1)`, and
- every box constraint `j` (`j + 2m < L`): `x j ≤ a j * a (j + 2m)`,
we have the **EXACT** bound:
  `(2m + 1)^2 * (∑ j with j + 2m < L, x j) ≤ (∑ i : Fin L, a i)^2 = N^2`!
In particular, for `m = 2` (distance 4), EVERY path blow-up `P_L[a_0, …, a_{L-1}]`
of ARBITRARY length `L ≥ 5` satisfies `Γ_box^{(4)} ≤ N^2` unconditionally! -/
theorem path_blowup_mod_oddCycle_fixed_dist_box_lpq
    (L m : ℕ) (hm : 1 ≤ m)
    (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : Fin L → ℝ) (hx : ∀ j, 0 ≤ x j)
    -- Prefix edge-cut constraints
    (hEdgeCut : ∀ (e : Fin L) (he : e.val + 1 < L),
      (∑ j ∈ Finset.univ.filter (fun j : Fin L =>
          j.val + 2 * m < L ∧ j.val ≤ e.val ∧ e.val < j.val + 2 * m), x j) ≤
        a e * a ⟨e.val + 1, he⟩)
    -- Box constraints `x j ≤ a j * a (j + 2m)`
    (hBox : ∀ (j : Fin L) (hj : j.val + 2 * m < L),
      x j ≤ a j * a ⟨j.val + 2 * m, hj⟩) :
    ((2 * m + 1 : ℕ) : ℝ) ^ 2 *
        (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val + 2 * m < L), x j) ≤
      (∑ i : Fin L, a i) ^ 2 := by
  let M := 2 * m + 1
  have hMpos : 0 < M := by dsimp [M]; omega
  -- Collapse `a` modulo `M = 2m + 1` into `w : Fin M → ℝ`
  let w : Fin M → ℝ := fun r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val % M = r.val), a i
  have hw : ∀ r : Fin M, 0 ≤ w r := fun r => Finset.sum_nonneg fun i _ => ha i
  -- `∑ r, w r = ∑ i, a i`
  have hsum_w : (∑ r : Fin M, w r) = ∑ i : Fin L, a i := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset (Fin M)))
      (g := fun i : Fin L => (⟨i.val % M, Nat.mod_lt _ hMpos⟩ : Fin M))
      (f := a)
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [w]
    congr 1
  -- Apply `cyclic_small_adjacent_product` to `w : Fin (2m + 1) → ℝ`!
  obtain ⟨r, hr⟩ := cyclic_small_adjacent_product (k := M) hMpos w hw
  rw [hsum_w] at hr
  -- Show that `∑_{j + 2m < L} x j ≤ w r * w (finNext hMpos r)`!
  let rNext : Fin M := finNext hMpos r
  have hprod_ge :
      (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val + 2 * m < L), x j) ≤ w r * w rNext := by
    -- Expand `w r * w rNext = ∑_{i ≡ r} ∑_{k ≡ r+1} a i * a k`
    -- Every valid `j` (`j + 2m < L`) falls into ONE of two disjoint cases:
    --   (A) `j.val % M = rNext.val`: then `(j + 2m) % M = r.val`! So `x j ≤ a (j + 2m) * a j`,
    --       which is the term `(i = j + 2m, k = j)` in `w r * w rNext`!
    --   (B) `j.val % M ≠ rNext.val`: then there is a UNIQUE `e` with `j ≤ e < j + 2m` and
    --       `e.val % M = r.val` (and `(e + 1) % M = rNext.val`!), so `x j` is covered by `hEdgeCut e`
    --       giving `a e * a (e + 1)` which is the term `(i = e, k = e + 1)` in `w r * w rNext`!
    -- Notice all pairs `(e, e + 1)` have `k = i + 1`, while all box pairs `(j + 2m, j)` have `k < i`
    -- (since `2m ≥ 2 > 0`), so the two sets of `(i, k)` pairs in `Fin L × Fin L` are DISJOINT!
    let Ar : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val % M = r.val)
    let Br : Finset (Fin L) := Finset.univ.filter (fun k : Fin L => k.val % M = rNext.val)
    have hProdEq : w r * w rNext = ∑ p ∈ Ar ×ˢ Br, a p.1 * a p.2 := by
      dsimp [w, Ar, Br]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hProdEq]
    -- Partition valid `j` into `S_box` (`j % M = rNext`) and `S_edge` (`j % M ≠ rNext`)
    let S_all := Finset.univ.filter (fun j : Fin L => j.val + 2 * m < L)
    let S_box := S_all.filter (fun j : Fin L => j.val % M = rNext.val)
    let S_edge := S_all.filter (fun j : Fin L => j.val % M ≠ rNext.val)
    have hPart : (∑ j ∈ S_all, x j) = (∑ j ∈ S_box, x j) + (∑ j ∈ S_edge, x j) := by
      exact (Finset.sum_filter_add_sum_filter_not S_all (fun j : Fin L => j.val % M = rNext.val) x).symm
    -- Define the two disjoint pair sets inside `Ar ×ˢ Br`:
    let P_box : Finset (Fin L × Fin L) :=
      S_box.attach.image fun ⟨j, hj⟩ =>
        have hj' : j.val + 2 * m < L := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        (⟨j.val + 2 * m, hj'⟩, j)
    let E_r : Finset (Fin L) := Finset.univ.filter (fun e : Fin L => e.val % M = r.val ∧ e.val + 1 < L)
    let P_edge : Finset (Fin L × Fin L) :=
      E_r.attach.image fun ⟨e, he⟩ =>
        have he' : e.val + 1 < L := (Finset.mem_filter.mp he).2.2
        (e, ⟨e.val + 1, he'⟩)
    -- Both `P_box` and `P_edge` are subsets of `Ar ×ˢ Br`, and they are disjoint!
    have hPbox_sub : P_box ⊆ Ar ×ˢ Br := by
      intro p hp
      simp only [P_box, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hj_mod : j.val % M = rNext.val := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_product, Ar, Br, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hj_mod⟩
      have h1 : (j.val + 2 * m) % M = (rNext.val + 2 * m) % M := by
        rw [Nat.add_mod, hj_mod, Nat.mod_eq_of_lt (by dsimp [M]; omega : 2 * m < M)]
      rw [h1]
      have hrN : rNext.val = (r.val + 1) % M := rfl
      rw [hrN]
      have h2 : ((r.val + 1) % M + 2 * m) % M = (r.val + 1 + 2 * m) % M := by
        simp [Nat.add_mod]
      rw [h2]
      have h3 : r.val + 1 + 2 * m = r.val + M := by dsimp [M]; omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hPedge_sub : P_edge ⊆ Ar ×ˢ Br := by
      intro p hp
      simp only [P_edge, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp
      rcases hp with ⟨e, he, rfl⟩
      have he_mod : e.val % M = r.val := (Finset.mem_filter.mp he).2.1
      simp only [Finset.mem_product, Ar, Br, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨he_mod, ?_⟩
      have hrN : rNext.val = (r.val + 1) % M := rfl
      rw [hrN, Nat.add_mod, he_mod, Nat.mod_eq_of_lt (by dsimp [M]; omega : 1 < M)]
    have hPdisj : Disjoint P_box P_edge := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P_box, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1
      simp only [P_edge, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h2
      rcases h1 with ⟨j, _, rfl⟩
      rcases h2 with ⟨e, _, hEq⟩
      rcases Prod.mk.inj hEq with ⟨h1', h2'⟩
      have h1v : e.val = j.val + 2 * m := congrArg Fin.val h1'
      have h2v : e.val + 1 = j.val := congrArg Fin.val h2'
      omega
    -- Bound `∑_{j ∈ S_box} x j ≤ ∑_{p ∈ P_box} a p.1 * a p.2`
    have hBoxSum : (∑ j ∈ S_box, x j) ≤ ∑ p ∈ P_box, a p.1 * a p.2 := by
      have hinj : ∀ j1 ∈ S_box.attach, ∀ j2 ∈ S_box.attach,
          ((⟨j1.1.val + 2 * m, (Finset.mem_filter.mp (Finset.mem_filter.mp j1.2).1).2⟩ : Fin L), j1.1) =
          (⟨j2.1.val + 2 * m, (Finset.mem_filter.mp (Finset.mem_filter.mp j2.2).1).2⟩, j2.1) →
          j1 = j2 := by
        intro j1 _ j2 _ h
        exact Subtype.ext (Prod.mk.inj h).2
      rw [Finset.sum_image hinj, ← Finset.sum_attach S_box x]
      refine Finset.sum_le_sum fun ⟨j, hj⟩ _ => ?_
      have hj' : j.val + 2 * m < L := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hb := hBox j hj'
      dsimp only
      linarith
    -- Bound `∑_{j ∈ S_edge} x j ≤ ∑_{p ∈ P_edge} a p.1 * a p.2`
    have hEdgeSum : (∑ j ∈ S_edge, x j) ≤ ∑ p ∈ P_edge, a p.1 * a p.2 := by
      have hinj : ∀ e1 ∈ E_r.attach, ∀ e2 ∈ E_r.attach,
          (e1.1, (⟨e1.1.val + 1, (Finset.mem_filter.mp e1.2).2.2⟩ : Fin L)) =
          (e2.1, ⟨e2.1.val + 1, (Finset.mem_filter.mp e2.2).2.2⟩) →
          e1 = e2 := by
        intro e1 _ e2 _ h
        exact Subtype.ext (Prod.mk.inj h).1
      rw [Finset.sum_image hinj]
      -- Each `j ∈ S_edge` has a unique `e ∈ E_r` with `j ≤ e < j + 2m`, so `S_edge` is covered
      -- by the disjoint union over `e ∈ E_r` of `F e := {j ∈ S_all | j ≤ e < j + 2m}`!
      have hCover : S_edge ⊆ E_r.biUnion (fun e =>
          Finset.univ.filter (fun j : Fin L =>
            j.val + 2 * m < L ∧ j.val ≤ e.val ∧ e.val < j.val + 2 * m)) := by
        intro j hj
        have hj_lt : j.val + 2 * m < L := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hj_ne : j.val % M ≠ rNext.val := (Finset.mem_filter.mp hj).2
        have hrN : rNext.val = (r.val + 1) % M := rfl
        rw [hrN] at hj_ne
        have hrlt : r.val < M := r.isLt
        have hjlt : j.val % M < M := Nat.mod_lt _ hMpos
        -- Choose `d < 2 * m` such that `(j.val + d) % M = r.val`!
        let d : ℕ := if j.val % M ≤ r.val then r.val - j.val % M else r.val + M - j.val % M
        have hd_lt : d < 2 * m := by
          dsimp only [d]
          split_ifs with hle
          · have : M = 2 * m + 1 := rfl
            by_cases h0 : j.val % M = 0 ∧ r.val = 2 * m
            · exfalso; apply hj_ne; rw [h0.1, h0.2]; exact (Nat.mod_self M).symm
            · omega
          · have : M = 2 * m + 1 := rfl
            by_cases h1 : j.val % M = r.val + 1
            · exfalso; apply hj_ne
              have : r.val + 1 < M := by omega
              rw [h1, Nat.mod_eq_of_lt this]
            · omega
        have he_lt : j.val + d < L := by omega
        let e : Fin L := ⟨j.val + d, he_lt⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, E_r]
        refine ⟨e, ⟨?_, by dsimp [e]; omega⟩, hj_lt, by dsimp [e]; omega, by dsimp [e]; omega⟩
        dsimp only [e, d]
        split_ifs with hle
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r.val - j.val % M < M)]
          have : j.val % M + (r.val - j.val % M) = r.val := by omega
          rw [this, Nat.mod_eq_of_lt hrlt]
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : r.val + M - j.val % M < M)]
          have : j.val % M + (r.val + M - j.val % M) = r.val + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
      have hDisjFib : Set.PairwiseDisjoint (E_r : Set (Fin L)) (fun e =>
          Finset.univ.filter (fun j : Fin L =>
            j.val + 2 * m < L ∧ j.val ≤ e.val ∧ e.val < j.val + 2 * m)) := by
        intro e1 he1 e2 he2 hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        have hm1 : e1.val % M = r.val := (Finset.mem_filter.mp he1).2.1
        have hm2 : e2.val % M = r.val := (Finset.mem_filter.mp he2).2.1
        have hne_val : e1.val ≠ e2.val := fun h => hne (Fin.ext h)
        have hdiv1 := Nat.div_add_mod e1.val M
        have hdiv2 := Nat.div_add_mod e2.val M
        have hMdef : M = 2 * m + 1 := rfl
        by_cases hlt : e1.val / M < e2.val / M
        · have : e1.val / M + 1 ≤ e2.val / M := hlt
          have : M * (e1.val / M) + M ≤ M * (e2.val / M) := by nlinarith
          omega
        · by_cases hgt : e2.val / M < e1.val / M
          · have : e2.val / M + 1 ≤ e1.val / M := hgt
            have : M * (e2.val / M) + M ≤ M * (e1.val / M) := by nlinarith
            omega
          · have heq : e1.val / M = e2.val / M := by omega
            rw [heq] at hdiv1; omega
      calc
        (∑ j ∈ S_edge, x j)
          ≤ ∑ j ∈ E_r.biUnion (fun e =>
              Finset.univ.filter (fun j : Fin L =>
                j.val + 2 * m < L ∧ j.val ≤ e.val ∧ e.val < j.val + 2 * m)), x j :=
            Finset.sum_le_sum_of_subset_of_nonneg hCover fun j _ _ => hx j
        _ = ∑ e ∈ E_r, ∑ j ∈ Finset.univ.filter (fun j : Fin L =>
              j.val + 2 * m < L ∧ j.val ≤ e.val ∧ e.val < j.val + 2 * m), x j :=
            Finset.sum_biUnion hDisjFib
        _ = ∑ e ∈ E_r.attach, ∑ j ∈ Finset.univ.filter (fun j : Fin L =>
              j.val + 2 * m < L ∧ j.val ≤ e.1.val ∧ e.1.val < j.val + 2 * m), x j :=
            (Finset.sum_attach E_r _).symm
        _ ≤ ∑ e ∈ E_r.attach, a e.1 * a ⟨e.1.val + 1, (Finset.mem_filter.mp e.2).2.2⟩ :=
            Finset.sum_le_sum fun ⟨e, he⟩ _ => hEdgeCut e (Finset.mem_filter.mp he).2.2
    -- Combine `P_box ∪ P_edge ⊆ Ar ×ˢ Br`!
    have hUnion : (∑ p ∈ P_box, a p.1 * a p.2) + (∑ p ∈ P_edge, a p.1 * a p.2) ≤
        ∑ p ∈ Ar ×ˢ Br, a p.1 * a p.2 := by
      rw [← Finset.sum_union hPdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hPbox_sub hPedge_sub)
        fun p _ _ => mul_nonneg (ha p.1) (ha p.2)
    change (∑ j ∈ S_all, x j) ≤ _
    linarith
  have hMsq : ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≥ 0 := by positivity
  nlinarith

end Erdos23
