module

public import Erdos23.FiveCutPartitionErdos23
public import Erdos23.Blowup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-!
# General Andrásfai Graphs `Γ_k` (`k ≥ 2`, `3k - 1` vertices, `k`-regular)

By Brandt–Thomassé (2005), every 3-colorable triangle-free graph `G` with
`δ(G) > |V(G)| / 3` admits a graph homomorphism to some Andrásfai graph `Γ_k`.

This file formalizes the general infinite family `Γ_k` (`k ≥ 2`, `n = 3k - 1`
vertices, `u ~ v` iff `k ≤ (v - u) mod n ≤ 2k - 1`) and proves:

1. `andrasfaiGraph_triangleFree`: `Γ_k` is triangle-free for ALL `k ≥ 2`.
2. `andrasfaiGraph_bipartizing_deletion` & `andrasfaiGraph_uniform_blowup_erdos23`:
   For EVERY `k ≥ 2`, the half-circle cut `{0, …, ⌊(3k-1)/2⌋ - 1}` leaves at most
   `k^2 / 4` edges uncut, and `(3k - 1)^2 - 25 * (k^2 / 4) = (k - 2)(11 k - 2) / 4 ≥ 0`.
   Hence EVERY `Γ_k` and EVERY uniform blow-up `Γ_k[T]` satisfies Erdős #23 unconditionally!
3. `andrasfaiGraph_homomorphic_erdos23_of_heavy_arc`:
   For EVERY `k ≥ 2` and EVERY finite simple graph `G` homomorphic to `Γ_k`
   (arbitrary unequal blow-ups and subgraphs), if ANY `k` consecutive fibers have
   total weight `≥ (3/5) |V(G)|`, then that length-`k` arc cut proves
   `β(G) ≤ |V(G)|^2 / 25`!
4. `andrasfaiGraph_homomorphic_erdos23_of_dense_or_sparse`:
   For EVERY `k ≥ 2` and EVERY finite simple graph `G` homomorphic to `Γ_k`,
   if `5 * |E(G)| ≥ |V(G)|^2` (EFPS high density) OR
   `25 * (k - 1) * |E(G)| ≤ (3 * k - 1) * |V(G)|^2` (half-circle average low density),
   then `β(G) ≤ |V(G)|^2 / 25`!
-/

/-- Adjacency predicate of the general Andrásfai graph `Γ_k` on `Fin (3 * k - 1)`:
`u ~ v` iff `k ≤ (v - u) mod (3k - 1) ≤ 2k - 1`. -/
@[expose] def andrasfaiAdj (k : ℕ) (u v : Fin (3 * k - 1)) : Bool :=
  let n := 3 * k - 1
  let d := (v.val + n - u.val) % n
  decide (k ≤ d ∧ d ≤ 2 * k - 1)

/-- The general Andrásfai graph `Γ_k` (`k ≥ 2`, `3k - 1` vertices, `k`-regular). -/
@[expose] def andrasfaiGraph (k : ℕ) (hk : 2 ≤ k) : SimpleGraph (Fin (3 * k - 1)) where
  Adj u v := andrasfaiAdj k u v = true
  symm.symm u v h := by
    simp only [andrasfaiAdj, decide_eq_true_eq] at h ⊢
    have hu : u.val < 3 * k - 1 := u.isLt
    have hv : v.val < 3 * k - 1 := v.isLt
    by_cases hle : u.val ≤ v.val
    · have h1 : (v.val + (3 * k - 1) - u.val) % (3 * k - 1) = v.val - u.val := by
        have : v.val + (3 * k - 1) - u.val = (v.val - u.val) + (3 * k - 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (u.val + (3 * k - 1) - v.val) % (3 * k - 1) = (3 * k - 1) - (v.val - u.val) := by
        have : u.val + (3 * k - 1) - v.val = (3 * k - 1) - (v.val - u.val) := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at h; rw [h2]; omega
    · have h1 : (v.val + (3 * k - 1) - u.val) % (3 * k - 1) = (3 * k - 1) - (u.val - v.val) := by
        have : v.val + (3 * k - 1) - u.val = (3 * k - 1) - (u.val - v.val) := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have h2 : (u.val + (3 * k - 1) - v.val) % (3 * k - 1) = u.val - v.val := by
        have : u.val + (3 * k - 1) - v.val = (u.val - v.val) + (3 * k - 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at h; rw [h2]; omega
  loopless.irrefl u h := by
    simp only [andrasfaiAdj, decide_eq_true_eq] at h
    have h0 : (u.val + (3 * k - 1) - u.val) % (3 * k - 1) = 0 := by
      have : u.val + (3 * k - 1) - u.val = 3 * k - 1 := by omega
      rw [this, Nat.mod_self]
    rw [h0] at h; omega

instance andrasfaiDecidableRel (k : ℕ) (hk : 2 ≤ k) :
    DecidableRel (andrasfaiGraph k hk).Adj :=
  fun u v => inferInstanceAs (Decidable (andrasfaiAdj k u v = true))

/-- Helper: cyclic distance `d = (v + n - u) % n` satisfies `d = v - u` if `u ≤ v`
and `d = v + n - u` if `v < u`. -/
private lemma cyclic_diff_eq {n u v : ℕ} (hu : u < n) (hv : v < n) :
    (v + n - u) % n = if u ≤ v then v - u else v + n - u := by
  split_ifs with hle
  · have : v + n - u = (v - u) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Helper: cyclic addition of differences mod `n`:
`((u + n - s) % n + (v + n - u) % n) % n = (v + n - s) % n`. -/
private lemma cyclic_diff_add {n s u v : ℕ} (hs : s < n) (hu : u < n) (_hv : v < n) :
    ((u + n - s) % n + (v + n - u) % n) % n = (v + n - s) % n := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : (u + n - s) + (v + n - u) = (v + n - s) + n := by omega
  rw [h, Nat.add_mod_right]

/-- Every Andrásfai graph `Γ_k` (`k ≥ 2`) is triangle-free. -/
theorem andrasfaiGraph_triangleFree (k : ℕ) (hk : 2 ≤ k) :
    ∀ a b c : Fin (3 * k - 1),
      (andrasfaiGraph k hk).Adj a b →
      (andrasfaiGraph k hk).Adj b c →
      (andrasfaiGraph k hk).Adj c a → False := by
  intro a b c hab hbc hca
  simp only [andrasfaiGraph, andrasfaiAdj, decide_eq_true_eq] at hab hbc hca
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  rw [cyclic_diff_eq ha hb] at hab
  rw [cyclic_diff_eq hb hc] at hbc
  rw [cyclic_diff_eq hc ha] at hca
  split_ifs at hab hbc hca <;> omega

/-- Half-circle 2-coloring of `Γ_k`: vertex `u` is on side `true` iff `u.val < (3*k - 1) / 2`. -/
@[expose] def andrasfaiHalfCut (k : ℕ) (u : Fin (3 * k - 1)) : Bool :=
  decide (u.val < (3 * k - 1) / 2)

/-- Exact count of ordered pairs `(u, v)` with `u < v < m` and `k ≤ v - u`:
`≤ (m - k) * (m - k + 1) / 2`, hence `2 * count ≤ (m - k) * (m - k + 1)`. -/
private lemma card_far_pairs_le (m k : ℕ) :
    2 * ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + k ≤ p.2)).card ≤
      (m - k) * (m - k + 1) := by
  by_cases hmk : m ≤ k
  · have hemp : (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + k ≤ p.2) = ∅ := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.notMem_empty, iff_false, not_and]; omega
    rw [hemp, Finset.card_empty]; omega
  · push Not at hmk
    have hcard : ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + k ≤ p.2)).card =
        ∑ a ∈ Finset.range (m - k), (m - k - a) := by
      have hbi : (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + k ≤ p.2) =
          (Finset.range (m - k)).biUnion fun a =>
            (Finset.Ico (a + k) m).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
          Finset.mem_map, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨ha, hb⟩, hle⟩
          exact ⟨a, by omega, b, ⟨hle, hb⟩, rfl⟩
        · rintro ⟨a', ha', b', ⟨hle, hb'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨by omega, hb'⟩, hle⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp [Nat.card_Ico]; omega
      · intro a1 _ a2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
        have e1 : a1 = x := (Prod.mk.inj h1).1
        have e2 : a2 = x := (Prod.mk.inj h2).1
        exact hne (e1.trans e2.symm)
    rw [hcard]
    -- `2 * ∑_{a < d} (d - a) = d * (d + 1)` by induction on `d = m - k`!
    have htri : ∀ d : ℕ, 2 * (∑ a ∈ Finset.range d, (d - a)) = d * (d + 1) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ']
        have hstep : (∑ i ∈ Finset.range d, (d + 1 - (i + 1))) = ∑ i ∈ Finset.range d, (d - i) := by
          refine Finset.sum_congr rfl fun i _ => by omega
        rw [hstep]
        have : d + 1 - 0 = d + 1 := by omega
        rw [this]; linarith
    exact le_of_eq (htri (m - k))

/-- **ALL Andrásfai Graphs `Γ_k` (`k ≥ 2`) Satisfy Erdős #23**:
The half-circle cut leaves at most `k^2 / 4 ≤ (3k - 1)^2 / 25` edges uncut! -/
theorem andrasfaiGraph_bipartizing_deletion (k : ℕ) (hk : 2 ≤ k) :
    ∃ S : Finset (Sym2 (Fin (3 * k - 1))),
      ((andrasfaiGraph k hk).deleteEdges (S : Set (Sym2 (Fin (3 * k - 1))))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Fin (3 * k - 1)) : ℚ) ^ 2 / 25 := by
  classical
  let G := andrasfaiGraph k hk
  let side := andrasfaiHalfCut k
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 (Fin (3 * k - 1)))) :
        Set (Sym2 (Fin (3 * k - 1)))) = (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · let n := 3 * k - 1
    let m := n / 2
    let m' := n - m
    -- Count directed uncut edges `(u, v)` with `u.val < v.val`:
    -- Either both `< m` (and `u + k ≤ v`), or both `≥ m` (and `(u - m) + k ≤ (v - m)`).
    have h2 := directed_uncut_count_eq_two_mul_undirected G side
    let Udir := (directedEdges G).filter (fun e => side e.1 = side e.2)
    let Uasc := Udir.filter (fun e => e.1.val < e.2.val)
    let Udesc := Udir.filter (fun e => e.2.val < e.1.val)
    have hSymmCard : Udesc.card = Uasc.card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ h
        simp only [Udesc, Uasc, Udir, Finset.mem_filter, mem_directedEdges_iff] at h ⊢
        exact ⟨⟨(G.adj_comm u v).mp h.1.1, h.1.2.symm⟩, h.2⟩
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
      · intro ⟨u, v⟩ h
        simp only [Udesc, Uasc, Udir, Finset.mem_filter, mem_directedEdges_iff] at h ⊢
        exact ⟨(v, u), ⟨⟨(G.adj_comm u v).mp h.1.1, h.1.2.symm⟩, h.2⟩, rfl⟩
    have hDirEq : Udir.card = 2 * Uasc.card := by
      have hdisj : Disjoint Uasc Udesc := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Uasc, Udesc, Finset.mem_filter] at h1 h2; omega
      have hunion : Udir = Uasc ∪ Udesc := by
        ext ⟨u, v⟩
        simp only [Uasc, Udesc, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h
          have hne : u ≠ v := G.ne_of_adj ((mem_directedEdges_iff G (u, v)).mp (Finset.mem_filter.mp h).1)
          have hnev : u.val ≠ v.val := fun heq => hne (Fin.ext heq)
          rcases lt_or_gt_of_ne hnev with hlt | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      rw [hunion, Finset.card_union_of_disjoint hdisj, hSymmCard]; omega
    have hUndirEq : (uncutSubgraph G side).edgeFinset.card = Uasc.card := by
      change Udir.card = 2 * (uncutSubgraph G side).edgeFinset.card at h2
      omega
    -- Split `Uasc` into `both < m` and `both ≥ m`
    let U1 := Uasc.filter (fun e => e.1.val < m)
    let U2 := Uasc.filter (fun e => ¬ e.1.val < m)
    have hUascSplit : Uasc.card = U1.card + U2.card := by
      exact (Finset.card_filter_add_card_filter_not (s := Uasc) (p := fun e => e.1.val < m)).symm
    have hU1 : U1.card ≤ ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 + k ≤ p.2)).card := by
      refine Finset.card_le_card_of_injOn (fun e => (e.1.val, e.2.val)) ?_ ?_
      · intro ⟨u, v⟩ h
        dsimp only [U1, Uasc, Udir] at h
        simp only [Finset.mem_coe, Finset.mem_filter, mem_directedEdges_iff] at h
        rcases h with ⟨⟨⟨hadj, hsame⟩, hlt⟩, hu_m⟩
        have hv_m : v.val < m := by
          dsimp only [side, andrasfaiHalfCut] at hsame
          have : decide (u.val < m) = true := decide_eq_true hu_m
          have : decide (v.val < m) = true := by simpa [m, n, this] using hsame.symm
          exact of_decide_eq_true this
        simp only [G, andrasfaiGraph, andrasfaiAdj, decide_eq_true_eq] at hadj
        rw [cyclic_diff_eq u.isLt v.isLt, ite_eq_left (le_of_lt hlt)] at hadj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hu_m, hv_m⟩, by omega⟩
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    have hU2 : U2.card ≤ ((Finset.range m' ×ˢ Finset.range m').filter (fun p => p.1 + k ≤ p.2)).card := by
      refine Finset.card_le_card_of_injOn (fun e => (e.1.val - m, e.2.val - m)) ?_ ?_
      · intro ⟨u, v⟩ h
        dsimp only [U2, Uasc, Udir] at h
        simp only [Finset.mem_coe, Finset.mem_filter, mem_directedEdges_iff] at h
        rcases h with ⟨⟨⟨hadj, _⟩, hlt⟩, hu_ge⟩
        have hu_lt := u.isLt; have hv_lt := v.isLt
        simp only [G, andrasfaiGraph, andrasfaiAdj, decide_eq_true_eq] at hadj
        rw [cyclic_diff_eq u.isLt v.isLt, ite_eq_left (le_of_lt hlt)] at hadj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 h
        dsimp only [U2, Uasc] at h1 h2
        simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
        have hlt1 : u1.val < v1.val := h1.1.2
        have hlt2 : u2.val < v2.val := h2.1.2
        have hge1 : ¬ u1.val < m := h1.2
        have hge2 : ¬ u2.val < m := h2.2
        rcases Prod.mk.inj h with ⟨ha, hb⟩
        dsimp only at ha hb
        exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    have hb1 := card_far_pairs_le m k
    have hb2 := card_far_pairs_le m' k
    -- Show `4 * Uasc.card ≤ k^2`!
    have h4U : 4 * Uasc.card ≤ k * k := by
      have h2U : 2 * Uasc.card ≤ (m - k) * (m - k + 1) + (m' - k) * (m' - k + 1) := by omega
      -- Since `m = (3k-1)/2` and `m' = (3k-1) - m`, either `k = 2r` (`m-k = r-1, m'-k = r`)
      -- or `k = 2r+1` (`m-k = r, m'-k = r`). In both cases `2*((m-k)*(m-k+1) + (m'-k)*(m'-k+1)) ≤ k^2`!
      have hpar : 2 * ((m - k) * (m - k + 1) + (m' - k) * (m' - k + 1)) ≤ k * k := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hm : m - k = r - 1 := by dsimp [m, n]; omega
          have hm' : m' - k = r := by dsimp [m', m, n]; omega
          rw [hm, hm', hr]
          have hr1 : 1 ≤ r := by omega
          zify [hr1]; nlinarith
        · have hm : m - k = r := by dsimp [m, n]; omega
          have hm' : m' - k = r := by dsimp [m', m, n]; omega
          rw [hm, hm', hr]
          nlinarith
      omega
    -- Finally: `25 * (k^2 / 4) ≤ (3k - 1)^2` since `(k - 2)(11 k - 2) ≥ 0`!
    rw [hUndirEq, Fintype.card_fin]
    have h4UQ : (4 : ℚ) * (Uasc.card : ℚ) ≤ (k : ℚ) ^ 2 := by
      have : (4 * Uasc.card : ℕ) ≤ k * k := h4U
      have hq : ((4 * Uasc.card : ℕ) : ℚ) ≤ ((k * k : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at hq; linarith
    have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hcast : ((3 * k - 1 : ℕ) : ℚ) = 3 * (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have hpoly : 0 ≤ ((k : ℚ) - 2) * (11 * (k : ℚ) - 2) := by nlinarith
    nlinarith

/-- **ALL Uniform Blow-Ups of ALL Andrásfai Graphs `Γ_k` (`k ≥ 2`) Satisfy Erdős #23**:
Unconditional theorem for the entire infinite family `Γ_k[T]` (`k ≥ 2`, `Nonempty T`). -/
theorem andrasfaiGraph_uniform_blowup_erdos23
    (k : ℕ) (hk : 2 ≤ k) {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] :
    ∃ S : Finset (Sym2 (Fin (3 * k - 1) × T)),
      ((blowupGraph (T := T) (andrasfaiGraph k hk)).deleteEdges
        (S : Set (Sym2 (Fin (3 * k - 1) × T)))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Fin (3 * k - 1) × T) : ℚ) ^ 2 / 25 :=
  (blowup_bipartizing_deletion_iff (T := T) (andrasfaiGraph k hk)).mpr
    (andrasfaiGraph_bipartizing_deletion k hk)

/-- **Heavy-Arc Theorem for Arbitrary Unequal Blow-Ups / Subgraphs of ALL `Γ_k` (`k ≥ 2`)**:
If `G` admits a homomorphism `f : G → Γ_k` and ANY contiguous arc of `k` fibers
contains at least `(3/5) |V(G)|` vertices, then taking that length-`k` arc as Side 0
leaves at most `(N - m)^2 / 4 ≤ N^2 / 25` edges uncut! -/
theorem andrasfaiGraph_homomorphic_erdos23_of_heavy_arc
    (k : ℕ) (hk : 2 ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin (3 * k - 1))
    (hf : ∀ u v : V, G.Adj u v → (andrasfaiGraph k hk).Adj (f u) (f v))
    (start : Fin (3 * k - 1))
    (hHeavy : (3 : ℝ) / 5 * (Fintype.card V : ℝ) ≤
      ((Finset.univ.filter fun v : V =>
        ((f v).val + (3 * k - 1) - start.val) % (3 * k - 1) < k).card : ℝ)) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  classical
  let n := 3 * k - 1
  let pos : V → ℕ := fun v => ((f v).val + n - start.val) % n
  let side : V → Bool := fun v => decide (pos v < k)
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · -- Partition `V \ A` into `B = {v | k ≤ pos v < 2k - 1}` and `C = {v | 2k - 1 ≤ pos v}`!
    -- Wait: `A` has length `k` (`0 ≤ pos < k`), `B` has length `k - 1` (`k ≤ pos < 2k - 1`),
    -- and `C` has length `k` (`2k - 1 ≤ pos < 3k - 1`).
    -- ALL THREE of `A`, `B`, `C` are independent sets in `G`!
    -- So EVERY uncut edge of `side` goes between `B` and `C`!
    let A := Finset.univ.filter fun v : V => pos v < k
    let B := Finset.univ.filter fun v : V => k ≤ pos v ∧ pos v < 2 * k - 1
    let C := Finset.univ.filter fun v : V => 2 * k - 1 ≤ pos v
    have hpos_lt : ∀ v : V, pos v < n := fun v => Nat.mod_lt _ (by dsimp [n]; omega)
    have hDiffPos : ∀ u v : V, G.Adj u v →
        k ≤ (pos v + n - pos u) % n ∧ (pos v + n - pos u) % n ≤ 2 * k - 1 := by
      intro u v huv
      have hadj := hf u v huv
      simp only [andrasfaiGraph, andrasfaiAdj, decide_eq_true_eq] at hadj
      have hEq : (pos v + n - pos u) % n = ((f v).val + n - (f u).val) % n := by
        dsimp only [pos]
        have hu := (f u).isLt; have hv := (f v).isLt; have hs := start.isLt
        rw [cyclic_diff_eq hs hu, cyclic_diff_eq hs hv, cyclic_diff_eq hu hv]
        split_ifs <;> rw [cyclic_diff_eq (by omega) (by omega)] <;> split_ifs <;> omega
      rw [hEq]; exact hadj
    have hSub : (directedEdges G).filter (fun e => side e.1 = side e.2) ⊆
        (B ×ˢ C) ∪ (C ×ˢ B) := by
      intro ⟨u, v⟩ he
      simp only [Finset.mem_filter, mem_directedEdges_iff] at he
      rcases he with ⟨huv, hsame⟩
      have hd := hDiffPos u v huv
      rw [cyclic_diff_eq (hpos_lt u) (hpos_lt v)] at hd
      have hu_lt := hpos_lt u; have hv_lt := hpos_lt v
      -- Cannot have both in `A` (`pos u < k ∧ pos v < k`), because diff `< k`!
      have hNotA : ¬ (pos u < k) ∧ ¬ (pos v < k) := by
        by_cases huA : pos u < k
        · have hvA : pos v < k := by
            have : decide (pos u < k) = true := decide_eq_true huA
            have : decide (pos v < k) = true := by simpa [side, this] using hsame.symm
            exact of_decide_eq_true this
          exfalso; split_ifs at hd <;> omega
        · have hvA : ¬ (pos v < k) := by
            intro hvA
            have : decide (pos v < k) = true := decide_eq_true hvA
            have : decide (pos u < k) = true := by simpa [side, this] using hsame
            exact huA (of_decide_eq_true this)
          exact ⟨huA, hvA⟩
      -- Cannot have both in `B` or both in `C`, because both have diameter `< k`!
      simp only [Finset.mem_union, Finset.mem_product, B, C, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases huB : pos u < 2 * k - 1
      · left; refine ⟨⟨by omega, huB⟩, ?_⟩
        split_ifs at hd <;> omega
      · right; refine ⟨by omega, ⟨by omega, ?_⟩⟩
        split_ifs at hd <;> omega
    have h2 := directed_uncut_count_eq_two_mul_undirected G side
    have hCard : (uncutSubgraph G side).edgeFinset.card ≤ B.card * C.card := by
      have h1 : uncutCount (directedEdges G) side ≤ ((B ×ˢ C) ∪ (C ×ˢ B)).card :=
        Finset.card_le_card hSub
      have h3 : ((B ×ˢ C) ∪ (C ×ˢ B)).card ≤ (B ×ˢ C).card + (C ×ˢ B).card :=
        Finset.card_union_le _ _
      simp only [Finset.card_product] at h3
      have hcomm : C.card * B.card = B.card * C.card := mul_comm _ _
      omega
    have hDisjBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [B, C, Finset.mem_filter] at h1 h2; omega
    have hDisjA : Disjoint A (B ∪ C) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hTot : A.card + B.card + C.card ≤ Fintype.card V := by
      have hsub : A ∪ (B ∪ C) ⊆ Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hDisjA, Finset.card_union_of_disjoint hDisjBC,
        Finset.card_univ] at hc
      omega
    have hCardR : ((uncutSubgraph G side).edgeFinset.card : ℝ) ≤ (B.card : ℝ) * (C.card : ℝ) := by
      exact_mod_cast hCard
    have hTotR : (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hTot
    have hHeavy' : (3 : ℝ) / 5 * (Fintype.card V : ℝ) ≤ (A.card : ℝ) := hHeavy
    have hBC_le : (B.card : ℝ) + (C.card : ℝ) ≤ (2 : ℝ) / 5 * (Fintype.card V : ℝ) := by linarith
    have hAMGM : 4 * ((B.card : ℝ) * (C.card : ℝ)) ≤ ((B.card : ℝ) + (C.card : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((B.card : ℝ) - (C.card : ℝ))]
    have hBC0 : 0 ≤ (B.card : ℝ) + (C.card : ℝ) := by positivity
    nlinarith

/-- **Dense-or-Sparse Theorem for ALL Andrásfai Graphs `Γ_k` (`k ≥ 2`)**:
For EVERY `k ≥ 2` and EVERY finite simple graph `G` homomorphic to `Γ_k`:
- if `5 * |E(G)| ≥ |V(G)|^2` (EFPS high density), OR
- if `25 * (k - 1) * |E(G)| ≤ (3 * k - 1) * |V(G)|^2` (half-circle average low density),
then `G` satisfies Erdős #23 unconditionally! -/
theorem andrasfaiGraph_homomorphic_erdos23_of_dense_or_sparse
    (k : ℕ) (hk : 2 ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin (3 * k - 1))
    (hf : ∀ u v : V, G.Adj u v → (andrasfaiGraph k hk).Adj (f u) (f v))
    (hRegime : (Fintype.card V : ℝ) ^ 2 ≤ 5 * (G.edgeFinset.card : ℝ) ∨
      (25 : ℝ) * ((k - 1 : ℕ) : ℝ) * (G.edgeFinset.card : ℝ) ≤
        ((3 * k - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  classical
  rcases hRegime with hdense | hsparse
  · exact efps_neighborhood_cut_of_dense_triangleFree G
      (fun a b c hab hbc hca =>
        andrasfaiGraph_triangleFree k hk (f a) (f b) (f c) (hf a b hab) (hf b c hbc) (hf c a hca))
      hdense
  · -- Average over all `n = 3k - 1` cyclic shifts of the half-circle cut!
    let n := 3 * k - 1
    let m := n / 2
    let shiftCut : Fin n → V → Bool := fun s v =>
      decide (((f v).val + n - s.val) % n < m)
    -- Every edge `(u, v)` of `G` has cyclic distance `d ∈ [k, 2k - 1]` in `Γ_k`,
    -- so it is left monochromatic by at most `k - 1` of the `n` shifted half-circle cuts!
    have hEdgeShifts : ∀ u v : V, G.Adj u v →
        (Finset.univ.filter fun s : Fin n => shiftCut s u = shiftCut s v).card ≤ k - 1 := by
      intro u v huv
      have hadj := hf u v huv
      simp only [andrasfaiGraph, andrasfaiAdj, decide_eq_true_eq] at hadj
      let d := ((f v).val + n - (f u).val) % n
      have hd_lo : k ≤ d := hadj.1
      have hd_hi : d ≤ 2 * k - 1 := hadj.2
      -- Express `s` in terms of `r = ((f u).val + n - s.val) % n` (`r` ranges bijectively over `Fin n`):
      -- Then `((f v).val + n - s.val) % n = (r + d) % n`!
      -- Both `r < m` and `(r + d) % n < m`, OR both `r ≥ m` and `(r + d) % n ≥ m`.
      -- Count `r ∈ Fin n` satisfying `(r < m ↔ (r + d) % n < m)`:
      --   Case 1: `r < m` and `r + d < m` (if `d < m`, count `m - d`; if `d ≥ m`, count `0`)
      --   Case 2: `r < m` and `r + d ≥ n` and `r + d - n < m` (count `m - (n - d)` if `n - d < m`)
      --   Case 3: `r ≥ m` and `r + d < n` (so `r + d ≥ m`, count `n - d - m` if `m + d < n`? Wait: `r ∈ [m, n-d-1]`, count `n - d - m`!)
      --   Case 4: `r ≥ m` and `r + d ≥ n + m` (count `d - m` if `d ≥ m`!)
      -- Total in ALL cases: `|n - 2d| ≤ n - 2k = k - 1`!
      have hBij : (Finset.univ.filter fun s : Fin n => shiftCut s u = shiftCut s v).card =
          (Finset.univ.filter fun r : Fin n =>
            decide (r.val < m) = decide ((r.val + d) % n < m)).card := by
        refine Finset.card_bij
          (fun s _ => (⟨((f u).val + n - s.val) % n, Nat.mod_lt _ (by dsimp [n]; omega)⟩ : Fin n))
          ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftCut] at hs ⊢
          have hStep : (((f u).val + n - s.val) % n + d) % n = ((f v).val + n - s.val) % n :=
            cyclic_diff_add s.isLt (f u).isLt (f v).isLt
          rw [hStep]; exact hs
        · intro s1 _ s2 _ h
          have hv : ((f u).val + n - s1.val) % n = ((f u).val + n - s2.val) % n := congrArg Fin.val h
          rw [cyclic_diff_eq s1.isLt (f u).isLt, cyclic_diff_eq s2.isLt (f u).isLt] at hv
          apply Fin.ext; split_ifs at hv <;> omega
        · intro r hr
          let s : Fin n := ⟨((f u).val + n - r.val) % n, Nat.mod_lt _ (by dsimp [n]; omega)⟩
          have hinv : ((f u).val + n - s.val) % n = r.val := by
            dsimp only [s]
            have hu := (f u).isLt; have hr' := r.isLt
            rw [cyclic_diff_eq hr' hu]
            split_ifs <;> rw [cyclic_diff_eq (by omega) hu] <;> split_ifs <;> omega
          refine ⟨s, ?_, Fin.ext hinv⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftCut] at hr ⊢
          have hStep : ((f v).val + n - s.val) % n = (r.val + d) % n := by
            rw [← hinv]
            exact (cyclic_diff_add s.isLt (f u).isLt (f v).isLt).symm
          rw [hinv, hStep]; exact hr
      rw [hBij]
      -- Bound `|{r : Fin n | r < m ↔ (r + d) % n < m}| ≤ k - 1`:
      -- Note `m ≤ d` or `d < m`:
      --   If `d ≤ m`: good `r` are `r < m - d` (at most `m - d`) OR `m ≤ r < n - d` (at most `n - d - m`),
      --               total `≤ n - 2d ≤ n - 2k = k - 1`!
      --   If `m < d`: good `r` are `n - d ≤ r < m` (if `n - d < m`, count `m + d - n`) OR `r ≥ n + m - d` (count `d - m`),
      --               total `≤ 2d - n ≤ 2(2k - 1) - (3k - 1) = k - 1`!
      by_cases hdm : d ≤ m
      · have hsub : (Finset.univ.filter fun r : Fin n =>
            decide (r.val < m) = decide ((r.val + d) % n < m)) ⊆
            (Finset.univ.filter fun r : Fin n => r.val < m - d) ∪
            (Finset.univ.filter fun r : Fin n => m ≤ r.val ∧ r.val < n - d) := by
          intro r hr
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have hr_lt := r.isLt
          by_cases hrm : r.val < m
          · left
            have h1 : (r.val + d) % n < m := by
              have : decide (r.val < m) = true := decide_eq_true hrm
              exact of_decide_eq_true (by simpa [this] using hr.symm)
            by_cases hsum : r.val + d < n
            · rw [Nat.mod_eq_of_lt hsum] at h1; omega
            · omega
          · right
            have h1 : ¬ ((r.val + d) % n < m) := by
              have : decide (r.val < m) = false := decide_eq_false hrm
              intro hc; have : decide ((r.val + d) % n < m) = true := decide_eq_true hc
              simp_all
            by_cases hsum : r.val + d < n
            · exact ⟨by omega, by omega⟩
            · have : (r.val + d) % n = r.val + d - n := by
                have hadd : r.val + d = (r.val + d - n) + n := by omega
                conv_lhs => rw [hadd]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [this] at h1; omega
        have hc1 : (Finset.univ.filter fun r : Fin n => r.val < m - d).card ≤ m - d := by
          have : (Finset.univ.filter fun r : Fin n => r.val < m - d).card ≤ (Finset.range (m - d)).card :=
            Finset.card_le_card_of_injOn Fin.val (fun r hr => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢; exact hr.2)
              (fun _ _ _ _ h => Fin.ext h)
          simpa using this
        have hc2 : (Finset.univ.filter fun r : Fin n => m ≤ r.val ∧ r.val < n - d).card ≤ n - d - m := by
          have : (Finset.univ.filter fun r : Fin n => m ≤ r.val ∧ r.val < n - d).card ≤
              (Finset.Ico m (n - d)).card :=
            Finset.card_le_card_of_injOn Fin.val (fun r hr => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr ⊢; exact hr.2)
              (fun _ _ _ _ h => Fin.ext h)
          simpa [Nat.card_Ico] using this
        have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        dsimp [n, m] at hc1 hc2 htot hd_lo hdm ⊢
        omega
      · push Not at hdm
        have hsub : (Finset.univ.filter fun r : Fin n =>
            decide (r.val < m) = decide ((r.val + d) % n < m)) ⊆
            (Finset.univ.filter fun r : Fin n => n - d ≤ r.val ∧ r.val < m) ∪
            (Finset.univ.filter fun r : Fin n => n + m - d ≤ r.val) := by
          intro r hr
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have hr_lt := r.isLt
          by_cases hrm : r.val < m
          · left
            have h1 : (r.val + d) % n < m := by
              have : decide (r.val < m) = true := decide_eq_true hrm
              exact of_decide_eq_true (by simpa [this] using hr.symm)
            by_cases hsum : r.val + d < n
            · rw [Nat.mod_eq_of_lt hsum] at h1; omega
            · exact ⟨by omega, hrm⟩
          · right
            have h1 : ¬ ((r.val + d) % n < m) := by
              have : decide (r.val < m) = false := decide_eq_false hrm
              intro hc; have : decide ((r.val + d) % n < m) = true := decide_eq_true hc
              simp_all
            have hsum : n ≤ r.val + d := by dsimp [n, m] at hdm hrm ⊢; omega
            have : (r.val + d) % n = r.val + d - n := by
              have hadd : r.val + d = (r.val + d - n) + n := by omega
              conv_lhs => rw [hadd]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this] at h1; omega
        have hc1 : (Finset.univ.filter fun r : Fin n => n - d ≤ r.val ∧ r.val < m).card ≤ m - (n - d) := by
          have : (Finset.univ.filter fun r : Fin n => n - d ≤ r.val ∧ r.val < m).card ≤
              (Finset.Ico (n - d) m).card :=
            Finset.card_le_card_of_injOn Fin.val (fun r hr => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr ⊢; exact hr.2)
              (fun _ _ _ _ h => Fin.ext h)
          simpa [Nat.card_Ico] using this
        have hc2 : (Finset.univ.filter fun r : Fin n => n + m - d ≤ r.val).card ≤ d - m := by
          have : (Finset.univ.filter fun r : Fin n => n + m - d ≤ r.val).card ≤
              (Finset.Ico (n + m - d) n).card :=
            Finset.card_le_card_of_injOn Fin.val (fun r hr => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr ⊢; exact ⟨hr.2, r.isLt⟩)
              (fun _ _ _ _ h => Fin.ext h)
          rw [Nat.card_Ico] at this
          dsimp [n, m] at this hdm hd_hi ⊢; omega
        have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        dsimp [n, m] at hc1 hc2 htot hd_hi hdm ⊢
        omega
    -- Double count over `s : Fin n` and `e ∈ directedEdges G`:
    have hDouble : (∑ s : Fin n, uncutCount (directedEdges G) (shiftCut s)) ≤
        (k - 1) * (directedEdges G).card := by
      have hSwap : (∑ s : Fin n, uncutCount (directedEdges G) (shiftCut s)) =
          ∑ e ∈ directedEdges G, (Finset.univ.filter fun s : Fin n => shiftCut s e.1 = shiftCut s e.2).card := by
        simp_rw [uncutCount, Finset.card_filter]; rw [Finset.sum_comm]
      rw [hSwap]
      calc
        (∑ e ∈ directedEdges G, (Finset.univ.filter fun s : Fin n => shiftCut s e.1 = shiftCut s e.2).card)
          ≤ ∑ _e ∈ directedEdges G, (k - 1) :=
            Finset.sum_le_sum fun e he => hEdgeShifts e.1 e.2 ((mem_directedEdges_iff G e).mp he)
        _ = (k - 1) * (directedEdges G).card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Convert to undirected counts: `∑ s, |(uncutSubgraph G (shiftCut s)).edgeFinset| ≤ (k - 1) * |E(G)|`
    have hDirCard : (directedEdges G).card = 2 * G.edgeFinset.card := by
      have h2 := directed_uncut_count_eq_two_mul_undirected G (fun _ => true)
      have huncut : uncutCount (directedEdges G) (fun _ => true) = (directedEdges G).card := by
        simp [uncutCount]
      have heq : (uncutSubgraph G (fun _ => true)).edgeFinset = G.edgeFinset := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          simp [uncutSubgraph]
      rw [huncut, heq] at h2; exact h2
    have hUndirSum : (∑ s : Fin n, (uncutSubgraph G (shiftCut s)).edgeFinset.card) ≤
        (k - 1) * G.edgeFinset.card := by
      have h2sum : 2 * (∑ s : Fin n, (uncutSubgraph G (shiftCut s)).edgeFinset.card) =
          ∑ s : Fin n, uncutCount (directedEdges G) (shiftCut s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => (directed_uncut_count_eq_two_mul_undirected G (shiftCut s)).symm
      rw [hDirCard] at hDouble
      have hmul : (k - 1) * (2 * G.edgeFinset.card) = 2 * ((k - 1) * G.edgeFinset.card) := by ring
      omega
    have hUndirSumR : (∑ s : Fin n, ((uncutSubgraph G (shiftCut s)).edgeFinset.card : ℝ)) ≤
        ((k - 1 : ℕ) : ℝ) * (G.edgeFinset.card : ℝ) := by exact_mod_cast hUndirSum
    have hnPos : 0 < n := by dsimp [n]; omega
    have hExists : ∃ s : Fin n,
        ((uncutSubgraph G (shiftCut s)).edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
      by_contra hall
      push Not at hall
      have hgt : ∑ _s : Fin n, ((Fintype.card V : ℝ) ^ 2 / 25) <
          ∑ s : Fin n, ((uncutSubgraph G (shiftCut s)).edgeFinset.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hnPos))
          fun s _ => hall s
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgt
      linarith
    obtain ⟨s, hs⟩ := hExists
    refine ⟨(uncutSubgraph G (shiftCut s)).edgeFinset, ?_, hs⟩
    have h : (((uncutSubgraph G (shiftCut s)).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G (shiftCut s)).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G (shiftCut s)

end Erdos23
