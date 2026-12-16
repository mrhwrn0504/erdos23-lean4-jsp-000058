module

public import Erdos23.ClebschGraph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

public section

namespace Erdos23

/-!
# Master 5-Cut Partition Theorem & EFPS High-Density Theorem for Erdős #23

This file proves two foundational theorems and two major `χ = 4` breakthroughs:

1. **EFPS High-Density Theorem (`efps_neighborhood_cut_of_dense_triangleFree`)**:
   For EVERY finite triangle-free simple graph `G` on `N` vertices with
   `5 * |E(G)| ≥ N^2`, there exists a vertex `x : V` whose neighborhood cut
   `N(x)` vs `V \ N(x)` leaves at most `N^2 / 25` edges uncut.
   The proof is pure finite double counting + Cauchy–Schwarz + the exact identity
   `N^2 / 25 - (e - 4 e^2 / N^2) = (5 e - N^2)(20 e - N^2) / (25 N^2) ≥ 0`.

2. **Master 5-Cut Partition Theorem (`exists_bipartizing_deletion_of_five_cut_partition`)**:
   For EVERY finite triangle-free simple graph `G` admitting 5 colorings
   `c : Fin 5 → V → Bool` such that every edge of `G` is monochromatic in at most
   one `c j`:
   - if `5 * |E(G)| ≤ N^2`, pigeonhole over the 5 cuts gives `uncut ≤ |E(G)| / 5 ≤ N^2 / 25`;
   - if `5 * |E(G)| ≥ N^2`, the EFPS neighborhood cut gives `uncut ≤ N^2 / 25`.
   Hence `β(G) ≤ |V(G)|^2 / 25` unconditionally!

3. **Homomorphic Pullback & Prism Closure**:
   - `exists_homomorphic_bipartizing_deletion_of_five_cut_partition`:
     EVERY finite simple graph homomorphic to a triangle-free 5-cut-partitionable
     target `H` satisfies Erdős #23 (all arbitrary unequal blow-ups and all subgraphs).
   - `five_cut_partition_prism`: if `H` is 5-cut-partitionable, so is `H □ K_2`
     (and by induction `H □ Q_d` for all `d : ℕ`).

4. **Two `χ = 4` Breakthrough Corollaries**:
   - `exists_grotzsch_homomorphic_bipartizing_deletion`:
     EVERY finite simple graph homomorphic to the 11-vertex 4-chromatic Grötzsch
     graph `M(C_5)` satisfies Erdős #23 unconditionally (5 disjoint 4-edge matching cuts).
   - `exists_clebsch_homomorphic_bipartizing_deletion`:
     EVERY finite simple graph homomorphic to the 16-vertex 5-regular 4-chromatic
     Clebsch graph (`d = 5/16 = 0.3125`, inside Balogh–Clemen–Lidický's open
     mid-density band!) satisfies Erdős #23 unconditionally (5 disjoint 8-edge
     `𝔽_2^4`-linear cuts `a ∈ {14, 13, 11, 7, 15}`).
-/

/-- Finite Cauchy–Schwarz on `V`: `(∑ v, f v)^2 ≤ |V| * ∑ v, (f v)^2`. -/
private lemma sq_sum_le_card_mul_sum_sq {V : Type*} [Fintype V] (f : V → ℝ) :
    (∑ v : V, f v) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ v : V, (f v) ^ 2 := by
  have h0 : 0 ≤ ∑ u : V, ∑ v : V, (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have hid : (∑ u : V, ∑ v : V, (f u - f v) ^ 2) =
      2 * ((Fintype.card V : ℝ) * (∑ v : V, (f v) ^ 2) - (∑ v : V, f v) ^ 2) := by
    have h1 : ∀ u : V, (∑ v : V, (f u - f v) ^ 2) =
        (Fintype.card V : ℝ) * (f u) ^ 2 - 2 * f u * (∑ v : V, f v) + ∑ v : V, (f v) ^ 2 := by
      intro u
      have hexp : ∀ v : V, (f u - f v) ^ 2 = (f u) ^ 2 - 2 * f u * f v + (f v) ^ 2 := fun v => by
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (∑ u : V, 2 * f u * (∑ v : V, f v)) = 2 * (∑ v : V, f v) ^ 2 := by
      have : ∀ u : V, 2 * f u * (∑ v : V, f v) = (2 * ∑ v : V, f v) * f u := fun u => by ring
      simp_rw [this, ← Finset.mul_sum]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

/-- **EFPS High-Density Theorem**:
For EVERY finite triangle-free simple graph `G` on `N` vertices with
`5 * |E(G)| ≥ N^2`, there exists a vertex `x : V` whose neighborhood cut
`N(x)` vs `V \ N(x)` leaves at most `N^2 / 25` edges uncut. -/
theorem efps_neighborhood_cut_of_dense_triangleFree
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hdense : (Fintype.card V : ℝ) ^ 2 ≤ 5 * (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  classical
  by_cases hV0 : Fintype.card V = 0
  · refine ⟨∅, ?_, by simp [hV0]⟩
    have hEmp : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    exact ⟨fun v => hEmp.elim v, fun {u} => hEmp.elim u⟩
  have hNpos_nat : 0 < Fintype.card V := Nat.pos_of_ne_zero hV0
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hNpos_nat
  -- For each `x : V`, define the neighborhood 2-coloring `nbColor x v := decide (G.Adj x v)`.
  let nbColor : V → V → Bool := fun x v => decide (G.Adj x v)
  -- Key triangle-free property: for any directed edge `(u, v)`, `nbColor x u = nbColor x v`
  -- iff `¬ G.Adj x u ∧ ¬ G.Adj x v` (since `G.Adj x u ∧ G.Adj x v` would form a triangle!).
  have hMonoIff : ∀ x u v : V, G.Adj u v →
      (nbColor x u = nbColor x v ↔ ¬ G.Adj x u ∧ ¬ G.Adj x v) := by
    intro x u v huv
    dsimp [nbColor]
    constructor
    · intro h
      by_cases hxu : G.Adj x u
      · have hxv : G.Adj x v := by
          have : decide (G.Adj x v) = true := by simpa [hxu] using h.symm
          exact of_decide_eq_true this
        exact False.elim (htf x u v hxu huv ((G.adj_comm _ _).mp hxv))
      · have hxv : ¬ G.Adj x v := by
          intro hxv
          have : decide (G.Adj x u) = true := by simpa [hxv] using h
          exact hxu (of_decide_eq_true this)
        exact ⟨hxu, hxv⟩
    · rintro ⟨hxu, hxv⟩
      simp [hxu, hxv]
  -- Count directed edges: `(directedEdges G).card = 2 * G.edgeFinset.card`.
  let deg : V → ℕ := fun v => (Finset.univ.filter fun u : V => G.Adj v u).card
  -- Helper: sum of `g e.1` over `directedEdges G` equals `∑ v, deg v * g v`.
  have hDirSumLeft : ∀ g : V → ℕ,
      (∑ e ∈ directedEdges G, g e.1) = ∑ v : V, deg v * g v := by
    intro g
    have hfilt : directedEdges G =
        (Finset.univ ×ˢ Finset.univ).filter (fun e : V × V => G.Adj e.1 e.2) := by
      ext ⟨u, v⟩; simp [mem_directedEdges_iff]
    rw [hfilt, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, smul_eq_mul]
  have hSumDeg : (∑ v : V, deg v) = (directedEdges G).card := by
    have h := hDirSumLeft (fun _ => 1)
    simp only [mul_one, Finset.sum_const, smul_eq_mul] at h
    exact h.symm
  have hDirCard : (directedEdges G).card = 2 * G.edgeFinset.card := by
    have hsum := cut_uncut_count_sum (directedEdges G) (fun _ => true)
    have hcut0 : cutCount (directedEdges G) (fun _ => true) = 0 := by
      simp [cutCount]
    have huncut : uncutCount (directedEdges G) (fun _ => true) = (directedEdges G).card := by
      simp [uncutCount]
    have h2 := directed_uncut_count_eq_two_mul_undirected G (fun _ => true)
    have heq : (uncutSubgraph G (fun _ => true)).edgeFinset = G.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        simp [uncutSubgraph]
    rw [huncut, heq] at h2
    exact h2
  -- Double counting: `∑ x, uncutCount (directedEdges G) (nbColor x) = N * |dirE| - 2 * ∑ v, (deg v)^2`!
  -- Wait: for each directed edge `(u, v)`, how many `x` have `¬ G.Adj x u ∧ ¬ G.Adj x v`?
  -- Since `N(u)` and `N(v)` are DISJOINT (triangle-free!), `|N(u) ∪ N(v)| = deg u + deg v`,
  -- so `|{x | ¬ G.Adj x u ∧ ¬ G.Adj x v}| = N - deg u - deg v`!
  have hPairCount : ∀ u v : V, G.Adj u v →
      (Finset.univ.filter fun x : V => nbColor x u = nbColor x v).card + deg u + deg v =
        Fintype.card V := by
    intro u v huv
    let Nu := Finset.univ.filter fun x : V => G.Adj u x
    let Nv := Finset.univ.filter fun x : V => G.Adj v x
    have hdisj : Disjoint Nu Nv := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      simp only [Nu, Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hxu hxv
      exact htf x u v ((G.adj_comm _ _).mp hxu) huv hxv
    have hcompl : (Finset.univ.filter fun x : V => nbColor x u = nbColor x v) =
        Finset.univ \ (Nu ∪ Nv) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_union, Nu, Nv, not_or]
      rw [hMonoIff x u v huv]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 ((G.adj_comm _ _).mp h), fun h => h2 ((G.adj_comm _ _).mp h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 ((G.adj_comm _ _).mp h), fun h => h2 ((G.adj_comm _ _).mp h)⟩
    rw [hcompl]
    have hsub : Nu ∪ Nv ⊆ Finset.univ := Finset.subset_univ _
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ] at hcard_sdiff
    dsimp [deg, Nu, Nv] at hcard_sdiff ⊢
    omega
  -- Sum over all directed edges `(u, v) ∈ directedEdges G`:
  have hDouble :
      (∑ x : V, (uncutCount (directedEdges G) (nbColor x) : ℝ)) =
        (Fintype.card V : ℝ) * ((directedEdges G).card : ℝ) -
        2 * ∑ v : V, ((deg v : ℝ) ^ 2) := by
    have hSwap :
        (∑ x : V, uncutCount (directedEdges G) (nbColor x)) =
          ∑ e ∈ directedEdges G,
            (Finset.univ.filter fun x : V => nbColor x e.1 = nbColor x e.2).card := by
      simp_rw [uncutCount, Finset.card_filter]
      rw [Finset.sum_comm]
    have hNat :
        (∑ x : V, uncutCount (directedEdges G) (nbColor x)) +
          ∑ e ∈ directedEdges G, (deg e.1 + deg e.2) =
          (directedEdges G).card * Fintype.card V := by
      rw [hSwap, ← Finset.sum_add_distrib]
      have hconst : (directedEdges G).card * Fintype.card V =
          ∑ _e ∈ directedEdges G, Fintype.card V := by
        simp [Finset.sum_const, smul_eq_mul]
      rw [hconst]
      refine Finset.sum_congr rfl fun e he => ?_
      have hadj : G.Adj e.1 e.2 := (mem_directedEdges_iff G e).mp he
      have hpc := hPairCount e.1 e.2 hadj
      omega
    have hDegSq : (∑ e ∈ directedEdges G, (deg e.1 + deg e.2)) = 2 * ∑ v : V, deg v * deg v := by
      rw [Finset.sum_add_distrib]
      have hLeft : (∑ e ∈ directedEdges G, deg e.1) = ∑ v : V, deg v * deg v :=
        hDirSumLeft deg
      have hRight : (∑ e ∈ directedEdges G, deg e.2) = ∑ e ∈ directedEdges G, deg e.1 := by
        refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
        · intro e he
          exact (mem_directedEdges_iff G (e.2, e.1)).mpr
            ((G.adj_comm _ _).mp ((mem_directedEdges_iff G e).mp he))
        · intro e1 _ e2 _ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext h2 h1
        · intro e he
          exact ⟨(e.2, e.1), (mem_directedEdges_iff G (e.2, e.1)).mpr
            ((G.adj_comm _ _).mp ((mem_directedEdges_iff G e).mp he)), Prod.ext rfl rfl⟩
        · intro _ _; rfl
      rw [hRight, hLeft]; ring
    have hNatR : (∑ x : V, (uncutCount (directedEdges G) (nbColor x) : ℝ)) +
        (2 * ∑ v : V, ((deg v : ℝ) ^ 2)) =
        ((directedEdges G).card : ℝ) * (Fintype.card V : ℝ) := by
      have h1 : ((∑ x : V, uncutCount (directedEdges G) (nbColor x) : ℕ) : ℝ) +
          ((∑ e ∈ directedEdges G, (deg e.1 + deg e.2) : ℕ) : ℝ) =
          (((directedEdges G).card * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast hNat
      rw [hDegSq] at h1
      push_cast at h1
      have hsq : ∀ v : V, (deg v : ℝ) * (deg v : ℝ) = (deg v : ℝ) ^ 2 := fun v => by ring
      simp_rw [hsq] at h1
      linarith
    linarith
  -- Apply Cauchy–Schwarz: `(∑ deg v)^2 ≤ N * ∑ (deg v)^2`, where `∑ deg v = 2 * |E|`.
  have hCS := sq_sum_le_card_mul_sum_sq (fun v : V => (deg v : ℝ))
  have hSumDegR : (∑ v : V, (deg v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    have : (∑ v : V, deg v) = 2 * G.edgeFinset.card := hSumDeg.trans hDirCard
    exact_mod_cast this
  rw [hSumDegR] at hCS
  have hDirCardR : ((directedEdges G).card : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hDirCard
  -- Combine: `N * ∑_x uncut(nbColor x) ≤ 2 * N^2 * e - 8 * e^2` (in directed counts = 2 * undirected!).
  -- So `∑_x (undirected uncut of nbColor x) ≤ N * e - 4 * e^2 / N ≤ N * (N^2 / 25)`!
  let N : ℝ := (Fintype.card V : ℝ)
  let e : ℝ := (G.edgeFinset.card : ℝ)
  have hSumUndir :
      (∑ x : V, ((uncutSubgraph G (nbColor x)).edgeFinset.card : ℝ)) ≤
        N * (N ^ 2 / 25) := by
    have hHalf : (∑ x : V, (uncutCount (directedEdges G) (nbColor x) : ℝ)) =
        2 * ∑ x : V, ((uncutSubgraph G (nbColor x)).edgeFinset.card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 := directed_uncut_count_eq_two_mul_undirected G (nbColor x)
      exact_mod_cast h2
    have hAlg : 0 ≤ (5 * e - N ^ 2) * (20 * e - N ^ 2) := by
      have h1 : 0 ≤ 5 * e - N ^ 2 := by dsimp [N, e]; linarith
      have h2 : 0 ≤ 20 * e - N ^ 2 := by dsimp [N, e]; nlinarith
      exact mul_nonneg h1 h2
    have hMul : N * (∑ x : V, ((uncutSubgraph G (nbColor x)).edgeFinset.card : ℝ)) ≤
        N * (N * (N ^ 2 / 25)) := by
      have h1 : N * (2 * ∑ x : V, ((uncutSubgraph G (nbColor x)).edgeFinset.card : ℝ)) =
          N * (N * (2 * e) - 2 * ∑ v : V, (deg v : ℝ) ^ 2) := by
        rw [← hHalf, hDouble, hDirCardR]
      nlinarith
    exact le_of_mul_le_mul_left hMul hNpos
  -- Pigeonhole: at least one vertex `x : V` has `(uncutSubgraph G (nbColor x)).edgeFinset.card ≤ N^2 / 25`!
  have hExists : ∃ x : V,
      ((uncutSubgraph G (nbColor x)).edgeFinset.card : ℝ) ≤ N ^ 2 / 25 := by
    by_contra hall
    push Not at hall
    have hgt : ∑ _x : V, (N ^ 2 / 25) <
        ∑ x : V, ((uncutSubgraph G (nbColor x)).edgeFinset.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hNpos_nat))
        fun x _ => hall x
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
    linarith
  obtain ⟨x, hx⟩ := hExists
  refine ⟨(uncutSubgraph G (nbColor x)).edgeFinset, ?_, hx⟩
  have h : (((uncutSubgraph G (nbColor x)).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
      (uncutSubgraph G (nbColor x)).edgeSet := by simp
  rw [h, delete_uncutSubgraph_eq_cutSubgraph]
  exact cutSubgraph_isBipartite G (nbColor x)

/-- **MASTER 5-CUT PARTITION THEOREM**:
If a finite triangle-free simple graph `G` admits 5 colorings `c : Fin 5 → V → Bool`
such that every edge of `G` is monochromatic in at most ONE `c j`, then `G`
satisfies Erdős #23 unconditionally:
`∃ S, (G.deleteEdges S).IsBipartite ∧ |S| ≤ |V(G)|^2 / 25`. -/
theorem exists_bipartizing_deletion_of_five_cut_partition
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (c : Fin 5 → V → Bool)
    (hdisj : ∀ u v : V, G.Adj u v →
      ∀ i j : Fin 5, c i u = c i v → c j u = c j v → i = j) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  classical
  by_cases hdense : (Fintype.card V : ℝ) ^ 2 ≤ 5 * (G.edgeFinset.card : ℝ)
  · exact efps_neighborhood_cut_of_dense_triangleFree G htf hdense
  · push Not at hdense
    -- Since the 5 uncut edge sets are pairwise disjoint subsets of `G.edgeFinset`,
    -- the sum of their cardinalities is at most `G.edgeFinset.card`!
    have hPairDisj : Pairwise fun i j : Fin 5 =>
        Disjoint (uncutSubgraph G (c i)).edgeFinset (uncutSubgraph G (c j)).edgeFinset := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e hi hj
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hi hj
        exact hij (hdisj u v hi.1 i j hi.2 hj.2)
    have hSumLe : (∑ j : Fin 5, (uncutSubgraph G (c j)).edgeFinset.card) ≤
        G.edgeFinset.card := by
      have hsub : (Finset.univ.biUnion fun j : Fin 5 => (uncutSubgraph G (c j)).edgeFinset) ⊆
          G.edgeFinset := by
        intro e he
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at he
        rcases he with ⟨j, hj⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hj ⊢
          exact hj.1
      calc
        (∑ j : Fin 5, (uncutSubgraph G (c j)).edgeFinset.card)
          = (Finset.univ.biUnion fun j : Fin 5 => (uncutSubgraph G (c j)).edgeFinset).card :=
            (Finset.card_biUnion fun i _ j _ hij => hPairDisj hij).symm
        _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
    have hSumLeR : (∑ j : Fin 5, ((uncutSubgraph G (c j)).edgeFinset.card : ℝ)) ≤
        (G.edgeFinset.card : ℝ) := by exact_mod_cast hSumLe
    have hExists : ∃ j : Fin 5,
        ((uncutSubgraph G (c j)).edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
      by_contra hall
      push Not at hall
      have hgt : ∑ _j : Fin 5, ((Fintype.card V : ℝ) ^ 2 / 25) <
          ∑ j : Fin 5, ((uncutSubgraph G (c j)).edgeFinset.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hall j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgt
      linarith
    obtain ⟨j, hj⟩ := hExists
    refine ⟨(uncutSubgraph G (c j)).edgeFinset, ?_, hj⟩
    have h : (((uncutSubgraph G (c j)).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G (c j)).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G (c j)

/-- **Homomorphic Pullback of the Master 5-Cut Partition Theorem**:
EVERY finite simple graph `G` admitting a homomorphism `f : G → H` to ANY
triangle-free graph `H` with a 5-cut partition satisfies Erdős #23 unconditionally
(covering ALL arbitrary unequal blow-ups of `H` and ALL their subgraphs!). -/
theorem exists_homomorphic_bipartizing_deletion_of_five_cut_partition
    {V W : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W)
    (htfH : ∀ a b c : W, H.Adj a b → H.Adj b c → H.Adj c a → False)
    (cH : Fin 5 → W → Bool)
    (hdisjH : ∀ u v : W, H.Adj u v →
      ∀ i j : Fin 5, cH i u = cH i v → cH j u = cH j v → i = j)
    (f : V → W)
    (hf : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v)) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 :=
  exists_bipartizing_deletion_of_five_cut_partition G
    (fun a b c hab hbc hca => htfH (f a) (f b) (f c) (hf a b hab) (hf b c hbc) (hf c a hca))
    (fun j v => cH j (f v))
    (fun u v huv i j hi hj => hdisjH (f u) (f v) (hf u v huv) i j hi hj)

/-- **Prism Closure (`H □ K_2`)**:
If `H` is 5-cut-partitionable, then its Cartesian prism `H □ K_2` is ALSO
5-cut-partitionable (via `c'(u, b) = xor (c u) b`, which cuts every `K_2`-edge
in all 5 cuts!). By induction, `H □ Q_d` is 5-cut-partitionable for all `d : ℕ`. -/
theorem five_cut_partition_prism
    {W : Type*} (H : SimpleGraph W)
    (cH : Fin 5 → W → Bool)
    (hdisjH : ∀ u v : W, H.Adj u v →
      ∀ i j : Fin 5, cH i u = cH i v → cH j u = cH j v → i = j) :
    let cP : Fin 5 → W × Bool → Bool := fun j p => xor (cH j p.1) p.2
    ∀ p q : W × Bool,
      ((H.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)) →
      ∀ i j : Fin 5, cP i p = cP i q → cP j p = cP j q → i = j := by
  intro cP ⟨u, b1⟩ ⟨v, b2⟩ hadj i j hi hj
  rcases hadj with ⟨huv, rfl⟩ | ⟨rfl, hne⟩
  · have hi' : cH i u = cH i v := by
      dsimp [cP] at hi; cases b1 <;> simpa using hi
    have hj' : cH j u = cH j v := by
      dsimp [cP] at hj; cases b1 <;> simpa using hj
    exact hdisjH u v huv i j hi' hj'
  · dsimp [cP] at hi
    cases b1 <;> cases b2 <;> simp at hne hi

/-! ## Corollary 1: Weighted Grötzsch Graph `M(C_5)` (11 vertices, `χ = 4`) -/

/-- The 11-vertex 20-edge 4-chromatic triangle-free Grötzsch graph `M(C_5)`:
- `0..4`: outer 5-cycle `x_0 - x_1 - x_2 - x_3 - x_4 - x_0`,
- `5..9`: inner independent set `y_i` adjacent to `x_{i-1}`, `x_{i+1}`, and apex `10`,
- `10`: apex vertex `z` adjacent to `5..9`. -/
@[expose] def grotzschAdj (u v : Fin 11) : Bool :=
  let a := u.val
  let b := v.val
  if a < 5 && b < 5 then
    ((b + 5 - a) % 5 == 1) || ((a + 5 - b) % 5 == 1)
  else if a < 5 && 5 ≤ b && b < 10 then
    let b' := b - 5
    ((b' + 5 - a) % 5 == 1) || ((a + 5 - b') % 5 == 1)
  else if 5 ≤ a && a < 10 && b < 5 then
    let a' := a - 5
    ((b + 5 - a') % 5 == 1) || ((a' + 5 - b) % 5 == 1)
  else if 5 ≤ a && a < 10 && b == 10 then true
  else if a == 10 && 5 ≤ b && b < 10 then true
  else false

@[expose] def grotzschGraph : SimpleGraph (Fin 11) where
  Adj u v := grotzschAdj u v = true
  symm.symm u v h := by revert u v h; decide
  loopless.irrefl u h := by revert u h; decide

instance grotzschDecidableRel : DecidableRel grotzschGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (grotzschAdj u v = true))

theorem grotzsch_triangleFree :
    ∀ a b c : Fin 11, grotzschGraph.Adj a b → grotzschGraph.Adj b c →
      grotzschGraph.Adj c a → False := by
  decide

/-- The 5 explicit 2-colorings of the Grötzsch graph whose monochromatic edges
partition all 20 edges into 5 disjoint 4-edge matchings. -/
@[expose] def grotzschFiveCut (j : Fin 5) (u : Fin 11) : Bool :=
  let k := j.val
  let a := u.val
  if a < 5 then
    let d := (a + 5 - k) % 5
    d == 2 || d == 4
  else if a < 10 then
    let d := (a - 5 + 5 - k) % 5
    d != 3
  else
    false

theorem grotzschFiveCut_disjoint :
    ∀ u v : Fin 11, grotzschGraph.Adj u v →
      ∀ i j : Fin 5, grotzschFiveCut i u = grotzschFiveCut i v →
        grotzschFiveCut j u = grotzschFiveCut j v → i = j := by
  decide

/-- **BREAKTHROUGH THEOREM (First `χ = 4` Homomorphism Class — Grötzsch `M(C_5)`)**:
EVERY finite simple graph `G` admitting a graph homomorphism to the 11-vertex
4-chromatic Grötzsch graph `M(C_5)` (including ALL arbitrary unequal blow-ups
`M(C_5)[a_0, …, a_{10}]` and ALL their subgraphs!) satisfies Erdős #23
unconditionally: `∃ S, (G.deleteEdges S).IsBipartite ∧ |S| ≤ |V(G)|^2 / 25`. -/
theorem exists_grotzsch_homomorphic_bipartizing_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin 11)
    (hf : ∀ u v : V, G.Adj u v → grotzschGraph.Adj (f u) (f v)) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 :=
  exists_homomorphic_bipartizing_deletion_of_five_cut_partition G grotzschGraph
    grotzsch_triangleFree grotzschFiveCut grotzschFiveCut_disjoint f hf

/-! ## Corollary 2: Weighted Clebsch Graph (16 vertices, 5-regular, `χ = 4`, `d = 5/16`) -/

/-- Parity of the 4-bit bitwise AND `a &&& u` (`𝔽_2^4` inner product). -/
@[expose] def gf2Dot4 (a u : Nat) : Bool :=
  let x := a &&& u
  (((x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)) % 2) == 1

/-- The 5 explicit `𝔽_2^4`-linear 2-colorings (`a ∈ {14, 13, 11, 7, 15}`) of the
16-vertex Clebsch graph whose monochromatic edges partition all 40 edges into
5 disjoint 8-edge matchings (one per XOR-generator `1, 2, 4, 8, 15`). -/
@[expose] def clebschFiveCut (j : Fin 5) (u : Fin 16) : Bool :=
  match j.val with
  | 0 => gf2Dot4 14 u.val
  | 1 => gf2Dot4 13 u.val
  | 2 => gf2Dot4 11 u.val
  | 3 => gf2Dot4 7 u.val
  | _ => gf2Dot4 15 u.val

theorem clebschFiveCut_disjoint :
    ∀ u v : Fin 16, clebschGraph.Adj u v →
      ∀ i j : Fin 5, clebschFiveCut i u = clebschFiveCut i v →
        clebschFiveCut j u = clebschFiveCut j v → i = j := by
  decide

/-- **BREAKTHROUGH THEOREM (Weighted 16-Vertex 4-Chromatic Clebsch Class)**:
EVERY finite simple graph `G` admitting a graph homomorphism to the 16-vertex
5-regular 4-chromatic Clebsch graph (which sits inside Balogh–Clemen–Lidický's
open mid-density band at `d = 5/16 = 0.3125`, and defeats both Goemans–Williamson
SDP and single-eigenvector spectral cuts!) satisfies Erdős #23 unconditionally
(covering ALL arbitrary unequal blow-ups `Clebsch[a_0, …, a_{15}]` and ALL their
subgraphs!):
`∃ S, (G.deleteEdges S).IsBipartite ∧ |S| ≤ |V(G)|^2 / 25`. -/
theorem exists_clebsch_homomorphic_bipartizing_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin 16)
    (hf : ∀ u v : V, G.Adj u v → clebschGraph.Adj (f u) (f v)) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 :=
  exists_homomorphic_bipartizing_deletion_of_five_cut_partition G clebschGraph
    clebschGraph_triangleFree clebschFiveCut clebschFiveCut_disjoint f hf

end Erdos23
