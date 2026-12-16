module

public import Erdos23.SimpleGraphCut
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Pulling back a triangle-free graph along an embedding `f : Fin 7 ↪ V`
yields a triangle-free graph on `Fin 7`. -/
theorem comap_embedding_triangleFree
    {V : Type*} (G : SimpleGraph V)
    (hTri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (f : Fin 7 ↪ V) :
    ∀ a b c : Fin 7, G.Adj (f a) (f b) → G.Adj (f b) (f c) → G.Adj (f c) (f a) → False :=
  fun a b c hab hbc hca => hTri (f a) (f b) (f c) hab hbc hca

/-- When `7 ≤ |V|`, the space of injective 7-tuples `Fin 7 ↪ V` is nonempty. -/
theorem embedding_fin7_card_pos
    {V : Type*} [Fintype V] (hn : 7 ≤ Fintype.card V) :
    0 < Fintype.card (Fin 7 ↪ V) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]
  exact Nat.descFactorial_pos.mpr hn

/-- Finite sampling negativity bridge: if a rational score on injective 7-tuples
is strictly negative on every embedding `f : Fin 7 ↪ V` (with `7 ≤ |V|`), then
its exact uniform average over all embeddings is strictly negative. -/
theorem order7_sampling_average_neg
    {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 7 ≤ Fintype.card V)
    (score : (Fin 7 ↪ V) → ℚ)
    (hNeg : ∀ f : Fin 7 ↪ V, score f < 0) :
    (∑ f : Fin 7 ↪ V, score f) / (Fintype.card (Fin 7 ↪ V) : ℚ) < 0 := by
  have hpos_nat : 0 < Fintype.card (Fin 7 ↪ V) := embedding_fin7_card_pos hn
  have hpos : (0 : ℚ) < (Fintype.card (Fin 7 ↪ V) : ℚ) := by exact_mod_cast hpos_nat
  have hne : (Finset.univ : Finset (Fin 7 ↪ V)).Nonempty :=
    Finset.card_pos.mp (by simpa using hpos_nat)
  have hsum : (∑ f : Fin 7 ↪ V, score f) < 0 :=
    Finset.sum_neg (fun f _ => hNeg f) hne
  exact div_neg_of_neg_of_pos hsum hpos

/-- For any two distinct positions `i ≠ j` in `Fin 7` and any distinct vertices
`u ≠ v` in `V` (with `7 ≤ |V|`), the number of embeddings `f : Fin 7 ↪ V` sending
`i ↦ u` and `j ↦ v` equals `(card V - 2).descFactorial 5`, independent of `(u, v)`. -/
theorem count_embeddings_fixing_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (i j : Fin 7) (hij : i ≠ j)
    (u v : V) (huv : u ≠ v) :
    (Finset.univ.filter fun f : Fin 7 ↪ V => f i = u ∧ f j = v).card =
      (Fintype.card V - 2).descFactorial 5 := by
  let S : Finset (Fin 7) := Finset.univ \ {i, j}
  let T : Finset V := Finset.univ \ {u, v}
  have hScard : S.card = 5 := by
    have hp : ({i, j} : Finset (Fin 7)).card = 2 := Finset.card_pair hij
    have hs := Finset.card_sdiff (s := ({i, j} : Finset (Fin 7))) (t := Finset.univ)
    rw [Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hp] at hs
    exact hs
  have hTcard : T.card = Fintype.card V - 2 := by
    have hp : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    have hs := Finset.card_sdiff (s := ({u, v} : Finset V)) (t := Finset.univ)
    rw [Finset.inter_univ, Finset.card_univ, hp] at hs
    exact hs
  have hbij : (Finset.univ.filter fun f : Fin 7 ↪ V => f i = u ∧ f j = v).card =
      Fintype.card (↥S ↪ ↥T) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨f, hf⟩ =>
          ⟨fun ⟨k, hk⟩ => ⟨f k, by
            simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
            exact ⟨fun h => hk.1 (f.injective (h.trans hf.1.symm)),
                   fun h => hk.2 (f.injective (h.trans hf.2.symm))⟩⟩,
           fun a b hab => Subtype.ext (f.injective (congrArg Subtype.val hab))⟩
        invFun := fun g =>
          ⟨⟨fun k => if hki : k = i then u else if hkj : k = j then v else
              (g ⟨k, by simp [S, hki, hkj]⟩).val,
            by
              intro a b hab
              dsimp at hab
              by_cases hai : a = i <;> by_cases hbi : b = i
              · rw [hai, hbi]
              · simp only [hai, hbi, ↓reduceIte] at hab
                by_cases hbj : b = j
                · simp only [hbj, ↓reduceIte] at hab; exact absurd hab huv
                · simp only [hbj, ↓reduceIte] at hab
                  have hg := (g ⟨b, by simp [S, hbi, hbj]⟩).property
                  simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, not_or] at hg
                  exact absurd hab.symm hg.1
              · simp only [hai, hbi, ↓reduceIte] at hab
                by_cases haj : a = j
                · simp only [haj, ↓reduceIte] at hab; exact absurd hab.symm huv
                · simp only [haj, ↓reduceIte] at hab
                  have hg := (g ⟨a, by simp [S, hai, haj]⟩).property
                  simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, not_or] at hg
                  exact absurd hab hg.1
              · simp only [hai, hbi, ↓reduceIte] at hab
                by_cases haj : a = j <;> by_cases hbj : b = j
                · rw [haj, hbj]
                · simp only [haj, hbj, ↓reduceIte] at hab
                  have hg := (g ⟨b, by simp [S, hbi, hbj]⟩).property
                  simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, not_or] at hg
                  exact absurd hab.symm hg.2
                · simp only [haj, hbj, ↓reduceIte] at hab
                  have hg := (g ⟨a, by simp [S, hai, haj]⟩).property
                  simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, not_or] at hg
                  exact absurd hab hg.2
                · simp only [haj, hbj, ↓reduceIte] at hab
                  exact congrArg Subtype.val (g.injective (Subtype.ext hab))⟩,
           by
             simp only [Finset.mem_filter, Finset.mem_univ, true_and]
             exact ⟨by change (if _ : i = i then u else _) = u; simp,
                    by change (if _ : j = i then u else if _ : j = j then v else _) = v; simp [hij.symm]⟩⟩
        left_inv := fun ⟨f, hf⟩ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          apply Subtype.ext; ext k; change (if hki : k = i then u else if hkj : k = j then v else f k) = f k
          by_cases hki : k = i
          · subst hki; simp [hf.1]
          · by_cases hkj : k = j
            · subst hkj; simp [hij.symm, hf.2]
            · simp [hki, hkj]
        right_inv := fun g => by
          ext ⟨k, hk⟩
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hk
          change (if hki : k = i then u else if hkj : k = j then v else (g ⟨k, _⟩).val) = (g ⟨k, _⟩).val
          simp [hk.1, hk.2] }
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hScard, hTcard]

/-- Exact finite-graph sampling identity for directed edge density:
for any simple graph `G` on `V` with `7 ≤ |V|`, the average of the induced
7-vertex directed edge density over all embeddings `f : Fin 7 ↪ V` equals the
global directed edge density `|directedEdges G| / (|V| * (|V| - 1))`. -/
theorem order7_expected_edge_density_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 7 ≤ Fintype.card V) :
    (∑ f : Fin 7 ↪ V,
      (∑ i : Fin 7, ∑ j : Fin 7, if G.Adj (f i) (f j) then (1 : ℚ) else 0) / 42) /
      (Fintype.card (Fin 7 ↪ V) : ℚ) =
    ((directedEdges G).card : ℚ) /
      ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) := by
  have hE : (∑ f : Fin 7 ↪ V, ∑ i : Fin 7, ∑ j : Fin 7,
      if G.Adj (f i) (f j) then (1 : ℚ) else 0) =
      42 * ((Fintype.card V - 2).descFactorial 5 : ℚ) * ((directedEdges G).card : ℚ) := by
    calc
      (∑ f : Fin 7 ↪ V, ∑ i : Fin 7, ∑ j : Fin 7,
          if G.Adj (f i) (f j) then (1 : ℚ) else 0)
        = ∑ i : Fin 7, ∑ j : Fin 7, ∑ f : Fin 7 ↪ V,
            if G.Adj (f i) (f j) then (1 : ℚ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 7, ∑ j : Fin 7,
            if i = j then (0 : ℚ)
            else ((Fintype.card V - 2).descFactorial 5 : ℚ) * ((directedEdges G).card : ℚ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ↓reduceIte]
            have hswap : (∑ f : Fin 7 ↪ V, if G.Adj (f i) (f j) then (1 : ℚ) else 0) =
                ∑ p ∈ directedEdges G,
                  ((Finset.univ.filter fun f : Fin 7 ↪ V => f i = p.1 ∧ f j = p.2).card : ℚ) := by
              calc
                (∑ f : Fin 7 ↪ V, if G.Adj (f i) (f j) then (1 : ℚ) else 0)
                  = ∑ f : Fin 7 ↪ V, ∑ p ∈ directedEdges G,
                      if f i = p.1 ∧ f j = p.2 then (1 : ℚ) else 0 := by
                    refine Finset.sum_congr rfl fun f _ => ?_
                    by_cases hadj : G.Adj (f i) (f j)
                    · have hmem : (f i, f j) ∈ directedEdges G := (mem_directedEdges_iff G _).mpr hadj
                      rw [ite_eq_left hadj, Finset.sum_eq_single (f i, f j)]
                      · simp
                      · intro p _ hpne
                        have hnot : ¬ (f i = p.1 ∧ f j = p.2) := by
                          rintro ⟨h1, h2⟩; exact hpne (Prod.ext h1.symm h2.symm)
                        simp [hnot]
                      · intro hnot; exact absurd hmem hnot
                    · rw [ite_eq_right hadj]
                      refine (Finset.sum_eq_zero fun p hp => ?_).symm
                      have hp_adj : G.Adj p.1 p.2 := (mem_directedEdges_iff G p).mp hp
                      have hnot : ¬ (f i = p.1 ∧ f j = p.2) := by
                        rintro ⟨h1, h2⟩; exact hadj (h1 ▸ h2 ▸ hp_adj)
                      simp [hnot]
                _ = ∑ p ∈ directedEdges G, ∑ f : Fin 7 ↪ V,
                      if f i = p.1 ∧ f j = p.2 then (1 : ℚ) else 0 := Finset.sum_comm
                _ = ∑ p ∈ directedEdges G,
                      ((Finset.univ.filter fun f : Fin 7 ↪ V => f i = p.1 ∧ f j = p.2).card : ℚ) := by
                    refine Finset.sum_congr rfl fun p _ => by simp
            rw [hswap]
            have hconst : ∀ p ∈ directedEdges G,
                ((Finset.univ.filter fun f : Fin 7 ↪ V => f i = p.1 ∧ f j = p.2).card : ℚ) =
                  ((Fintype.card V - 2).descFactorial 5 : ℚ) := by
              intro p hp
              have huv : p.1 ≠ p.2 := G.ne_of_adj ((mem_directedEdges_iff G p).mp hp)
              exact_mod_cast count_embeddings_fixing_pair i j hij p.1 p.2 huv
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = 42 * ((Fintype.card V - 2).descFactorial 5 : ℚ) * ((directedEdges G).card : ℚ) := by
          have hcnt : (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℚ) else 1) = 42 := by
            have hnat : (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℕ) else 1) = 42 := by decide
            exact_mod_cast hnat
          have hfactor : ∀ (c : ℚ),
              (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℚ) else c) =
              (∑ i : Fin 7, ∑ j : Fin 7, if i = j then (0 : ℚ) else 1) * c := by
            intro c
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [hfactor, hcnt]; ring
  have hcard_emb : (Fintype.card (Fin 7 ↪ V) : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) *
        ((Fintype.card V - 2).descFactorial 5 : ℚ) := by
    have hnat : Fintype.card (Fin 7 ↪ V) =
        Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2).descFactorial 5 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      set n := Fintype.card V
      have h1 : n.descFactorial 7 = n * (n - 1).descFactorial 6 := by
        simp [Nat.descFactorial_succ, Nat.sub_sub]; ring
      have h2 : (n - 1).descFactorial 6 = (n - 1) * (n - 2).descFactorial 5 := by
        simp [Nat.descFactorial_succ, Nat.sub_sub]; ring
      rw [h1, h2, mul_assoc]
    have hsub : ((Fintype.card V - 1 : ℕ) : ℚ) = (Fintype.card V : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hq : (Fintype.card (Fin 7 ↪ V) : ℚ) =
        (Fintype.card V : ℚ) * ((Fintype.card V - 1 : ℕ) : ℚ) *
          ((Fintype.card V - 2).descFactorial 5 : ℚ) := by exact_mod_cast hnat
    rw [hq, hsub]
  have hdesc_pos : (0 : ℚ) < ((Fintype.card V - 2).descFactorial 5 : ℚ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 5 ≤ Fintype.card V - 2)
  have hnn1 : (0 : ℚ) < (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by
    have hn' : (7 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    nlinarith
  have hsum_div : (∑ f : Fin 7 ↪ V, (∑ i : Fin 7, ∑ j : Fin 7,
      if G.Adj (f i) (f j) then (1 : ℚ) else 0) / 42) =
      (∑ f : Fin 7 ↪ V, ∑ i : Fin 7, ∑ j : Fin 7,
        if G.Adj (f i) (f j) then (1 : ℚ) else 0) / 42 := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
  rw [hsum_div, hE, hcard_emb]
  field_simp

/-- Direct bipartizing-deletion corollary from a normalized directed-uncut-density
bound `D_2 ≤ μ` (e.g., `μ = 10/219` from the order-7 global flag-algebra
certificate, or `μ = 1/25` from the tail certificates): if a coloring leaves
at most `μ * |V| * (|V| - 1)` directed edges uncut, then the undirected edge
deletion set satisfies `|S| ≤ (μ / 2) * |V|^2`. -/
theorem bipartizing_deletion_of_directed_uncut_density_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (μ : ℚ) (hμ : 0 ≤ μ)
    (huncut : (uncutCount (directedEdges G) side : ℚ) ≤
      μ * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))) :
    ∃ S : Finset (Sym2 V),
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℚ) ≤ (μ / 2) * (Fintype.card V : ℚ) ^ 2 := by
  classical
  refine ⟨(uncutSubgraph G side).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph G side).edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
        (uncutSubgraph G side).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite G side
  · have h2 : (uncutCount (directedEdges G) side : ℚ) =
        2 * ((uncutSubgraph G side).edgeFinset.card : ℚ) := by
      exact_mod_cast directed_uncut_count_eq_two_mul_undirected G side
    have hnn : (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ≤ (Fintype.card V : ℚ) ^ 2 := by
      have : (0 : ℚ) ≤ (Fintype.card V : ℚ) := Nat.cast_nonneg _
      nlinarith
    nlinarith

end Erdos23