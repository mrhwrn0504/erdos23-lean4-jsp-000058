import Erdos23.SimpleGraphCut
import Erdos23.RadiusTwo

namespace Erdos23

variable {V : Type*} [Fintype V] [DecidableEq V]

private def outPairs (F : Finset (V × V)) (S : Finset V) :=
  F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S

omit [Fintype V] in
private theorem double_outPairs (F : Finset (V × V)) (S : Finset V)
    (hs : ∀ u v, (u,v) ∈ F → (v,u) ∈ F) :
    (boundaryEdges F S).card = 2 * (outPairs F S).card := by
  let R := F.filter fun e => e.2 ∈ S ∧ e.1 ∉ S
  have he : boundaryEdges F S = outPairs F S ∪ R := by
    ext ⟨u,v⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp [boundaryEdges, outPairs, R, hu, hv]
  have hd : Disjoint (outPairs F S) R := by
    apply Finset.disjoint_left.mpr
    intro e h k
    exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp k).2.1
  have hr : R = (outPairs F S).image Prod.swap := by
    ext ⟨u,v⟩
    constructor
    · intro h
      obtain ⟨h, hv, hu⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨(v,u),Finset.mem_filter.mpr ⟨hs u v h,hv,hu⟩,rfl⟩
    · intro h
      obtain ⟨⟨i,j⟩,hp,hij⟩ := Finset.mem_image.mp h
      change (j,i) = (u,v) at hij
      cases hij
      obtain ⟨hp,hi,hj⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hs _ _ hp,hi,hj⟩
  rw [he, Finset.card_union_of_disjoint hd, hr,
    Finset.card_image_of_injective _ Prod.swap_injective, two_mul]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool)

private def monoPairs := (directedEdges G).filter fun e => s e.1 = s e.2
private def crossPairs := (directedEdges G).filter fun e => s e.1 ≠ s e.2

omit [DecidableEq V] in
private theorem monoSymm (u v : V) (h : (u,v) ∈ monoPairs G s) :
    (v,u) ∈ monoPairs G s := by
  simp only [monoPairs,directedEdges,Finset.mem_filter,Finset.mem_univ,true_and] at *
  exact ⟨h.1.symm,h.2.symm⟩

private theorem out_dominance (hMax : ∀ t, cutCount (directedEdges G) t ≤
    cutCount (directedEdges G) s) (S : Finset V) :
    (outPairs (monoPairs G s) S).card ≤ (outPairs (crossPairs G s) S).card := by
  have hc : ∀ u v, (u,v) ∈ crossPairs G s → (v,u) ∈ crossPairs G s := by
    intro u v h
    simp only [crossPairs,directedEdges,Finset.mem_filter,Finset.mem_univ,true_and] at *
    exact ⟨h.1.symm,h.2.symm⟩
  have h : (boundaryEdges (monoPairs G s) S).card ≤ (boundaryEdges (crossPairs G s) S).card := by
    have ht := maximum_cut_uncut_boundary_le_cut_boundary (directedEdges G) s hMax S
    simp only [boundaryEdges, monoPairs, crossPairs, cutCount, uncutCount, Finset.filter_filter] at *
    simpa only [and_comm] using ht
  rw [double_outPairs _ _ (monoSymm G s), double_outPairs _ _ hc] at h
  omega

variable {ι : Type*} [Fintype ι]

private theorem massBudget (a b : ι → ℕ) (c n : ℕ)
    (hs : (∑ i, a i) + (∑ i, b i) + c ≤ n) :
    ((∑ i, (a i : ℝ)) + (∑ i, (b i : ℝ)) + (c : ℝ))^2 ≤ (n : ℝ)^2 := by
  simp only [← Nat.cast_sum, ← Nat.cast_add]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) 2

set_option maxHeartbeats 400000 in
/-- No assumption of completeness within any link. Only the external links
of each leaf set and each enlarged branch matter. -/
theorem exists_bipartizing_deletion_of_branch_cuts
    (hMax : ∀ t, cutCount (directedEdges G) t ≤ cutCount (directedEdges G) s)
    (A B : ι → Finset V) (C : Finset V)
    (hsize : (∑ i, (A i).card) + (∑ i, (B i).card) + C.card ≤ Fintype.card V)
    (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hm : ∀ u v, G.Adj u v → s u = s v →
      ∃ i, u ∈ A i ∧ v ∉ A i ∪ B i)
    (ho : ∀ i u v, G.Adj u v → s u ≠ s v → u ∈ A i → v ∉ A i → v ∈ B i)
    (hi : ∀ i u v, G.Adj u v → s u ≠ s v → u ∈ A i ∪ B i → v ∉ A i ∪ B i →
      u ∈ B i ∧ v ∈ C) :
    ∃ S : Finset (Sym2 V), (G.deleteEdges (S : Set (Sym2 V))).IsBipartite ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 25 := by
  classical
  let M := monoPairs G s
  let U := Finset.univ.biUnion A
  let D := fun i => outPairs M (A i)
  let X := (uncutSubgraph G s).edgeFinset.card
  have hmc : M.card = 2 * X := directed_uncut_count_eq_two_mul_undirected G s
  have hm' (e : V × V) (he : e ∈ M) : ∃ i, e.1 ∈ A i ∧ e.2 ∉ A i ∪ B i :=
    hm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 (Finset.mem_filter.mp he).2
  have huniq (i : ι) (e : V × V) (he : e ∈ M) (hu : e.1 ∈ A i) : e.2 ∉ A i ∪ B i := by
    obtain ⟨j,hj,hv⟩ := hm' e he
    by_cases h : i = j
    · subst j; exact hv
    exact (Finset.disjoint_left.mp (hdis i j h) hu hj).elim
  have hU : U.card = ∑ i, (A i).card := Finset.card_biUnion (fun i _ j _ => hdis i j)
  have htotal : ∑ i, (D i).card = 2 * X := by
    have he : Finset.univ.biUnion D = M := by
      ext e
      constructor
      · intro h
        obtain ⟨i,_,hi'⟩ := Finset.mem_biUnion.mp h
        exact (Finset.mem_filter.mp hi').1
      · intro h
        obtain ⟨i,hu,hv⟩ := hm' e h
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨h,hu,fun hv' => hv (Finset.mem_union_left _ hv')⟩⟩
    rw [← hmc, ← he]
    symm
    apply Finset.card_biUnion
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ => Finset.disjoint_left.mp
      (hdis i j h) (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1
  have honce (i : ι) : (D i).card ≤ X := by
    have h := Finset.card_le_card (Finset.filter_subset
      (fun e : V × V => (e.1 ∈ A i) ≠ (e.2 ∈ A i)) M)
    change (boundaryEdges M (A i)).card ≤ M.card at h
    rw [double_outPairs _ _ (monoSymm G s),hmc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have hpair (i : ι) : (D i).card ≤ (A i).card * (U.card - (A i).card) := by
    have hs : A i ⊆ U := Finset.subset_biUnion_of_mem A (Finset.mem_univ i)
    rw [← Finset.card_sdiff_of_subset hs, ← Finset.card_product]
    apply Finset.card_le_card
    rintro ⟨u,v⟩ h
    obtain ⟨h,hu,hv⟩ := Finset.mem_filter.mp h
    obtain ⟨j,hj,_⟩ := hm' (v,u) (monoSymm G s u v h)
    exact Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩,hv⟩⟩
  have hout (i : ι) : (D i).card ≤ (A i).card * (B i).card := by
    refine (out_dominance G s hMax (A i)).trans ?_
    rw [← Finset.card_product]
    apply Finset.card_le_card
    rintro ⟨u,v⟩ h
    obtain ⟨h,hu,hv⟩ := Finset.mem_filter.mp h
    obtain ⟨h,hs⟩ := Finset.mem_filter.mp h
    exact Finset.mem_product.mpr ⟨hu,ho i u v (Finset.mem_filter.mp h).2 hs hu hv⟩
  have hin (i : ι) : (D i).card ≤ C.card * (B i).card := by
    have hsub : D i ⊆ outPairs M (A i ∪ B i) := by
      intro e h
      obtain ⟨h,hu,_⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h,Finset.mem_union_left _ hu,huniq i e h hu⟩
    refine (Finset.card_le_card hsub).trans ((out_dominance G s hMax _).trans ?_)
    rw [Nat.mul_comm, ← Finset.card_product]
    apply Finset.card_le_card
    rintro ⟨u,v⟩ h
    obtain ⟨h,hu,hv⟩ := Finset.mem_filter.mp h
    obtain ⟨h,hs⟩ := Finset.mem_filter.mp h
    exact Finset.mem_product.mpr (hi i u v (Finset.mem_filter.mp h).2 hs hu hv)
  have hbound := radius_two_load_bound (fun i => ((A i).card : ℝ))
    (fun i => ((B i).card : ℝ)) (fun i => ((D i).card : ℝ)) C.card X
    (fun i => by positivity) (fun i => by positivity) (by positivity) (by positivity)
    (fun i => by positivity) (by exact_mod_cast htotal) (fun i => by exact_mod_cast honce i)
    (fun i => by
      have hle : (A i).card ≤ U.card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))
      have hp : ((D i).card : ℝ) ≤ (A i).card * ((U.card - (A i).card : ℕ) : ℝ) := by
        exact_mod_cast hpair i
      rw [Nat.cast_sub hle, hU, Nat.cast_sum] at hp
      exact hp)
    (fun i => by exact_mod_cast hout i) (fun i => by exact_mod_cast hin i)
  apply (maximum_cut_uncut_card_le_iff_bipartizing_deletion_bound G s hMax _).mp
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 25)).mpr
  rw [mul_comm]
  exact hbound.trans (massBudget (fun i => (A i).card) (fun i => (B i).card)
    C.card (Fintype.card V) hsize)

end Erdos23
