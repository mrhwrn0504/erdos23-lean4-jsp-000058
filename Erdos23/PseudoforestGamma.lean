module

public import Erdos23.UnicyclicGamma
public import Erdos23.ComponentReduction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- Subadditivity of squares for finite sums of nonnegative reals. -/
theorem sum_sq_le_sq_sum_of_nonneg_real {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    have hih := ih hfs
    nlinarith [mul_nonneg hfa hsum_nn]

/-- Component-wise Γ subadditivity: if a vertex type `V` is partitioned into
parts `part : V → ι` and each part `i` satisfies its own Γ bound
`∑_{p in part i} w p * x p ≤ |part i|^2`, then the total sum over all
within-part demands is at most `|V|^2`. -/
theorem gamma_bound_of_component_bounds
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (part : V → ι)
    (P : ι → Type*) [∀ i, Fintype (P i)]
    (w : ∀ i, P i → ℝ) (x : ∀ i, P i → ℝ)
    (hComp : ∀ i : ι, (∑ p : P i, w i p * x i p) ≤
      (Fintype.card {v : V // part v = i} : ℝ) ^ 2) :
    (∑ i : ι, ∑ p : P i, w i p * x i p) ≤ (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hcard_sum :
      (∑ i : ι, (Fintype.card {v : V // part v = i} : ℝ)) = (Fintype.card V : ℝ) := by
    have hnat : (∑ i : ι, Fintype.card {v : V // part v = i}) = Fintype.card V := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv part)
    exact_mod_cast hnat
  calc
    (∑ i : ι, ∑ p : P i, w i p * x i p) ≤
        ∑ i : ι, (Fintype.card {v : V // part v = i} : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => hComp i
    _ ≤ (∑ i : ι, (Fintype.card {v : V // part v = i} : ℝ)) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg_real Finset.univ
        (fun i => (Fintype.card {v : V // part v = i} : ℝ))
        (fun i _ => Nat.cast_nonneg _)
    _ = (Fintype.card V : ℝ) ^ 2 := by rw [hcard_sum]

/-- Disjoint union of finite simple graphs indexed by `ι`. -/
@[expose] def disjointUnionGraph {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) : SimpleGraph (Σ i, W i) where
  Adj p q := ∃ h : p.1 = q.1, (G p.1).Adj p.2 (h ▸ q.2)
  symm.symm p q := by
    rintro ⟨h, hadj⟩
    rcases p with ⟨i, u⟩
    rcases q with ⟨j, v⟩
    dsimp at h
    subst h
    exact ⟨rfl, (G i).symm.symm _ _ hadj⟩
  loopless.irrefl p := by
    rintro ⟨_, hadj⟩
    exact (G p.1).loopless.irrefl p.2 hadj

/-- Every bipartite pseudoforest (disjoint union of connected unicyclic
bipartite graphs, each `C_{2k_i}` with attached trees) satisfies the all-cut
LP-Q Γ bound `≤ |V|^2` across all within-component eligible pairs. -/
theorem pseudoforest_unicyclic_components_gamma_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) (hk : ∀ i, 2 ≤ k i)
    (V : ∀ i, Fin (2 * k i) → Type*)
    [∀ i j, Fintype (V i j)] [∀ i j, DecidableEq (V i j)]
    (root : ∀ i j, V i j)
    (T : ∀ i j, SimpleGraph (V i j))
    [∀ i j, DecidableRel (T i j).Adj]
    (hT : ∀ i j, (T i j).IsTree)
    [∀ i, DecidableRel (unicyclicGraph (hk i) (root i) (T i)).Adj]
    (x : ∀ i, unicyclicEligiblePairs (hk i) (root i) (T i) → ℝ)
    (hx : ∀ i p, 0 ≤ x i p)
    (hcut : ∀ i (S : Finset (Σ j, V i j)),
      (∑ p : unicyclicEligiblePairs (hk i) (root i) (T i),
        (if decide ((p.1.1 ∈ S) ≠ (p.1.2 ∈ S)) then x i p else 0)) ≤
          (cutEdgeBoundaryFinset (unicyclicGraph (hk i) (root i) (T i)) S).card) :
    (∑ i : ι, ∑ p : unicyclicEligiblePairs (hk i) (root i) (T i),
      ((graphWalkDistance (unicyclicGraph (hk i) (root i) (T i)) p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x i p) ≤
        (Fintype.card (Σ i, Σ j, V i j) : ℝ) ^ 2 := by
  classical
  have hcomp : ∀ i : ι,
      (∑ p : unicyclicEligiblePairs (hk i) (root i) (T i),
        ((graphWalkDistance (unicyclicGraph (hk i) (root i) (T i)) p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x i p) ≤
      (Fintype.card (Σ j, V i j) : ℝ) ^ 2 := fun i =>
    unicyclic_all_cut_lpq_gamma_bound (hk i) (root i) (T i) (hT i) (x i) (hx i) (hcut i)
  have hcard_sum :
      (∑ i : ι, (Fintype.card (Σ j, V i j) : ℝ)) = (Fintype.card (Σ i, Σ j, V i j) : ℝ) := by
    rw [Fintype.card_sigma]
    simp [Nat.cast_sum]
  calc
    (∑ i : ι, ∑ p : unicyclicEligiblePairs (hk i) (root i) (T i),
        ((graphWalkDistance (unicyclicGraph (hk i) (root i) (T i)) p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x i p) ≤
      ∑ i : ι, (Fintype.card (Σ j, V i j) : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => hcomp i
    _ ≤ (∑ i : ι, (Fintype.card (Σ j, V i j) : ℝ)) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg_real Finset.univ
        (fun i => (Fintype.card (Σ j, V i j) : ℝ))
        (fun i _ => Nat.cast_nonneg _)
    _ = (Fintype.card (Σ i, Σ j, V i j) : ℝ) ^ 2 := by rw [hcard_sum]

end Erdos23
