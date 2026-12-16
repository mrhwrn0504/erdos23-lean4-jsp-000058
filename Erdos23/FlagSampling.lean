import Erdos23.Loc6Sampling

namespace Erdos23
noncomputable section

abbrev FlagSlots (k l : ℕ) := Fin k ⊕ (Fin l ⊕ Fin l)

variable {n k l : ℕ} {V : Type*}

def flagLeft : Fin k ⊕ Fin l → FlagSlots k l :=
  Sum.elim Sum.inl (fun j => Sum.inr (.inl j))

def flagRight : Fin k ⊕ Fin l → FlagSlots k l :=
  Sum.elim Sum.inl (fun j => Sum.inr (.inr j))

/-- Scores can encode any linear combination of flag indicators. A score
can be defined as zero whenever the labeled root has the wrong type. -/
def flagPairEval (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ)
    (H : SimpleGraph (FlagSlots k l)) : ℚ :=
  T (H.comap flagLeft) * T (H.comap flagRight)

def flagPairAverage (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ)
    (H : SimpleGraph (Fin n)) : ℚ :=
  (∑ e : FlagSlots k l ≃ Fin n, flagPairEval T (H.comap e)) /
    (Fintype.card (FlagSlots k l ≃ Fin n) : ℚ)

theorem flag_pair_iso (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ)
    {H J : SimpleGraph (Fin n)} (g : H ≃g J) :
    flagPairAverage T H = flagPairAverage T J := by
  unfold flagPairAverage
  apply congrArg (fun z : ℚ => z / (Fintype.card (FlagSlots k l ≃ Fin n) : ℚ))
  refine Fintype.sum_equiv ((Equiv.refl _).equivCongr g.toEquiv) _ _ ?_
  intro e
  apply congrArg (flagPairEval T)
  ext i j
  exact (g.map_rel_iff (a := e i) (b := e j)).symm

variable [Fintype V]

theorem iid_reindex_graph {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (e : I ≃ J) (G : SimpleGraph V) (w : V → ℚ) (F : SimpleGraph I → ℚ) :
    (∑ f : J → V, finiteIidTupleWeight w f * F ((G.comap f).comap e)) =
    ∑ f : I → V, finiteIidTupleWeight w f * F (G.comap f) := by
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl V)) _ _ ?_
  intro f
  have he : finiteIidTupleWeight w (fun i => f (e i)) = finiteIidTupleWeight w f :=
    e.prod_comp (fun i => w (f i))
  exact congrArg (fun z => z * F ((G.comap f).comap e)) he.symm

def flagGivenRoot (G : SimpleGraph V) (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ)
    (a : Fin k → V) (b : Fin l → V) := T (G.comap (Sum.elim a b))

theorem iid_flag_pair_square (G : SimpleGraph V) (w : V → ℚ)
    (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ) :
    (∑ f : FlagSlots k l → V, finiteIidTupleWeight w f * flagPairEval T (G.comap f)) =
    ∑ a : Fin k → V, finiteIidTupleWeight w a *
      (∑ b : Fin l → V, finiteIidTupleWeight w b * flagGivenRoot G T a b)^2 := by
  let E := Equiv.sumArrowEquivProdArrow (Fin k) (Fin l ⊕ Fin l) V
  let H := fun p : (Fin k → V) × (Fin l ⊕ Fin l → V) =>
    finiteIidTupleWeight w p.1 * (finiteIidTupleWeight w p.2 *
      flagGivenRoot G T p.1 (fun j => p.2 (.inl j)) *
      flagGivenRoot G T p.1 (fun j => p.2 (.inr j)))
  refine Eq.trans (b := ∑ p, H p) (Fintype.sum_equiv E _ H ?_) ?_
  · intro f
    have hw : finiteIidTupleWeight w f = finiteIidTupleWeight w (E f).1 *
        finiteIidTupleWeight w (E f).2 := Fintype.prod_sum_type (fun i => w (f i))
    have hL : (G.comap f).comap flagLeft =
        G.comap (Sum.elim (E f).1 (fun j => (E f).2 (.inl j))) := by
      ext (i|i) (j|j) <;> rfl
    have hR : (G.comap f).comap flagRight =
        G.comap (Sum.elim (E f).1 (fun j => (E f).2 (.inr j))) := by
      ext (i|i) (j|j) <;> rfl
    unfold flagPairEval
    rw [hw,hL,hR]
    simp only [H,flagGivenRoot,mul_assoc]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [H,← Finset.mul_sum]
    rw [finite_iid_split_expectation_factorizes w (flagGivenRoot G T a) (flagGivenRoot G T a),sq]

theorem iid_flag_average_nonneg (G : SimpleGraph V) (w : V → ℚ) (hw : ∀ v, 0 ≤ w v)
    (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ) :
    0 ≤ ∑ f : Fin n → V, finiteIidTupleWeight w f * flagPairAverage T (G.comap f) := by
  simp only [flagPairAverage, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  apply mul_nonneg _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro e _
  rw [iid_reindex_graph e G w (flagPairEval T), iid_flag_pair_square]
  exact Finset.sum_nonneg fun a _ => mul_nonneg
    (Finset.prod_nonneg fun i _ => hw (a i)) (sq_nonneg _)


theorem loc6_type_transfer (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (w : V → ℚ) (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ) :
    (∑ r : Loc6RootId, loc6RootMass G w r * flagPairAverage T (loc6RootGraph r)) =
    ∑ f : Fin 6 → V, finiteIidTupleWeight w f * flagPairAverage T (G.comap f) := by
  classical
  simp only [loc6RootMass,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  obtain ⟨r,hr,huniq⟩ := loc6_root_classification (G.comap f) (iid_comap_trianglefree G ht f)
  rw [Finset.sum_eq_single r]
  · have hh : loc6RootHit G r f = 1 := ite_eq_left hr
    rw [hh,mul_one,flag_pair_iso T hr.some]
  · intro s _ hne
    have hh : loc6RootHit G s f = 0 := ite_eq_right (fun h => hne (huniq s h))
    rw [hh,mul_zero,zero_mul]
  · simp

def loc6LocalizedScore (H : SimpleGraph (Fin 10)) (ht : H.CliqueFree 3)
    (lo hi : ℚ) (kind : Loc6Kind) (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ) :=
  ∑ r : Loc6RootId, loc6ExactW H ht r lo hi kind * flagPairAverage T (loc6RootGraph r)

/-- Combined exact scalar localization and flag score under the actual
ten-draw distribution. No assumption on positivity of individual states. -/
theorem loc6_localized_expectation (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (w : V → ℚ) (hw : ∑ v, w v = 1) (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ)
    (lo hi : ℚ) (kind : Loc6Kind) :
    (∑ f : Fin 10 → V, finiteIidTupleWeight w f *
      loc6LocalizedScore (G.comap f) (iid_comap_trianglefree G ht f) lo hi kind T) =
      loc6BandFactor lo hi (loc6EdgeMean G w) kind *
      ∑ f : Fin 6 → V, finiteIidTupleWeight w f * flagPairAverage T (G.comap f) := by
  rw [← loc6_type_transfer G ht]
  simp only [loc6LocalizedScore,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [← mul_assoc, ← Finset.sum_mul, loc6_exact_expectation G ht w hw]
  ring

theorem loc6_localized_score_nonneg (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (w : V → ℚ) (hw : ∑ v, w v = 1) (hw0 : ∀ v, 0 ≤ w v)
    (T : SimpleGraph (Fin k ⊕ Fin l) → ℚ) (lo hi : ℚ) (kind : Loc6Kind)
    (hl : lo ≤ loc6EdgeMean G w) (hu : loc6EdgeMean G w ≤ hi) :
    0 ≤ ∑ f : Fin 10 → V, finiteIidTupleWeight w f *
      loc6LocalizedScore (G.comap f) (iid_comap_trianglefree G ht f) lo hi kind T := by
  rw [loc6_localized_expectation G ht w hw]
  apply mul_nonneg _ (iid_flag_average_nonneg G w hw0 T)
  cases kind with
  | ll => exact sq_nonneg _
  | hh => exact sq_nonneg _
  | lh => exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)


variable {I : Type*} [Fintype I]

def flagPairMatrix (F : SimpleGraph (Fin k ⊕ Fin l) → I → ℚ)
    (H : SimpleGraph (Fin n)) (i j : I) : ℚ :=
  (∑ e : FlagSlots k l ≃ Fin n,
    F ((H.comap e).comap flagLeft) i * F ((H.comap e).comap flagRight) j) /
    (Fintype.card (FlagSlots k l ≃ Fin n) : ℚ)

theorem flag_pair_quadratic (F : SimpleGraph (Fin k ⊕ Fin l) → I → ℚ)
    (H : SimpleGraph (Fin n)) (v : I → ℚ) :
    (∑ i, ∑ j, v i * flagPairMatrix F H i j * v j) =
    flagPairAverage (fun S => ∑ i, v i * F S i) H := by
  unfold flagPairMatrix flagPairAverage flagPairEval
  let m := (Fintype.card (FlagSlots k l ≃ Fin n) : ℚ)⁻¹
  let X := fun (e : FlagSlots k l ≃ Fin n) i => v i * F ((H.comap e).comap flagLeft) i
  let Y := fun (e : FlagSlots k l ≃ Fin n) j => v j * F ((H.comap e).comap flagRight) j
  have h (i j : I) :
      v i * ((∑ e : FlagSlots k l ≃ Fin n,
        F ((H.comap e).comap flagLeft) i * F ((H.comap e).comap flagRight) j) * m) * v j =
      (∑ e, X e i * Y e j) * m := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold X Y
    ring
  unfold m at h
  simp only [div_eq_mul_inv, h, ← Finset.sum_mul]
  apply congrArg (fun z => z * m)
  calc
    _ = ∑ i, ∑ e, ∑ j, X e i * Y e j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ j, X e i * Y e j := Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul,X,Y]

/-- This is the expectation of the quadratic score computed by Loc6.row
when both arrays are replaced by their exact combinatorial definitions. -/
theorem loc6_exact_quadratic_nonneg (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (w : V → ℚ) (hw : ∑ v, w v = 1) (hw0 : ∀ v, 0 ≤ w v)
    (F : SimpleGraph (Fin k ⊕ Fin l) → I → ℚ) (v : I → ℚ)
    (lo hi : ℚ) (kind : Loc6Kind)
    (hl : lo ≤ loc6EdgeMean G w) (hu : loc6EdgeMean G w ≤ hi) :
    0 ≤ ∑ f : Fin 10 → V, finiteIidTupleWeight w f *
      (∑ r : Loc6RootId, loc6ExactW (G.comap f) (iid_comap_trianglefree G ht f) r lo hi kind *
        (∑ i, ∑ j, v i * flagPairMatrix F (loc6RootGraph r) i j * v j)) := by
  simp only [flag_pair_quadratic]
  exact loc6_localized_score_nonneg G ht w hw hw0 _ lo hi kind hl hu

end
end Erdos23
