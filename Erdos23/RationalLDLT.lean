module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Exact rational quadratic form evaluated on a real vector `v`. -/
@[expose] noncomputable def ratQuadForm {n : ℕ}
    (Q : Fin n → Fin n → ℚ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, v i * (Q i j : ℝ) * v j

/-- Direct `LDL^T` soundness: if `Q = L D L^T` over `ℚ` with nonnegative
diagonal pivots `D k ≥ 0`, then `Q` is positive semidefinite over `ℝ`. -/
theorem ldlt_factorization_psd {n m : ℕ}
    (Q : Fin n → Fin n → ℚ) (L : Fin n → Fin m → ℚ) (D : Fin m → ℚ)
    (hD : ∀ k, 0 ≤ D k)
    (hEq : ∀ i j, Q i j = ∑ k : Fin m, L i k * D k * L j k) :
    ∀ v : Fin n → ℝ, 0 ≤ ratQuadForm Q v := by
  intro v
  unfold ratQuadForm
  have hrew :
      (∑ i : Fin n, ∑ j : Fin n, v i * (Q i j : ℝ) * v j) =
        ∑ k : Fin m, (D k : ℝ) * (∑ i : Fin n, v i * (L i k : ℝ)) ^ 2 := by
    have h1 : ∀ i j : Fin n,
        v i * (Q i j : ℝ) * v j =
          ∑ k : Fin m, (D k : ℝ) * ((v i * (L i k : ℝ)) * (v j * (L j k : ℝ))) := by
      intro i j
      have hcast : ((Q i j : ℚ) : ℝ) = ∑ k : Fin m, ((L i k : ℝ) * (D k : ℝ) * (L j k : ℝ)) := by
        rw [hEq i j]
        have hsum : ((∑ k : Fin m, L i k * D k * L j k : ℚ) : ℝ) =
            ∑ k : Fin m, ((L i k * D k * L j k : ℚ) : ℝ) :=
          map_sum (Rat.castHom ℝ) _ _
        rw [hsum]
        apply Finset.sum_congr rfl; intro k _
        push_cast; ring
      rw [hcast, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [h1]
    have hswap1 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m,
            (D k : ℝ) * ((v i * (L i k : ℝ)) * (v j * (L j k : ℝ)))) =
          ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n,
            (D k : ℝ) * ((v i * (L i k : ℝ)) * (v j * (L j k : ℝ))) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hrew]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (by exact_mod_cast hD k) (sq_nonneg _)

/-- Scaled integer `LDL^T` soundness: if `S > 0` and
`S * Q i j = ∑ k, L i k * D k * L j k` in `ℤ` with `0 ≤ D k`, then the
integer matrix `Q` is positive semidefinite over `ℝ`. This enables fast pure
integer kernel `decide` verification of rational `LDL^T` certificates. -/
theorem int_ldlt_factorization_psd {n m : ℕ}
    (S : ℤ) (hS : 0 < S)
    (Q : Fin n → Fin n → ℤ) (L : Fin n → Fin m → ℤ) (D : Fin m → ℤ)
    (hD : ∀ k, 0 ≤ D k)
    (hEq : ∀ i j, S * Q i j = ∑ k : Fin m, L i k * D k * L j k) :
    ∀ v : Fin n → ℝ, 0 ≤ ratQuadForm (fun i j => (Q i j : ℚ)) v := by
  intro v
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hscaled : 0 ≤ (S : ℝ) * ratQuadForm (fun i j => (Q i j : ℚ)) v := by
    have hpsd := ldlt_factorization_psd
      (fun i j => ((S * Q i j : ℤ) : ℚ))
      (fun i k => (L i k : ℚ))
      (fun k => (D k : ℚ))
      (fun k => by exact_mod_cast hD k)
      (fun i j => by
        rw [hEq i j]
        push_cast
        rfl)
      v
    have hmul :
        ratQuadForm (fun i j => ((S * Q i j : ℤ) : ℚ)) v =
          (S : ℝ) * ratQuadForm (fun i j => (Q i j : ℚ)) v := by
      unfold ratQuadForm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      push_cast
      ring
    rw [← hmul]
    exact hpsd
  exact nonneg_of_mul_nonneg_right hscaled hSpos

/-- Upper-triangle version of `int_ldlt_factorization_psd`: when `Q` is
symmetric, checking `S * Q i j = ∑ k, L i k * D k * L j k` only for `i ≤ j`
halves the kernel `decide` work. -/
theorem int_ldlt_factorization_psd_triu {n m : ℕ}
    (S : ℤ) (hS : 0 < S)
    (Q : Fin n → Fin n → ℤ) (hSymm : ∀ i j, Q i j = Q j i)
    (L : Fin n → Fin m → ℤ) (D : Fin m → ℤ)
    (hD : ∀ k, 0 ≤ D k)
    (hEq : ∀ i j : Fin n, i.val ≤ j.val →
      S * Q i j = ∑ k : Fin m, L i k * D k * L j k) :
    ∀ v : Fin n → ℝ, 0 ≤ ratQuadForm (fun i j => (Q i j : ℚ)) v := by
  apply int_ldlt_factorization_psd S hS Q L D hD
  intro i j
  by_cases h : i.val ≤ j.val
  · exact hEq i j h
  · rw [hSymm i j, hEq j i (by omega)]
    apply Finset.sum_congr rfl; intro k _; ring

/-- Exact rational Schur complement of a `(n + 1) × (n + 1)` matrix with
respect to pivot `A 0 0`. -/
@[expose] def schurComplement {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℚ) :
    Fin n → Fin n → ℚ :=
  fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

/-- Symmetry is preserved by the Schur complement. -/
theorem schurComplement_symm {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℚ)
    (hSymm : ∀ i j, A i j = A j i) :
    ∀ i j, schurComplement A i j = schurComplement A j i := by
  intro i j
  unfold schurComplement
  rw [hSymm i.succ j.succ, hSymm i.succ 0, hSymm 0 j.succ]
  ring

/-- Computable exact rational `LDL^T` / Schur-complement PSD checker, matching
the exact algorithm of `verify_order7_rational_certs.py` with zero floating
point arithmetic. -/
@[expose] def rationalLDLTCheck : ∀ {n : ℕ}, (Fin n → Fin n → ℚ) → Bool
  | 0, _ => true
  | n + 1, A =>
    let piv := A 0 0
    if piv < 0 then false
    else if piv = 0 then
      ((List.finRange (n + 1)).all fun i => A 0 i == 0 && A i 0 == 0) &&
        rationalLDLTCheck (fun i j => A i.succ j.succ)
    else
      rationalLDLTCheck (schurComplement A)

/-- Soundness of the computable exact rational `LDL^T` checker: any symmetric
rational matrix accepted by `rationalLDLTCheck` is positive semidefinite over
`ℝ`. -/
theorem rationalLDLTCheck_sound : ∀ {n : ℕ} (A : Fin n → Fin n → ℚ),
    (∀ i j, A i j = A j i) →
    rationalLDLTCheck A = true →
    ∀ v : Fin n → ℝ, 0 ≤ ratQuadForm A v
  | 0, _, _, _, _ => by
    unfold ratQuadForm
    simp
  | n + 1, A, hSymm, hCheck, v => by
    unfold rationalLDLTCheck at hCheck
    dsimp only at hCheck
    by_cases hneg : A 0 0 < 0
    · simp [hneg] at hCheck
    · by_cases hzero : A 0 0 = 0
      · simp only [hzero, lt_self_iff_false, ite_false, ite_true, Bool.and_eq_true] at hCheck
        have hrow : ∀ i : Fin (n + 1), A 0 i = 0 ∧ A i 0 = 0 := by
          intro i
          have h1 := (List.all_eq_true.mp hCheck.1) i (List.mem_finRange i)
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          exact h1
        have hminorSymm : ∀ i j : Fin n, A i.succ j.succ = A j.succ i.succ :=
          fun i j => hSymm i.succ j.succ
        have hih := rationalLDLTCheck_sound (fun i j => A i.succ j.succ) hminorSymm hCheck.2
          (fun i => v i.succ)
        have hsplit : ratQuadForm A v =
            ratQuadForm (fun i j => A i.succ j.succ) (fun i => v i.succ) := by
          unfold ratQuadForm
          rw [Fin.sum_univ_succ]
          have hz0 : (∑ j : Fin (n + 1), v 0 * (A 0 j : ℝ) * v j) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [(hrow j).1]; simp
          rw [hz0, zero_add]
          apply Finset.sum_congr rfl; intro i _
          rw [Fin.sum_univ_succ, (hrow i.succ).2]
          simp
        rw [hsplit]
        exact hih
      · simp only [hneg, hzero, ite_false] at hCheck
        have hpivPosQ : (0 : ℚ) < A 0 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hzero)
        have hpivPos : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast hpivPosQ
        have hih := rationalLDLTCheck_sound (schurComplement A)
          (schurComplement_symm A hSymm) hCheck (fun i => v i.succ)
        -- Exact Schur-complement quadratic identity:
        -- `v^T A v = (A 0 0) * (v 0 + ∑ i, (A 0 i.succ / A 0 0) * v i.succ)^2 + v_tail^T S v_tail`
        let p : ℝ := (A 0 0 : ℝ)
        let s : ℝ := ∑ i : Fin n, (A 0 i.succ : ℝ) * v i.succ
        have hident :
            ratQuadForm A v =
              (p * v 0 + s) ^ 2 / p + ratQuadForm (schurComplement A) (fun i => v i.succ) := by
          unfold ratQuadForm schurComplement
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have hrow0 : (∑ j : Fin n, v 0 * (A 0 j.succ : ℝ) * v j.succ) = v 0 * s := by
            dsimp [s]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
          have htail :
              (∑ i : Fin n, ∑ j : Fin (n + 1), v i.succ * (A i.succ j : ℝ) * v j) =
                v 0 * s + ∑ i : Fin n, ∑ j : Fin n, v i.succ * (A i.succ j.succ : ℝ) * v j.succ := by
            simp_rw [Fin.sum_univ_succ]
            rw [Finset.sum_add_distrib]
            congr 1
            dsimp [s]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [hSymm i.succ 0]
            ring
          rw [hrow0, htail]
          have hschur :
              (∑ i : Fin n, ∑ j : Fin n,
                v i.succ * (((A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 : ℚ) : ℝ)) * v j.succ) =
              (∑ i : Fin n, ∑ j : Fin n, v i.succ * (A i.succ j.succ : ℝ) * v j.succ) -
                s ^ 2 / p := by
            have hterm : ∀ i j : Fin n,
                v i.succ * (((A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 : ℚ) : ℝ)) * v j.succ =
                  v i.succ * (A i.succ j.succ : ℝ) * v j.succ -
                    ((A 0 i.succ : ℝ) * v i.succ) * ((A 0 j.succ : ℝ) * v j.succ) / p := by
              intro i j
              push_cast
              rw [hSymm i.succ 0]
              dsimp [p]
              ring
            simp_rw [hterm, Finset.sum_sub_distrib]
            congr 1
            dsimp [s]
            rw [sq, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _
            rw [div_eq_mul_inv]
          rw [hschur]
          have hpne : p ≠ 0 := hpivPos.ne'
          apply mul_left_cancel₀ hpne
          have hcancel1 : p * ((p * v 0 + s) ^ 2 / p) = (p * v 0 + s) ^ 2 :=
            mul_div_cancel₀ _ hpne
          have hcancel2 : p * (s ^ 2 / p) = s ^ 2 := mul_div_cancel₀ _ hpne
          have hA00 : (A 0 0 : ℝ) = p := rfl
          rw [hA00]
          calc
            p * (v 0 * p * v 0 + v 0 * s +
                (v 0 * s + ∑ i : Fin n, ∑ j : Fin n, v i.succ * (A i.succ j.succ : ℝ) * v j.succ)) =
              (p * v 0 + s) ^ 2 +
                p * (∑ i : Fin n, ∑ j : Fin n, v i.succ * (A i.succ j.succ : ℝ) * v j.succ) - s ^ 2 := by
              ring
            _ = p * ((p * v 0 + s) ^ 2 / p) +
                p * (∑ i : Fin n, ∑ j : Fin n, v i.succ * (A i.succ j.succ : ℝ) * v j.succ) -
                p * (s ^ 2 / p) := by
              rw [hcancel1, hcancel2]
            _ = p * ((p * v 0 + s) ^ 2 / p +
                ((∑ i : Fin n, ∑ j : Fin n, v i.succ * (A i.succ j.succ : ℝ) * v j.succ) - s ^ 2 / p)) := by
              ring
        rw [hident]
        have hsq : 0 ≤ (p * v 0 + s) ^ 2 / p := div_nonneg (sq_nonneg _) (le_of_lt hpivPos)
        linarith

end Erdos23
