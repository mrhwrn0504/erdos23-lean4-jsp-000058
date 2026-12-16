module
public import Erdos23.LPQSparseCertificateCommon
public import Mathlib.Data.List.GetD

public section

namespace Erdos23

private theorem lpqSparseCertificateCheck_cut_nonneg
    (d : LPQSparseCertificate) (hcheck : lpqSparseCertificateCheck d = true)
    (c : Fin d.dualCuts.length) :
    0 ≤ (lpqSparseCutEntry d c).2 := by
  have h := hcheck
  simp only [lpqSparseCertificateCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hall := h.1.1.1.1.2
  have hentry : lpqSparseCutEntry d c ∈ d.dualCuts := by
    rw [lpqSparseCutEntry, List.getD_eq_getElem d.dualCuts (0, 0) c.isLt]
    exact List.getElem_mem c.isLt
  have hvalid := (List.all_eq_true.mp hall) _ hentry
  exact (of_decide_eq_true hvalid).2

private theorem lpqSparseLookup_nonneg
    (multipliers : List (ℕ × ℚ))
    (hvalues : ∀ e ∈ multipliers, 0 ≤ e.2) (i : ℕ) :
    0 ≤ lpqSparseLookup multipliers i := by
  induction multipliers with
  | nil => simp [lpqSparseLookup]
  | cons e tail ih =>
      simp only [lpqSparseLookup]
      split
      · exact hvalues e (by simp)
      · apply ih
        intro f hf
        exact hvalues f (by simp [hf])

private theorem lpqSparseCertificateCheck_upper_nonneg
    (d : LPQSparseCertificate) (hcheck : lpqSparseCertificateCheck d = true)
    (j : Fin d.demands.length) :
    0 ≤ lpqSparseUpperMultiplier d j := by
  have h := hcheck
  simp only [lpqSparseCertificateCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hall := h.1.1.1.2
  have hvalues : ∀ e ∈ d.dualUpper, 0 ≤ e.2 := by
    intro e he
    have hentry := (List.all_eq_true.mp hall) e he
    exact (of_decide_eq_true hentry).2
  exact lpqSparseLookup_nonneg d.dualUpper hvalues j.val

private theorem lpqSparseCertificateCheck_cover
    (d : LPQSparseCertificate) (hcheck : lpqSparseCertificateCheck d = true)
    (j : Fin d.demands.length) :
    (d.weights.getD j.val 0 : ℚ) ≤ lpqSparseCover d j.val := by
  have h := hcheck
  simp only [lpqSparseCertificateCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hall := h.1.1.2
  have hj := (List.all_eq_true.mp hall) j.val (by simp [j.isLt])
  exact of_decide_eq_true hj

private theorem lpqSparseCertificateCheck_objective
    (d : LPQSparseCertificate) (hcheck : lpqSparseCertificateCheck d = true) :
    lpqSparseObjective d = d.recordedValue ∧
      d.recordedValue ≤ (d.vertexCount ^ 2 : ℚ) := by
  have h := hcheck
  simp only [lpqSparseCertificateCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

@[expose] def lpqSparsePrimalObjective (d : LPQSparseCertificate)
    (x : Fin d.demands.length → ℝ) : ℝ :=
  ∑ e : Fin d.demands.length, (d.weights.getD e.val 0 : ℝ) * x e

@[expose] def lpqSparseLPQFeasible (d : LPQSparseCertificate)
    (x : Fin d.demands.length → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
  ∀ mask : ℕ,
    (∑ e : Fin d.demands.length,
      if lpqSparseSeparates mask (d.demands.getD e.val (0, 0))
      then x e else 0) ≤ (lpqSparseCapacity d mask : ℝ)

/-- An exact sparse dual check bounds every real primal vector satisfying the
corresponding cut constraints. The cut family may contain only the rows with
nonzero dual multipliers. -/
theorem lpq_sparse_certificate_bounds_real_primal
    (d : LPQSparseCertificate) (hcheck : lpqSparseCertificateCheck d = true)
    (x : Fin d.demands.length → ℝ)
    (hx0 : ∀ e, 0 ≤ x e) (hx1 : ∀ e, x e ≤ 1)
    (hcuts : ∀ mask : ℕ,
      (∑ e : Fin d.demands.length,
        if lpqSparseSeparates mask (d.demands.getD e.val (0, 0))
        then x e else 0) ≤ (lpqSparseCapacity d mask : ℝ)) :
    (∑ e : Fin d.demands.length,
      (d.weights.getD e.val 0 : ℝ) * x e) ≤ (d.vertexCount : ℝ) ^ 2 := by
  classical
  let separated : Fin d.dualCuts.length → Fin d.demands.length → Bool :=
    fun c e => lpqSparseSeparates (lpqSparseCutEntry d c).1
      (d.demands.getD e.val (0, 0))
  let capacity : Fin d.dualCuts.length → ℚ :=
    fun c => lpqSparseCapacity d (lpqSparseCutEntry d c).1
  let weight : Fin d.demands.length → ℚ :=
    fun e => d.weights.getD e.val 0
  let y : Fin d.dualCuts.length → ℚ :=
    fun c => (lpqSparseCutEntry d c).2
  let z : Fin d.demands.length → ℚ := lpqSparseUpperMultiplier d
  have hy : ∀ c, 0 ≤ y c := by
    intro c
    exact lpqSparseCertificateCheck_cut_nonneg d hcheck c
  have hz : ∀ e, 0 ≤ z e := by
    intro e
    exact lpqSparseCertificateCheck_upper_nonneg d hcheck e
  have hcuts' : ∀ c,
      (∑ e ∈ Finset.univ.filter (fun e => separated c e), x e) ≤
        (capacity c : ℝ) := by
    intro c
    rw [Finset.sum_filter]
    simpa [separated, capacity] using hcuts (lpqSparseCutEntry d c).1
  have hcover : ∀ e : Fin d.demands.length,
      weight e ≤
        (∑ c, y c * (if separated c e then (1 : ℚ) else 0)) + z e := by
    intro e
    have h := lpqSparseCertificateCheck_cover d hcheck e
    simpa [weight, separated, y, z, lpqSparseCover,
      lpqSparseCutEntry, lpqSparseUpperMultiplier] using h
  have hdual := lpq_rational_dual_certificate_sound_for_real_primal
    Finset.univ separated capacity weight x y z
    (by intro e he; exact hx0 e)
    (by intro e he; exact hx1 e)
    hcuts' hy (by intro e he; exact hz e)
      (by intro e he; exact hcover e)
  have hobj := lpqSparseCertificateCheck_objective d hcheck
  calc
    _ ≤ (lpqSparseObjective d : ℝ) := by
      simpa [lpqSparseObjective, capacity, weight, y, z, lpqSparseCutEntry,
        lpqSparseUpperMultiplier] using hdual
    _ = (d.recordedValue : ℝ) := by rw [hobj.1]
    _ ≤ ((d.vertexCount ^ 2 : ℚ) : ℝ) := by exact_mod_cast hobj.2
    _ = (d.vertexCount : ℝ) ^ 2 := by norm_cast

/-- The sparse exact certificate check therefore proves the LP-Q objective
bound for every feasible real demand vector on its supplied finite instance. -/
theorem lpq_sparse_certificate_bounds_lp_feasible
    (d : LPQSparseCertificate) (hcheck : lpqSparseCertificateCheck d = true)
    (x : Fin d.demands.length → ℝ) (hfeasible : lpqSparseLPQFeasible d x) :
    lpqSparsePrimalObjective d x ≤ (d.vertexCount : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_real_primal d hcheck x
    (fun e => (hfeasible.1 e).1)
    (fun e => (hfeasible.1 e).2)
    hfeasible.2

end Erdos23
