import Erdos23.Radial

namespace Erdos23

private theorem compare_sq (r t n z : ℝ) (hz : 0 ≤ z) (hn : z ≤ n)
    (h : 25*r^2+24*t^2 ≤ z^2) : 25*r^2+24*t^2 ≤ n^2 :=
  h.trans (pow_le_pow_left₀ hz hn 2)

/-- Mixed distances 4 and 6 through a single center. r² is total demand,
s² the distance-four part and t² the distance-six part. -/
theorem mixed_radial_budget (r s t c a b d : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : r^2 = s^2+t^2)
    (hca : 2*r^2 ≤ c*a) (hab : 4*r^2 ≤ a*b)
    (hshort : 3*s ≤ b+a/2)
    (hlong : ∀ w : ℝ, 0 ≤ w → 3*w*t ≤ d+w^3*b/2) :
    25*s^2+49*t^2 ≤ (c+a+b+d)^2 := by
  have h0 : 2*r ≤ c+a/2 := by
    by_contra! h
    linarith only [hca,sq_nonneg (c-a/2),
      mul_pos (sub_pos.mpr h) (show 0 < 2*r+(c+a/2) by linarith)]
  have h1 : 4*r ≤ a+b := by
    by_contra! h
    linarith only [hab,sq_nonneg (a-b),
      mul_pos (sub_pos.mpr h) (show 0 < 4*r+(a+b) by linarith)]
  have h2 : 48985/10000*r ≤ c+a+b := by
    by_contra! h
    linarith only [hca,hab,sq_nonneg (c+b-a),sq_nonneg r,
      mul_pos (sub_pos.mpr h) (show 0 < 48985/10000*r+(c+a+b) by linarith)]
  rw [show 25*s^2+49*t^2 = 25*r^2+24*t^2 by linarith]
  have htr : t ≤ r := by nlinarith [sq_nonneg s]
  by_cases hbig : 3*r ≤ 5*t
  · apply compare_sq _ _ _ (4*r+3*t) (by positivity)
    · linarith only [h0,h1,hlong 1 (by norm_num)]
    · linarith only [mul_nonneg (sub_nonneg.mpr hbig) (sub_nonneg.mpr htr)]
  have htang (w : ℝ) (hw : 0 ≤ w) (hw' : w^3 ≤ 1) :
      48985/10000*r+3*w*t-w^3*r ≤ c+a+b+d := by
    rcases le_total b (2*r) with h|h
    · linarith only [h2,hlong w hw,mul_le_mul_of_nonneg_left h (pow_nonneg hw 3)]
    · linarith only [h0,h1,hr,hlong w hw,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hw')]
  by_cases hsm : 4*t ≤ r
  · have hsr : 30/31*r ≤ s := by
      by_contra! h
      linarith only [he,sq_nonneg t, mul_nonneg (sub_nonneg.mpr hsm) (show 0 ≤ r+4*t by positivity),
        mul_pos (sub_pos.mpr h) (show 0 < 30/31*r+s by linarith)]
    have hd' : 16*t^2 ≤ 4*(c+a+b+d-(2*r+3*s))*r := by
      rcases hr.eq_or_lt with h|h
      · have : t = 0 := by linarith
        rw [this,h.symm]; norm_num
      have hq : 3*(2*t/r)*t-(2*t/r)^3*r ≤ c+a+b+d-(2*r+3*s) := by
        have hw : (2*t/r)^3 ≤ 1 := pow_le_one₀ (by positivity)
          ((div_le_one h).mpr (by linarith))
        rcases le_total b (2*r) with hbb|hbb
        · linarith only [h0,hshort,hlong (2*t/r) (by positivity),
            mul_le_mul_of_nonneg_left hbb (show 0 ≤ (2*t/r)^3 by positivity)]
        · have hsr' : s ≤ r := by nlinarith [sq_nonneg t]
          linarith only [h0,h1,hsr',hlong (2*t/r) (by positivity),
            mul_nonneg (sub_nonneg.mpr hbb) (sub_nonneg.mpr hw)]
      field_simp at hq
      apply le_of_mul_le_mul_left _ h
      linarith only [hq,mul_le_mul_of_nonneg_left hsm (sq_nonneg t)]
    let D := c+a+b+d-(2*r+3*s)
    have hD : 0 ≤ D := by unfold D; linarith
    change 16*t^2 ≤ 4*D*r at hd'
    apply compare_sq _ _ _ (2*r+3*s+D) (by positivity) (by unfold D; linarith)
    have h4 : 31*(r-s)*r ≤ 16*t^2 := by
      have hsr' : s ≤ r := by nlinarith [sq_nonneg t]
      linarith only [he,mul_nonneg (sub_nonneg.mpr hsr') (sub_nonneg.mpr hsr),
        mul_nonneg (sub_nonneg.mpr hsr') hr]
    linarith only [he,h4,hd',sq_nonneg D,sq_nonneg t,mul_le_mul_of_nonneg_right hsr hD]
  by_cases hmid : 5*t ≤ 2*r
  · apply compare_sq _ _ _ ((48985/10000-1/8)*r+3/2*t) (by positivity)
    · linarith only [h2,htang (1/2) (by norm_num) (by norm_num)]
    · linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hsm)) (sub_nonneg.mpr hmid),
        mul_le_mul_of_nonneg_right (le_of_not_ge hsm) hr, sq_nonneg r]
  · apply compare_sq _ _ _ ((48985/10000-343/1000)*r+21/10*t) (by positivity)
    · linarith only [h2,htang (7/10) (by norm_num) (by norm_num)]
    · linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hmid)) (sub_nonneg.mpr (le_of_not_ge hbig)),
        mul_le_mul_of_nonneg_right (le_of_not_ge hbig) hr, sq_nonneg r]

variable {ι : Type*} [Fintype ι]

theorem radial_tangent (a b q : ι → ℝ) (x : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : 0 ≤ x) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 2*x)
    (hone : ∀ i, q i ≤ x)
    (hpair : ∀ i, q i ≤ a i*((∑ j, a j)-a i))
    (hcut : ∀ i, q i ≤ a i*b i) :
    ∀ w : ℝ, 0 ≤ w → 3*w*Real.sqrt x ≤ (∑ i, a i) + w^3*(∑ i, b i)/2 := by
  let A := ∑ i, a i
  let B := ∑ i, b i
  let r := Real.sqrt x
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = x := Real.sq_sqrt hx
  intro w hw
  change 3*w*r ≤ A+w^3*B/2
  rcases hr.eq_or_lt with he|he
  · rw [← he,mul_zero]; positivity
  have hq' (i : ι) : q i ≤ r*A/2 := by
    have h : q i ≤ a i*(A-a i) := hpair i
    rcases le_total r (A/2) with ht|ht
    · nlinarith [hone i]
    · nlinarith [sq_nonneg (A/2-a i)]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := q) (f := a) (g := fun i => r*A/2*b i) (fun i _ => ha i)
    (fun i _ => mul_nonneg (by positivity) (hb i)) (fun i _ => by
      rw [sq, mul_left_comm (a i) (r*A/2)]
      exact mul_le_mul (hq' i) (hcut i) (hq i) (by positivity))
  rw [hs, ← Finset.mul_sum, ← hr2] at hcs
  change _ ≤ A * (r*A/2 * B) at hcs
  have h : 8*r^3 ≤ A^2*B := by
    apply le_of_mul_le_mul_left _ he
    linarith only [hcs]
  have hap : 0 < A := by
    by_contra! hn
    rw [le_antisymm hn hA] at h
    linarith [show 0 < r^3 by positivity]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hap)
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hw 3),
    mul_nonneg (sq_nonneg (A-2*w*r)) (show 0 ≤ A+w*r by positivity)]


theorem mixed_radial_load_bound (a b d p q : ι → ℝ) (c x y : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i, p i = 2*x) (hsq : ∑ i, q i = 2*y)
    (hop : ∀ i, p i ≤ x) (hoq : ∀ i, q i ≤ y)
    (hpp : ∀ i, p i ≤ b i*((∑ j, b j)-b i))
    (hpq : ∀ i, q i ≤ d i*((∑ j, d j)-d i))
    (hca : 2*(x+y) ≤ c*(∑ i, a i))
    (hab : ∀ i, p i+q i ≤ a i*b i)
    (hbd : ∀ i, q i ≤ d i*b i) :
    25*x+49*y ≤ (c+(∑ i, a i)+(∑ i, b i)+(∑ i, d i))^2 := by
  have hxy : 0 ≤ x+y := by positivity
  have ht := outer_shared_capacity a b (fun i => p i+q i) (fun _ => 0) (x+y)
    ha hb (fun i => add_nonneg (hp i) (hq i)) (fun _ => le_rfl) hxy
    (by rw [Finset.sum_add_distrib, hsp, hsq, mul_add])
    (fun i => add_le_add (hop i) (hoq i)) (fun i => by rw [add_zero]; exact hab i)
  simp only [Finset.sum_const_zero, add_zero] at ht
  have h := mixed_radial_budget (Real.sqrt (x+y)) (Real.sqrt x) (Real.sqrt y)
    c (∑ i, a i) (∑ i, b i) (∑ i, d i)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hc
    (Finset.sum_nonneg fun i _ => ha i) (Finset.sum_nonneg fun i _ => hb i)
    (Finset.sum_nonneg fun i _ => hd i)
    (by rw [Real.sq_sqrt hxy, Real.sq_sqrt hx, Real.sq_sqrt hy])
    (by rw [Real.sq_sqrt hxy]; exact hca) (by rw [Real.sq_sqrt hxy]; exact ht)
    (radial_outer b a p x hb ha hx hp hsp hop hpp (fun i => by linarith [hab i,hq i]))
    (radial_tangent d b q y hd hb hy hq hsq hoq hpq hbd)
  rwa [Real.sq_sqrt hx,Real.sq_sqrt hy] at h

end Erdos23
