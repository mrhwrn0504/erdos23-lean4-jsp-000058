import Erdos23.RadiusTwo

namespace Erdos23

private theorem five_prod (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a*b*c*d*e ≤ ((a+b+c+d+e)/5)^5 := by
  let t := a+b+c+d
  have ht : 0 ≤ t := by unfold t; positivity
  have h4 : a*b*c*d ≤ t^4/256 := by
    have h1 : a*b ≤ (a+b)^2/4 := by nlinarith [sq_nonneg (a-b)]
    have h2 : c*d ≤ (c+d)^2/4 := by nlinarith [sq_nonneg (c-d)]
    have h3 : (a+b)*(c+d) ≤ t^2/4 := by unfold t; nlinarith [sq_nonneg (a+b-(c+d))]
    have h := pow_le_pow_left₀ (by positivity) h3 2
    linarith only [h, mul_le_mul h1 h2 (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right h4 he).trans ?_
  change t^4/256*e ≤ ((t+e)/5)^5
  have h : 0 ≤ (t-4*e)^2 * (256*t^3+203*t^2*e+88*t*e^2+16*e^3) := by positivity
  linarith only [h]

private theorem large_cross (a b c d e x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : 4*x+z ≤ a*b) (h2 : 4*y+z ≤ a*d)
    (h3 : 2*x+z ≤ b*c) (h4 : 2*y+z ≤ d*e)
    (h5 : z ≤ c*e) (hl : 5*(x+y) ≤ z) :
    25*(x+y+z) ≤ (a+b+c+d+e)^2 := by
  let t := x+y
  have ht : 0 ≤ t := add_nonneg hx hy
  have h6 : (4*t+z)*z ≤ (a*b)*(a*d) := by
    unfold t
    nlinarith only [mul_le_mul h1 h2 (by positivity) (by positivity), mul_nonneg hx hy]
  have h7 : (2*t+z)*z ≤ (b*c)*(d*e) := by
    unfold t
    nlinarith only [mul_le_mul h3 h4 (by positivity) (by positivity), mul_nonneg hx hy]
  have h8 : (t+z)^5 ≤ (4*t+z)*z*((2*t+z)*z)*z := by
    let s := z-5*t
    have hs : 0 ≤ s := sub_nonneg.mpr hl
    have h : 0 ≤ t*(s^4+18*s^3*t+110*s^2*t^2+245*s*t^3+99*t^4) := by positivity
    unfold s at h
    linarith only [h]
  have hp : (t+z)^5 ≤ (a*b*c*d*e)^2 := by
    refine h8.trans ?_
    have h := mul_le_mul (mul_le_mul h6 h7 (by positivity) (by positivity))
      h5 hz (by positivity)
    linarith only [h]
  have h := hp.trans (pow_le_pow_left₀ (by positivity) (five_prod a b c d e ha hb hc hd he) 2)
  rw [← pow_mul, Nat.mul_comm, pow_mul] at h
  have hk := le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity) h
  unfold t at hk
  linarith only [hk]

private theorem side_pair (l r x y z u v : ℝ)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : z = u+v)
    (h1 : 25*x ≤ l^2) (h2 : 25*y ≤ r^2)
    (h3 : 4*(6*x+u+z) ≤ l^2) (h4 : 4*(6*y+v+z) ≤ r^2)
    (hsmall : z ≤ 5*(x+y)) : 25*(x+y+z) ≤ (l+r)^2 := by
  have hz' : 0 ≤ z := hz.symm ▸ add_nonneg hu hv
  have hp := mul_le_mul h3 h4 (by positivity) (by positivity)
  have hlr := mul_nonneg hl hr
  by_cases ht : x+y ≤ 100*z
  · have hp' : 16*(6*(x+y)+2*z)*z ≤ (l*r)^2 := by
      rw [hz] at hp ⊢
      linarith only [hp,mul_nonneg hx hy,mul_nonneg hx hv,mul_nonneg hy hu,mul_nonneg hu hv]
    have hh : x+y+13*z ≤ 2*l*r := by
      by_contra! hh
      have hn := mul_pos (sub_pos.mpr hh)
        (show 0 < x+y+13*z+2*l*r by linarith)
      linarith only [hn,hp',mul_le_mul_of_nonneg_right ht (add_nonneg hx hy),
        mul_le_mul_of_nonneg_right hsmall hz',mul_nonneg (add_nonneg hx hy) hz']
    linarith
  · have ha : 4*z ≤ r^2 := by linarith
    have hb : 4*z ≤ l^2 := by linarith
    have hh : 25*z ≤ 2*l*r := by
      by_contra! hh
      have hn := mul_pos (sub_pos.mpr hh) (show 0 < 25*z+2*l*r by linarith)
      linarith only [hn,mul_le_mul h1 ha (by positivity) (by positivity),
        mul_le_mul hb h2 (by positivity) (by positivity),
        mul_le_mul_of_nonneg_right (le_of_not_ge ht) hz', sq_nonneg z]
    linarith


/-- The same branch capacities pay for internal and outgoing leaf demands.
The unused part A*b_i-u_i avoids any division by individual masses. -/
theorem outer_shared_capacity {ι : Type*} [Fintype ι] (a b q u : ι → ℝ) (x : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, 0 ≤ u i)
    (hx : 0 ≤ x) (hs : ∑ i, q i = 2*x) (hone : ∀ i, q i ≤ x)
    (hcut : ∀ i, q i + u i ≤ a i * b i) :
    4*x + ∑ i, u i ≤ (∑ i, a i)*(∑ i, b i) := by
  let A := ∑ i, a i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => ha i)
  have hai (i : ι) : a i ≤ A := Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)
  have hrem (i : ι) : 0 ≤ A*b i-u i := by
    linarith [mul_le_mul_of_nonneg_right (hai i) (hb i), hq i, hcut i]
  have hu' : ∑ i, u i ≤ A*(∑ i, b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => sub_nonneg.mp (hrem i)
  rcases hx.eq_or_lt with hh|hh
  · rw [← hh, mul_zero, zero_add]; exact hu'
  have hap : 0 < A := by
    by_contra! h
    have he : ∑ i, q i ≤ 0 := Finset.sum_nonpos fun i _ => by
      linarith [mul_nonpos_of_nonpos_of_nonneg ((hai i).trans h) (hb i), hcut i, hu i]
    linarith
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => A*q i) (f := a) (g := fun i => A*x*(A*b i-u i))
    (fun i _ => ha i) (fun i _ => mul_nonneg (by positivity) (hrem i)) (fun i _ => by
      have h : A*q i ≤ a i*(A*b i-u i) := by
        linarith only [mul_le_mul_of_nonneg_left (hcut i) hA, mul_le_mul_of_nonneg_right (hai i) (hu i)]
      linarith only [mul_le_mul (mul_le_mul_of_nonneg_left (hone i) hA) h
        (mul_nonneg hA (hq i)) (by positivity)])
  rw [← Finset.mul_sum, hs, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcs
  change _ ≤ A * _ at hcs
  change _ ≤ A * _
  apply le_of_mul_le_mul_left _ (show 0 < A^2*x by positivity)
  linarith only [hcs]

/-- Internal demands x,y, outgoing demands u,v. All have length four.
The hypotheses use only side bounds and total link capacities. -/
theorem twin_center_bound (a b c d e f x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : 25*x ≤ (a+b+c)^2) (hr : 25*y ≤ (d+e+f)^2)
    (hlb : 4*x+u ≤ a*b) (hre : 4*y+v ≤ d*e)
    (hlc : 2*x+(u+v) ≤ b*c) (hrf : 2*y+(u+v) ≤ e*f)
    (hue : u ≤ a*e) (hvb : v ≤ d*b) (hcf : u+v ≤ c*f) :
    25*(x+y+(u+v)) ≤ (a+b+c+d+e+f)^2 := by
  rcases le_total (5*(x+y)) (u+v) with h|h
  · have ht := large_cross (a+d) b c e f x y (u+v) (by positivity) hb hc he hf hx hy
      (by positivity) (by linarith) (by linarith) hlc hrf hcf h
    linarith only [ht]
  · have ht := side_pair (a+b+c) (d+e+f) x y (u+v) u v
      (by positivity) (by positivity) hx hy hu hv rfl hl hr
      (by linarith only [hlb,hlc,sq_nonneg (a+c-b)])
      (by linarith only [hre,hrf,sq_nonneg (d+f-e)]) h
    linarith only [ht]


/-- Data on one half of a tree with a central edge. q records incidences
of internal demands, p outgoing demands and r incoming demands. -/
structure BranchSide (ι : Type*) [Fintype ι] where
  a : ι → ℝ
  b : ι → ℝ
  c : ℝ
  x : ℝ
  q : ι → ℝ
  p : ι → ℝ
  r : ι → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ i, 0 ≤ b i
  hc : 0 ≤ c
  hx : 0 ≤ x
  hq : ∀ i, 0 ≤ q i
  hp : ∀ i, 0 ≤ p i
  hr : ∀ i, 0 ≤ r i
  hs : ∑ i, q i = 2*x
  hone : ∀ i, q i ≤ x
  hpair : ∀ i, q i ≤ a i * ((∑ j, a j)-a i)
  hout : ∀ i, q i + p i ≤ a i * b i
  hin : ∀ i, q i + p i + r i ≤ c * b i

namespace BranchSide
variable {ι : Type*} [Fintype ι] (L : BranchSide ι)
noncomputable def A := ∑ i, L.a i
noncomputable def B := ∑ i, L.b i
noncomputable def U := ∑ i, L.p i
noncomputable def R := ∑ i, L.r i

theorem bounds :
    25*L.x ≤ (L.A+L.B+L.c)^2 ∧ 4*L.x+L.U ≤ L.A*L.B ∧
    2*L.x+(L.U+L.R) ≤ L.B*L.c := by
  refine ⟨radius_two_load_bound L.a L.b L.q L.c L.x L.ha L.hb L.hc L.hx L.hq
    L.hs L.hone L.hpair (fun i => by linarith [L.hout i, L.hp i])
    (fun i => by linarith [L.hin i, L.hp i, L.hr i]),
    outer_shared_capacity L.a L.b L.q L.p L.x L.ha L.hb L.hq L.hp L.hx L.hs L.hone L.hout, ?_⟩
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => L.hin i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, L.hs, ← Finset.mul_sum] at ht
  unfold U R B
  linarith only [ht]
end BranchSide

theorem diameter_five_tree_load_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : BranchSide ι) (H : BranchSide κ)
    (hl : L.R = H.U) (hr : H.R = L.U)
    (hleft : L.U ≤ L.A * H.B) (hright : H.U ≤ H.A * L.B)
    (hcentral : L.U + H.U ≤ L.c * H.c) :
    25*(L.x+H.x+(L.U+H.U)) ≤ (L.A+L.B+L.c+H.A+H.B+H.c)^2 := by
  obtain ⟨hlx,hlo,hli⟩ := L.bounds
  obtain ⟨hrx,hro,hri⟩ := H.bounds
  rw [hl] at hli
  rw [hr, add_comm H.U L.U] at hri
  exact twin_center_bound _ _ _ _ _ _ _ _ _ _
    (Finset.sum_nonneg fun i _ => L.ha i) (Finset.sum_nonneg fun i _ => L.hb i) L.hc
    (Finset.sum_nonneg fun i _ => H.ha i) (Finset.sum_nonneg fun i _ => H.hb i) H.hc
    L.hx H.hx (Finset.sum_nonneg fun i _ => L.hp i) (Finset.sum_nonneg fun i _ => H.hp i)
    hlx hrx hlo hro hli hri hleft hright hcentral

end Erdos23
