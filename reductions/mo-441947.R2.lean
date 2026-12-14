import OMAStatements.S_mo_441947

/-!
Credit: @bigdegenenergy

The quadratic case has sharp ratio 3/4. The remaining comparison is with
Gaussian-damped parabolas, allowing every base and apex in that model. The
open steps are the higher-degree comparison, a uniform gap in the Gaussian
model, and convergence of the proposed family to the Gaussian supremum.
-/

namespace OMA.R_mo_441947_R2

open Set Filter Polynomial
open OMA.S_mo_441947 (shoulder ratios family familyRatios)
open scoped Interval Topology Polynomial

/-- The maximum normalized ratio for quadratic lobes is attained and is 3/4. -/
def H1 : Prop :=
  IsGreatest {r : ℝ | ∃ (p : ℝ[X]) (a L U : ℝ), p.natDegree = 2 ∧
    p.Splits ∧ a ∈ Icc (-1 : ℝ) 1 ∧ L ≤ -1 ∧ 1 ≤ U ∧
    p.eval L = 0 ∧ p.eval U = 0 ∧ (∀ x ∈ Ioo L U, 0 < p.eval x) ∧ 1 ≤ p.eval a ∧
    (∀ s ∈ Icc 0 (a-L), shoulder (a+1) s ≤ p.eval (a-s)) ∧
    (∀ s ∈ Icc 0 (U-a), shoulder (1-a) s ≤ p.eval (a+s)) ∧
    r = 1 / (∫ x in L..U, p.eval x)} (3 / 4)

/-- Higher-degree lobes do not beat the Gaussian-model supremum. -/
def H2 : Prop :=
  let G : Set ℝ := {r | ∃ (c l u a h : ℝ),
    let f := fun x : ℝ => (1 - x^2) * Real.exp (-c*x^2)
    0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1 : ℝ)..1, f x)}
  ∀ (p : ℝ[X]) (a L U : ℝ), 3 ≤ p.natDegree → p.Splits →
    a ∈ Icc (-1 : ℝ) 1 → L ≤ -1 → 1 ≤ U → p.eval L = 0 → p.eval U = 0 →
    (∀ x ∈ Ioo L U, 0 < p.eval x) → 1 ≤ p.eval a →
    (∀ s ∈ Icc 0 (a-L), shoulder (a+1) s ≤ p.eval (a-s)) →
    (∀ s ∈ Icc 0 (U-a), shoulder (1-a) s ≤ p.eval (a+s)) →
    1 / (∫ x in L..U, p.eval x) ≤ sSup G

/-- A uniform strict gap below one for the Gaussian model. -/
def H3 : Prop :=
  let G : Set ℝ := {r | ∃ (c l u a h : ℝ),
    let f := fun x : ℝ => (1 - x^2) * Real.exp (-c*x^2)
    0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1 : ℝ)..1, f x)}
  ∃ b : ℝ, b < 1 ∧ b ∈ upperBounds G

/-- The optimized polynomial family converges to the Gaussian-model optimum. -/
def H4 : Prop :=
  let G : Set ℝ := {r | ∃ (c l u a h : ℝ),
    let f := fun x : ℝ => (1 - x^2) * Real.exp (-c*x^2)
    0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1 : ℝ)..1, f x)}
  Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup G))

lemma two_root_factors {p : ℝ[X]} {L U : ℝ} (hne : p ≠ 0) (hLU : L < U)
    (hL : p.eval L = 0) (hU : p.eval U = 0) :
    ∃ q : ℝ[X], q ≠ 0 ∧ p = (X - C L) * (X - C U) * q ∧
      p.natDegree = 2 + q.natDegree := by
  obtain ⟨v, hv⟩ := dvd_iff_isRoot.mpr (show p.IsRoot L from hL)
  have hvU : v.eval U = 0 := by
    rw [hv, eval_mul, eval_sub, eval_X, eval_C] at hU
    exact (mul_eq_zero.mp hU).resolve_left (sub_ne_zero.mpr hLU.ne')
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show v.IsRoot U from hvU)
  have hp : p = (X - C L) * (X - C U) * q := by rw [hv, hq, mul_assoc]
  have hq0 : q ≠ 0 := by intro h; apply hne; simp [hp, h]
  refine ⟨q, hq0, hp, ?_⟩
  rw [hp, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero L) (X_sub_C_ne_zero U)) hq0,
    natDegree_mul (X_sub_C_ne_zero L) (X_sub_C_ne_zero U)]
  simp

private lemma lobe_integral (k L U : ℝ) :
    (∫ x in L..U, k*(x-L)*(U-x)) = k*(U-L)^3/6 := by
  have hf : (fun x : ℝ => k*(x-L)*(U-x)) =
      fun x => (k*(U+L))*x - k*x^2 - k*(L*U) := by funext x; ring
  have hlin : (∫ x in L..U, (k*(U+L))*x) = (k*(U+L))*((U^2-L^2)/2) := by
    rw [intervalIntegral.integral_const_mul _ (fun x : ℝ => x), integral_id]
  rw [hf, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hlin]
  simp only [intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
  ring

private lemma parabola_integral : (∫ x in (-1 : ℝ)..1, 1-x^2) = 4/3 := by
  convert lobe_integral 1 (-1) 1 using 1
  · apply intervalIntegral.integral_congr
    intro x _
    ring
  · norm_num

private lemma shoulder_parabola (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    shoulder 1 s ≤ 1-s^2 := by
  have h : 1-s ≤ 1-s^2 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  simpa [shoulder, max_eq_right (sub_nonneg.mpr hs.2)] using h

lemma quadratic_case : H1 := by
  constructor
  · let p : ℝ[X] := C (-1) * ((X - C (-1)) * (X - C 1))
    have he (x : ℝ) : p.eval x = 1-x^2 := by simp [p]; ring
    have hd : p.natDegree = 2 := by
      dsimp only [p]
      rw [natDegree_C_mul (by norm_num : (-1 : ℝ) ≠ 0),
        natDegree_mul (X_sub_C_ne_zero (-1)) (X_sub_C_ne_zero 1)]
      simp only [natDegree_X_sub_C, Nat.reduceAdd]
    refine ⟨p, 0, -1, 1, hd, (Splits.C _).mul ((Splits.X_sub_C _).mul (Splits.X_sub_C _)),
      ⟨by norm_num, by norm_num⟩, le_rfl, le_rfl, by norm_num [he], by norm_num [he],
      ?_, by norm_num [he], ?_, ?_, ?_⟩
    · intro x hx
      rw [he]
      nlinarith only [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
    · intro s hs
      simpa [he] using shoulder_parabola s (by simpa using hs)
    · intro s hs
      simpa [he] using shoulder_parabola s (by simpa using hs)
    · simp_rw [he]
      rw [parabola_integral]
      norm_num
  · intro r hr
    obtain ⟨p, a, L, U, hd, _, ha, hL, hU, hrootL, hrootU, _, hap, _, _, rfl⟩ := hr
    have hp0 : p ≠ 0 := by
      intro hp
      norm_num [hp] at hap
    obtain ⟨q, _, hp, hdeg⟩ := two_root_factors hp0 (by linarith) hrootL hrootU
    obtain ⟨b, hb⟩ := natDegree_eq_zero.mp (show q.natDegree = 0 by omega)
    have he (x : ℝ) : p.eval x = (-b)*(x-L)*(U-x) := by
      rw [hp, ← hb]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring
    let k := -b
    change ∀ x : ℝ, p.eval x = k*(x-L)*(U-x) at he
    have haL : 0 ≤ a-L := sub_nonneg.mpr (hL.trans ha.1)
    have haU : 0 ≤ U-a := sub_nonneg.mpr (ha.2.trans hU)
    rw [he] at hap
    have hk : 0 < k := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h haL) haU
      linarith
    have hdiff : 2 ≤ U-L := by linarith
    have hsq : 4 ≤ k*(U-L)^2 := by
      nlinarith only [hap, mul_nonneg hk.le (sq_nonneg (2*a-L-U))]
    have hcube : 8 ≤ k*(U-L)^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ U-L by linarith), hdiff]
    have hI : (4 : ℝ)/3 ≤ ∫ x in L..U, p.eval x := by
      simp_rw [he]
      rw [lobe_integral]
      linarith
    apply (div_le_iff₀ (show 0 < ∫ x in L..U, p.eval x by linarith)).2
    linarith

/-- Convert an interpolated edge bound into a bound by the truncated shoulder. -/
private lemma shoulder_from_edge {w v : ℝ} {f : ℝ → ℝ}
    (hn : ∀ s ∈ Icc 0 v, 0 ≤ f s) (he : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ f ((1-t)*w)) :
    ∀ s ∈ Icc 0 v, shoulder w s ≤ f s := by
  intro s hs
  by_cases hw : 0 < w
  · rw [shoulder, if_pos hw, max_le_iff]
    refine ⟨hn s hs, ?_⟩
    by_cases hsw : s ≤ w
    · have hdiv0 := div_nonneg hs.1 hw.le
      have hdiv1 : s/w ≤ 1 := (div_le_iff₀ hw).2 (by simpa using hsw)
      have hh := he (1-s/w) ⟨by linarith, by linarith⟩
      have hx : (1-(1-s/w))*w = s := by field_simp; ring
      rwa [hx] at hh
    · have hh : 1 ≤ s/w := (le_div_iff₀ hw).2 (by simpa using (le_of_not_ge hsw))
      exact (sub_nonpos.mpr hh).trans (hn s hs)
  · simpa [shoulder, hw] using hn s hs

/-- Affine normalization places every family triangle among the global competitors. -/
private lemma family_subset {A : ℝ} (hA : 1 < A) : familyRatios A ⊆ ratios := by
  intro r hr
  obtain ⟨n, l, u, a, h, _, hl, hlu, hu, ha, hh, hleft, hright, rfl⟩ := hr
  let d := (u-l)/2
  let m := (l+u)/2
  have hd : 0 < d := by dsimp [d]; linarith
  let L := (-1-m)/d
  let U := (1-m)/d
  let b := (a-m)/d
  have affine_inv (y : ℝ) : d*((y-m)/d)+m = y := by field_simp; ring
  have eL : d*L+m = -1 := affine_inv _
  have eU : d*U+m = 1 := affine_inv _
  have eb : d*b+m = a := affine_inv _
  have el : d*(-1)+m = l := by dsimp [d, m]; ring
  have eu : d*1+m = u := by dsimp [d, m]; ring
  have hmono : StrictMono (fun z : ℝ => d*z+m) :=
    fun _ _ hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy hd) _
  have hL : L ≤ -1 := hmono.le_iff_le.mp (show d*L+m ≤ d*(-1)+m by rwa [eL, el])
  have hU : 1 ≤ U := hmono.le_iff_le.mp (show d*1+m ≤ d*U+m by rwa [eu, eU])
  have hb : b ∈ Icc (-1 : ℝ) 1 :=
    ⟨hmono.le_iff_le.mp (show d*(-1)+m ≤ d*b+m by rw [el, eb]; exact ha.1),
      hmono.le_iff_le.mp (show d*b+m ≤ d*1+m by rw [eb, eu]; exact ha.2)⟩
  let Q : ℝ[X] := C d * X + C m
  let P : ℝ[X] := (1-X)*(1+X) * ((1-C (1/A)*X)*(1+C (1/A)*X))^n
  let p : ℝ[X] := C (1/h) * P.comp Q
  have hsplits : P.Splits := by
    have hminus (c : ℝ) : (1 - C c * X : ℝ[X]).Splits := by
      apply Splits.of_natDegree_le_one
      compute_degree
    have hplus (c : ℝ) : (1 + C c * X : ℝ[X]).Splits := by
      apply Splits.of_natDegree_le_one
      compute_degree
    have h₁ := (hminus 1).mul (hplus 1)
    simp only [map_one, one_mul] at h₁
    exact h₁.mul (((hminus (1/A)).mul (hplus (1/A))).pow n)
  have hq : Q.natDegree ≤ 1 := by dsimp [Q]; compute_degree
  have hp : p.Splits := (Splits.C _).mul (hsplits.comp_of_natDegree_le_one hq)
  have eP (x : ℝ) : P.eval x = family A n x := by
    simp only [P, family, eval_mul, eval_sub, eval_add, eval_one, eval_C, eval_X, eval_pow]
    have h₁ : (1-x)*(1+x) = 1-x^2 := by ring
    have h₂ : (1-1/A*x)*(1+1/A*x) = 1-(x/A)^2 := by ring
    rw [h₁, h₂]
  have ep (z : ℝ) : p.eval z = family A n (d*z+m)/h := by
    simp only [p, eval_mul, eval_C, eval_comp, eP, Q, eval_add, eval_X]
    ring
  have hAf : 0 < A := by linarith
  have hfactor (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < 1-(x/A)^2 := by
    have hs : x/A < 1 := (div_lt_iff₀ hAf).2 (by linarith [hx.2])
    have ht : -1 < x/A := (lt_div_iff₀ hAf).2 (by linarith [hx.1])
    nlinarith only [mul_pos (show 0 < 1-x/A by linarith) (show 0 < 1+x/A by linarith)]
  have hf (z : ℝ) (hz : z ∈ Icc L U) : 0 ≤ p.eval z := by
    have hxl : -1 ≤ d*z+m := eL ▸ hmono.monotone hz.1
    have hxu : d*z+m ≤ 1 := eU ▸ hmono.monotone hz.2
    have hnon : 0 ≤ 1-(d*z+m)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1-(d*z+m) by linarith)
        (show 0 ≤ 1+(d*z+m) by linarith)]
    rw [ep, family]
    exact div_nonneg (mul_nonneg hnon (pow_nonneg (hfactor _ ⟨hxl, hxu⟩).le _)) hh.le
  have hevalL : p.eval L = 0 := by rw [ep, eL]; simp [family]
  have hevalU : p.eval U = 0 := by rw [ep, eU]; simp [family]
  refine ⟨p, b, L, U, hp, hb, hL, hU, hevalL, hevalU, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hxl : -1 < d*z+m := eL ▸ hmono hz.1
    have hxu : d*z+m < 1 := eU ▸ hmono hz.2
    have hpos : 0 < 1-(d*z+m)^2 := by
      nlinarith only [mul_pos (show 0 < 1-(d*z+m) by linarith)
        (show 0 < 1+(d*z+m) by linarith)]
    rw [ep, family]
    exact div_pos (mul_pos hpos (pow_pos (hfactor _ ⟨hxl.le, hxu.le⟩) _)) hh
  · rw [ep, eb, le_div_iff₀ hh]
    simpa using hleft 1 ⟨by norm_num, le_rfl⟩
  · apply shoulder_from_edge (f := fun s => p.eval (b-s))
    · intro s hs
      exact hf _ ⟨by linarith [hs.2], by linarith [hb.2, hU, hs.1]⟩
    · intro t ht
      have e : d*(b-(1-t)*(b+1))+m = (1-t)*l+t*a := by
        calc
          _ = (1-t)*(d*(-1)+m)+t*(d*b+m) := by ring
          _ = _ := by rw [el, eb]
      simpa only [ep, e, le_div_iff₀ hh] using hleft t ht
  · apply shoulder_from_edge (f := fun s => p.eval (b+s))
    · intro s hs
      exact hf _ ⟨by linarith [hs.1, hb.1, hL], by linarith [hs.2]⟩
    · intro t ht
      have e : d*(b+(1-t)*(1-b))+m = (1-t)*u+t*a := by
        calc
          _ = (1-t)*(d*1+m)+t*(d*b+m) := by ring
          _ = _ := by rw [eu, eb]
      simpa only [ep, e, le_div_iff₀ hh] using hright t ht
  · simp_rw [ep]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_add (family A n) hd.ne' m, eL, eU, smul_eq_mul]
    rw [show (u-l)*h/2 = d*h by dsimp [d]; ring]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
    ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_441947.main := by
  intro h1 h2 h3 h4
  let G : Set ℝ := {r | ∃ (c l u a h : ℝ),
    let f := fun x : ℝ => (1 - x^2) * Real.exp (-c*x^2)
    0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1 : ℝ)..1, f x)}
  have hG : (3/4 : ℝ) ∈ G := by
    refine ⟨0, -1, 1, 0, 1, le_rfl, le_rfl, by norm_num, le_rfl,
      ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_⟩
    · intro t ht
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, mul_neg]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    · intro t ht
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, mul_zero, add_zero]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    · dsimp only
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      rw [parabola_integral]
      norm_num
  change ∃ B : ℝ, B < 1 ∧ B ∈ upperBounds G at h3
  change Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup G)) at h4
  obtain ⟨B, hB, hBG⟩ := h3
  have h34 : (3/4 : ℝ) ≤ sSup G := le_csSup ⟨B, hBG⟩ hG
  have hgap : sSup G < 1 := (csSup_le ⟨_, hG⟩ hBG).trans_lt hB
  have hr34 : (3/4 : ℝ) ∈ ratios := by
    obtain ⟨p, a, L, U, _, hp⟩ := h1.1
    exact ⟨p, a, L, U, hp⟩
  have hub : sSup G ∈ upperBounds ratios := by
    intro r hr
    obtain ⟨p, a, L, U, hsp, ha, hL, hU, heL, heU, hpos, hh, hleft, hright, rfl⟩ := hr
    have hp0 : p ≠ 0 := by intro h; norm_num [h] at hh
    obtain ⟨q, _, _, hdeg⟩ := two_root_factors hp0 (by linarith) heL heU
    by_cases hd : p.natDegree = 2
    · exact (h1.2 ⟨p, a, L, U, hd, hsp, ha, hL, hU, heL, heU, hpos, hh, hleft, hright,
        rfl⟩).trans h34
    · exact h2 p a L U (by omega) hsp ha hL hU heL heU hpos hh hleft hright
  have hRs : sSup ratios ≤ sSup G := csSup_le ⟨_, hr34⟩ hub
  have hSR : sSup G ≤ sSup ratios := by
    apply le_of_tendsto h4
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with A hA
    have hu : sSup ratios ∈ upperBounds (familyRatios A) :=
      fun _ hr => le_csSup ⟨sSup G, hub⟩ (family_subset hA hr)
    by_cases hn : (familyRatios A).Nonempty
    · exact csSup_le hn hu
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
      exact (by norm_num : (0 : ℝ) ≤ 3/4).trans (le_csSup ⟨sSup G, hub⟩ hr34)
  exact ⟨hRs.trans_lt hgap, (le_antisymm hRs hSR) ▸ h4⟩

end OMA.R_mo_441947_R2
