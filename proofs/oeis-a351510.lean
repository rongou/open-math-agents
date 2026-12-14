import OMAStatements.S_oeis_a351510

/-!
# Iterated reciprocal square roots and OEIS A351510

The finite coefficient recurrence stabilizes in a formal power series. After
scaling the variable by four, its normalized analytic iterates converge inside
the unit disk. A rotated half-plane and Schwarz's lemma control the principal
square roots away from one. A logarithmic coordinate at one isolates the
leading singularity. The derivative of the q116 has an integrable
boundary trace, so its Fourier coefficients tend to zero.

The logarithmic iteration and Fourier argument were suggested by @minimumnz in
reduction PR #120273. The estimates, analytic continuation, and connection to
the registered finite recurrence are proved below.
-/

section

open Complex Set Metric
open scoped ComplexConjugate
namespace RadicalIteration

noncomputable def q0 (c w : ℂ) := (w-c)/(w+conj c)
noncomputable def q1 (c z : ℂ) := (c+z*conj c)/(1-z)

theorem q2 (c w : ℂ) : ‖w+conj c‖^2-‖w-c‖^2 = 4*c.re*w.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

theorem q3 {c w : ℂ} (hc : 0 < c.re) (hw : 0 < w.re) : w+conj c ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh
  linarith

theorem q4 {c w : ℂ} (hc : 0 < c.re) (hw : 0 < w.re) : ‖q0 c w‖ < 1 := by
  rw [q0,norm_div,div_lt_one (norm_pos_iff.mpr (q3 hc hw))]
  nlinarith [q2 c w,mul_pos hc hw,norm_nonneg (w-c),norm_nonneg (w+conj c)]

theorem q5 {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro h
  rw [←sub_eq_zero.mp h] at hz
  simpa using hz

theorem q6 {c z : ℂ} (hz : 1-z ≠ 0) :
    q1 c z+conj c = (c+conj c)/(1-z) := by
  unfold q1; field_simp; ring

theorem q7 {c z : ℂ} (hz : 1-z ≠ 0) :
    q1 c z-c = z*(q1 c z+conj c) := by
  rw [q6 hz]; unfold q1; field_simp; ring

theorem q8 {c z : ℂ} (hc : 0 < c.re) (hz : ‖z‖ < 1) : 0 < (q1 c z).re := by
  have hd := q5 hz
  have hn : 0 < ‖q1 c z+conj c‖ := by
    rw [q6 hd]
    exact norm_pos_iff.mpr (div_ne_zero (q3 hc hc) hd)
  have hsmall : ‖q1 c z-c‖ < ‖q1 c z+conj c‖ := by
    rw [q7 hd,norm_mul]; simpa using mul_lt_mul_of_pos_right hz hn
  have hg := q2 c (q1 c z)
  have hsq := mul_self_lt_mul_self (norm_nonneg _) hsmall
  by_contra! h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]

theorem q9 {c z : ℂ} (hc : 0 < c.re) (hz : ‖z‖ < 1) : q0 c (q1 c z) = z := by
  rw [q0,q7 (q5 hz),mul_div_cancel_right₀ _ (q3 hc (q8 hc hz))]

theorem q10 {c w : ℂ} (hc : 0 < c.re) (hw : 0 < w.re) : q1 c (q0 c w) = w := by
  have hd := q5 (q4 hc hw)
  rw [q1,div_eq_iff hd]
  unfold q0
  field_simp [q3 hc hw]; ring

theorem q11 {c w : ℂ} (hc : 0 < c.re) (hw : 0 < w.re) :
    DifferentiableAt ℂ (q0 c) w := by
  exact (differentiableAt_id.sub_const c).div (differentiableAt_id.add_const _) (q3 hc hw)

theorem q12 {c z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (q1 c) z := by
  exact ((differentiableAt_id.mul_const _).const_add _).div
    (differentiableAt_id.const_sub _) (q5 hz)

theorem q13 {c : ℂ} (hc : 0 < c.re) :
    HasDerivAt (q0 c) (1/(c+conj c)) c := by
  convert ((hasDerivAt_id c).sub_const c).div ((hasDerivAt_id c).add_const (conj c)) (q3 hc hc) using 1
  all_goals first | rfl | (dsimp; field_simp [q3 hc hc] <;> ring)

theorem q14 (c : ℂ) : HasDerivAt (q1 c) (c+conj c) 0 := by
  convert (((hasDerivAt_id (0:ℂ)).mul_const (conj c)).const_add c).div
    ((hasDerivAt_id (0:ℂ)).const_sub (1:ℂ)) (by simp) using 1
  all_goals first | rfl | (dsimp; ring)

end RadicalIteration

end

section

open Metric Set Filter
open scoped Topology
namespace RadicalIteration

theorem q15 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (h₀ : f 0 = 0) (hm : MapsTo f (ball 0 1) (closedBall (f 0) 1))
    (hd : ‖deriv f 0‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => f^[n] z) atTop (𝓝 0) := by
  have hball : ball (0:ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ (by norm_num)
  have strict (w : ℂ) (hw : w ∈ ball 0 1) : ‖dslope f 0 w‖ < 1 := by
    have hle := Complex.norm_dslope_le_div_of_mapsTo_ball hf hm hw
    simp only [div_one] at hle
    apply lt_of_le_of_ne hle
    intro he
    have ha := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf hm hw (by simpa using he)
    have hl : f =ᶠ[𝓝 0] (fun x : ℂ => x * dslope f 0 w) := by
      filter_upwards [hball] with x hx
      simpa [h₀,smul_eq_mul] using ha hx
    have hd' := hl.deriv_eq
    simp at hd'
    rw [hd',he] at hd
    exact lt_irrefl _ hd
  have inc : closedBall (0:ℂ) ‖z‖ ⊆ ball 0 1 := closedBall_subset_ball hz
  have hds := (Complex.differentiableOn_dslope hball).mpr hf
  obtain ⟨v,hv,hmax⟩ := (isCompact_closedBall (0:ℂ) ‖z‖).exists_isMaxOn
    ⟨0,mem_closedBall_self (norm_nonneg z)⟩ (hds.continuousOn.norm.mono inc)
  let q := ‖dslope f 0 v‖
  have hq : q < 1 := strict v (inc hv)
  have hq₀ : 0 ≤ q := norm_nonneg _
  have hstep (x : ℂ) (hx : ‖x‖ ≤ ‖z‖) : ‖f x‖ ≤ q*‖x‖ := by
    have hx' : x ∈ closedBall 0 ‖z‖ := by simpa using hx
    have he : x*dslope f 0 x = f x := by simpa [h₀,smul_eq_mul] using sub_smul_dslope f 0 x
    rw [←he,norm_mul,mul_comm q]
    exact mul_le_mul_of_nonneg_left ((isMaxOn_iff.mp hmax) x hx') (norm_nonneg _)
  have bound (n : ℕ) : ‖f^[n] z‖ ≤ q^n*‖z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ']
      calc
        ‖f (f^[n] z)‖ ≤ q*‖f^[n] z‖ := hstep _ (ih.trans (by
          simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hq₀ hq.le : q^n ≤ 1) (norm_nonneg z)))
        _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih hq₀
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) bound
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).mul_const ‖z‖

end RadicalIteration

end

section

open Complex Real
open scoped ComplexConjugate
namespace RadicalIteration

theorem q16 {c k : ℂ} (hc : 0 < c.re) (hk : 0 ≤ k.re) (hk₀ : k ≠ 0) :
    c*k ∈ slitPlane ∧ 0 < (c * Complex.exp ((-1/2:ℂ)*Complex.log (c*k))).re := by
  have hc₀ : c ≠ 0 := by rintro rfl; simp at hc
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc))
  have hb := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hk)
  have hsum : c.arg+k.arg ∈ Set.Ioc (-π) π := ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  have hlog := (log_mul_eq_add_log_iff hc₀ hk₀).mpr hsum
  refine ⟨mem_slitPlane_iff_arg.mpr ⟨?_,mul_ne_zero hc₀ hk₀⟩,?_⟩
  · rw [(arg_mul_eq_add_arg_iff hc₀ hk₀).mpr hsum]
    linarith [ha.2,hb.2]
  · rw [hlog,show c * Complex.exp ((-1/2:ℂ)*(Complex.log c+Complex.log k)) =
        Complex.exp ((Complex.log c-Complex.log k)/2) by
          rw [show (Complex.log c-Complex.log k)/2 =
                  Complex.log c+(-1/2:ℂ)*(Complex.log c+Complex.log k) by ring,
              Complex.exp_add,Complex.exp_log hc₀],Complex.exp_re]
    apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo _)
    simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.log_im,Set.mem_Ioo]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem q17 {c p : ℂ} {ρ : ℝ} (hc : 0 < c.re)
    (hunit : c * conj c = 1) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hp : 0 < (c*p).re) :
    let h := 1-(ρ:ℂ)*c^2+(ρ:ℂ)*c^2*p
    h ∈ slitPlane ∧ 0 < (c * Complex.exp ((-1/2:ℂ)*Complex.log h)).re := by
  let k := conj c-(ρ:ℂ)*c+(ρ:ℂ)*(c*p)
  have heq : 1-(ρ:ℂ)*c^2+(ρ:ℂ)*c^2*p = c*k := by
    dsimp [k]; linear_combination -hunit
  have hre : k.re = (1-ρ)*c.re+ρ*(c*p).re := by
    simp [k,Complex.add_re,Complex.sub_re]; ring
  have hk : 0 < k.re := by rw [hre]; positivity
  exact heq.symm ▸ q16 hc hk.le (by rintro h; simp [h] at hk)
theorem q18 {c : ℂ} {ρ : ℝ} (hc : 0 < c.re) (hu : c*conj c = 1)
    (hr : ρ ≤ 1) (ht : (ρ:ℂ)*c^2 ≠ 1) :
    let h := 1-(ρ:ℂ)*c^2
    h ∈ slitPlane ∧ 0 < (c * Complex.exp ((-1/2:ℂ)*Complex.log h)).re := by
  let k := conj c-(ρ:ℂ)*c
  have heq : 1-(ρ:ℂ)*c^2 = c*k := by dsimp [k]; linear_combination -hu
  have hk : 0 ≤ k.re := by
    have hre : k.re = (1-ρ)*c.re := by simp [k,Complex.sub_re]; ring
    rw [hre]; positivity
  have hk₀ : k ≠ 0 := by
    intro h
    rw [h,mul_zero] at heq
    exact ht (sub_eq_zero.mp heq).symm
  exact heq.symm ▸ q16 hc hk hk₀

theorem q19 {t : ℂ} (ht : t ∈ slitPlane) :
    ∃ c : ℂ, 0 < c.re ∧ c*conj c = 1 ∧ (‖t‖:ℂ)*c^2 = t := by
  let c := Complex.exp ((t.arg/2:ℝ)*Complex.I)
  have him : (((t.arg/2:ℝ):ℂ)*Complex.I).im = t.arg/2 := by simp
  have hre : (((t.arg/2:ℝ):ℂ)*Complex.I).re = 0 := by simp
  have ha := (mem_slitPlane_iff_arg.mp ht).1
  have hb := Complex.neg_pi_lt_arg t
  have hd := lt_of_le_of_ne (Complex.arg_le_pi t) ha
  have hpos : 0 < c.re := by
    rw [show c.re = Real.exp 0 * Real.cos (t.arg/2) by dsimp only [c]; rw [Complex.exp_re,hre,him]]
    apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo _)
    constructor <;> linarith
  refine ⟨c,hpos,?_,?_⟩
  · rw [Complex.mul_conj',show ‖c‖ = 1 by dsimp only [c]; rw [Complex.norm_exp,hre,Real.exp_zero]]; norm_num
  · rw [show c^2 = Complex.exp (t.arg*Complex.I) by
          dsimp only [c]; rw [pow_two,←Complex.exp_add]; congr 1; push_cast; ring]
    exact Complex.norm_mul_exp_arg_mul_I t

end RadicalIteration

end

section

open Complex Metric Set Filter
open scoped Topology ComplexConjugate
namespace RadicalIteration

theorem q20 {F : ℂ → ℂ} {c d w : ℂ} (hc : 0 < c.re) (hw : 0 < w.re)
    (hfix : F c = c) (hF : ∀ v : ℂ, 0 < v.re → 0 < (F v).re ∧ DifferentiableAt ℂ F v)
    (hd : HasDerivAt F d c) (hsmall : ‖d‖ < 1) :
    Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 c) := by
  let g := (q0 c) ∘ F ∘ (q1 c)
  have hzero : q1 c 0 = c := by simp [q1]
  have hgzero : g 0 = 0 := by simp [g,hzero,hfix,q0]
  have hmap (z : ℂ) (hz : ‖z‖ < 1) : 0 < (F (q1 c z)).re ∧ DifferentiableAt ℂ F (q1 c z) :=
    hF _ (q8 hc hz)
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    exact ((q11 hc (hmap z hz').1).comp z ((hmap z hz').2.comp z (q12 hz'))).differentiableWithinAt
  have hmaps : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [hgzero]
    simpa [g] using (q4 hc (hmap z hz').1).le
  have hder : HasDerivAt g d 0 := by
    have hf := hd
    rw [←hzero] at hf
    have ho := q13 hc
    have ho' : HasDerivAt (q0 c) (1/(c+conj c)) (F (q1 c 0)) := by
      simpa [hzero,hfix] using ho
    have he : (1/(c+conj c))*(d*(c+conj c)) = d := by field_simp [q3 hc hc]
    exact he ▸ ho'.comp 0 (hf.comp 0 (q14 c))
  have horbit := q15 hg hgzero hmaps (hder.deriv.symm ▸ hsmall) (q4 hc hw)
  have hpos (n : ℕ) : 0 < (F^[n] w).re := by
    induction n with
    | zero => exact hw
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hF _ ih).1
  have heq (n : ℕ) : g^[n] (q0 c w) = q0 c (F^[n] w) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,g,Function.comp_apply,q10 hc (hpos n)]
  have hcont := (q12 (c := c) (z := 0) (by simp)).continuousAt
  have hh := hcont.tendsto.comp horbit
  simpa only [Function.comp_def,heq,q10 hc (hpos _),hzero] using hh

end RadicalIteration

end

section

namespace RadicalIteration
open OMA.S_oeis_a351510 PowerSeries

def q21 (d : ℕ) (l : List ℚ) (F : PowerSeries ℚ) : Prop :=
  ∀ k < d, l.getD k 0 = coeff k F

private theorem q22 (f : ℕ → ℚ) {k d : ℕ} (hk : k < d) :
    ((List.range d).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem q23 (d : ℕ) : q21 d (unitCoeffs d) 1 := by
  intro k hk
  rw [unitCoeffs,q22 _ hk,coeff_one]

theorem q24 {d : ℕ} {l m : List ℚ} {F G : PowerSeries ℚ}
    (hl : q21 d l F) (hm : q21 d m G) :
    q21 d (mulCoeffs d l m) (F*G) := by
  intro k hk
  rw [mulCoeffs,q22 _ hk,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i F * coeff j G)]
  apply Finset.sum_congr rfl
  intro i hi
  have : i < k+1 := Finset.mem_range.mp hi
  rw [hl i (by omega),hm (k-i) (by omega)]

def q25 (j : ℕ) : ℚ := (-1 : ℚ)^j * (Nat.choose (2*j) j : ℚ)/4^j

noncomputable def q26 (F : PowerSeries ℚ) (m : ℕ) :=
  ∑ j ∈ Finset.range m, C (q25 j) * F^j

private def q27 (d : ℕ) (h : List ℚ) (s : List ℚ × List ℚ) (j : ℕ) :=
  ((List.range d).map (fun k => s.1.getD k 0 + q25 j * s.2.getD k 0),
   mulCoeffs d s.2 h)

private theorem q28 {d : ℕ} {h : List ℚ} {F : PowerSeries ℚ}
    (hh : q21 d h F) (m : ℕ) :
    let s := (List.range m).foldl (q27 d h) (List.replicate d 0, unitCoeffs d)
    q21 d s.1 (q26 F m) ∧ q21 d s.2 (F^m) := by
  induction m with
  | zero =>
    constructor
    · intro k hk
      simp [q26,List.getD_eq_getElem?_getD,hk]
    · simpa using q23 d
  | succ m ih =>
    obtain ⟨hs,hp⟩ := ih
    rw [List.range_succ,List.foldl_append]
    constructor
    · intro k hk
      dsimp only [List.foldl,q27]
      rw [q22 _ hk,hs k hk,hp k hk]
      simp only [q26,Finset.sum_range_succ,map_add,coeff_C_mul]
    · simpa only [List.foldl,q27,pow_succ] using q24 hp hh

theorem q29 {d : ℕ} {h : List ℚ} {F : PowerSeries ℚ}
    (hh : q21 d h F) : q21 d (reciprocalSqrt d h) (q26 F d) :=
  (q28 hh d).1

noncomputable def q30 (G : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff n (q26 (X*G) (n+1))

theorem q31 (G : PowerSeries ℚ) (k d : ℕ) (hd : k < d) :
    coeff k (q26 (X*G) d) = coeff k (q30 G) := by
  rw [q30,coeff_mk]
  induction d,hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    rw [q26,Finset.sum_range_succ,map_add,coeff_C_mul,mul_pow,coeff_X_pow_mul',
      if_neg (by omega),mul_zero,add_zero]
    exact ih

noncomputable def q32 : ℕ → PowerSeries ℚ
  | 0 => q30 (-4)
  | m+1 => q30 (4*(q32 m - 1))

theorem q33 (d m : ℕ) : q21 d (stage d m) (q32 m) := by
  induction m with
  | zero =>
    have h : q21 d ((List.range d).map fun k => if k = 1 then -4 else 0) (X*(-4)) := by
      intro k hk
      rw [q22 _ hk]
      rw [show X*(-4 : PowerSeries ℚ) = C (-4:ℚ) * X^1 by
        rw [map_neg,map_ofNat,pow_one,mul_comm], coeff_C_mul_X_pow]
    intro k hk
    exact (q29 h k hk).trans (q31 _ _ _ hk)
  | succ m ih =>
    let G := 4*(q32 m-1)
    have h : q21 d ((List.range d).map (fun k =>
        if k = 0 then 0 else 4*((stage d m).getD (k-1) 0 - if k=1 then 1 else 0))) (X*G) := by
      intro k hk
      rw [q22 _ hk]
      cases k with
      | zero => simp [coeff_zero_eq_constantCoeff_apply]
      | succ k =>
        rw [show X*G = X^1*G by simp,coeff_X_pow_mul']
        simp only [Nat.succ_ne_zero, if_false,Nat.succ_sub_one, Nat.succ_le_succ_iff,
          Nat.zero_le, if_true]
        rw [ih k (by omega)]
        change _ = coeff k (4*(q32 m-1))
        rw [show (4:PowerSeries ℚ) = C (4:ℚ) by rw [map_ofNat],coeff_C_mul,map_sub,coeff_one]
        simp
    intro k hk
    exact (q29 h k hk).trans (q31 _ _ _ hk)

theorem q34 (n : ℕ) :
    a n = -coeff (2*n+1) (q32 n) / (-2:ℚ)^(n+1) := by
  rw [a,q33 (2*n+2) n (2*n+1) (by omega)]

end RadicalIteration

end

section

namespace RadicalIteration
open PowerSeries

theorem q35 (n : ℕ) : q25 n = Ring.choose (-1/2:ℚ) n := by
  induction n with
  | zero => simp [q25]
  | succ n ih =>
    have hc : ((n:ℚ)+1)*(Nat.centralBinom (n+1):ℚ) =
        2*(2*n+1)*(Nat.centralBinom n:ℚ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hw : ((n:ℚ)+1)*q25 (n+1) = (-1/2-n)*q25 n := by
      unfold q25
      change ((n:ℚ)+1)*((-1:ℚ)^(n+1)*(Nat.centralBinom (n+1):ℚ)/4^(n+1)) =
        (-1/2-n)*((-1:ℚ)^n*(Nat.centralBinom n:ℚ)/4^n)
      rw [pow_succ,pow_succ (4:ℚ)]
      field_simp
      linear_combination -2*hc
    have hq : ((n:ℚ)+1)*Ring.choose (-1/2:ℚ) (n+1) =
        (-1/2-n)*Ring.choose (-1/2:ℚ) n := by
      simp only [Ring.choose_eq_smul,smul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        descPochhammer_succ_right,Polynomial.smeval_mul]
      simp [Polynomial.smeval_natCast,Polynomial.smeval_sub]
      <;> field_simp <;> ring
    rw [ih] at hw
    exact mul_left_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0) (hw.trans hq.symm)

private theorem q36 (G : PowerSeries ℚ) : HasSubst (X*G) :=
  HasSubst.of_constantCoeff_zero' (by simp)

theorem q37 (G : PowerSeries ℚ) :
    q30 G = subst (X*G) (PowerSeries.binomialSeries ℚ (-1/2:ℚ)) := by
  ext k
  rw [q30,coeff_mk,q26,map_sum,coeff_subst' (q36 G)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k+1)) ?_]
  · apply Finset.sum_congr rfl
    intro j _
    simp [coeff_C_mul,q35,smul_eq_mul]
  · intro j hj
    by_contra! h
    have h' : k < j := by simpa using h
    apply hj
    simp [mul_pow,coeff_X_pow_mul',Nat.not_le.mpr h']

theorem q38 (G : PowerSeries ℚ) :
    (1 + X*G)*(q30 G)^2 = 1 := by
  let B := PowerSeries.binomialSeries ℚ (R := ℚ)
  have hone : B 1 = 1+X := by simpa [B] using PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1
  have hid : B 1 * (B (-1/2))^2 = 1 := by
    rw [pow_two,show B (-1/2)*B (-1/2) = B ((-1/2)+(-1/2)) from
      (PowerSeries.binomialSeries_add ..).symm]
    dsimp [B]
    rw [← PowerSeries.binomialSeries_add]; norm_num
  rw [hone] at hid
  have h := congrArg (substAlgHom (R := ℚ) (q36 G)) hid
  simp only [map_mul,map_add,map_pow,map_one,substAlgHom_X] at h
  simpa only [q37,B,coe_substAlgHom] using h

end RadicalIteration

end

section

namespace RadicalIteration
open PowerSeries Filter
open scoped Topology

noncomputable def q39 (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => iteratedDeriv k f 0 / (k.factorial:ℂ)

theorem q40 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    q39 f = q39 g := by
  ext k
  simp [q39,h.iteratedDeriv_eq k]

theorem q41 (c : ℂ) : q39 (fun _ => c) = C c := by
  ext k
  cases k <;> simp [q39,iteratedDeriv_const,coeff_C]

theorem q42 : q39 (fun z => z) = X := by
  ext k
  simp only [q39,coeff_mk,iteratedDeriv_fun_id_zero,coeff_X]
  by_cases h : k = 1 <;> simp [h]

theorem q43 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    q39 (f+g) = q39 f + q39 g := by
  ext k
  simp [q39,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

theorem q44 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    q39 (f*g) = q39 f * q39 g := by
  ext k
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (q39 f) * coeff j (q39 g))]
  simp only [q39,coeff_mk,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := by simpa using hi
  have h : (k.choose i:ℂ)*i.factorial*(k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hn (v : ℕ) : (v.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
  field_simp [hn]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (k-i) g 0)*h

end RadicalIteration

end

section

namespace RadicalIteration
open PowerSeries Filter
open scoped Topology

noncomputable def q45 (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp ((-1/2:ℂ)*Complex.log (h z))

theorem q46 {h : ℂ → ℂ} (h₀ : h 0 = 1) : q45 h 0 = 1 := by
  simp [q45,h₀]

theorem q47 {h : ℂ → ℂ} (ha : AnalyticAt ℂ h 0) (h₀ : h 0 = 1) :
    AnalyticAt ℂ (q45 h) 0 := by
  exact (analyticAt_const.mul (ha.clog (by simp [h₀]))).cexp

theorem q48 {h : ℂ → ℂ} {z : ℂ} (hz : h z ≠ 0) :
    h z * (q45 h z)^2 = 1 := by
  rw [q45,pow_two,←Complex.exp_add,show (-1/2:ℂ)*Complex.log (h z)+
      (-1/2)*Complex.log (h z) = -Complex.log (h z) by ring,Complex.exp_neg,
      Complex.exp_log hz,mul_inv_cancel₀ hz]

theorem q49 {h : ℂ → ℂ} (ha : AnalyticAt ℂ h 0) (h₀ : h 0 = 1)
    (P : PowerSeries ℂ) (hp : constantCoeff P = 1) (heq : q39 h * P^2 = 1) :
    q39 (q45 h) = P := by
  let f := q45 h
  have hf : AnalyticAt ℂ f 0 := q47 ha h₀
  have hh : (h*(f*f)) =ᶠ[𝓝 0] (fun _ => (1:ℂ)) := by
    filter_upwards [ha.continuousAt.eventually_ne (by simpa [h₀] : h 0 ≠ 0)] with z hz
    change h z * (q45 h z * q45 h z) = 1
    simpa only [pow_two] using q48 hz
  have ht := q40 hh
  rw [q44 ha (hf.mul hf),q44 hf hf,q41,map_one,←pow_two] at ht
  have hn : q39 h ≠ 0 := by intro hz; simp [hz] at heq
  have hs := mul_left_cancel₀ hn (ht.trans heq.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e | e
  · exact e
  · have hh' := congrArg (coeff 0) e
    simp [q39,f,q46 h₀,coeff_zero_eq_constantCoeff_apply,hp] at hh'
    norm_num at hh'

end RadicalIteration

end

section

namespace RadicalIteration
open PowerSeries

/-- A perturbation starting at degree r+1 agrees with the linear term of the
    binomial series through degree 2r+1. -/
theorem q50 (G : PowerSeries ℚ) (r k : ℕ) (hk : k < 2*(r+1)) :
    coeff k (q30 (X^r*G)) = coeff k (1 + C (-1/2:ℚ)*(X^(r+1)*G)) := by
  rw [←q31 _ k (k+2) (by omega),q26,map_sum]
  have hX : X*(X^r*G) = X^(r+1)*G := by rw [pow_succ]; ring
  rw [hX]
  let term (j : ℕ) := coeff k (C (q25 j)*(X^(r+1)*G)^j)
  change (∑ j ∈ Finset.range (k+2),term j) = _
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  have z (j : ℕ) : term (j+1+1) = 0 := by
    have h : k < (r+1)*(j+1+1) := by nlinarith [Nat.zero_le (r*j)]
    simp [term,coeff_C_mul,mul_pow,←pow_mul,coeff_X_pow_mul',Nat.not_le.mpr h]
  simp only [z,Finset.sum_const_zero,zero_add,term,zero_add,add_zero,pow_zero,pow_one,mul_one]
  rw [map_add]
  norm_num [q25, Nat.choose] <;> ring

theorem q51 (m : ℕ) : (X : PowerSeries ℚ)^(m+1) ∣ q32 m - 1 := by
  induction m with
  | zero =>
    apply X_pow_dvd_iff.mpr
    intro k hk
    have : k = 0 := by omega
    subst k
    have h := q50 (-4) 0 0 (by decide)
    simp [q32,coeff_zero_eq_constantCoeff_apply] at h ⊢
    exact sub_eq_zero.mpr h
  | succ m ih =>
    obtain ⟨G,hG⟩ := ih
    apply X_pow_dvd_iff.mpr
    intro k hk
    have h := q50 (4*G) (m+1) k (by omega)
    rw [map_sub,q32,hG,show 4*(X^(m+1)*G) = X^(m+1)*(4*G) by ring,h,
      map_add,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega)]
    ring

theorem q52 (m k : ℕ) (hk : k+1 < 2*(m+2)) :
    coeff (k+1) (q32 (m+1)) = -2*coeff k (q32 m-1) := by
  obtain ⟨G,hG⟩ := q51 m
  have h := q50 (4*G) (m+1) (k+1) hk
  rw [q32,hG,show 4*(X^(m+1)*G) = X^(m+1)*(4*G) by ring,h,map_add,
    coeff_one,if_neg (by omega),zero_add]
  have hr : C (-1/2:ℚ)*(X^(m+1+1)*(4*G)) = X*(C (-2:ℚ)*(X^(m+1)*G)) := by
    have hc : C (-1/2:ℚ)*(4 : PowerSeries ℚ) = C (-2:ℚ) := by
      rw [←map_ofNat (C : ℚ →+* PowerSeries ℚ) 4, ←map_mul]; norm_num
    rw [pow_succ X (m+1),←hc]; ring
  rw [hr,show X*(C (-2:ℚ)*(X^(m+1)*G)) = (C (-2:ℚ)*(X^(m+1)*G))*X^1 by simp [mul_comm],
    coeff_mul_X_pow,coeff_C_mul]

theorem q53 (n m : ℕ) (hn : n ≤ m) :
    OMA.S_oeis_a351510.a n = -coeff (m+n+1) (q32 m) / (-2:ℚ)^(m+1) := by
  induction m,hn using Nat.le_induction with
  | base => simpa [two_mul] using q34 n
  | succ m hm ih =>
    rw [ih,show m+1+n+1 = (m+n+1)+1 by omega,
      q52 m (m+n+1) (by omega),map_sub,coeff_one,if_neg (by omega),sub_zero,
      pow_succ (-2:ℚ) (m+1)]
    field_simp <;> ring

end RadicalIteration

end

section

namespace RadicalIteration
open PowerSeries

noncomputable def q54 : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ)

noncomputable def q55 (g : ℂ → ℂ) := (fun _ => (1:ℂ)) + (fun z => z)*g

theorem q56 {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) : AnalyticAt ℂ (q55 g) 0 :=
  analyticAt_const.add (analyticAt_id.mul hg)

theorem q57 (g : ℂ → ℂ) : q55 g 0 = 1 := by simp [q55]

theorem q58 {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {G : PowerSeries ℚ}
    (hG : q39 g = q54 G) :
    q39 (q45 (q55 g)) = q54 (q30 G) := by
  apply q49 (q56 hg) (q57 _)
  · have h := q50 G 0 0 (by decide)
    rw [←coeff_zero_eq_constantCoeff_apply,q54,coeff_map]
    simpa [q54,coeff_zero_eq_constantCoeff_apply] using congrArg (algebraMap ℚ ℂ) h
  · have hi : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 := analyticAt_const
    rw [q55,q43 hc (hi.mul hg),q44 hi hg,q41,map_one,q42,hG]
    have h := congrArg q54 (q38 G)
    simpa [q54] using h

noncomputable def q59 : ℕ → ℂ → ℂ
  | 0 => q45 (q55 (fun _ => -4))
  | m+1 => q45 (q55 ((fun _ => 4)*((q59 m)+(fun _ => -1))))

theorem q60 (m : ℕ) : AnalyticAt ℂ (q59 m) 0 ∧
    q39 (q59 m) = q54 (q32 m) := by
  induction m with
  | zero =>
    constructor
    · exact q47 (q56 analyticAt_const) (q57 _)
    · apply q58 analyticAt_const
      rw [q41]
      simp only [map_neg,map_ofNat]
  | succ m ih =>
    have ha := (analyticAt_const (v := (4:ℂ))).mul
      (ih.1.add (analyticAt_const (v := (-1:ℂ))))
    constructor
    · exact q47 (q56 ha) (q57 _)
    · apply q58 ha
      rw [q44 analyticAt_const (ih.1.add analyticAt_const),
        q43 ih.1 analyticAt_const,q41,q41,ih.2]
      simp [map_ofNat,sub_eq_add_neg]

/-- Every sufficiently deep analytic iterate already gives the required diagonal entry. -/
theorem q61 (n m : ℕ) (hn : n ≤ m) :
    (OMA.S_oeis_a351510.a n : ℂ) =
    -iteratedDeriv (m+n+1) (q59 m) 0 / ((m+n+1).factorial : ℂ) / (-2:ℂ)^(m+1) := by
  have h := congrArg (coeff (m+n+1)) (q60 m).2
  simp only [q39,coeff_mk,q54,coeff_map] at h
  rw [neg_div, h]
  simpa only [map_div₀,map_neg,map_pow,map_ofNat,eq_ratCast] using
    congrArg (algebraMap ℚ ℂ) (q53 n m hn)

end RadicalIteration

end

section

open Complex Filter
open scoped Topology ComplexConjugate
namespace RadicalIteration

noncomputable def q62 (ρ : ℝ) (c w : ℂ) :=
  c*Complex.exp ((-1/2:ℂ)*Complex.log (1-(ρ:ℂ)*c^2+(ρ:ℂ)*c*w))

theorem q63 {ρ : ℝ} {c w : ℂ} (hc : 0 < c.re) (hu : c*conj c = 1)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hw : 0 < w.re) :
    Tendsto (fun n : ℕ => (q62 ρ c)^[n] w) atTop (𝓝 c) := by
  have hc₀ : c ≠ 0 := by rintro rfl; simp at hc
  let h := fun x : ℂ => 1-(ρ:ℂ)*c^2+(ρ:ℂ)*c*x
  have hder (x : ℂ) : HasDerivAt h ((ρ:ℂ)*c) x := by
    simpa [h] using (((hasDerivAt_id x).const_mul ((ρ:ℂ)*c)).const_add (1-(ρ:ℂ)*c^2))
  have hin (v : ℂ) (hv : 0 < v.re) : h v ∈ slitPlane ∧ 0 < (q62 ρ c v).re := by
    have hp : 0 < (c*(v/c)).re := by rw [show c*(v/c) = v by field_simp]; exact hv
    have eqv : (ρ:ℂ)*c^2*(v/c) = (ρ:ℂ)*c*v := by field_simp
    simpa only [h,q62,eqv] using q17 hc hu hr hr' hp
  have hbase : h c = 1 := by dsimp [h]; ring
  have hd (v : ℂ) (hv : 0 < v.re) : HasDerivAt (q62 ρ c)
      (c*(Complex.exp ((-1/2:ℂ)*Complex.log (h v))*((-1/2:ℂ)*((h v)⁻¹*((ρ:ℂ)*c))))) v := by
    have hlog := (Complex.hasDerivAt_log (hin v hv).1).comp v (hder v)
    exact ((hlog.const_mul (-1/2:ℂ)).cexp).const_mul c
  have hcn : ‖c‖ = 1 := by
    have hh := congrArg norm hu
    simp at hh
    nlinarith [norm_nonneg c]
  apply q20 hc hw (d := -((ρ:ℂ)*c^2)/2)
  · change c*Complex.exp ((-1/2:ℂ)*Complex.log (h c)) = c
    simp [hbase]
  · intro v hv; exact ⟨(hin v hv).2,(hd v hv).differentiableAt⟩
  · convert hd c hc using 1
    rw [hbase]; simp; ring
  · simp [norm_div,norm_mul,norm_pow,hcn,abs_of_pos hr]; linarith

end RadicalIteration

end

section

open Complex Filter
open scoped Topology
namespace RadicalIteration

noncomputable def q64 (t p : ℂ) :=
  Complex.exp ((-1/2:ℂ)*Complex.log (1-t+t*p))

theorem q65 (t : ℂ) (m : ℕ) :
    q59 m (t/4) = (q64 t)^[m+1] 0 := by
  induction m with
  | zero =>
    change Complex.exp ((-1/2:ℂ)*Complex.log (1+(t/4)*(-4))) =
      Complex.exp ((-1/2:ℂ)*Complex.log (1-t+t*0))
    rw [show 1+(t/4)*(-4) = 1-t+t*0 by ring]
  | succ m ih =>
    rw [Function.iterate_succ_apply',←ih]
    change Complex.exp ((-1/2:ℂ)*Complex.log (1+(t/4)*(4*(q59 m (t/4)+(-1))))) =
      Complex.exp ((-1/2:ℂ)*Complex.log (1-t+t*q59 m (t/4)))
    rw [show 1+(t/4)*(4*(q59 m (t/4)+(-1))) = 1-t+t*q59 m (t/4) by ring]

theorem q66 {r x : ℝ} (hr : 0 ≤ r) (hx : x ≤ 1) :
    q64 (-(r:ℂ)) (x:ℂ) = ((Real.sqrt (1+r*(1-x)))⁻¹ : ℝ) := by
  let a := 1+r*(1-x)
  have ha : 0 < a := by dsimp [a]; nlinarith [mul_nonneg hr (sub_nonneg.mpr hx)]
  rw [q64,show 1-(-(r:ℂ))+(-(r:ℂ))*(x:ℂ) = (a:ℂ) by dsimp [a]; push_cast; ring,
      ←Complex.ofReal_log ha.le]
  change _ = (((Real.sqrt a)⁻¹ : ℝ) : ℂ)
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ha,←Real.exp_neg,Complex.ofReal_exp]
  congr 1; push_cast; ring

theorem q67 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    ∃ x : ℝ, (q64 (-(r:ℂ)))^[n] 0 = (x:ℂ) ∧
      x ≤ 1 ∧ 1-x ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => exact ⟨0,by simp,by norm_num,by norm_num⟩
  | succ n ih =>
    obtain ⟨x,he,hx,hb⟩ := ih
    let a := 1+r*(1-x)
    let s := Real.sqrt a
    have ha : 1 ≤ a := by dsimp [a]; linarith [mul_nonneg hr (sub_nonneg.mpr hx)]
    have hs : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt ha
    have hs₀ : 0 < s := by linarith
    have hs₂ : s^2 = a := Real.sq_sqrt (by linarith)
    refine ⟨s⁻¹,?_,(inv_le_one₀ hs₀).mpr hs,?_⟩
    · rw [Function.iterate_succ_apply',he,q66 hr hx]
    · have hsq : 2*(s-1) ≤ r*(1-x) := by
        change s^2 = 1+r*(1-x) at hs₂
        nlinarith [sq_nonneg (s-1)]
      have hi : 1-s⁻¹ ≤ s-1 := by
        rw [show 1-s⁻¹ = (s-1)/s by field_simp,div_le_iff₀ hs₀]
        nlinarith [sq_nonneg (s-1)]
      have hrx : r*(1-x) ≤ 1-x := by
        simpa using mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr hx)
      rw [pow_succ]; linarith

end RadicalIteration

end

section

open Complex Filter
open scoped Topology ComplexConjugate
namespace RadicalIteration

theorem q68 {t : ℂ} (ht : ‖t‖ ≤ 1) (hone : t ≠ 1) :
    Tendsto (fun n : ℕ => (q64 t)^[n] 0) atTop (𝓝 1) ∧
    ∀ n : ℕ, 1-t+t*((q64 t)^[n] 0) ∈ slitPlane := by
  by_cases hcut : t ∈ slitPlane
  · obtain ⟨c,hc,hu,he⟩ := q19 hcut
    have hc₀ : c ≠ 0 := by rintro rfl; simp at hc
    have hr := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hcut)
    have hs := q18 hc hu ht (by rwa [he])
    rw [he] at hs
    let F := q64 t
    have first : 0 < (c * F 0).re := by simpa [F,q64] using hs.2
    have hmul (p : ℂ) : q62 ‖t‖ c (c*p) = c*F p := by
      dsimp [q62,F,q64]
      rw [show (‖t‖:ℂ)*c*(c*p) = ((‖t‖:ℂ)*c^2)*p by ring,he]
    have heq (n : ℕ) : (q62 ‖t‖ c)^[n] (c*F 0) = c * F^[n+1] 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply',ih,hmul,Function.iterate_succ_apply' F (n+1)]
    have hpos (n : ℕ) : 0 < (c * F^[n+1] 0).re := by
      induction n with
      | zero => exact first
      | succ n ih =>
        have h := q17 hc hu hr ht ih
        rw [he] at h
        rw [Function.iterate_succ_apply' F (n+1)]
        exact h.2
    constructor
    · have hv := (q63 hc hu hr ht first).const_mul c⁻¹
      have htend : Tendsto (fun n : ℕ => F^[n+1] 0) atTop (𝓝 1) := by
        simpa only [heq,←mul_assoc,inv_mul_cancel₀ hc₀,one_mul] using hv
      exact (Filter.tendsto_add_atTop_iff_nat 1).mp htend
    · intro n; cases n with
      | zero => simpa using hs.1
      | succ n =>
        have h := q17 hc hu hr ht (hpos n)
        rw [he] at h
        exact h.1
  · have hcut' := mt Complex.mem_slitPlane_iff.mpr hcut
    push_neg at hcut'
    obtain ⟨hre,him⟩ := hcut'
    let r := -t.re
    have hr : 0 ≤ r := neg_nonneg.mpr hre
    have teq : t = -(r:ℂ) := by apply Complex.ext <;> simp [r,him]
    have hr' : r ≤ 1 := by simpa [teq,abs_of_nonneg hr] using ht
    rw [teq]
    constructor
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      obtain ⟨x,hx,hx₁,hx₂⟩ := q67 hr hr' n
      rw [hx,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hx₁)]
      linarith
    · intro n
      obtain ⟨x,hx,hx₁,_⟩ := q67 hr hr' n
      rw [hx,show 1-(-(r:ℂ))+(-(r:ℂ))*(x:ℂ) = ((1+r*(1-x):ℝ):ℂ) by push_cast; ring]
      apply Complex.ofReal_mem_slitPlane.mpr
      nlinarith [mul_nonneg hr (sub_nonneg.mpr hx₁)]

theorem q69 {t : ℂ} (ht : ‖t‖ ≤ 1) (hone : t ≠ 1) (n : ℕ) :
    AnalyticAt ℂ (fun v : ℂ => (q64 v)^[n] 0) t := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply',q64]
    exact (analyticAt_const.mul (((analyticAt_const.sub analyticAt_id).add
      (analyticAt_id.mul ih)).clog ((q68 ht hone).2 n))).cexp

end RadicalIteration

end

section

open Complex Metric
open scoped Real
namespace RadicalIteration

theorem q70 (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun x => f (c*x)) = fun x => c^n*iteratedDeriv n f (c*x) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ,ih,deriv_const_mul_field,deriv_comp_mul_left,iteratedDeriv_succ,pow_succ]
    simp [smul_eq_mul,mul_assoc]

noncomputable def q71 (m : ℕ) (t : ℂ) := 1-q59 m (t/4)

theorem q72 (m n : ℕ) (hm : n ≤ m) :
    iteratedDeriv (m+n+1) (q71 m) 0 / ((m+n+1).factorial:ℂ) / (-1/2:ℂ)^(m+1) =
      (OMA.S_oeis_a351510.a n:ℂ)/4^n := by
  have hscale : (fun t : ℂ => q59 m (t/4)) = fun t => q59 m ((1/4:ℂ)*t) :=
    funext fun t => by congr 1; ring
  have h := q61 n m hm
  unfold q71
  rw [iteratedDeriv_const_sub (f := fun z => q59 m (z/4)) (by omega),
      iteratedDeriv_neg,hscale,q70,h]
  simp only [mul_zero]
  let X := iteratedDeriv (m+n+1) (q59 m) 0
  let Y : ℂ := (m+n+1).factorial
  change -((1/4:ℂ)^(m+n+1)*X)/Y/(-1/2)^(m+1) = -X/Y/(-2)^(m+1)/4^n
  have hratio : (1/4:ℂ)^(m+n+1)/(-1/2)^(m+1) = (1/4:ℂ)^n*(1/(-2:ℂ))^(m+1) := by
    rw [show m+n+1=n+(m+1) by omega,pow_add,mul_div_assoc,←div_pow]
    norm_num
  calc
    _ = -X/Y*((1/4:ℂ)^(m+n+1)/(-1/2)^(m+1)) := by ring
    _ = _ := by rw [hratio,one_div_pow,one_div_pow]; ring

theorem q73 {t : ℂ} (ht : ‖t‖ < 1) (m : ℕ) : AnalyticAt ℂ (q71 m) t := by
  have heq : q71 m = fun z => 1-(q64 z)^[m+1] 0 := funext (fun z => by rw [q71,q65])
  rw [heq]
  exact analyticAt_const.sub (q69 ht.le (by rintro rfl; simp at ht) _)

theorem q74 {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m n : ℕ) (hm : n ≤ m) :
    (∮ z in C(0,r), (1/z^(n+1))*(q71 m z/(-z/2)^(m+1))) =
      (2*(Real.pi:ℂ)*Complex.I)*((OMA.S_oeis_a351510.a n:ℂ)/4^n) := by
  let k := m+n+1
  have hd : DifferentiableOn ℂ (q71 m) (closedBall 0 r) := by
    intro z hz
    exact (q73 ((show ‖z‖ ≤ r by simpa using hz).trans_lt hr') m).differentiableAt.differentiableWithinAt
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr k
  simp only [sub_zero,smul_eq_mul] at hc
  have heq (z : ℂ) : (1/z^(n+1))*(q71 m z/(-z/2)^(m+1)) =
      (1/(-1/2:ℂ)^(m+1))*((1/z^(k+1))*q71 m z) := by
    rw [show -z/2 = (-1/2:ℂ)*z by ring,mul_pow,
      show k+1 = (n+1)+(m+1) by dsimp [k]; omega,pow_add]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  simp_rw [heq]
  rw [circleIntegral.integral_const_mul,hc,←q72 m n hm]
  dsimp only [k]; ring

end RadicalIteration

end

section

open Complex Metric Set
open scoped Real
namespace RadicalIteration

noncomputable def q75 (f : ℂ → ℂ) (n : ℕ) (r : ℝ) :=
  ∮ z in C(0,r), (1/z^(n+1))*f z

theorem q76 {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hf : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → DifferentiableAt ℂ f z) (n : ℕ) :
    q75 f n R = q75 f n r := by
  let g := fun z : ℂ => z⁻¹^n*f z
  have hdiff {z : ℂ} (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ R) : DifferentiableAt ℂ g z :=
    (((differentiableAt_id.inv (norm_pos_iff.mp (hr.trans_le hz))).pow n).mul (hf z hz hz'))
  have hc : ContinuousOn g (closedBall 0 R \ ball 0 r) := by
    intro z hz
    exact (hdiff (by simpa using hz.2) (by simpa using hz.1)).continuousAt.continuousWithinAt
  have h := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hR (s := ∅) countable_empty hc (by
      intro z hz
      apply hdiff
      · exact (show r < ‖z‖ by simpa using hz.1.2).le
      · exact (show ‖z‖ < R by simpa using hz.1.1).le)
  have heq : (fun z : ℂ => (z-0)⁻¹ • g z) = fun z => (1/z^(n+1))*f z := by
    funext z
    simp only [g,sub_zero,smul_eq_mul,pow_succ,one_div,mul_inv_rev,inv_pow]
    ring
  rw [heq] at h
  exact h

theorem q77 {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    q75 (fun z => Complex.log (1-z)) (n+1) r =
      -(2*(Real.pi:ℂ)*I)/(n+1:ℂ) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.log (1-z)) (closedBall 0 r) := by
    intro z hz
    apply ((differentiableAt_id.const_sub (1:ℂ)).clog _).differentiableWithinAt
    have hn : ‖z‖ < 1 := (show ‖z‖ ≤ r by simpa using hz).trans_lt hr'
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -z) (by simpa)
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr (n+1)
  simp only [sub_zero,smul_eq_mul] at hc
  change (∮ z in C(0,r), _) = _
  rw [hc,iteratedDeriv_comp_const_sub]
  simp only [sub_zero,iteratedDeriv_succ_log Complex.one_mem_slitPlane,one_zpow,
    mul_one,smul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn : (-1:ℂ)^(n+1)*(-1)^n = -1 := by
    rw [pow_succ',mul_assoc,←mul_pow]; norm_num
  rw [←mul_assoc ((-1:ℂ)^(n+1)) ((-1:ℂ)^n),hn]
  have hfac : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hfac] <;> ring

end RadicalIteration

end

section

open Complex Real Filter MeasureTheory Set
open scoped Topology FourierTransform
namespace RadicalIteration

noncomputable def q78 (n : ℕ) (θ : ℝ) := Complex.exp (((-(n:ℝ)*θ:ℝ):ℂ)*Complex.I)

theorem q79 (f : ℝ → ℂ) :
    Tendsto (fun n : ℕ => ∫ θ in -π..π, q78 n θ*f θ) atTop (𝓝 0) := by
  let s := Ioc (-π) π
  let g := s.indicator f
  have hπ : 0 < 2*π := by positivity
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)/(2*π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hπ
  have h := (Real.zero_at_infty_fourier g).comp (hnat.mono_right atTop_le_cocompact)
  apply h.congr
  intro n
  change 𝓕 g ((n:ℝ)/(2*π)) = _
  rw [Real.fourier_real_eq_integral_exp_smul,intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  change _ = ∫ θ in s, q78 n θ*f θ
  rw [←MeasureTheory.integral_indicator (show MeasurableSet s from measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards with θ
  by_cases hθ : θ ∈ s
  · simp only [g,indicator_of_mem hθ,smul_eq_mul,q78]
    rw [show -2*π*θ*((n:ℝ)/(2*π)) = -(n:ℝ)*θ by field_simp]
  · simp [g,hθ]

end RadicalIteration

end

section

open Complex Real Filter
open scoped Topology
namespace RadicalIteration

noncomputable def q80 (f : ℂ → ℂ) (n : ℕ) (r : ℝ) :=
  ∫ θ in -π..π, q78 n θ*f (circleMap 0 r θ)

theorem q81 (n : ℕ) (θ : ℝ) : q78 n θ = (Complex.exp ((θ:ℂ)*I)^n)⁻¹ := by
  rw [←Complex.exp_nat_mul,←Complex.exp_neg]
  unfold q78; congr 1; push_cast; ring

theorem q82 (f : ℂ → ℂ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (r:ℂ)^n * q75 f n r = I*q80 f n r := by
  let p := circleMap 0 r
  let H := fun z : ℂ => (r:ℂ)^n*((z*I)*((1/z^(n+1))*f z))
  have heq (θ : ℝ) : H (p θ) = I*(q78 n θ*f (p θ)) := by
    let u := Complex.exp ((θ:ℂ)*I)
    have hp : p θ = (r:ℂ)*u := by simp [p,circleMap,u]
    have hu : u ≠ 0 := Complex.exp_ne_zero _
    have hr₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp only [H]; rw [q81]
    change (r:ℂ)^n*(p θ*I*(1/p θ^(n+1)*f (p θ))) = I*((u^n)⁻¹*f (p θ))
    rw [hp,pow_succ,mul_pow]; field_simp [hr₀,hu] <;> ring
  have hperiod := ((periodic_circleMap 0 r).comp H).intervalIntegral_add_eq 0 (-π)
  simp only [zero_add,show -π+2*π=π by ring,Function.comp_apply] at hperiod
  unfold q75 circleIntegral q80
  simp only [deriv_circleMap,smul_eq_mul]
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  change (∫ θ in 0..2*π,H (p θ)) = _
  rw [hperiod]; exact intervalIntegral.integral_congr (fun θ _ => heq θ)

noncomputable def q83 (k : ℕ) : ℝ := 1-(1/2)*(1/((k:ℝ)+1))

theorem q84 (k : ℕ) : 1/2 ≤ q83 k ∧ q83 k < 1 := by
  have hk : (1:ℝ) ≤ k+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hk
  have hp : 0 < 1/((k:ℝ)+1) := by positivity
  dsimp [q83]; constructor <;> linarith

theorem q85 : Tendsto q83 atTop (𝓝 1) := by
  unfold q83
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2:ℝ))

end RadicalIteration

end

section

namespace RadicalIteration
open Filter
open scoped Topology

/-- The normalized iterates have summable successive differences once the squared
    contraction is smaller than the linear multiplier. -/
theorem q86 (u : ℕ → ℂ) {l : ℂ} (hl : l ≠ 0)
    {q U D : ℝ} (hq : 0 ≤ q) (hU : 0 ≤ U) (hD : 0 ≤ D) (hr : q^2 < ‖l‖)
    (hu : ∀ n, ‖u n‖ ≤ U*q^n)
    (he : ∀ n, ‖u (n+1)-l*u n‖ ≤ D*‖u n‖^2) :
    ∃ L : ℂ, Tendsto (fun n => u n/l^n) atTop (𝓝 L) ∧
      ‖L-u 0‖ ≤ (D*U^2/‖l‖)/(1-q^2/‖l‖) := by
  let v (n : ℕ) := u n/l^n
  let d (n : ℕ) := v (n+1)-v n
  let r := q^2/‖l‖
  let K := D*U^2/‖l‖
  have hl' := norm_pos_iff.mpr hl
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hl').mpr hr
  have hb (n : ℕ) : ‖d n‖ ≤ K*r^n := by
    have hed : d n = (u (n+1)-l*u n)/l^(n+1) := by
      dsimp [d,v]; rw [pow_succ]; field_simp
    rw [hed,norm_div,norm_pow]
    have hsq := mul_self_le_mul_self (norm_nonneg _) (hu n)
    have hstep : ‖u (n+1)-l*u n‖ ≤ D*(U*q^n)^2 := by
      apply (he n).trans
      apply mul_le_mul_of_nonneg_left _ hD
      simpa only [sq] using hsq
    apply (div_le_div_of_nonneg_right hstep (by positivity)).trans_eq
    dsimp [K,r]; rw [div_pow,pow_succ ‖l‖,mul_pow,← pow_mul,← pow_mul q]
    rw [Nat.mul_comm n 2]; ring
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left K
  have hd : Summable d := .of_norm_bounded hg hb
  let L := u 0 + ∑' n, d n
  refine ⟨L,?_,?_⟩
  · have h := (tendsto_const_nhds (x := u 0)).add hd.hasSum.tendsto_sum_nat
    apply h.congr
    intro n
    change u 0 + ∑ i ∈ Finset.range n, (v (i+1)-v i) = v n
    rw [Finset.sum_range_sub]; simp [v]
  · dsimp [L]
    rw [add_sub_cancel_left]
    apply (norm_tsum_le_tsum_norm hd.norm).trans
    apply (hd.norm.tsum_le_tsum hb hg).trans_eq
    rw [tsum_mul_left,tsum_geometric_of_lt_one hr0 hr1]
    rfl

theorem q87 (F : ℂ → ℂ) (u₀ l : ℂ) {U D q : ℝ}
    (hinit : ‖u₀‖ ≤ U) (hD : 0 ≤ D) (hl : l ≠ 0) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hcontract : ‖l‖+D*U ≤ q) (hr : q^2 < ‖l‖)
    (he : ∀ u, ‖u‖ ≤ U → ‖F u - l*u‖ ≤ D*‖u‖^2) :
    ∃ L : ℂ, Tendsto (fun n => F^[n] u₀ / l^n) atTop (𝓝 L) ∧
      ‖L-u₀‖ ≤ (D*U^2/‖l‖)/(1-q^2/‖l‖) := by
  have hU := (norm_nonneg u₀).trans hinit
  have hpow (n : ℕ) : U*q^n ≤ U := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq') hU
  have bound (n : ℕ) : ‖F^[n] u₀‖ ≤ U*q^n := by
    induction n with
    | zero => simpa using hinit
    | succ n ih =>
      let z := F^[n] u₀
      have hz : ‖z‖ ≤ U := ih.trans (hpow n)
      have hd := he z hz
      have ht : ‖F z‖ ≤ ‖F z-l*z‖ + ‖l‖*‖z‖ := by
        simpa [norm_mul] using norm_add_le (F z-l*z) (l*z)
      rw [Function.iterate_succ_apply',pow_succ]
      change ‖F z‖ ≤ _
      calc
        _ ≤ (‖l‖+D*U)*‖z‖ := by
          nlinarith [mul_le_mul_of_nonneg_right hz (mul_nonneg hD (norm_nonneg z))]
        _ ≤ q*(U*q^n) := mul_le_mul hcontract ih (norm_nonneg z) hq
        _ = _ := by ring
  exact q86 (fun n => F^[n] u₀) hl hq hU hD hr bound
    (fun n => by simpa only [Function.iterate_succ_apply'] using he _ ((bound n).trans (hpow n)))

end RadicalIteration

end

section

namespace RadicalIteration

noncomputable def q88 (t w : ℂ) :=
  Complex.exp ((-1/2:ℂ)*Complex.log (1+t*w))-1

theorem q89 (t w : ℂ) (hz : ‖t*w‖ ≤ 1/8) :
    ‖q88 t w - (-t/2)*w‖ ≤ ‖t*w‖^2 := by
  let z := t*w
  have hz' : ‖z‖ ≤ 1/8 := hz
  have hlog : ‖Complex.log (1+z)-z‖ ≤ ‖z‖^2 := by
    apply (Complex.norm_log_one_add_sub_self_le (by linarith : ‖z‖ < 1)).trans
    have hinv : (1-‖z‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖z‖)]
  have hnorm := norm_add_le (Complex.log (1+z)-z) z
  rw [sub_add_cancel] at hnorm
  let y := -Complex.log (1+z)/2
  have hy : ‖y‖ ≤ (9/16)*‖z‖ := by
    simp only [y,norm_div,norm_neg,Complex.norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hz' (norm_nonneg z)]
  have hexp := Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖y‖ ≤ 1)
  have ht : q88 t w - (-t/2)*w =
      (Complex.exp y - 1 - y) - (Complex.log (1+z)-z)/2 := by
    dsimp [q88,y,z]
    rw [show (-1/2:ℂ)*Complex.log (1+t*w) = -Complex.log (1+t*w)/2 by ring]
    ring
  rw [ht]
  apply (norm_sub_le _ _).trans
  rw [norm_div,Complex.norm_ofNat]
  nlinarith [mul_self_le_mul_self (norm_nonneg y) hy,sq_nonneg ‖z‖]

theorem q90 (t w : ℂ) (ht : t ≠ 0) (ht' : ‖t‖ ≤ 17/16) (hw : ‖w‖ ≤ 1/16) :
    ∃ L : ℂ, Filter.Tendsto (fun n => (q88 t)^[n] w / (-t/2)^n)
      Filter.atTop (nhds L) ∧ ‖L-w‖ ≤
      (‖t‖^2 * (1/16:ℝ)^2 / ‖-t/2‖)/(1-(3/5*‖t‖)^2/‖-t/2‖) := by
  have ht₀ := norm_pos_iff.mpr ht
  have hn : ‖-t/2‖ = ‖t‖/2 := by simp only [norm_div,norm_neg,Complex.norm_ofNat]
  apply q87 (q := 3/5*‖t‖) (D := ‖t‖^2) (U := 1/16) (q88 t) w (-t/2)
    hw (sq_nonneg _) (div_ne_zero (neg_ne_zero.mpr ht) (by norm_num)) (by positivity) (by linarith)
  · rw [hn]; nlinarith [mul_le_mul_of_nonneg_right ht' ht₀.le]
  · rw [hn]; nlinarith [mul_le_mul_of_nonneg_right ht' ht₀.le]
  · intro z hz
    rw [←mul_pow,←norm_mul]
    apply q89
    rw [norm_mul]
    exact (mul_le_mul ht' hz (norm_nonneg _) (by norm_num)).trans (by norm_num)

end RadicalIteration

end

section

open Filter Set
open scoped Topology
namespace RadicalIteration

theorem q91 {t w : ℂ} (ht : ‖t‖ ≤ 17/16) (hw : ‖w‖ ≤ 1/16) (n : ℕ) :
    ‖(q88 t)^[n] w‖ ≤ (1/16:ℝ)*(3/5*‖t‖)^n := by
  let q := 3/5*‖t‖
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 := by dsimp [q]; linarith
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    let z := (q88 t)^[n] w
    have hz : ‖z‖ ≤ 1/16 := ih.trans (by
      simpa [q] using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq' : q^n ≤ 1) (by norm_num : (0:ℝ) ≤ 1/16))
    have htw : ‖t*z‖ ≤ 1/8 := by
      rw [norm_mul]; exact (mul_le_mul ht hz (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have he := q89 t z htw
    have hadd := norm_add_le (q88 t z-(-t/2)*z) ((-t/2)*z)
    rw [sub_add_cancel] at hadd
    rw [norm_mul,norm_div,norm_neg,Complex.norm_ofNat] at hadd
    have ht' : ‖t*z‖ ≤ 1/10 := by
      rw [norm_mul]; exact (mul_le_mul ht hz (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hs := mul_le_mul_of_nonneg_right ht' (norm_nonneg (t*z))
    rw [norm_mul] at hs he
    have hlin : ‖q88 t z‖ ≤ q*‖z‖ := by dsimp [q]; nlinarith
    rw [Function.iterate_succ_apply',pow_succ]
    exact hlin.trans (by simpa [q,mul_left_comm,mul_comm,mul_assoc] using mul_le_mul_of_nonneg_left ih hq)

/-- A single summable majorant works all the way down to parameters arbitrarily close to zero. -/
theorem q92 {t w : ℂ} (ht₀ : t ≠ 0) (ht : ‖t‖ ≤ 17/16)
    (hw : ‖w‖ ≤ 1/16) (n : ℕ) :
    let u := fun k : ℕ => (q88 t)^[k] w
    let l := -t/2
    ‖u (n+1)/l^(n+1)-u n/l^n‖ ≤ (4/5:ℝ)^n := by
  let u := fun k : ℕ => (q88 t)^[k] w
  let l := -t/2
  let q := 3/5*‖t‖
  have hl : l ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht₀) (by norm_num)
  have hln : ‖l‖ = ‖t‖/2 := by simp [l,norm_div]
  have htpos := norm_pos_iff.mpr ht₀
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 := by dsimp [q]; linarith
  have hn := q91 ht hw n
  have hz : ‖u n‖ ≤ 1/16 := hn.trans (by
    simpa [q] using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq' : q^n ≤ 1) (by norm_num : (0:ℝ) ≤ 1/16))
  have htw : ‖t*u n‖ ≤ 1/8 := by
    rw [norm_mul]; exact (mul_le_mul ht hz (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have he := q89 t (u n) htw
  have hs := pow_le_pow_left₀ (norm_nonneg (t*u n))
    (show ‖t*u n‖ ≤ ‖t‖*((1/16)*q^n) by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)) 2
  have hsucc : u (n+1) = q88 t (u n) := Function.iterate_succ_apply' _ _ _
  change ‖u (n+1)/l^(n+1)-u n/l^n‖ ≤ _
  rw [show u (n+1)/l^(n+1)-u n/l^n = (u (n+1)-l*u n)/l^(n+1) by rw [pow_succ]; field_simp,
      norm_div,norm_pow,hsucc]
  calc
    _ ≤ (‖t‖*((1/16)*q^n))^2/‖l‖^(n+1) := div_le_div_of_nonneg_right (he.trans hs) (by positivity)
    _ = ((‖t‖/128)*((18/25)*‖t‖)^n) := by
      have heq : (q^2)^n = (q^n)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      rw [pow_succ ‖l‖ n,hln,show (18/25:ℝ)*‖t‖ = q^2/(‖t‖/2) by dsimp [q]; field_simp; ring,
        div_pow (q^2) (‖t‖/2) n,heq]
      field_simp; ring
    _ ≤ _ := by
      have h : 18/25*‖t‖ ≤ 4/5 := by linarith
      simpa using mul_le_mul (show ‖t‖/128 ≤ 1 by linarith)
        (pow_le_pow_left₀ (by positivity) h n) (by positivity) zero_le_one

end RadicalIteration

end

section

open Complex Filter Set
open scoped Topology
namespace RadicalIteration

noncomputable def q93 (w : ℂ → ℂ) (n : ℕ) (t : ℂ) := (q88 t)^[n] (w t)
noncomputable def q94 (w : ℂ → ℂ) (n : ℕ) (t : ℂ) := q93 w n t/(-t/2)^n
noncomputable def q95 (w : ℂ → ℂ) (t : ℂ) :=
  w t + ∑' n : ℕ, (q94 w (n+1) t-q94 w n t)

theorem q96 {w : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (ha : DifferentiableOn ℂ w U)
    (hp : ∀ t ∈ U, t ≠ 0 ∧ ‖t‖ ≤ 17/16 ∧ ‖w t‖ ≤ 1/16) :
    DifferentiableOn ℂ (q95 w) U ∧ ∀ t ∈ U,
      Tendsto (fun n => q94 w n t) atTop (𝓝 (q95 w t)) := by
  have hsmall (n : ℕ) {t : ℂ} (ht : t ∈ U) : ‖t * q93 w n t‖ < 1 := by
    obtain ⟨_,ht',hw⟩ := hp t ht
    have hq : (3/5)*‖t‖ ≤ 1 := by linarith
    have hz := q91 ht' hw n
    have hz' : ‖q93 w n t‖ ≤ 1/16 := hz.trans (by
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hq : ((3/5)*‖t‖)^n ≤ 1)
        (by norm_num : (0:ℝ) ≤ 1/16))
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_mul ht' hz' (norm_nonneg _) (by norm_num)) (by norm_num)
  have hd (n : ℕ) : DifferentiableOn ℂ (q93 w n) U := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      intro t ht
      have hv := ih.differentiableAt (hU.mem_nhds ht)
      have hrad : DifferentiableAt ℂ (fun x : ℂ => 1+x*q93 w n x) t :=
        (differentiableAt_id.mul hv).const_add (1:ℂ)
      have hmem : 1+t*q93 w n t ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_of_norm_lt_one (hsmall n ht)
      have hl := hrad.clog hmem
      have heq : q93 w (n+1) = fun x => q88 x (q93 w n x) :=
        funext fun x => Function.iterate_succ_apply' _ _ _
      rw [heq]
      exact (((hl.const_mul (-1/2:ℂ)).cexp).sub_const (1:ℂ)).differentiableWithinAt
  have hdv (n : ℕ) : DifferentiableOn ℂ (q94 w n) U := by
    apply (hd n).div (((differentiableOn_id.neg).div_const (2:ℂ)).pow n)
    intro t ht
    exact pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (hp t ht).1) (by norm_num))
  let d := fun (n : ℕ) (t : ℂ) => q94 w (n+1) t-q94 w n t
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)
  have hb (n : ℕ) (t : ℂ) (ht : t ∈ U) : ‖d n t‖ ≤ (4/5:ℝ)^n :=
    q92 (hp t ht).1 (hp t ht).2.1 (hp t ht).2.2 n
  refine ⟨ha.add (Complex.differentiableOn_tsum_of_summable_norm hg
    (fun n => (hdv (n+1)).sub (hdv n)) hU hb),?_⟩
  intro t ht
  have hs : Summable (fun n => d n t) := .of_norm_bounded hg (fun n => hb n t ht)
  apply ((tendsto_const_nhds (x := w t)).add hs.hasSum.tendsto_sum_nat).congr
  intro n
  dsimp only [d]
  rw [Finset.sum_range_sub (fun i => q94 w i t)]
  simp [q94,q93]

end RadicalIteration

end

section

open Filter Complex Set
open scoped Topology
namespace RadicalIteration

noncomputable def q97 (k : ℕ) (t : ℂ) :=
  (1-(q64 t)^[k] 0)/(-t/2)^k
noncomputable def q98 (t : ℂ) := limUnder atTop (fun k : ℕ => q97 k t)
noncomputable def q99 (k : ℕ) (t : ℂ) := (q64 t)^[k] 0-1

theorem q100 (k n : ℕ) (t : ℂ) :
    q93 (q99 k) n t = (q64 t)^[n+k] 0-1 := by
  induction n with
  | zero => simp [q93,q99]
  | succ n ih =>
    rw [Nat.succ_add,Function.iterate_succ_apply']
    rw [show q93 (q99 k) (n+1) t =
        q88 t (q93 (q99 k) n t) from Function.iterate_succ_apply' _ _ _]
    rw [ih]
    change Complex.exp ((-1/2:ℂ)*Complex.log (1+t*((q64 t)^[n+k] 0-1)))-1 =
      Complex.exp ((-1/2:ℂ)*Complex.log (1-t+t*((q64 t)^[n+k] 0)))-1
    rw [show 1+t*((q64 t)^[n+k] 0-1) = 1-t+t*((q64 t)^[n+k] 0) by ring]

theorem q101 (k n : ℕ) (t : ℂ) :
    -q94 (q99 k) n t/(-t/2)^k = q97 (n+k) t := by
  rw [q94,q100,q97,pow_add]; ring

theorem q102 {t : ℂ} (ht : t ≠ 0) (hr : ‖t‖ < 17/16) {k : ℕ}
    (ha : AnalyticAt ℂ (q99 k) t) (hw : ‖q99 k t‖ < 1/16) :
    AnalyticAt ℂ q98 t ∧ Tendsto (fun n => q97 n t) atTop (𝓝 (q98 t)) := by
  let w := q99 k
  have hn : ∀ᶠ z : ℂ in 𝓝 t, z ≠ 0 := isOpen_ne.mem_nhds ht
  have hp : ∀ᶠ z : ℂ in 𝓝 t, z ≠ 0 ∧ ‖z‖ < 17/16 ∧ ‖w z‖ < 1/16 ∧ AnalyticAt ℂ w z := by
    filter_upwards [hn,continuous_norm.continuousAt.eventually_lt_const hr,
      ha.continuousAt.norm.eventually_lt_const hw,ha.eventually_analyticAt] with z hz h₁ h₂ h₃
    exact ⟨hz,h₁,h₂,h₃⟩
  obtain ⟨U,hpU,hU,htU⟩ := eventually_nhds_iff.mp hp
  have hspec := q96 hU (fun z hz => (hpU z hz).2.2.2.differentiableAt.differentiableWithinAt)
    (fun z hz => ⟨(hpU z hz).1,(hpU z hz).2.1.le,(hpU z hz).2.2.1.le⟩)
  let b := fun z : ℂ => -q95 w z/(-z/2)^k
  have hlim (z : ℂ) (hz : z ∈ U) : Tendsto (fun n => q97 n z) atTop (𝓝 (b z)) := by
    apply (tendsto_add_atTop_iff_nat k).mp
    apply (((hspec.2 z hz).neg).div_const ((-z/2)^k)).congr
    intro n; exact q101 k n z
  have heq : q98 =ᶠ[𝓝 t] b := by
    filter_upwards [hU.mem_nhds htU] with z hz
    exact (hlim z hz).limUnder_eq
  refine ⟨?_,heq.self_of_nhds ▸ hlim t htU⟩
  apply AnalyticAt.congr _ heq.symm
  have hh := hspec.1.analyticAt (hU.mem_nhds htU)
  have hl : AnalyticAt ℂ (fun z : ℂ => -z/2) t := analyticAt_id.neg.div_const
  exact hh.neg.div (hl.pow k)
    (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr ht) (by norm_num)))

theorem q103 {t : ℂ} (h₀ : t ≠ 0) (ht : ‖t‖ ≤ 1) (h₁ : t ≠ 1) :
    AnalyticAt ℂ q98 t ∧ Tendsto (fun n => q97 n t) atTop (𝓝 (q98 t)) := by
  have hc := (q68 ht h₁).1.sub_const (1:ℂ)
  have hlim : Tendsto (fun n => q99 n t) atTop (𝓝 0) := by simpa [q99] using hc
  obtain ⟨k,hk⟩ := (hlim.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 1/16)).exists
  exact q102 h₀ (by linarith) ((q69 ht h₁ k).sub analyticAt_const) hk

end RadicalIteration

end

section

namespace RadicalIteration

/-- Near the singular point t=1 use e=1-t and the logarithm of the iterate. -/
noncomputable def q104 (e u : ℂ) :=
  -(u + Complex.log (1+e*(Complex.exp (-u)-1)))/2

theorem q105 (e u : ℂ) {M : ℝ} (hM : Real.exp ‖u‖ ≤ M)
    (hsmall : ‖e‖*‖u‖*M ≤ 1/2) :
    ‖q104 e u - (-(1-e)/2)*u‖ ≤
      ((‖e‖^2*M^2 + ‖e‖*M)/2)*‖u‖^2 := by
  have hM0 : 0 ≤ M := (Real.exp_pos _).le.trans hM
  let v := e*(Complex.exp (-u)-1)
  have hexp : ‖Complex.exp (-u)-1‖ ≤ ‖u‖*M := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (-u) 1
    simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
      norm_neg,pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
  have hexp₂ : ‖Complex.exp (-u)-1+u‖ ≤ ‖u‖^2*M := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (-u) 2
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,
      Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,zero_add,div_one,norm_neg] at h
    rw [show Complex.exp (-u)-1+u = Complex.exp (-u)-(1+(-u)) by ring]
    exact h.trans (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
  have hv : ‖v‖ ≤ ‖e‖*‖u‖*M := by
    dsimp [v]; rw [norm_mul,mul_assoc]; gcongr
  have hv' := hv.trans hsmall
  have hlog : ‖Complex.log (1+v)-v‖ ≤ ‖v‖^2 := by
    refine (Complex.norm_log_one_add_sub_self_le (by linarith : ‖v‖ < 1)).trans ?_
    have hinv : (1-‖v‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖v‖)]
  have hrewrite : q104 e u - (-(1-e)/2)*u =
      -((Complex.log (1+v)-v)+e*(Complex.exp (-u)-1+u))/2 := by
    dsimp [q104,v]; ring
  rw [hrewrite,norm_div,norm_neg]
  norm_num only [Complex.norm_ofNat]
  have ht := norm_add_le (Complex.log (1+v)-v) (e*(Complex.exp (-u)-1+u))
  rw [norm_mul] at ht
  have hv₂ := mul_self_le_mul_self (norm_nonneg _) hv
  have he₂ := mul_le_mul_of_nonneg_left hexp₂ (norm_nonneg e)
  nlinarith

/-- The orbit estimate is uniform for starting values of size U, including U
    growing logarithmically as e tends to zero. -/
theorem q106 (e u₀ : ℂ) (U : ℝ) (hU : ‖u₀‖ ≤ U)
    (he : ‖e‖ ≤ 1/16) (hA : ‖e‖*Real.exp U ≤ 1)
    (hAU : ‖e‖*Real.exp U*U ≤ 1/32) :
    ∃ L : ℂ, Filter.Tendsto (fun n => (q104 e)^[n] u₀ / (-(1-e)/2)^n)
      Filter.atTop (nhds L) ∧ ‖L-u₀‖ ≤ 10*(‖e‖*Real.exp U)*U^2 := by
  let A := ‖e‖*Real.exp U
  let l := -(1-e)/2
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have he₁ := norm_add_le (1-e) e
  have he₂ := norm_sub_le (1:ℂ) e
  simp only [sub_add_cancel,norm_one] at he₁
  rw [norm_one] at he₂
  have hl : ‖l‖ = ‖1-e‖/2 := by simp only [l,norm_div,norm_neg,Complex.norm_ofNat]
  have hlow : 15/32 ≤ ‖l‖ := by linarith
  have hhigh : ‖l‖ ≤ 17/32 := by linarith
  have hD (u : ℂ) (hu : ‖u‖ ≤ U) : ‖q104 e u-l*u‖ ≤ A*‖u‖^2 := by
    have hM := Real.exp_le_exp.mpr hu
    have hsmall : ‖e‖*‖u‖*Real.exp U ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left hu hA₀
      dsimp [A] at hh
      linarith
    apply (q105 e u hM hsmall).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change (‖e‖^2*Real.exp U^2+A)/2 ≤ A
    have hs : A*A ≤ A*1 := mul_le_mul_of_nonneg_left hA hA₀
    dsimp [A] at hs ⊢
    nlinarith only [hs]
  have hlp : 0 < ‖l‖ := by linarith
  have hAU' : A*U ≤ 1/32 := hAU
  obtain ⟨L,ht,hn⟩ := q87 (q104 e) u₀ l (U := U) (D := A) (q := 3/5)
    hU hA₀ (norm_pos_iff.mp hlp) (by norm_num) (by norm_num) (by linarith) (by linarith) hD
  refine ⟨L,ht,hn.trans ?_⟩
  have hp : 0 < 1-(3/5:ℝ)^2/‖l‖ := by
    apply sub_pos.mpr; apply (div_lt_one hlp).mpr; linarith
  apply (div_le_iff₀ hp).mpr
  apply (div_le_iff₀ hlp).mpr
  have hnon : 0 ≤ A*U^2 := mul_nonneg hA₀ (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hlow hnon
  have hid : 10*A*U^2*(1-(3/5:ℝ)^2/‖l‖)*‖l‖ =
      10*(A*U^2)*(‖l‖-(3/5:ℝ)^2) := by field_simp
  rw [hid]; nlinarith

end RadicalIteration

end

section

namespace RadicalIteration

theorem q107 (e u : ℂ) (hu : |u.im| ≤ Real.pi/2)
    (hv : ‖e*(Complex.exp (-u)-1)‖ < 1) :
    |(q104 e u).im| ≤ Real.pi/2 ∧
      Complex.exp (q104 e u) =
        Complex.exp ((-1/2:ℂ)*Complex.log (e+(1-e)*Complex.exp u)) := by
  let v := e*(Complex.exp (-u)-1)
  have hv' : ‖v‖ < 1 := hv
  have hvR : 0 < (1+v).re := by
    have ht := (abs_le.mp (Complex.abs_re_le_norm v)).1
    simp only [Complex.add_re,Complex.one_re]; linarith
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hvR)
  have hn : 1+v ≠ 0 := by intro hz; rw [hz] at hvR; exact (lt_irrefl _) hvR
  let w := u+Complex.log (1+v)
  have hw : |w.im| < Real.pi := by
    change |(u+Complex.log (1+v)).im| < _
    rw [Complex.add_im,Complex.log_im]
    linarith [abs_add_le u.im (Complex.arg (1+v))]
  have hl : Complex.log (Complex.exp w) = w :=
    Complex.log_exp (abs_lt.mp hw).1 (abs_lt.mp hw).2.le
  have hwexp : Complex.exp w = e+(1-e)*Complex.exp u := by
    rw [show w = u+Complex.log (1+v) from rfl,Complex.exp_add,Complex.exp_log hn]
    dsimp [v]; rw [Complex.exp_neg]; field_simp
    <;> ring
  change |(-w/2).im| ≤ _ ∧ Complex.exp (-w/2) = _
  constructor
  · rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.neg_im,abs_div,abs_neg]
    norm_num; linarith [le_of_lt hw]
  · rw [←hwexp,hl]; congr 1; ring

theorem q108 (e u₀ : ℂ) (hangle : |u₀.im| ≤ Real.pi/2)
    (hs : ∀ n : ℕ, ‖e*(Complex.exp (-((q104 e)^[n] u₀))-1)‖ < 1)
    (hfirst : Complex.exp u₀ = q59 0 ((1-e)/4)) (n : ℕ) :
    |((q104 e)^[n] u₀).im| ≤ Real.pi/2 ∧
    Complex.exp ((q104 e)^[n] u₀) = q59 n ((1-e)/4) := by
  induction n with
  | zero => exact ⟨hangle,hfirst⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨ha,hp⟩ := q107 e _ ih.1 (hs n)
    refine ⟨ha,hp.trans ?_⟩
    rw [ih.2]
    dsimp [q59,q45,q55]
    congr 3 <;> ring

theorem q109 (e u₀ : ℂ) (U : ℝ) (hinit : ‖u₀‖ ≤ U)
    (he : ‖e‖ ≤ 1/16) (hM : ‖e‖*Real.exp U ≤ 1) (hMU : ‖e‖*Real.exp U*U ≤ 1/32)
    (n : ℕ) : ‖e*(Complex.exp (-((q104 e)^[n] u₀))-1)‖ < 1 := by
  let A := ‖e‖*Real.exp U
  have ha₀ : 0 ≤ A := by dsimp [A]; positivity
  have haU : A*U ≤ 1/32 := hMU
  have hU₀ := (norm_nonneg u₀).trans hinit
  have hg (u : ℂ) (hu : ‖u‖ ≤ U) : ‖e‖*‖u‖*Real.exp U ≤ 1/32 := by
    have hh := mul_le_mul_of_nonneg_left hu ha₀
    dsimp [A] at hh; linarith
  have radius (k : ℕ) : ‖(q104 e)^[k] u₀‖ ≤ U := by
    induction k with
    | zero => exact hinit
    | succ k ih =>
      let u := (q104 e)^[k] u₀
      have hu : ‖u‖ ≤ U := ih
      let l := -(1-e)/2
      have hl : ‖l‖ ≤ 17/32 := by
        simp only [l,norm_div,norm_neg,Complex.norm_ofNat]
        have h := norm_sub_le (1:ℂ) e
        rw [norm_one] at h
        linarith
      have hd := q105 e u (Real.exp_le_exp.mpr hu) (by linarith [hg u hu])
      have hd' : ‖q104 e u-l*u‖ ≤ A*‖u‖^2 := by
        apply hd.trans; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hs := mul_le_mul_of_nonneg_left hM ha₀
        dsimp [A] at hs ⊢; nlinarith
      have hnorm := norm_add_le (q104 e u-l*u) (l*u)
      rw [sub_add_cancel,norm_mul] at hnorm
      have hsmall : A*‖u‖ ≤ 1/32 := (mul_le_mul_of_nonneg_left hu ha₀).trans haU
      rw [Function.iterate_succ_apply']
      change ‖q104 e u‖ ≤ U
      nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg u),
        mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)]
  let u := (q104 e)^[n] u₀
  have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (-u) 1
  simp only [Finset.sum_range_one,pow_zero,pow_one,Nat.factorial_zero,Nat.cast_one,
    div_one,norm_neg] at hh
  have h' : ‖Complex.exp (-u)-1‖ ≤ ‖u‖*Real.exp U :=
    hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (radius n)) (norm_nonneg _))
  change ‖e*(Complex.exp (-u)-1)‖ < 1
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left h' (norm_nonneg e),hg u (radius n)]

theorem q110 {e u : ℂ} (hu : |u.im| ≤ Real.pi/2)
    (hv : ‖e*(Complex.exp (-u)-1)‖ < 1) :
    e+(1-e)*Complex.exp u ∈ Complex.slitPlane := by
  let v := e*(Complex.exp (-u)-1)
  have hv' : ‖v‖ < 1 := hv
  have hvR : 0 < (1+v).re := by
    have ht := (abs_le.mp (Complex.abs_re_le_norm v)).1
    simp only [Complex.add_re,Complex.one_re]; linarith
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hvR)
  have hn : 1+v ≠ 0 := by rintro h; simp [h] at hvR
  have harg : |(u+Complex.log (1+v)).im| < Real.pi := by
    rw [Complex.add_im,Complex.log_im]
    linarith [abs_add_le u.im (Complex.arg (1+v))]
  have heq : Complex.exp (u+Complex.log (1+v)) = e+(1-e)*Complex.exp u := by
    rw [Complex.exp_add,Complex.exp_log hn]; dsimp [v]; rw [Complex.exp_neg]; field_simp <;> ring
  rw [←heq,Complex.mem_slitPlane_iff_arg]
  refine ⟨?_,Complex.exp_ne_zero _⟩
  have him := congrArg Complex.im (Complex.log_exp (abs_lt.mp harg).1 (abs_lt.mp harg).2.le)
  simpa only [Complex.log_im] using him.trans_ne (ne_of_lt (abs_lt.mp harg).2)

theorem q111 {e u : ℂ} (he : e ∈ Complex.slitPlane)
    (ha : ∀ n : ℕ, |((q104 e)^[n] u).im| ≤ Real.pi/2 ∧
      Complex.exp ((q104 e)^[n] u) = q59 n ((1-e)/4))
    (hs : ∀ n : ℕ, ‖e*(Complex.exp (-((q104 e)^[n] u))-1)‖ < 1) (n : ℕ) :
    AnalyticAt ℂ (q59 n) ((1-e)/4) := by
  induction n with
  | zero =>
    have h : q55 (fun _ : ℂ => -4) ((1-e)/4) = e := by dsimp [q55]; ring
    have hr : AnalyticAt ℂ (q55 (fun _ : ℂ => -4)) ((1-e)/4) :=
      analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    exact (analyticAt_const.mul (hr.clog (by rwa [h]))).cexp
  | succ n ih =>
    let g := (fun _ : ℂ => (4:ℂ))*((q59 n)+(fun _ => -1))
    have hg : AnalyticAt ℂ (q55 g) ((1-e)/4) :=
      analyticAt_const.add (analyticAt_id.mul (analyticAt_const.mul (ih.add analyticAt_const)))
    have h := q110 (ha n).1 (hs n)
    rw [(ha n).2] at h
    have heq : q55 g ((1-e)/4) = e+(1-e)*q59 n ((1-e)/4) := by dsimp [q55,g]; ring
    exact (analyticAt_const.mul (hg.clog (heq ▸ h))).cexp

end RadicalIteration

end

section

namespace RadicalIteration
open Filter
open scoped Topology

theorem q112 {u : ℕ → ℂ} {l L : ℂ} (hl : l ≠ 0) (hl' : ‖l‖ < 1)
    (h : Tendsto (fun n => u n/l^n) atTop (𝓝 L)) :
    Tendsto (fun n => (Complex.exp (u n)-1)/l^n) atTop (𝓝 L) := by
  have hu : Tendsto u atTop (𝓝 0) := by
    have hh := h.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hl')
    simpa [Pi.mul_def,div_mul_cancel₀ _ (pow_ne_zero _ hl)] using hh
  let v (n : ℕ) := (Complex.exp (u n)-1-u n)/l^n
  have hv : Tendsto v atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    · filter_upwards [hu.norm.eventually_lt_const (by simp : ‖(0:ℂ)‖ < 1)] with n hn
      change ‖(Complex.exp (u n)-1-u n)/l^n‖ ≤ ‖u n‖*‖u n/l^n‖
      simp only [norm_div]
      rw [←mul_div_assoc,←sq]
      exact div_le_div_of_nonneg_right (Complex.norm_exp_sub_one_sub_id_le hn.le) (norm_nonneg _)
    · simpa [Pi.mul_def] using hu.norm.mul h.norm
  have hh := h.add hv
  simp only [add_zero] at hh
  apply hh.congr
  intro n
  change u n/l^n + (Complex.exp (u n)-1-u n)/l^n = _
  ring

end RadicalIteration

end

section

namespace RadicalIteration
open Filter
open scoped Topology

/-- At distance exp(-s) from the singularity, the limit of the normalized
    logarithmic recursion differs from its initial logarithm by O(exp(-s/4)). -/
theorem q113 :
    ∀ᶠ s : ℝ in atTop, ∀ e : ℂ, ‖e‖ = Real.exp (-s) →
      ∃ B : ℂ, Tendsto (fun n => (1-q59 n ((1-e)/4)) / (-(1-e)/2)^(n+1))
          atTop (𝓝 B) ∧ ‖B+Complex.log e‖ ≤ 4*Real.exp (-s/4) ∧
        (e ∈ Complex.slitPlane → ∀ n : ℕ, AnalyticAt ℂ (q59 n) ((1-e)/4)) := by
  let K := Real.exp (Real.pi/2)
  have ht : Tendsto (fun s : ℝ => 32*K*(s^2*Real.exp (-(1/4:ℝ)*s))) atTop (𝓝 0) := by
    simpa [Real.rpow_ofNat] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/4) (by norm_num)).const_mul (32*K)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ) < 1),
    eventually_ge_atTop (Real.pi+16)] with s hs hlarge
  intro e he
  let U := (s+Real.pi)/2
  let T := Real.exp (-s/4)
  have hs₁ : 1 ≤ s := by linarith [Real.pi_pos]
  have hU₀ : 0 ≤ U := by dsimp [U]; linarith [Real.pi_pos]
  have hUs : U ≤ s := by dsimp [U]; linarith
  have hpos : 0 < T := Real.exp_pos _
  have hT : T ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hmag : ‖e‖*Real.exp U = K*T^2 := by
    rw [he]; dsimp [U,K,T]; rw [sq,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1; ring
  have hlog : ‖-(Complex.log e)/2‖ ≤ U := by
    have hp := Complex.norm_le_abs_re_add_abs_im (Complex.log e)
    rw [Complex.log_re,he,Real.log_exp,abs_neg,abs_of_nonneg (by linarith : 0 ≤ s),Complex.log_im] at hp
    rw [norm_div,norm_neg]; norm_num only [Complex.norm_ofNat]; dsimp [U]
    linarith [Complex.abs_arg_le_pi e]
  have he' : ‖e‖ ≤ 1/16 := by
    rw [he,Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp s, Real.pi_pos]
  have hsmall : 32*K*s^2*T ≤ 1 := by
    dsimp [T]; rw [show -s/4 = -(1/4:ℝ)*s by ring]; linarith
  have hcore : K*T^2*s^2 ≤ T/32 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hpos.le]
  have hA : 0 ≤ K*T^2 := by positivity
  have hA' : K*T^2 ≤ K*T^2*s^2 := by
    apply le_mul_of_one_le_right hA
    nlinarith [mul_self_le_mul_self zero_le_one hs₁]
  have hAU : K*T^2*U ≤ K*T^2*s^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (by linarith : 0 ≤ s)]) hA
  have hAone : ‖e‖*Real.exp U ≤ 1 := by rw [hmag]; linarith
  have hAtiny : ‖e‖*Real.exp U*U ≤ 1/32 := by rw [hmag]; linarith
  obtain ⟨L,hl,hb⟩ := q106 e _ U hlog he' hAone hAtiny
  have hsq : U^2 ≤ s^2 := by simpa only [sq] using mul_self_le_mul_self hU₀ hUs
  have herr : ‖L-(-Complex.log e/2)‖ ≤ T := by
    rw [hmag] at hb; nlinarith [mul_le_mul_of_nonneg_left hsq hA]
  let l := -(1-e)/2
  have hnorm : ‖l‖ = ‖1-e‖/2 := by simp only [l,norm_div,norm_neg,Complex.norm_ofNat]
  have ht₁ := norm_add_le (1-e) e
  simp only [sub_add_cancel,norm_one] at ht₁
  have hlo : 15/32 ≤ ‖l‖ := by linarith
  have ht₂ := norm_sub_le (1:ℂ) e
  simp only [norm_one] at ht₂
  have hhi : ‖l‖ < 1 := by linarith
  have hn : l ≠ 0 := norm_pos_iff.mp (by linarith)
  have hangle : |(-(Complex.log e)/2).im| ≤ Real.pi/2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.neg_im,abs_div,
      abs_neg,Complex.log_im]; norm_num; linarith [Complex.abs_arg_le_pi e]
  have hfirst : Complex.exp (-(Complex.log e)/2) = q59 0 ((1-e)/4) := by
    dsimp [q59,q45,q55]
    rw [show 1+(1-e)/4*(-4) = e by ring]; congr 1; ring
  have horb := q108 e _ hangle (q109 e _ U hlog he' hAone hAtiny) hfirst
  have hlim := q112 (l := l) hn hhi hl
  refine ⟨-L/l,?_,?_,fun hecut => q111 hecut horb
    (q109 e _ U hlog he' hAone hAtiny)⟩
  · apply (hlim.neg.div_const l).congr
    intro n
    change -((Complex.exp _-1)/l^n)/l = _
    rw [(horb n).2]
    change _ = _/l^(n+1)
    rw [pow_succ]; ring
  · change ‖-L/l+Complex.log e‖ ≤ 4*T
    have hid : -L/l+Complex.log e = (-(L-(-Complex.log e/2)) + e*Complex.log e/2)/l := by
      field_simp [hn]; dsimp [l]; ring
    rw [hid,norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    have hnlog : ‖Complex.log e‖/2 ≤ U := by simpa only [norm_div,norm_neg,Complex.norm_ofNat] using hlog
    have hy : ‖e‖*U ≤ T/32 := by
      have hEU : 1 ≤ Real.exp U := by simpa using Real.exp_le_exp.mpr hU₀
      have ht := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hEU (norm_nonneg e)) hU₀
      rw [mul_one,hmag] at ht
      linarith
    have hw := norm_add_le (-(L-(-Complex.log e/2))) (e*Complex.log e/2)
    simp only [norm_neg,norm_div,norm_mul,Complex.norm_ofNat] at hw
    nlinarith [mul_le_mul_of_nonneg_left hnlog (norm_nonneg e),
      mul_le_mul_of_nonneg_left hlo hpos.le]

theorem q114 :
    ∀ᶠ s : ℝ in atTop, ∀ e : ℂ, ‖e‖ = Real.exp (-s) →
      ∃ B : ℂ, Tendsto (fun n => (1-q59 n ((1-e)/4)) / (-(1-e)/2)^(n+1))
          atTop (𝓝 B) ∧ ‖B+Complex.log e‖ ≤ 4*Real.exp (-s/4) := by
  filter_upwards [q113] with s hs
  intro e he
  obtain ⟨B,hB,herr,_⟩ := hs e he
  exact ⟨B,hB,herr⟩

end RadicalIteration

end

section

open Complex Filter
open scoped Topology
namespace RadicalIteration

theorem q115 : ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℂ, e ∈ slitPlane → ‖e‖ < δ →
    AnalyticAt ℂ q98 (1-e) ∧ ‖q98 (1-e)+Complex.log e‖ ≤ 4*‖e‖^(1/4:ℝ) := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp q113
  refine ⟨min (1/32) (Real.exp (-S)),lt_min (by norm_num) (Real.exp_pos _),?_⟩
  intro e he hδ
  have hepos := norm_pos_iff.mpr (slitPlane_ne_zero he)
  have heS := Real.log_lt_log hepos (lt_of_lt_of_le hδ (min_le_right _ _))
  rw [Real.log_exp] at heS
  let s := -Real.log ‖e‖
  have hs : S ≤ s := by dsimp [s]; linarith
  have heq : ‖e‖ = Real.exp (-s) := by simp [s,Real.exp_log hepos]
  obtain ⟨B,hB,herr,ha⟩ := hS s hs e heq
  let t := 1-e
  let l := -t/2
  have hsmall := lt_of_lt_of_le hδ (min_le_left _ _)
  have ht : ‖t‖ < 17/16 := by
    have hb := norm_sub_le (1:ℂ) e
    rw [norm_one] at hb; dsimp [t]; linarith
  have ht₀ : t ≠ 0 := by
    intro h
    have he₁ := sub_eq_zero.mp h
    change (1:ℂ) = e at he₁
    rw [←he₁,norm_one] at hsmall; linarith
  have hl₀ : l ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht₀) (by norm_num)
  have hl : ‖l‖ < 1 := by dsimp [l]; rw [norm_div,norm_neg,Complex.norm_ofNat]; linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hl
  have hv := hB.mul (hpow.mul_const l)
  have hw : Tendsto (fun n => q99 (n+1) t) atTop (𝓝 0) := by
    convert hv.neg using 1
    · funext n
      change (q64 t)^[n+1] 0-1 = -((1-q59 n (t/4))/l^(n+1)*(l^n*l))
      rw [q65,pow_succ]; field_simp; ring
    · simp
  obtain ⟨k,hk⟩ := (hw.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 1/16)).exists
  have hg : AnalyticAt ℂ (q99 (k+1)) t := by
    have heq' : q99 (k+1) = fun z => q59 k (z/4)-1 :=
      funext fun z => by rw [q99,q65]
    rw [heq']
    have hc : AnalyticAt ℂ (fun z : ℂ => z/4) t := analyticAt_id.div_const
    exact ((ha he k).comp (f := fun z : ℂ => z/4) hc).sub analyticAt_const
  have hcont := q102 ht₀ ht hg hk
  have hB' : Tendsto (fun n => q97 (n+1) t) atTop (𝓝 B) := by
    apply hB.congr
    intro n; rw [q97,←q65]
  have hident := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hcont.2) hB'
  refine ⟨hcont.1,?_⟩
  change ‖q98 t+Complex.log e‖ ≤ _
  rw [hident,Real.rpow_def_of_pos hepos]
  convert herr using 2
  dsimp [s]; ring

end RadicalIteration

end

section

open Complex Metric Set
open scoped Real
namespace RadicalIteration

noncomputable def q116 (z : ℂ) := q98 z + Complex.log (1-z)

theorem q117 {e v : ℂ} (he : 0 ≤ e.re) (hv : ‖v-e‖ < ‖e‖) : v ∈ slitPlane := by
  by_contra hh
  have hn := mt Complex.mem_slitPlane_iff.mpr hh
  push Not at hn
  obtain ⟨hv',him⟩ := hn
  have hsq := mul_self_lt_mul_self (norm_nonneg _) hv
  simp only [←sq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,him] at hsq
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hv' he,sq_nonneg v.re]

theorem q118 : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
    ‖1-z‖ < δ → ‖deriv q116 z‖ ≤ 16*‖1-z‖^(-(3/4):ℝ) := by
  obtain ⟨D,hD,hs⟩ := q115
  refine ⟨D/2,by positivity,?_⟩
  intro z hz hz₁ hδ
  let e := 1-z
  let r := ‖e‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz₁))
  have hp : 0 ≤ e.re := by
    simp only [e,Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm z]
  have hgeom (w : ℂ) (hw : w ∈ closedBall z (r/2)) :
      1-w ∈ slitPlane ∧ ‖1-w‖ ≤ 2*r ∧ ‖1-w‖ < D := by
    have hw' : ‖w-z‖ ≤ r/2 := mem_closedBall_iff_norm.mp hw
    have hd : ‖(1-w)-e‖ = ‖w-z‖ := by
      rw [show 1-w-e = -(w-z) by dsimp [e]; ring,norm_neg]
    have hsl := q117 hp (show ‖(1-w)-e‖ < ‖e‖ by rw [hd]; change _ < r; linarith)
    have hnorm := norm_add_le ((1-w)-e) e
    rw [sub_add_cancel,hd] at hnorm
    change ‖1-w‖ ≤ ‖w-z‖+r at hnorm
    change r < D/2 at hδ
    exact ⟨hsl,by linarith,by linarith⟩
  have hball (w : ℂ) (hw : w ∈ closedBall z (r/2)) :
      AnalyticAt ℂ q116 w ∧ ‖q116 w‖ ≤ 8*r^(1/4:ℝ) := by
    obtain ⟨hsl,h₂,h₃⟩ := hgeom w hw
    have h := hs (1-w) hsl h₃
    rw [sub_sub_cancel] at h
    refine ⟨h.1.add ((analyticAt_const.sub analyticAt_id).clog hsl),h.2.trans ?_⟩
    have hm := Real.rpow_le_rpow (norm_nonneg _) h₂ (by norm_num : (0:ℝ) ≤ 1/4)
    rw [Real.mul_rpow (by norm_num) hr.le] at hm
    have htwo : (2:ℝ)^(1/4:ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/4:ℝ) ≤ 1)
    nlinarith [mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hr.le (1/4))]
  have hd : DifferentiableOn ℂ q116 (closedBall z (r/2)) :=
    fun w hw => (hball w hw).1.differentiableAt.differentiableWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    (hd.mono closure_ball_subset_closedBall).diffContOnCl (fun w hw => (hball w (sphere_subset_closedBall hw)).2)
  apply h.trans_eq
  change 8*r^(1/4:ℝ)/(r/2) = 16*r^(-(3/4):ℝ)
  rw [show (-(3/4):ℝ) = 1/4-1 by norm_num,Real.rpow_sub hr,Real.rpow_one]
  ring

end RadicalIteration

end

section

open Real Complex Set Metric MeasureTheory
open scoped Topology
namespace RadicalIteration

theorem q119 {r θ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hθ : |θ| ≤ π) :
    |θ|/π ≤ ‖1-circleMap 0 r θ‖ := by
  let u := Complex.exp ((θ:ℂ)*I)
  have hu : ‖u‖ = 1 := by simp [u,Complex.norm_exp]
  have hc : circleMap 0 r θ = (r:ℂ)*u := by simp [circleMap,u]
  have hj := Real.mul_abs_le_abs_sin (x := θ/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  have heq : ‖u-1‖ = 2*|Real.sin (θ/2)| := by
    dsimp [u]; rw [mul_comm (θ:ℂ),Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
    norm_num
  have h₁ := norm_sub_norm_le (1:ℂ) ((r:ℂ)*u)
  simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,hu,mul_one] at h₁
  have h₂ := norm_sub_le (u-(r:ℂ)*u) (1-(r:ℂ)*u)
  rw [show u-(r:ℂ)*u-(1-(r:ℂ)*u) = u-1 by ring,
      show u-(r:ℂ)*u = ((1-r:ℝ):ℂ)*u by push_cast; ring,norm_mul,hu,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr')] at h₂
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hj
  rw [show 2/π*(|θ|/2) = |θ|/π by ring] at hj
  rw [hc]; linarith [heq]

theorem q120 {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    AnalyticAt ℂ q116 z := by
  apply (q103 hz₀ hz hz₁).1.add
  apply (analyticAt_const.sub analyticAt_id).clog
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  have hr : z.re = 1 := by
    have hh : 1-z.re ≤ 0 := h.1
    linarith [Complex.re_le_norm z]
  have hi : z.im = 0 := by simpa using h.2
  exact hz₁ (Complex.ext hr hi)

theorem q121 : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1/2 ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ 1 →
    ‖deriv q116 z‖ ≤ C+16*‖1-z‖^(-(3/4):ℝ) := by
  obtain ⟨δ,hδ,hs⟩ := q118
  let K := closedBall (0:ℂ) 1 ∩ {z : ℂ | 1/2 ≤ ‖z‖ ∧ δ ≤ ‖1-z‖}
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) 1).inter_right
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_const (continuous_const.sub continuous_id).norm))
  have hc : ContinuousOn (fun z : ℂ => ‖deriv q116 z‖) K := by
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := hz
    have hz₀ : z ≠ 0 := norm_pos_iff.mp (by change 1/2 ≤ ‖z‖ at h₂; linarith)
    have hz₁ : z ≠ 1 := by rintro rfl; simp at h₃; linarith
    exact (q120 (by simpa using h₁) hz₀ hz₁).deriv.continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hlo hhi hz₁
  by_cases hnear : ‖1-z‖ < δ
  · linarith [hs z hhi hz₁ hnear,le_max_right C 0]
  · have hz : z ∈ K := ⟨by simpa using hhi,hlo,le_of_not_gt hnear⟩
    have hb : ‖deriv q116 z‖ ≤ C := hC ⟨z,hz,rfl⟩
    linarith [le_max_left C 0,Real.rpow_nonneg (norm_nonneg (1-z)) (-(3/4):ℝ)]

theorem q122 : IntervalIntegrable (fun θ : ℝ => |θ|^(-(3/4):ℝ)) volume (-π) π := by
  have hpos : IntervalIntegrable (fun θ : ℝ => |θ|^(-(3/4):ℝ)) volume 0 π := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π) (by norm_num : (-1:ℝ) < -(3/4))
    rw [intervalIntegrable_iff] at h ⊢
    apply h.congr_fun _ measurableSet_uIoc
    intro θ hθ; rw [uIoc_of_le Real.pi_pos.le] at hθ; simp [abs_of_pos hθ.1]
  apply IntervalIntegrable.trans (b := 0) _ hpos
  rw [IntervalIntegrable.iff_comp_neg,neg_zero,neg_neg]
  simpa only [abs_neg] using hpos.symm

end RadicalIteration

end

section

open Filter Real Complex Metric Set MeasureTheory
open scoped Topology
namespace RadicalIteration

theorem q123 (n : ℕ) :
    Tendsto (fun k => q80 (deriv q116) n (q83 k)) atTop
      (𝓝 (q80 (deriv q116) n 1)) := by
  obtain ⟨C,hC,hg⟩ := q121
  let α : ℝ := -(3/4)
  let p := fun (k : ℕ) (θ : ℝ) => circleMap 0 (q83 k) θ
  have hn (k : ℕ) (θ : ℝ) : ‖p k θ‖ = q83 k := by
    have h := circleMap_mem_sphere (0:ℂ) (by linarith [(q84 k).1] : 0 ≤ q83 k) θ
    simpa [p] using h
  have hd (k : ℕ) (θ : ℝ) : AnalyticAt ℂ q116 (p k θ) := by
    have hr := q84 k
    have hnorm := hn k θ
    apply q120 (by linarith) (norm_pos_iff.mp (by linarith))
    intro h; rw [h,norm_one] at hnorm; linarith
  have hfreq : Continuous (q78 n) := by unfold q78; fun_prop
  have hfn (θ : ℝ) : ‖q78 n θ‖ = 1 := by simp [q78,Complex.norm_exp]
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have hθabs {θ : ℝ} (hθ : θ ∈ Set.uIoc (-π) π) : |θ| ≤ π :=
    abs_le.mpr (by rw [Set.uIoc_of_le hπ] at hθ; exact ⟨hθ.1.le,hθ.2⟩)
  unfold q80
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ : ℝ => C + (16/(π^α))*|θ|^α)
  · apply Eventually.of_forall; intro k
    apply Continuous.aestronglyMeasurable
    apply hfreq.mul
    exact continuous_iff_continuousAt.mpr fun θ =>
      (hd k θ).deriv.continuousAt.comp (continuous_circleMap 0 _).continuousAt
  · apply Eventually.of_forall; intro k
    filter_upwards [volume.ae_ne (0:ℝ)] with θ hne hθ
    have hr := q84 k
    have ht := hn k θ
    have hz₁ : p k θ ≠ 1 := by intro h; rw [h,norm_one] at ht; linarith [hr.2]
    have hdist := q119 (by linarith [hr.1] : 0 ≤ q83 k) hr.2.le (hθabs hθ)
    have hpos : 0 < |θ|/π := div_pos (abs_pos.mpr hne) Real.pi_pos
    have hpow := Real.rpow_le_rpow_of_nonpos hpos hdist (by norm_num : α ≤ 0)
    rw [Real.div_rpow (abs_nonneg _) Real.pi_pos.le] at hpow
    rw [norm_mul,hfn,one_mul]
    apply (hg (p k θ) (ht.symm ▸ hr.1) (ht.symm ▸ hr.2.le) hz₁).trans
    change C+16*‖1-circleMap 0 (q83 k) θ‖^α ≤ _
    linarith [show 16*(|θ|^α/π^α) = 16/π^α*|θ|^α by ring]
  · exact intervalIntegrable_const.add (q122.const_mul _)
  · filter_upwards [volume.ae_ne (0:ℝ)] with θ hne hθ
    let z := circleMap 0 1 θ
    have hz : ‖z‖ = 1 := by simpa [z] using (circleMap_mem_sphere (0:ℂ) (by norm_num : (0:ℝ) ≤ 1) θ)
    have hz₁ : z ≠ 1 := by
      have h := q119 (r := 1) zero_le_one le_rfl (hθabs hθ)
      change |θ|/π ≤ ‖1-z‖ at h
      intro heq; rw [heq,sub_self,norm_zero] at h
      exact (not_lt_of_ge h) (div_pos (abs_pos.mpr hne) Real.pi_pos)
    have hp : Tendsto (fun k => p k θ) atTop (𝓝 z) := by
      simpa [p,z,circleMap] using ((Complex.continuous_ofReal.tendsto _).comp q85).mul_const
        (Complex.exp ((θ:ℂ)*I))
    have hcont := (q120 hz.le (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)) hz₁).deriv.continuousAt
    exact (hcont.tendsto.comp hp).const_mul _

end RadicalIteration

end

section

open Complex Metric MeasureTheory Filter Set
open scoped Topology Real
namespace RadicalIteration

theorem q124 {t : ℂ} (ht : ‖t‖ ≤ 1/32) : ‖q99 1 t‖ ≤ 1/16 := by
  have hx : q99 1 t = q88 t (-1) := by
    simp [q99,q64,q88,sub_eq_add_neg]
  have he := q89 t (-1) (by simpa using ht.trans (by norm_num : (1/32:ℝ) ≤ 1/8))
  simp only [mul_neg_one,norm_neg,neg_div,neg_neg] at he
  have ha := norm_add_le (q88 t (-1)-t/2) (t/2)
  rw [sub_add_cancel,norm_div,Complex.norm_ofNat] at ha
  rw [hx]; nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg t)]

theorem q125 {w : ℂ → ℂ} {t : ℂ} (ht₀ : t ≠ 0) (ht : ‖t‖ ≤ 17/16)
    (hw : ‖w t‖ ≤ 1/16) (n : ℕ) : ‖q94 w n t‖ ≤ 6 := by
  have hb (k : ℕ) : ‖q94 w k t‖ ≤ 6-5*(4/5:ℝ)^k := by
    induction k with
    | zero => simpa [q94,q93] using hw.trans (by norm_num : (1/16:ℝ) ≤ 6-5*1)
    | succ k ih =>
      have he := q92 ht₀ ht hw k
      change ‖q94 w (k+1) t-q94 w k t‖ ≤ (4/5:ℝ)^k at he
      have hadd := norm_add_le (q94 w (k+1) t-q94 w k t) (q94 w k t)
      rw [sub_add_cancel] at hadd
      rw [pow_succ]; linarith
  exact (hb n).trans (by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 4/5) n])

theorem q126 {t : ℂ} (ht : ‖t‖ = 1/32) (n : ℕ) :
    ‖q97 (n+1) t‖ ≤ 384 := by
  have ht₀ := norm_pos_iff.mp (show 0 < ‖t‖ by rw [ht]; norm_num)
  rw [←q101 1 n,norm_div,norm_neg,pow_one,norm_div,norm_neg,Complex.norm_ofNat,ht]
  have h := q125 ht₀ (ht.le.trans (by norm_num : (1/32:ℝ) ≤ 17/16)) (q124 ht.le) n
  linarith

end RadicalIteration

end

section

open Complex Metric MeasureTheory Filter Set
open scoped Topology Real
namespace RadicalIteration

theorem q127 {r : ℝ} (hr : 0 < r) {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {C : ℝ}
    (hc : ∀ n, ContinuousOn (f n) (sphere 0 r))
    (hb : ∀ n z, ‖z‖ = r → ‖f n z‖ ≤ C)
    (hl : ∀ z : ℂ, ‖z‖ = r → Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => ∮ z in C(0,r), f n z) atTop (𝓝 (∮ z in C(0,r), g z)) := by
  let p := circleMap 0 r
  have hm (θ : ℝ) : p θ ∈ sphere 0 r := circleMap_mem_sphere _ hr.le _
  have hn (θ : ℝ) : ‖p θ‖ = r := by simpa using hm θ
  simp only [circleIntegral,deriv_circleMap,smul_eq_mul]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => r*C)
  · apply Eventually.of_forall; intro n
    exact ((continuous_circleMap 0 r).mul_const I |>.mul
      ((hc n).comp_continuous (continuous_circleMap 0 r) hm)).aestronglyMeasurable
  · apply Eventually.of_forall; intro n
    filter_upwards with θ _
    simp only [norm_mul,Complex.norm_I,mul_one]
    change ‖p θ‖*‖f n (p θ)‖ ≤ r*C
    rw [hn]; exact mul_le_mul_of_nonneg_left (hb n _ (hn θ)) hr.le
  · exact intervalIntegrable_const
  · filter_upwards with θ _
    exact (hl _ (hn θ)).const_mul _

theorem q128 (n : ℕ) :
    (∮ z in C(0,1/32), (1/z^(n+1))*q98 z) =
      (2*(Real.pi:ℂ)*Complex.I)*((OMA.S_oeis_a351510.a n:ℂ)/4^n) := by
  let r : ℝ := 1/32
  let f := fun (m : ℕ) (z : ℂ) => (1/z^(n+1))*(q71 m z/(-z/2)^(m+1))
  have hv (m : ℕ) (z : ℂ) : q71 m z/(-z/2)^(m+1) = q97 (m+1) z := by
    rw [q71,q65,q97]
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have hc (m : ℕ) : ContinuousOn (f m) (sphere 0 r) := by
    intro z hz
    have hz' : ‖z‖ = r := by simpa using hz
    have hz₀ : z ≠ 0 := norm_pos_iff.mp (hz' ▸ hr)
    have hraw := (q73 (hz'.trans_lt hr') m).continuousAt
    exact ((continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ hz₀)).mul
      (hraw.div (((continuousAt_id.neg).div_const (2:ℂ)).pow _) (pow_ne_zero _
        (div_ne_zero (neg_ne_zero.mpr hz₀) (by norm_num))))).continuousWithinAt
  have hb (m : ℕ) (z : ℂ) (hz : ‖z‖ = r) : ‖f m z‖ ≤ (1/r^(n+1))*384 := by
    dsimp only [f]; rw [hv,norm_mul,norm_div,norm_one,norm_pow,hz]
    exact mul_le_mul_of_nonneg_left (q126 hz m) (by positivity)
  have hlim (z : ℂ) (hz : ‖z‖ = r) :
      Tendsto (fun m => f m z) atTop (𝓝 ((1/z^(n+1))*q98 z)) := by
    have hz₀ : z ≠ 0 := norm_pos_iff.mp (hz ▸ hr)
    have hz₁ : z ≠ 1 := by rintro rfl; simp [r] at hz
    have horb := (q103 hz₀ (hz.le.trans hr'.le) hz₁).2
    simpa only [f,hv] using ((tendsto_add_atTop_iff_nat 1).mpr horb).const_mul (1/z^(n+1))
  apply tendsto_nhds_unique (q127 hr hc hb hlim)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (q74 hr hr' m n hm).symm

end RadicalIteration

end

section

open Complex Metric Set
open scoped Real
namespace RadicalIteration

theorem q129 {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z ∈ sphere (0:ℂ) r, AnalyticAt ℂ f z) (n : ℕ) :
    q75 (deriv f) n r = (n+1:ℂ)*q75 f (n+1) r := by
  let a := fun z : ℂ => (1/z^(n+1))*deriv f z
  let b := fun z : ℂ => (1/z^(n+1+1))*f z
  have hn {z : ℂ} (hz : z ∈ sphere 0 r) : z ≠ 0 := by
    apply norm_pos_iff.mp; simpa [show ‖z‖ = r by simpa using hz] using hr
  have hz : (∮ z in C(0,r), a z-(n+1:ℂ)*b z) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => f z/z^(n+1)) hr.le
    intro z hz
    apply HasDerivAt.hasDerivWithinAt
    have hpow := (hasDerivAt_id z).pow (n+1)
    have hh := (ha z hz).differentiableAt.hasDerivAt.div hpow (pow_ne_zero _ (hn hz))
    convert hh using 1 <;> first | rfl | skip
    simp only [a,b,Pi.pow_apply,id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one]
    rw [pow_succ z (n+1),pow_succ z n]; field_simp [hn hz] <;> ring
  have hc {m : ℕ} {g : ℂ → ℂ} (hg : ∀ z ∈ sphere (0:ℂ) r, ContinuousAt g z) :
      ContinuousOn (fun z : ℂ => 1/z^m*g z) (sphere 0 r) := by
    intro z hz
    exact ((continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ (hn hz))).mul (hg z hz)).continuousWithinAt
  have hca : ContinuousOn a (sphere 0 r) := hc (fun z hz => (ha z hz).deriv.continuousAt)
  have hcb : ContinuousOn b (sphere 0 r) := hc (fun z hz => (ha z hz).continuousAt)
  rw [circleIntegral.integral_sub (hca.circleIntegrable hr.le) ((hcb.const_mul _).circleIntegrable hr.le),
      circleIntegral.integral_const_mul] at hz
  exact sub_eq_zero.mp hz

theorem q130 {t : ℂ} (ht₀ : t ≠ 0) (ht : ‖t‖ < 1) : AnalyticAt ℂ q116 t := by
  have ht₁ : t ≠ 1 := by rintro rfl; simp at ht
  apply (q103 ht₀ ht.le ht₁).1.add
  apply (analyticAt_const.sub analyticAt_id).clog
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -t) (by simpa)

theorem q131 {r : ℝ} (hr₀ : 1/32 ≤ r) (hr : r < 1) (n : ℕ) :
    q75 (deriv q116) n r =
      (2*(Real.pi:ℂ)*I)*((n+1:ℂ)*((OMA.S_oeis_a351510.a (n+1):ℂ)/4^(n+1))-1) := by
  have hrpos : 0 < r := by linarith
  have hall {z : ℂ} (h₁ : (1/32:ℝ) ≤ ‖z‖) (h₂ : ‖z‖ ≤ r) : AnalyticAt ℂ q98 z := by
    have hz := h₂.trans_lt hr
    exact (q103 (norm_pos_iff.mp (by linarith)) hz.le (by rintro rfl; simp at hz)).1
  have hnorm {z : ℂ} (hz : z ∈ sphere 0 r) : ‖z‖ = r := by simpa using hz
  have hz₀ {z : ℂ} (hz : z ∈ sphere 0 r) : z ≠ 0 := norm_pos_iff.mp ((hnorm hz).symm ▸ hrpos)
  rw [q129 hrpos (fun z hz => q130 (hz₀ hz) ((hnorm hz).trans_lt hr))]
  have hbase := q76 (f := q98) (by norm_num : (0:ℝ) < 1/32) hr₀
    (fun _ h₁ h₂ => (hall h₁ h₂).differentiableAt) (n+1)
  have heq : q75 q116 (n+1) r =
      q75 q98 (n+1) r + q75 (fun z => Complex.log (1-z)) (n+1) r := by
    unfold q75 q116
    simp_rw [mul_add]
    apply circleIntegral.integral_add
    · apply ContinuousOn.circleIntegrable hrpos.le
      intro z hz
      have he := hnorm hz
      exact ((continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ (hz₀ hz))).mul
        (hall (he.symm ▸ hr₀) he.le).continuousAt).continuousWithinAt
    · apply ContinuousOn.circleIntegrable hrpos.le
      intro z hz
      apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ (hz₀ hz))).mul
      apply (continuousAt_id.const_sub (1:ℂ)).clog
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -z) (by simpa using (hnorm hz).trans_lt hr)
  rw [heq,hbase,q77 hrpos hr,show q75 q98 (n+1) (1/32) = _ from q128 (n+1)]
  have hn : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn] <;> ring

end RadicalIteration

end

section

open Complex Filter
open scoped Topology
namespace RadicalIteration

noncomputable def q132 (n : ℕ) : ℂ :=
  (n+1:ℂ)*((OMA.S_oeis_a351510.a (n+1):ℂ)/4^(n+1))-1

theorem q133 (n : ℕ) :
    I*q80 (deriv q116) n 1 = (2*(Real.pi:ℂ)*I)*q132 n := by
  have hr : Tendsto (fun k => (q83 k:ℂ)^n) atTop (𝓝 (1:ℂ)) := by
    simpa using ((Complex.continuous_ofReal.tendsto _).comp q85).pow n
  have hv := (q123 n).const_mul I
  have he := hr.mul_const ((2*(Real.pi:ℂ)*I)*q132 n)
  apply tendsto_nhds_unique hv
  apply (show Tendsto (fun k => (q83 k:ℂ)^n*((2*(Real.pi:ℂ)*I)*q132 n))
    atTop (𝓝 ((2*(Real.pi:ℂ)*I)*q132 n)) by simpa using he).congr
  intro k
  have h := q84 k
  rw [←q82 _ _ (by linarith [h.1] : 0 < q83 k),
      q131 (by linarith [h.1]) h.2]; rfl

theorem q134 :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a351510.a n:ℝ)/((4:ℝ)^n/(n:ℝ))) atTop (𝓝 1) := by
  let C : ℂ := 2*(Real.pi:ℂ)*I
  have hC : C ≠ 0 := by simp [C,Real.pi_ne_zero]
  have hf := q79 (fun θ => deriv q116 (circleMap 0 1 θ))
  have hc : Tendsto (fun n => q132 n) atTop (𝓝 0) := by
    have hh := (hf.const_mul I).div_const C
    apply (show Tendsto (fun n => I*q80 (deriv q116) n 1/C) atTop (𝓝 0) by simpa [q80] using hh).congr
    intro n; rw [q133]; change C*q132 n/C = _; field_simp
  have hv := Complex.continuous_re.continuousAt.tendsto.comp (hc.add_const 1)
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hh : Tendsto (fun n => (q132 n+1).re) atTop (𝓝 1) := by
    simpa only [Function.comp_def,zero_add,Complex.one_re] using hv
  apply hh.congr
  intro n
  unfold q132
  rw [sub_add_cancel]
  have heq : ((n+1:ℂ)*((OMA.S_oeis_a351510.a (n+1):ℂ)/4^(n+1))) =
      (((n+1:ℝ)*((OMA.S_oeis_a351510.a (n+1):ℝ)/4^(n+1)):ℝ):ℂ) := by push_cast; rfl
  rw [heq,Complex.ofReal_re,Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring

end RadicalIteration

theorem OMA.solution : type_of% @OMA.S_oeis_a351510.main :=
  RadicalIteration.q134

end
