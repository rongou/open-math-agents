import OMAStatements.S_mo_275705

/-!
The displaced cosine sum satisfies the homogeneous second-order difference
equation between consecutive multiples of p by roots-of-unity orthogonality.
At the endpoints its values are multiples of the diagonal Green function.
Hyperbolic-sine interpolation solves this boundary problem. The first step at
the origin fixes the diagonal normalization. Angle addition identifies both
the corrected hyperbolic expression and the Chebyshev expression. An exact
three-vertex evaluation detects the factor of two in the printed expression.
-/
section
noncomputable section
open Real Finset
open scoped Real
namespace OMA.S_mo_275705

/-- Spectral side of (44), with t = 2γ and φ = 2πα. The equivalent
denominator 2(cosh t - cos θ) is the doubled-angle form of (42). -/
def spectral (p : ℕ) (j : ℤ) (φ t : ℝ) : ℝ :=
  (∑ n ∈ range p, let θ := (2*π*n + φ)/p
                  Real.cos (j*θ)/(Real.cosh t - Real.cos θ)) / (2*p)

lemma log_values : Real.cosh (Real.log 2) = 5/4 ∧ Real.sinh (Real.log 2) = 3/4 := by
  norm_num [Real.cosh_eq,Real.sinh_eq,Real.exp_neg,Real.exp_log]

lemma middle_witness (d : ℝ) : hyperbolic 3 1 1 (π/2) (Real.log 2) d = -d*(16/65) := by
  unfold hyperbolic
  norm_num [Real.cosh_three_mul,log_values.1,log_values.2]
  ring

lemma spectral_witness : spectral 3 4 (π/2) (Real.log 2) = -(8/65) := by
  have c₀ : Real.cos (π/6)=Real.sqrt 3/2 := Real.cos_pi_div_six
  have c₁ : Real.cos (5*π/6) = -Real.sqrt 3/2 := by
    rw [show 5*π/6 = π - π/6 by ring,Real.cos_pi_sub,c₀];ring
  have c₂ : Real.cos (3*π/2) = 0 := by
    rw [show 3*π/2 = π/2+π by ring,Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]
  have h₀ : Real.cos (2*π/3) = -(1/2) := by
    rw [show 2*π/3 = π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have h₁ : Real.cos (10*π/3) = -(1/2) := by
    rw [show 10*π/3 = (π/3+π)+2*π by ring,Real.cos_add_two_pi,Real.cos_add_pi,Real.cos_pi_div_three]
  have h₂ : Real.cos (6*π) = 1 := by
    convert Real.cos_nat_mul_two_pi 3 using 2 <;> norm_num <;> ring
  unfold spectral
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  norm_num only [Finset.sum_range_zero,zero_add,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    Int.cast_ofNat, mul_zero, mul_one, log_values.1]
  ring_nf at c₀ c₁ c₂ h₀ h₁ h₂ ⊢
  rw [c₀,c₁,c₂,h₀,h₁,h₂]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hlt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hn := Real.sqrt_nonneg 3
  clear c₀ c₁ c₂ h₀ h₁ h₂
  generalize hx : Real.sqrt 3 = x at *
  field_simp (disch := first | positivity | nlinarith) <;> nlinarith

end OMA.S_mo_275705
end

section
noncomputable section
open Real Finset
open scoped Real
namespace OMA.S_mo_275705

lemma doubled (x γ : ℝ) :
    Real.cosh (2*γ) - Real.cos (2*x) =
      2*((Real.sin x)^2 + (Real.sinh γ)^2) := by
  rw [Real.cosh_two_mul,Real.cos_two_mul_eq_one_sub]
  linarith [Real.cosh_sq_sub_sinh_sq γ]

lemma same_spectrum (p : ℕ) (j : ℤ) (α γ : ℝ) :
    displayedSpectrum p j α γ = spectral p j (2*π*α) (2*γ) := by
  unfold displayedSpectrum spectral
  have hh (n : ℕ) :
      let θ := (2*π*n + 2*π*α)/p
      Real.cos (j*θ)/(Real.cosh (2*γ) - Real.cos θ) =
        (1/2)* (Real.cos (2*π*(n+α)*j/p) /
        ((Real.sin (π*(n+α)/p))^2 + (Real.sinh γ)^2)) := by
    dsimp
    rw [show (2*π*(n:ℝ)+2*π*α)/(p:ℝ) = 2*(π*(n+α)/p) by ring,doubled]
    rw [show (j:ℝ)*(2*(π*(n+α)/p)) = 2*π*(n+α)*j/p by ring]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp_rw [hh]
  rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem printed_mismatch :
    displayedSpectrum 3 4 (1/4) (Real.log 2/2) = -(8/65) ∧
    hyperbolic 3 1 1 (2*π*(1/4)) (2*(Real.log 2/2)) 1 = -(16/65) := by
  rw [same_spectrum,show 2*π*(1/4)=π/2 by ring,
    show 2*(Real.log 2/2)=Real.log 2 by ring,spectral_witness,middle_witness]
  norm_num

end OMA.S_mo_275705
end

section
noncomputable section
open Real Finset
open scoped Real
namespace OMA.S_mo_275705

lemma sinh_rec (x t : ℝ) :
    Real.sinh (x+2*t) = 2*Real.cosh t*Real.sinh (x+t) - Real.sinh x := by
  rw [show x+2*t=(x+t)+t by ring,Real.sinh_add,Real.cosh_add,Real.sinh_add]
  linear_combination -Real.sinh x * (Real.cosh_sq_sub_sinh_sq t)

lemma sequence_terms (u : ℕ → ℝ) (t : ℝ) (p : ℕ)
    (rec : ∀ k, k+2 ≤ p → u (k+2) = 2*Real.cosh t * u (k+1) - u k) :
    ∀ k ≤ p, Real.sinh t*u k =
      Real.sinh ((k:ℝ)*t)*u 1 - Real.sinh (((k:ℝ)-1)*t)*u 0 := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h₀ h₁ =>
    intro hk
    have e₀ := h₀ (by omega)
    have e₁ := h₁ (by omega)
    rw [rec k hk]
    push_cast at e₁ ⊢
    have s₀ := sinh_rec ((k:ℝ)*t) t
    have s₁ := sinh_rec (((k:ℝ)-1)*t) t
    ring_nf at s₀ s₁ e₀ e₁ ⊢
    linear_combination 2*Real.cosh t*e₁ - e₀ - u 1*s₀ + u 0*s₁

lemma sinh_det (P R t : ℝ) :
    Real.sinh R * Real.sinh (P-t) - Real.sinh P * Real.sinh (R-t) =
    Real.sinh (P-R)*Real.sinh t := by
  simp only [Real.sinh_sub];ring

lemma interpolate (u : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (p r : ℕ) (hr : r ≤ p)
    (rec : ∀ k, k+2 ≤ p → u (k+2) = 2*Real.cosh t * u (k+1) - u k) :
    Real.sinh ((p:ℝ)*t)*u r = Real.sinh (((p:ℝ)-r)*t)*u 0 +
      Real.sinh ((r:ℝ)*t)*u p := by
  apply mul_left_cancel₀ (Real.sinh_pos_iff.mpr ht).ne'
  have hp' := sequence_terms u t p rec p le_rfl
  have hr' := sequence_terms u t p rec r hr
  have hd := sinh_det ((p:ℝ)*t) ((r:ℝ)*t) t
  simp only [sub_mul,one_mul] at hp' hr' ⊢
  linear_combination Real.sinh ((p:ℝ)*t)*hr' - Real.sinh ((r:ℝ)*t)*hp' + u 0*hd

end OMA.S_mo_275705
end

section
noncomputable section
open Real Finset
open scoped Real
namespace OMA.S_mo_275705

def phase (p n : ℕ) (φ : ℝ) : ℝ := (2*π*n+φ)/p

lemma cos_wrap {p : ℕ} (hp : 0 < p) (J : ℤ) (r n : ℕ) (φ : ℝ) :
    Real.cos (((J:ℝ)*p+r)*phase p n φ) =
      Real.cos (φ*J+(r:ℝ)*phase p n φ) := by
  rw [← Real.cos_add_int_mul_two_pi (φ*J+(r:ℝ)*phase p n φ) (J*(n:ℤ))]
  congr 1
  unfold phase
  push_cast
  field_simp
  ring

lemma mode_zero {p r : ℕ} (hr : 0 < r) (hrp : r < p) (x φ : ℝ) :
    ∑ n ∈ range p, Real.cos (x+(r:ℝ)*phase p n φ) = 0 := by
  have hp : p ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2*π*Complex.I/p)
  have hz : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp _ hp
  have hne : ζ^r ≠ 1 := fun e ↦ (Nat.le_of_dvd hr ((hz.pow_eq_one_iff_dvd r).mp e)).not_gt hrp
  have hzero : ∑ n ∈ range p,(ζ^r)^n=0 := by
    rw [geom_sum_eq hne,← pow_mul,Nat.mul_comm, pow_mul,hz.pow_eq_one,one_pow,sub_self,zero_div]
  let A := Complex.exp (((x + r*φ/p : ℝ):ℂ)*Complex.I)
  have term (n : ℕ) : Complex.exp (((x+(r:ℝ)*phase p n φ : ℝ):ℂ)*Complex.I) =
      A * (ζ^r)^n := by
    unfold A ζ phase
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : (∑ n ∈ range p, Complex.exp (((x+(r:ℝ)*phase p n φ:ℝ):ℂ)*Complex.I)) = 0 := by
    simp_rw [term,← Finset.mul_sum,hzero,mul_zero]
  have h := congrArg Complex.re hsum
  have hreal (y : ℝ) : (Complex.exp ((y:ℂ)*Complex.I)).re = Real.cos y := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
    rfl
  simpa only [Complex.re_sum,hreal,Complex.zero_re] using h

lemma shifted_zero {p r : ℕ} (hr : 0 < r) (hrp : r < p) (J : ℤ) (φ : ℝ) :
    ∑ n ∈ range p, Real.cos (((J:ℝ)*p+r)*phase p n φ) = 0 := by
  simp_rw [cos_wrap (by omega : 0 < p)]
  exact mode_zero hr hrp _ _

end OMA.S_mo_275705
end

section
noncomputable section
open Real Finset
open scoped Real
namespace OMA.S_mo_275705

def block (p : ℕ) (J : ℤ) (φ t : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ range p, Real.cos (((J:ℝ)*p+k)*phase p n φ) /
    (Real.cosh t - Real.cos (phase p n φ))

lemma denom {t : ℝ} (ht : 0 < t) (θ : ℝ) : 0 < Real.cosh t - Real.cos θ :=
  sub_pos.mpr ((Real.cos_le_one θ).trans_lt (Real.one_lt_cosh.mpr ht.ne'))

lemma trig_step (y θ : ℝ) :
    Real.cos ((y+2)*θ) = 2*Real.cos θ*Real.cos ((y+1)*θ) - Real.cos (y*θ) := by
  have h := Real.cos_add_cos ((y+2)*θ) (y*θ)
  rw [show ((y+2)*θ + y*θ)/2=(y+1)*θ by ring,show ((y+2)*θ-y*θ)/2=θ by ring] at h
  linarith only [h,mul_comm (Real.cos θ) (Real.cos ((y+1)*θ))]

lemma block_rec {p : ℕ} (J : ℤ) (φ : ℝ) {t : ℝ} (ht : 0<t)
    (k : ℕ) (hk : k+2 ≤ p) :
    block p J φ t (k+2) = 2*Real.cosh t*block p J φ t (k+1) - block p J φ t k := by
  have zero := shifted_zero (Nat.succ_pos k) (by omega : k+1 < p) J φ
  unfold block
  rw [show (2*Real.cosh t * _ - _) = (2*Real.cosh t * (∑ n ∈ range p,
      Real.cos (((J:ℝ)*p+(k+1:ℕ))*phase p n φ)/(Real.cosh t-Real.cos (phase p n φ))) -
      (∑ n ∈ range p,Real.cos (((J:ℝ)*p+k)*phase p n φ)/(Real.cosh t-Real.cos (phase p n φ)))) -
      2*(∑ n ∈ range p,Real.cos (((J:ℝ)*p+(k+1:ℕ))*phase p n φ)) by rw [zero];ring]
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  let θ := phase p n φ
  have h := trig_step ((J:ℝ)*p+k) θ
  change Real.cos (((J:ℝ)*p+(k+2:ℕ))*θ)/(Real.cosh t-Real.cos θ) = _
  push_cast
  simp only [← add_assoc]
  rw [h]
  dsimp only [θ]
  field_simp [(denom ht _).ne']
  ring

lemma block_left {p : ℕ} (hp : 0 < p) (J : ℤ) (φ t : ℝ) :
    block p J φ t 0 = Real.cos (φ*J)*block p 0 φ t 0 := by
  unfold block
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [cos_wrap hp J 0 n φ]
  simp [div_eq_mul_inv]

lemma block_right {p : ℕ} (hp : 0 < p) (J : ℤ) (φ t : ℝ) :
    block p J φ t p = Real.cos (φ*(J+1))*block p 0 φ t 0 := by
  have e := block_left hp (J+1) φ t
  push_cast at e
  rw [← e]
  unfold block
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring_nf

lemma first_step (p : ℕ) (φ : ℝ) {t : ℝ} (ht : 0<t) :
    block p 0 φ t 1 = Real.cosh t * block p 0 φ t 0 - p := by
  have hc : (p:ℝ) = ∑ _ ∈ range p,(1:ℝ) := by simp
  unfold block
  rw [Finset.mul_sum, hc, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Int.cast_zero,Nat.cast_one,Nat.cast_zero,zero_mul,zero_add,one_mul,Real.cos_zero]
  field_simp [(denom ht _).ne']
  ring_nf

end OMA.S_mo_275705
end

section
noncomputable section
open Real Finset
open scoped Real
namespace OMA.S_mo_275705

lemma diagonal {p : ℕ} (hp : 0 < p) (φ : ℝ) {t : ℝ} (ht : 0<t) :
    Real.sinh t * (Real.cosh ((p:ℝ)*t)-Real.cos φ) * block p 0 φ t 0 =
      p*Real.sinh ((p:ℝ)*t) := by
  have h := interpolate (block p 0 φ t) ht p 1 (by omega)
    (block_rec 0 φ ht)
  rw [first_step p φ ht,block_right hp] at h
  simp only [Nat.cast_one,Int.cast_zero,zero_add,mul_one,one_mul,
    sub_mul,Real.sinh_sub] at h
  linear_combination h

/-- Symmetric hyperbolic-sine form, equivalent to the last expression of (44). -/
def closedForm (p r : ℕ) (J : ℤ) (φ t : ℝ) : ℝ :=
  (Real.cos (φ*J)*Real.sinh (((p:ℝ)-r)*t) +
   Real.cos (φ*((J:ℝ)+1))*Real.sinh ((r:ℝ)*t)) /
    (2*Real.sinh t*(Real.cosh ((p:ℝ)*t)-Real.cos φ))

lemma spectral_closed {p : ℕ} (hp : 0 < p) (J : ℤ) (r : ℕ) (hr : r ≤ p)
    (φ : ℝ) {t : ℝ} (ht : 0<t) :
    spectral p (J*(p:ℤ)+r) φ t = closedForm p r J φ t := by
  have h := interpolate (block p J φ t) ht p r hr (block_rec J φ ht)
  rw [block_left hp,block_right hp] at h
  have hdiag := diagonal hp φ ht
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hpt : 0 < (p:ℝ)*t := mul_pos hp' ht
  have hD := denom hpt φ
  have hs := Real.sinh_pos_iff.mpr ht
  have hsP := Real.sinh_pos_iff.mpr hpt
  have hb : spectral p (J*(p:ℤ)+r) φ t = block p J φ t r/(2*p) := by
    unfold spectral block phase
    push_cast
    rfl
  rw [hb]
  unfold closedForm
  field_simp [hp'.ne',hs.ne',hD.ne']
  apply mul_left_cancel₀ hsP.ne'
  linear_combination Real.sinh t*(Real.cosh ((p:ℝ)*t)-Real.cos φ)*h +
    (Real.cos (φ*J)*Real.sinh (((p:ℝ)-r)*t) +
    Real.cos (φ*((J:ℝ)+1))*Real.sinh ((r:ℝ)*t))*hdiag

lemma closed_eq_half {p : ℕ} (hp : 0<p) (r : ℕ) (J : ℤ) (φ : ℝ) {t : ℝ}
    (ht : 0<t) : closedForm p r J φ t = hyperbolic p r J φ t (1/2) := by
  have hpt : 0 < (p:ℝ)*t := by positivity
  have hd := (denom hpt φ).ne'
  have hs := (Real.sinh_pos_iff.mpr ht).ne'
  unfold closedForm hyperbolic
  rw [sub_mul,Real.sinh_sub,mul_add,mul_one,Real.cos_add]
  field_simp [hd,hs]
  ring

theorem corrected {p r : ℕ} (hr : r < p) (J : ℤ) (α : ℝ) {γ : ℝ} (hγ : 0<γ) :
    displayedSpectrum p (J*(p:ℤ)+r) α γ =
      hyperbolic p r J (2*π*α) (2*γ) (1/2) := by
  rw [same_spectrum,spectral_closed (by omega) J r hr.le _ (by positivity),
    closed_eq_half (by omega) _ _ _ (by positivity)]

end OMA.S_mo_275705
end

section
noncomputable section
open Real Polynomial.Chebyshev
open scoped Real
namespace OMA.S_mo_275705

lemma cheb_closed (p r : ℕ) (J : ℤ) (φ : ℝ) {t : ℝ} (ht : 0 < t) :
    chebForm p r J φ t = closedForm p r J φ t := by
  have h (n : ℤ) : (U ℝ n).eval (Real.cosh t) = Real.sinh (((n:ℝ)+1)*t)/Real.sinh t :=
    (eq_div_iff (Real.sinh_pos_iff.mpr ht).ne').mpr (U_real_cosh t n)
  unfold chebForm closedForm
  rw [h,h,T_real_cosh]
  push_cast
  rw [show ((p:ℝ)-1-r+1)=(p:ℝ)-r by ring,show ((r:ℝ)-1+1)=(r:ℝ) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem spectral_cheb {p r : ℕ} (hr : r < p) (J : ℤ) (α : ℝ) {γ : ℝ} (hγ : 0<γ) :
    displayedSpectrum p (J*(p:ℤ)+r) α γ = chebForm p r J (2*π*α) (2*γ) := by
  rw [same_spectrum,spectral_closed (by omega) J r hr.le _ (by positivity),
    cheb_closed _ _ _ _ (by positivity)]
/-- The precise cases where the erroneous middle expression gives the right answer. -/
theorem printed_cases {p r : ℕ} (hr : r<p) (J : ℤ) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    displayedSpectrum p (J*(p:ℤ)+r) α γ = hyperbolic p r J (2*π*α) (2*γ) 1 ↔
      r = 0 ∨ Real.sin (2*π*α*J) = 0 ∨ Real.sin (2*π*α) = 0 := by
  rw [corrected hr J α hγ]
  let t := 2*γ
  let φ := 2*π*α
  have ht : 0 < t := by dsimp [t];positivity
  have hp : 0 < p := by omega
  have hd := (denom (show 0<(p:ℝ)*t by positivity) φ).ne'
  have hs := (Real.sinh_pos_iff.mpr ht).ne'
  change hyperbolic p r J φ t (1/2) = hyperbolic p r J φ t 1 ↔ _
  unfold hyperbolic
  constructor
  · intro h
    have hz : Real.sin (φ*J)*Real.sin φ*Real.sinh ((r:ℝ)*t) = 0 := by
      have hh := (div_left_inj' (mul_ne_zero hs hd)).mp (sub_right_inj.mp h)
      linear_combination -2*hh
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · left
      by_contra hn
      exact (Real.sinh_pos_iff.mpr (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) ht)).ne' h
  · rintro (h|h|h)
    · subst r; simp
    · change Real.sin (φ*J) = 0 at h
      simp [h]
    · change Real.sin φ = 0 at h
      simp [h]
end OMA.S_mo_275705
end

open OMA.S_mo_275705 in
theorem OMA.solution : type_of% @OMA.S_mo_275705.main := by
  refine ⟨printed_mismatch, ?_⟩
  intro p r hr J α γ hγ
  exact ⟨corrected hr J α hγ, spectral_cheb hr J α hγ, printed_cases hr J α hγ⟩
