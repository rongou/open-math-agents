import OMAStatements.S_mo_279043
import Mathlib

-- Problem: mo-279043
-- Upstream: https://mathoverflow.net/questions/279043
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_279043
open OMA.S_mo_279043 Matrix
open scoped Matrix

theorem unit_mul {R : Type} [CommRing R] {a : R} (h : IsUnit a) :
    (↑h.unit⁻¹ : R) * a = 1 := by
  calc
    _ = (↑h.unit⁻¹ : R) * ↑h.unit := congrArg (fun t => (↑h.unit⁻¹ : R) * t) h.unit_spec.symm
    _ = _ := by simp

theorem action_mul {R : Type} [CommRing R] (M : GL (Fin 2) R) (z : R)
    (h : IsUnit (M.1 1 0 * z + M.1 1 1)) :
    homographyAct M z h * (M.1 1 0 * z + M.1 1 1) = M.1 0 0 * z + M.1 0 1 := by
  rw [homographyAct, mul_assoc, unit_mul, mul_one]

theorem action_diff {R : Type} [CommRing R] (M : GL (Fin 2) R) (x y : R)
    (hx : IsUnit (M.1 1 0 * x + M.1 1 1)) (hy : IsUnit (M.1 1 0 * y + M.1 1 1)) :
    (homographyAct M x hx - homographyAct M y hy) *
      ((M.1 1 0 * x + M.1 1 1) * (M.1 1 0 * y + M.1 1 1)) =
        M.1.det * (x-y) := by
  rw [Matrix.det_fin_two]
  linear_combination (M.1 1 0 * y + M.1 1 1) * action_mul M x hx -
    (M.1 1 0 * x + M.1 1 1) * action_mul M y hy

theorem act_comp :
(∀ (R : Type) [CommRing R] (M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) R) (z : R)
      (h₂ : IsUnit (M₂.1 1 0 * z + M₂.1 1 1))
      (h₁ : IsUnit (M₁.1 1 0 * homographyAct M₂ z h₂ + M₁.1 1 1))
      (h₁₂ : IsUnit ((M₁ * M₂).1 1 0 * z + (M₁ * M₂).1 1 1)),
      homographyAct (M₁ * M₂) z h₁₂ = homographyAct M₁ (homographyAct M₂ z h₂) h₁) := by
  intro R _ M N z hN hM hMN
  apply hN.mul_right_cancel
  apply hMN.mul_right_cancel
  have hn := action_mul N z hN
  have hm := action_mul M _ hM
  have hmn := action_mul (M*N) z hMN
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hmn ⊢
  linear_combination (M.1 1 1 + M.1 1 0 * homographyAct N z hN) * 0 * hn +
    (N.1 1 0 * z + N.1 1 1) * hmn -
    (N.1 1 0 * z + N.1 1 1)^2 * hm -
    (N.1 1 0 * z + N.1 1 1) * (M.1 0 0 - homographyAct M _ hM * M.1 1 0) * hn

theorem cr_mul {R : Type} [CommRing R] (x y z w : R)
    (hx : IsUnit (x-w)) (hy : IsUnit (y-z)) :
    crossRatio x y z w hx hy * ((x-w)*(y-z)) = (x-z)*(y-w) := by
  rw [crossRatio]
  calc
    _ = (x-z)*(y-w) * ((↑hx.unit⁻¹ * (x-w)) * (↑hy.unit⁻¹ * (y-z))) := by ring
    _ = _ := by rw [unit_mul, unit_mul]; ring

theorem act_cr :
(∀ (R : Type) [CommRing R] (M : Matrix.GeneralLinearGroup (Fin 2) R) (z₁ z₂ z₃ z₄ : R)
      (h₁ : IsUnit (M.1 1 0 * z₁ + M.1 1 1)) (h₂ : IsUnit (M.1 1 0 * z₂ + M.1 1 1))
      (h₃ : IsUnit (M.1 1 0 * z₃ + M.1 1 1)) (h₄ : IsUnit (M.1 1 0 * z₄ + M.1 1 1))
      (h14 : IsUnit (z₁ - z₄)) (h23 : IsUnit (z₂ - z₃)),
      ∃ (h14' : IsUnit (homographyAct M z₁ h₁ - homographyAct M z₄ h₄))
        (h23' : IsUnit (homographyAct M z₂ h₂ - homographyAct M z₃ h₃)),
        crossRatio (homographyAct M z₁ h₁) (homographyAct M z₂ h₂)
          (homographyAct M z₃ h₃) (homographyAct M z₄ h₄) h14' h23' =
          crossRatio z₁ z₂ z₃ z₄ h14 h23) := by
  intro R _ M x y z w hx hy hz hw hxw hyz
  have hd : IsUnit M.1.det := (M.det).isUnit
  have hdiff (u v : R) (hu : IsUnit (M.1 1 0 * u + M.1 1 1))
      (hv : IsUnit (M.1 1 0 * v + M.1 1 1)) (huv : IsUnit (u-v)) :
      IsUnit (homographyAct M u hu - homographyAct M v hv) := by
    have he := action_diff M u v hu hv
    exact isUnit_of_mul_isUnit_left (he ▸ hd.mul huv)
  refine ⟨hdiff x w hx hw hxw, hdiff y z hy hz hyz, ?_⟩
  have e14 := action_diff M x w hx hw
  have e23 := action_diff M y z hy hz
  have e13 := action_diff M x z hx hz
  have e24 := action_diff M y w hy hw
  have p := cr_mul x y z w hxw hyz
  have q := cr_mul _ _ _ _ (hdiff x w hx hw hxw) (hdiff y z hy hz hyz)
  apply (hd.mul hd |>.mul (hxw.mul hyz)).mul_right_cancel
  calc
    _ = crossRatio (homographyAct M x hx) (homographyAct M y hy)
        (homographyAct M z hz) (homographyAct M w hw) _ _ *
        ((homographyAct M x hx - homographyAct M w hw) *
         (homographyAct M y hy - homographyAct M z hz)) *
        ((M.1 1 0 * x + M.1 1 1) * (M.1 1 0 * w + M.1 1 1) *
         ((M.1 1 0 * y + M.1 1 1) * (M.1 1 0 * z + M.1 1 1))) := by
      linear_combination -crossRatio (homographyAct M x hx) (homographyAct M y hy)
        (homographyAct M z hz) (homographyAct M w hw) (hdiff x w hx hw hxw) (hdiff y z hy hz hyz) *
        (M.1.det * (y-z) * e14 + ((homographyAct M x hx - homographyAct M w hw) *
          ((M.1 1 0 * x + M.1 1 1) * (M.1 1 0 * w + M.1 1 1))) * e23)
    _ = _ := by
      rw [q]
      calc
        _ = ((homographyAct M x hx - homographyAct M z hz) *
              ((M.1 1 0 * x + M.1 1 1) * (M.1 1 0 * z + M.1 1 1))) *
            ((homographyAct M y hy - homographyAct M w hw) *
              ((M.1 1 0 * y + M.1 1 1) * (M.1 1 0 * w + M.1 1 1))) := by ring
        _ = _ := by rw [e13,e24]; linear_combination -(M.1.det^2) * p

open PowerSeries in
theorem dd_zero {K : Type} [Field K] (f : PowerSeries K) (u v : K) :
    (divDiff f u v).coeff 0 = f.coeff 1 := by
  simp [divDiff]

open PowerSeries in
theorem dd_one {K : Type} [Field K] (f : PowerSeries K) (u v : K) :
    (divDiff f u v).coeff 1 = f.coeff 2 * (u+v) := by
  simp [divDiff, Finset.sum_range_succ, add_comm]

open PowerSeries in
theorem dd_two {K : Type} [Field K] (f : PowerSeries K) (u v : K) :
    (divDiff f u v).coeff 2 = f.coeff 3 * (u^2+u*v+v^2) := by
  simp only [divDiff, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one, zero_add]
  ring

open PowerSeries in
theorem ps_mul_zero {K : Type} [Field K] (f g : PowerSeries K) :
    (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp [PowerSeries.coeff_mul]

open PowerSeries in
theorem ps_mul_one {K : Type} [Field K] (f g : PowerSeries K) :
    (f*g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]

open PowerSeries in
theorem ps_mul_two {K : Type} [Field K] (f g : PowerSeries K) :
    (f*g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

theorem ps_part :
(∀ (K : Type) [Field K] [CharZero K] (f : PowerSeries K) (u₁ u₂ u₃ u₄ : K),
      f.coeff 1 ≠ 0 →
      (∀ u v : K, PowerSeries.rescale u f - PowerSeries.rescale v f =
        (PowerSeries.C (u - v) * PowerSeries.X) * divDiff f u v) ∧
      ∃ (hD : IsUnit (divDiff f u₁ u₄ * divDiff f u₂ u₃)),
        let R := (divDiff f u₁ u₃ * divDiff f u₂ u₄) * ↑hD.unit⁻¹
        R.coeff 0 = 1 ∧ R.coeff 1 = 0 ∧
        R.coeff 2 = ((u₁ - u₂) * (u₃ - u₄) / 6) *
          schwarzianJet (f.coeff 1) (2 * f.coeff 2) (6 * f.coeff 3)) := by
  intro K _ _ f u v w t hf
  constructor
  · intro x y
    ext n
    cases n with
    | zero => rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, mul_assoc]; simp
    | succ n =>
      rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, divDiff, PowerSeries.coeff_mk]
      have e := geom_sum₂_mul x y (n+1)
      simp only [Nat.add_sub_cancel] at e
      linear_combination -(f.coeff (n+1)) * e
  have hD : IsUnit (divDiff f u t * divDiff f v w) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ps_mul_zero, dd_zero, dd_zero]
    exact (isUnit_iff_ne_zero.mpr hf).mul (isUnit_iff_ne_zero.mpr hf)
  refine ⟨hD, ?_⟩
  let R := (divDiff f u w * divDiff f v t) * (↑hD.unit⁻¹ : PowerSeries K)
  change R.coeff 0 = 1 ∧ R.coeff 1 = 0 ∧ _
  have e : R * (divDiff f u t * divDiff f v w) = divDiff f u w * divDiff f v t := by
    dsimp [R]
    rw [mul_assoc, unit_mul, mul_one]
  have e0 := congrArg (PowerSeries.coeff 0) e
  have e1 := congrArg (PowerSeries.coeff 1) e
  have e2 := congrArg (PowerSeries.coeff 2) e
  simp only [ps_mul_zero, dd_zero] at e0
  have r0 : R.coeff 0 = 1 := (mul_right_cancel₀ (mul_ne_zero hf hf)) (by simpa using e0)
  simp only [ps_mul_one, ps_mul_zero, dd_zero, dd_one, r0, one_mul] at e1
  have r1 : R.coeff 1 = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero hf hf)
    linear_combination e1
  refine ⟨r0,r1,?_⟩
  simp only [ps_mul_two, ps_mul_one, ps_mul_zero, dd_zero, dd_one, dd_two, r0, r1,
    one_mul, zero_mul, add_zero] at e2
  change R.coeff 2 = _
  unfold schwarzianJet
  apply mul_right_cancel₀ (mul_ne_zero hf hf)
  field_simp [hf]
  linear_combination 6 * e2

theorem log_schwarz {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (f : F) (hf : D f ≠ 0) :
    schwarzianDeriv D f = D (D (D f) / D f) - (D (D f) / D f)^2 / 2 := by
  rw [schwarzianDeriv, D.leibniz_div, smul_eq_mul]
  field_simp [hf]
  ring

theorem deriv_part :
(∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
      (D : Derivation K F F),
      (∀ (f a b c d : F), D f ≠ 0 →
        D a = 0 → D b = 0 → D c = 0 → D d = 0 →
        a * d - b * c ≠ 0 → c * f + d ≠ 0 →
        D ((a * f + b) / (c * f + d)) ≠ 0 ∧
        schwarzianDeriv D ((a * f + b) / (c * f + d)) = schwarzianDeriv D f) ∧
      (∀ (u₁ u₂ q : F),
        D (D u₁) + (q / 2) * u₁ = 0 →
        D (D u₂) + (q / 2) * u₂ = 0 →
        u₂ ≠ 0 → u₁ * D u₂ - u₂ * D u₁ ≠ 0 →
        D (u₁ / u₂) ≠ 0 ∧ schwarzianDeriv D (u₁ / u₂) = q) ∧
      (∀ (f w : F), D f ≠ 0 → w ^ 2 = (D f)⁻¹ →
        let u₁ := f * w
        let u₂ := w
        u₂ ≠ 0 ∧ u₁ / u₂ = f ∧ u₁ * D u₂ - u₂ * D u₁ = -1 ∧
        D (D u₁) + (schwarzianDeriv D f / 2) * u₁ = 0 ∧
        D (D u₂) + (schwarzianDeriv D f / 2) * u₂ = 0)) := by
  intro K F _ _ _ _ D
  let : CharZero F := Algebra.charZero_of_charZero K F
  have htwo : D (2:F) = 0 := by
    rw [show (2:F) = 1+1 by ring, map_add]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro f a b c d hf ha hb hc hd hdet hden
    let g := (a*f+b)/(c*f+d)
    have hDg : D g = (a*d-b*c)*D f/(c*f+d)^2 := by
      dsimp [g]
      simp only [D.leibniz_div, D.leibniz, map_add, ha, hb, hc, hd,
        smul_eq_mul, mul_zero, add_zero]
      field_simp [hden]
      ring
    have hg : D g ≠ 0 := by rw [hDg]; exact div_ne_zero (mul_ne_zero hdet hf) (pow_ne_zero _ hden)
    change D g ≠ 0 ∧ schwarzianDeriv D g = schwarzianDeriv D f
    refine ⟨hg, ?_⟩
    have hl : D (D g) / D g = D (D f) / D f - 2*c*D f/(c*f+d) := by
      rw [hDg]
      simp only [D.leibniz_div, D.leibniz, D.leibniz_pow, map_add, map_sub,
        smul_eq_mul, ha, hb, hc, hd, mul_zero, add_zero, sub_zero, Nat.reduceSub, pow_one, two_nsmul]
      have hdet' : d*a-c*b ≠ 0 := by simpa [mul_comm] using hdet
      field_simp [hden, hdet, hdet', hf]
      ring
    rw [log_schwarz D g hg, log_schwarz D f hf, hl]
    simp only [map_sub, D.leibniz_div, D.leibniz, map_add, smul_eq_mul,
      hc, hd, mul_zero, add_zero, htwo]
    field_simp [hden,hf]
    ring
  · intro u v q hu hv hn hw
    let g := u/v
    let W := v*D u-u*D v
    have Wn : W ≠ 0 := by
      intro h
      apply hw
      dsimp [W] at h
      linear_combination -h
    have hdW : D W = 0 := by
      dsimp [W]
      simp only [map_sub, D.leibniz, smul_eq_mul]
      linear_combination v*hu-u*hv
    have hDg : D g = W/v^2 := by
      dsimp [g,W]
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp [hn]
    have hg : D g ≠ 0 := by rw [hDg]; exact div_ne_zero Wn (pow_ne_zero _ hn)
    change D g ≠ 0 ∧ schwarzianDeriv D g = q
    refine ⟨hg, ?_⟩
    have hl : D (D g) / D g = -2*D v/v := by
      rw [hDg]
      simp only [D.leibniz_div, D.leibniz_pow, smul_eq_mul, hdW, mul_zero, zero_sub,
        Nat.reduceSub, pow_one, two_nsmul]
      field_simp [hn,Wn]
      ring
    rw [log_schwarz D g hg, hl]
    simp only [D.leibniz_div, D.leibniz, smul_eq_mul, map_neg, htwo,
      neg_zero, mul_zero, add_zero]
    field_simp [hn]
    linear_combination -2*v*hv
  · intro f w hf hw
    dsimp
    have hn : w ≠ 0 := by
      intro h
      simp [h] at hw
      exact hf hw.symm
    have hw' : w^2 * D f = 1 := by rw [hw, inv_mul_cancel₀ hf]
    have e := congrArg D hw'
    simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, Nat.reduceSub, pow_one,
      two_nsmul] at e
    rw [D.map_one_eq_zero] at e
    have hdw : D w = -(w * (D (D f) / D f)) / 2 := by
      have ee : (2*D f*D w+w*D (D f))*w=0 := by linear_combination e
      have ee' := (mul_eq_zero.mp ee).resolve_right hn
      field_simp [hf]
      linear_combination ee'
    have hddw : D (D w) + (schwarzianDeriv D f / 2)*w = 0 := by
      nth_rw 1 [hdw]
      rw [log_schwarz D f hf]
      simp only [D.leibniz_div, map_neg, D.leibniz, smul_eq_mul, htwo,
        mul_zero, sub_zero, hdw]
      ring
    refine ⟨hn, ?_, ?_, ?_, hddw⟩
    · field_simp [hn]
    · simp only [D.leibniz, smul_eq_mul]
      linear_combination -hw'
    · simp only [D.leibniz, map_add, smul_eq_mul]
      have h := hddw
      have hh : D (D f)*w + 2*D f*D w = 0 := by
        rw [hdw]
        field_simp [hf]
        ring
      linear_combination f*hddw + hh

theorem inverse_act {R : Type} [CommRing R] (M : GL (Fin 2) R) (x y : R)
    (h : IsUnit (M.1 1 0 * x + M.1 1 1))
    (he : y * (M.1 1 0 * x + M.1 1 1) = M.1 0 0 * x + M.1 0 1) :
    ∃ hi : IsUnit (M⁻¹.1 1 0 * y + M⁻¹.1 1 1), homographyAct M⁻¹ y hi = x := by
  have hm : (M⁻¹ * M : GL (Fin 2) R) = 1 := inv_mul_cancel M
  have h0 := congrArg (fun A : GL (Fin 2) R => A.1 0 0) hm
  have h1 := congrArg (fun A : GL (Fin 2) R => A.1 0 1) hm
  have h2 := congrArg (fun A : GL (Fin 2) R => A.1 1 0) hm
  have h3 := congrArg (fun A : GL (Fin 2) R => A.1 1 1) hm
  change (↑(M⁻¹ * M) : Matrix (Fin 2) (Fin 2) R) 0 0 = (1 : Matrix (Fin 2) (Fin 2) R) 0 0 at h0
  change (↑(M⁻¹ * M) : Matrix (Fin 2) (Fin 2) R) 0 1 = (1 : Matrix (Fin 2) (Fin 2) R) 0 1 at h1
  change (↑(M⁻¹ * M) : Matrix (Fin 2) (Fin 2) R) 1 0 = (1 : Matrix (Fin 2) (Fin 2) R) 1 0 at h2
  change (↑(M⁻¹ * M) : Matrix (Fin 2) (Fin 2) R) 1 1 = (1 : Matrix (Fin 2) (Fin 2) R) 1 1 at h3
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide, if_true, if_false] at h0 h1 h2 h3
  have hh : (M⁻¹.1 1 0 * y + M⁻¹.1 1 1) * (M.1 1 0 * x + M.1 1 1) = 1 := by
    linear_combination M⁻¹.1 1 0 * he + x*h2+h3
  have hi : IsUnit (M⁻¹.1 1 0 * y + M⁻¹.1 1 1) := isUnit_of_mul_isUnit_left (hh.symm ▸ isUnit_one)
  refine ⟨hi, ?_⟩
  apply h.mul_right_cancel
  apply hi.mul_right_cancel
  have ee := action_mul M⁻¹ y hi
  linear_combination (M.1 1 0 * x + M.1 1 1)*ee + M⁻¹.1 0 0 * he + x*h0+h1-x*hh

open Polynomial in
noncomputable def J {K : Type} [Field K] (n : ℕ) : Polynomial K →+* JetRing K n :=
  Ideal.Quotient.mk _

open Polynomial in
theorem j_eq {K : Type} [Field K] {n : ℕ} (p q : Polynomial K) :
    J n p = J n q ↔ ∀ i < n, p.coeff i = q.coeff i := by
  rw [J, Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub, sub_eq_zero]

open Polynomial in
theorem j_pow {K : Type} [Field K] (n : ℕ) :
    (jetEps K n)^n = 0 := by
  rw [jetEps, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

open Polynomial in
theorem j_C {K : Type} [Field K] (n : ℕ) (a : K) :
    J n (C a) = algebraMap K (JetRing K n) a := by rfl

open Polynomial in
theorem j_trunc {K : Type} [Field K] (p : Polynomial K) :
    jetTrunc43 K (J 4 p) = J 3 p := by rfl

open Polynomial in
noncomputable def P {K : Type} [Field K] (a b c d : K) : Polynomial K :=
  C a + C b * X + C c * X^2 + C d * X^3

open Polynomial in
noncomputable def L {K : Type} [Field K] (a b : K) : Polynomial K :=
  C a * X + C b

open Polynomial in
theorem P_mul_L {K : Type} [Field K] (a b c d e f : K) :
    P a b c d * L e f = P (a*f) (a*e+b*f) (b*e+c*f) (c*e+d*f) + C (d*e)*X^4 := by
  unfold P L
  simp only [map_add, map_mul]
  ring

open Polynomial in
theorem P_coeff_zero {K : Type} [Field K] (a b c d : K) :
    (P a b c d).coeff 0 = a := by simp [P, coeff_X_pow]

open Polynomial in
theorem P_coeff_one {K : Type} [Field K] (a b c d : K) :
    (P a b c d).coeff 1 = b := by simp [P, coeff_C_mul, coeff_X_pow]

open Polynomial in
theorem P_coeff_two {K : Type} [Field K] (a b c d : K) :
    (P a b c d).coeff 2 = c := by simp [P, coeff_C_mul, coeff_X_pow]

open Polynomial in
theorem P_coeff_three {K : Type} [Field K] (a b c d : K) :
    (P a b c d).coeff 3 = d := by simp [P, coeff_C_mul, coeff_X_pow]

open Polynomial in
theorem j_L {K : Type} [Field K] (n : ℕ) (a b : K) :
    J n (L a b) = algebraMap K (JetRing K n) a * jetEps K n +
      algebraMap K (JetRing K n) b := by
  simp only [L, map_add, map_mul, j_C]
  rfl

open Polynomial in
theorem j_mul_L {K : Type} [Field K] (a b c d e f g h : K) (n : ℕ) (hn : n = 3 ∨ n = 4) :
    J n (P a b c d * L e f) = J n (L g h) ↔
      a*f = h ∧ a*e+b*f = g ∧ b*e+c*f = 0 ∧ (n = 4 → c*e+d*f = 0) := by
  rw [P_mul_L, j_eq]
  have eqi (i : ℕ) (hi : i < n) :
      (P (a*f) (a*e+b*f) (b*e+c*f) (c*e+d*f) + C (d*e)*X^4).coeff i =
        (P (a*f) (a*e+b*f) (b*e+c*f) (c*e+d*f)).coeff i := by
    rw [coeff_add, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, add_zero]
  simp only [L, coeff_add, coeff_C_mul, coeff_C, coeff_X]
  constructor
  · intro H
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [P_coeff_zero] using H 0 (by omega)
    · simpa [P_coeff_one] using H 1 (by omega)
    · simpa [P_coeff_two] using H 2 (by omega)
    · intro h4
      simpa [P_coeff_three] using H 3 (by omega)
  · rintro ⟨h0,h1,h2,h3⟩ i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi' with rfl|rfl|rfl|rfl
    · simpa [P_coeff_zero] using h0
    · simpa [P_coeff_one] using h1
    · simpa [P_coeff_two] using h2
    · simpa [P_coeff_three] using h3 (by omega)

open Polynomial in
theorem j_denom_unit {K : Type} [Field K] (a b : K) (hb : b ≠ 0) :
    IsUnit (J 4 (L a b)) := by
  rw [j_L]
  have hh : IsNilpotent (algebraMap K (JetRing K 4) a * jetEps K 4) :=
    ⟨4, by rw [mul_pow, j_pow, mul_zero]⟩
  exact hh.isUnit_add_right_of_commute ((isUnit_iff_ne_zero.mpr hb).map (algebraMap K _))
    (Commute.all _ _)


theorem j_action_eq {K : Type} [Field K] (M : GL (Fin 2) K)
    (h : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1))
    (a b c d : K) :
    homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) h = J 4 (P a b c d) ↔
       a * M.1 1 1 = M.1 0 1 ∧ a * M.1 1 0 + b * M.1 1 1 = M.1 0 0 ∧
       b * M.1 1 0 + c * M.1 1 1 = 0 ∧ c * M.1 1 0 + d * M.1 1 1 = 0 := by
  have e := action_mul (M.map (algebraMap K (JetRing K 4))) _ h
  have hh := j_mul_L a b c d (M.1 1 0) (M.1 1 1) (M.1 0 0) (M.1 0 1) 4 (Or.inr rfl)
  simp only [map_mul, j_L, true_implies] at hh
  change _ * (algebraMap K (JetRing K 4) (M.1 1 0) * jetEps K 4 +
    algebraMap K (JetRing K 4) (M.1 1 1)) = _ at e
  rw [show (M.map (algebraMap K (JetRing K 4))).1 0 0 = algebraMap K (JetRing K 4) (M.1 0 0) from rfl,
    show (M.map (algebraMap K (JetRing K 4))).1 0 1 = algebraMap K (JetRing K 4) (M.1 0 1) from rfl] at e
  rw [← hh]
  constructor
  · intro he
    rw [← he]
    exact e
  · intro he
    apply h.mul_right_cancel
    exact e.trans he.symm

theorem j_action_trunc {K : Type} [Field K] (M : GL (Fin 2) K)
    (h : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1))
    (a b c d : K) :
    jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) h) =
      jetTrunc43 K (J 4 (P a b c d)) ↔
       a * M.1 1 1 = M.1 0 1 ∧ a * M.1 1 0 + b * M.1 1 1 = M.1 0 0 ∧
       b * M.1 1 0 + c * M.1 1 1 = 0 := by
  have e := action_mul (M.map (algebraMap K (JetRing K 4))) _ h
  change _ * (algebraMap K (JetRing K 4) (M.1 1 0) * jetEps K 4 +
    algebraMap K (JetRing K 4) (M.1 1 1)) =
      algebraMap K (JetRing K 4) (M.1 0 0) * jetEps K 4 +
      algebraMap K (JetRing K 4) (M.1 0 1) at e
  rw [← j_L, ← j_L] at e
  have ee := congrArg (jetTrunc43 K) e
  simp only [map_mul, j_trunc] at ee
  have hu : IsUnit (J 3 (L (M.1 1 0) (M.1 1 1))) := by
    rw [← j_trunc]
    exact (show IsUnit (J 4 (L (M.1 1 0) (M.1 1 1))) from by rw [j_L]; exact h).map (jetTrunc43 K)
  have hh := j_mul_L a b c d (M.1 1 0) (M.1 1 1) (M.1 0 0) (M.1 0 1) 3 (Or.inl rfl)
  simp only [map_mul, Nat.reduceEqDiff, false_implies, and_true] at hh
  rw [j_trunc, ← hh]
  constructor
  · intro he
    rw [← he]
    exact ee
  · intro he
    exact hu.mul_right_cancel (ee.trans he.symm)

open Polynomial in
theorem j_P {K : Type} [Field K] (n : ℕ) (a b c d : K) :
    J n (P a b c d) = algebraMap K (JetRing K n) a +
      algebraMap K (JetRing K n) b * jetEps K n +
      algebraMap K (JetRing K n) c * jetEps K n ^ 2 +
      algebraMap K (JetRing K n) d * jetEps K n ^ 3 := by
  simp only [P, map_add, map_mul, map_pow, j_C]
  rfl

theorem j_cube_inj {K : Type} [Field K] {a : K}
    (h : algebraMap K (JetRing K 4) a * jetEps K 4 ^ 3 = 0) : a = 0 := by
  have hh : J 4 (Polynomial.C a * Polynomial.X ^ 3) = J 4 0 := by
    simp only [map_mul,map_pow,j_C,map_zero]
    exact h
  have e := (j_eq _ _).mp hh 3 (by decide)
  simpa [Polynomial.coeff_C_mul_X_pow] using e

theorem jet_part :
(∀ (K : Type) [Field K] [CharZero K] (a₀ a₁ a₂ a₃ : K), a₁ ≠ 0 →
      (∃ (M : Matrix.GeneralLinearGroup (Fin 2) K)
        (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1)),
        jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
          jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃)) ∧
      (∀ (M : Matrix.GeneralLinearGroup (Fin 2) K)
        (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1)),
        jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
          jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃) →
        jet3Poly a₀ a₁ a₂ a₃ -
          homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM =
          algebraMap K (JetRing K 4) (a₁ / 6 * schwarzianJet a₁ a₂ a₃) * jetEps K 4 ^ 3 ∧
        ∃ (hMinv : IsUnit ((M⁻¹.map (algebraMap K (JetRing K 4))).1 1 0 * jet3Poly a₀ a₁ a₂ a₃ +
            (M⁻¹.map (algebraMap K (JetRing K 4))).1 1 1)),
          homographyAct (M⁻¹.map (algebraMap K (JetRing K 4))) (jet3Poly a₀ a₁ a₂ a₃) hMinv =
            jetEps K 4 + algebraMap K (JetRing K 4) (schwarzianJet a₁ a₂ a₃ / 6) * jetEps K 4 ^ 3) ∧
      ((∃ (M : Matrix.GeneralLinearGroup (Fin 2) K)
        (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1)),
        homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM =
          jet3Poly a₀ a₁ a₂ a₃) ↔
        schwarzianJet a₁ a₂ a₃ = 0)) := by
  intro K _ _ a₀ a₁ a₂ a₃ h₁
  let b := a₂ / 2
  let c := a₃ / 6
  let k := b^2/a₁
  let s := schwarzianJet a₁ a₂ a₃ / 6
  have hJet : jet3Poly a₀ a₁ a₂ a₃ = J 4 (P a₀ a₁ b c) := rfl
  have hS : c - k = a₁*s := by
    dsimp [b,c,k,s,schwarzianJet]
    field_simp [h₁]
    ring
  have hS' : a₁*s = a₁ / 6 * schwarzianJet a₁ a₂ a₃ := by dsimp [s]; ring
  have hex : ∃ (M : GL (Fin 2) K)
      (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1)),
        jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
          jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃) := by
    let A : Matrix (Fin 2) (Fin 2) K := !![a₁-a₀*(b/a₁),a₀; -b/a₁,1]
    have he : A.det = a₁ := by
      rw [Matrix.det_fin_two]
      simp [A]
      ring
    let M := Matrix.GeneralLinearGroup.mkOfDetNeZero A (he.symm ▸ h₁)
    have hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1) := by
      change IsUnit (algebraMap K (JetRing K 4) (-b/a₁) * jetEps K 4 +
        algebraMap K (JetRing K 4) 1)
      rw [← j_L]
      exact j_denom_unit _ _ one_ne_zero
    refine ⟨M,hM,?_⟩
    rw [hJet, j_action_trunc]
    change a₀*1=a₀ ∧ a₀*(-b/a₁)+a₁*1=a₁-a₀*(b/a₁) ∧ a₁*(-b/a₁)+b*1=0
    constructor
    · ring
    constructor
    · ring
    · field_simp [h₁]
      ring
  have hcorr (M : GL (Fin 2) K)
      (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
          (M.map (algebraMap K (JetRing K 4))).1 1 1))
      (htr : jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
          jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃)) :
      homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM = J 4 (P a₀ a₁ b k) := by
    rw [hJet, j_action_trunc] at htr
    rw [j_action_eq]
    refine ⟨htr.1, htr.2.1, htr.2.2, ?_⟩
    dsimp [k]
    field_simp [h₁]
    linear_combination b*htr.2.2
  refine ⟨hex, ?_, ?_⟩
  · intro M hM ht
    have hc := hcorr M hM ht
    constructor
    · rw [hJet,hc,j_P,j_P,← hS',← hS,map_sub]
      ring
    · let N := M.map (algebraMap K (JetRing K 4))
      let E := jetEps K 4
      let A := algebraMap K (JetRing K 4)
      let x := E + A s * E^3
      let y := jet3Poly a₀ a₁ a₂ a₃
      have hNil : IsNilpotent (N.1 1 0 * (A s * E^3)) := by
        refine ⟨4, ?_⟩
        have hE : E^4 = 0 := j_pow 4
        rw [mul_pow,mul_pow,← pow_mul,show 3*4=12 by decide,show 12=4*3 by decide,pow_mul,hE]
        simp
      have hx : IsUnit (N.1 1 0*x+N.1 1 1) := by
        change IsUnit (N.1 1 0*(E+A s*E^3)+N.1 1 1)
        rw [show N.1 1 0*(E+A s*E^3)+N.1 1 1 =
          (N.1 1 0*(A s*E^3)) + (N.1 1 0*E+N.1 1 1) by ring]
        exact hNil.isUnit_add_right_of_commute hM (Commute.all _ _)
      have he : y*(N.1 1 0*x+N.1 1 1) = N.1 0 0*x+N.1 0 1 := by
        have hm := action_mul N E hM
        change homographyAct N E hM * _ = _ at hm
        rw [hc] at hm
        rw [j_P] at hm
        have hh := ht
        rw [hJet, j_action_trunc] at hh
        have h0 := congrArg A hh.1
        have h1 := congrArg A hh.2.1
        have hs := congrArg A hS
        simp only [map_mul,map_add,map_sub] at h0 h1 hs
        have hE : E^4=0 := j_pow 4
        change A a₀ * A (M.1 1 1) = A (M.1 0 1) at h0
        change A a₀ * A (M.1 1 0)+A a₁*A (M.1 1 1)=A (M.1 0 0) at h1
        change A c - A k = A a₁ * A s at hs
        change (A a₀+A a₁*E+A b*E^2+A k*E^3) *
          (A (M.1 1 0)*E+A (M.1 1 1)) = A (M.1 0 0)*E+A (M.1 0 1) at hm
        dsimp only [y,x]
        rw [hJet,j_P]
        change (A a₀+A a₁*E+A b*E^2+A c*E^3) *
          (A (M.1 1 0)*(E+A s*E^3)+A (M.1 1 1)) =
          A (M.1 0 0)*(E+A s*E^3)+A (M.1 0 1)
        linear_combination hm + E^3*A s*h1 + E^3*A (M.1 1 1)*hs +
          (A (M.1 1 0)*(A c-A k + A s*(A a₁+A b*E+A c*E^2)))*hE
      obtain ⟨hi,hei⟩ := inverse_act N x y hx he
      change ∃ hMinv : IsUnit (((M⁻¹).map _).1 1 0 * y + ((M⁻¹).map _).1 1 1),
        homographyAct ((M⁻¹).map _) y hMinv = x
      have hmap : (M⁻¹).map A = N⁻¹ := map_inv (Matrix.GeneralLinearGroup.map A) M
      rw [hmap]
      exact ⟨hi,hei⟩
  · constructor
    · rintro ⟨M,hM,he⟩
      have hc := hcorr M hM (congrArg (jetTrunc43 K) he)
      rw [hJet] at he
      have hh : J 4 (P a₀ a₁ b c) = J 4 (P a₀ a₁ b k) := he.symm.trans hc
      have eqk := (j_eq _ _).mp hh 3 (by decide)
      rw [P_coeff_three,P_coeff_three] at eqk
      have hsk : a₁*s=0 := by rw [← hS,eqk,sub_self]
      have hs := (mul_eq_zero.mp hsk).resolve_left h₁
      dsimp [s] at hs
      exact (div_eq_zero_iff.mp hs).resolve_right (by norm_num)
    · intro hs
      obtain ⟨M,hM,ht⟩ := hex
      refine ⟨M,hM,?_⟩
      rw [hcorr M hM ht,hJet]
      have hk : c=k := by
        have hh : c-k=0 := by rw [hS]; simp [s,hs]
        exact sub_eq_zero.mp hh
      rw [hk]

end OMA.Aux_mo_279043

theorem OMA.solution : type_of% @OMA.S_mo_279043.main := by
  exact ⟨OMA.Aux_mo_279043.act_comp, OMA.Aux_mo_279043.act_cr, OMA.Aux_mo_279043.jet_part,
    OMA.Aux_mo_279043.ps_part, OMA.Aux_mo_279043.deriv_part⟩
