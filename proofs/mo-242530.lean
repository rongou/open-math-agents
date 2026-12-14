import OMAStatements.S_mo_242530
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.X242530

theorem peetre_real {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E) {n : ℕ}
    (c x y : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖x - c‖ / R) ^ (-E) ≤ (1 + ‖x - y‖ / R) ^ E * (1 + ‖y - c‖ / R) ^ (-E) := by
  have ha : 0 < 1 + ‖x - c‖ / R := by positivity
  have hb : 0 < 1 + ‖x - y‖ / R := by positivity
  have hd : 0 < 1 + ‖y - c‖ / R := by positivity
  have htri : ‖y - c‖ ≤ ‖x - y‖ + ‖x - c‖ := by
    calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x - c‖ := by rw [norm_sub_rev]
  have hle : 1 + ‖y - c‖ / R ≤ (1 + ‖x - c‖ / R) * (1 + ‖x - y‖ / R) := by
    have h1 : ‖y - c‖ / R ≤ ‖x - y‖ / R + ‖x - c‖ / R := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hR.le
    have h2 : 0 ≤ ‖x - c‖ / R * (‖x - y‖ / R) := by positivity
    nlinarith
  rw [Real.rpow_neg ha.le, Real.rpow_neg hd.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hd E), inv_mul_le_iff₀ (Real.rpow_pos_of_pos ha E),
    ← Real.mul_rpow ha.le hb.le]
  exact Real.rpow_le_rpow hd.le hle hE

theorem p1a {n : ℕ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E) (c x y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) ≤
      ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E) * ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (peetre_real hR hE c x y)

theorem p1b {n : ℕ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E) (c : EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin n) → ℂ) (y : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x, ‖K (x - y)‖ₑ * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) ≤
      (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
        ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
  calc ∫⁻ x, ‖K (x - y)‖ₑ * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
      ≤ ∫⁻ x, ‖K (x - y)‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E) *
          ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
        refine lintegral_mono fun x => ?_
        rw [mul_assoc]
        gcongr
        exact p1a hR hE c x y
    _ = (∫⁻ x, ‖K (x - y)‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E)) *
          ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_sub_right_eq_self (fun z => ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) y]

theorem wmeas {n : ℕ} (R E : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) := by
  fun_prop

theorem holder_pt {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (f K : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Measurable f) (hK : Measurable K) (x : EuclideanSpace ℝ (Fin n)) :
    ‖∫ y, f y * K (x - y)‖ₑ ^ p ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ := by
  have hp0 : 0 < p := by linarith
  have hKx : Measurable fun y => K (x - y) := hK.comp (measurable_const.sub measurable_id)
  have h1 : ‖∫ y, f y * K (x - y)‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ := by
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1; funext y; exact enorm_mul _ _
  have h2 : ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ ≤
      (∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) ^ (1 / p) * (∫⁻ y, ‖K (x - y)‖ₑ) ^ (1 - 1 / p) := by
    refine le_trans (le_of_eq ?_) (ENNReal.lintegral_mul_norm_pow_le
      ((hf.enorm.pow_const p).mul hKx.enorm).aemeasurable hKx.enorm.aemeasurable
      (by positivity) (by rw [sub_nonneg, div_le_one hp0]; exact hp) (by ring))
    congr 1; funext y
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
        (by rw [sub_nonneg, div_le_one hp0]; exact hp), add_sub_cancel, ENNReal.rpow_one]
  have h3 : ∫⁻ y, ‖K (x - y)‖ₑ = ∫⁻ z, ‖K z‖ₑ :=
    lintegral_sub_left_eq_self (fun z => ‖K z‖ₑ) x
  rw [h3] at h2
  calc ‖∫ y, f y * K (x - y)‖ₑ ^ p
      ≤ ((∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) ^ (1 / p) * (∫⁻ z, ‖K z‖ₑ) ^ (1 - 1 / p)) ^ p :=
        ENNReal.rpow_le_rpow (h1.trans h2) hp0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        field_simp

theorem p2 {n : ℕ} {p R E : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hE : 0 ≤ E)
    (c : EuclideanSpace ℝ (Fin n)) (f K : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Measurable f) (hK : Measurable K) :
    ∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
        (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
        ∫⁻ y, ‖f y‖ₑ ^ p * ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
  have hp0 : 0 < p := by linarith
  set W := fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) with hW
  have hWm : Measurable W := wmeas R E c
  set M := ∫⁻ z, ‖K z‖ₑ
  set C := ∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)
  have hjm : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ‖f q.2‖ₑ ^ p * ‖K (q.1 - q.2)‖ₑ :=
    ((hf.comp measurable_snd).enorm.pow_const p).mul
      ((hK.comp (measurable_fst.sub measurable_snd)).enorm)
  have hjm2 : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ‖f q.2‖ₑ ^ p * (‖K (q.1 - q.2)‖ₑ * W q.1) :=
    ((hf.comp measurable_snd).enorm.pow_const p).mul
      (((hK.comp (measurable_fst.sub measurable_snd)).enorm).mul (hWm.comp measurable_fst))
  have hm3 : Measurable fun y => ‖f y‖ₑ ^ p * W y := (hf.enorm.pow_const p).mul hWm
  calc ∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * W x
      ≤ ∫⁻ x, M ^ (p - 1) * ((∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) * W x) := by
        refine lintegral_mono fun x => ?_
        rw [← mul_assoc]
        gcongr
        exact holder_pt hp f K hf hK x
    _ = M ^ (p - 1) * ∫⁻ x, (∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) * W x :=
        lintegral_const_mul _ ((Measurable.lintegral_prod_right' hjm).mul hWm)
    _ = M ^ (p - 1) * ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ p * (‖K (x - y)‖ₑ * W x) := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [← lintegral_mul_const' _ _ (by simp [hW])]
        refine lintegral_congr fun y => ?_
        ring
    _ = M ^ (p - 1) * ∫⁻ y, ∫⁻ x, ‖f y‖ₑ ^ p * (‖K (x - y)‖ₑ * W x) := by
        rw [lintegral_lintegral_swap hjm2.aemeasurable]
    _ = M ^ (p - 1) * ∫⁻ y, ‖f y‖ₑ ^ p * ∫⁻ x, ‖K (x - y)‖ₑ * W x := by
        congr 1
        refine lintegral_congr fun y => ?_
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top)
    _ ≤ M ^ (p - 1) * ∫⁻ y, ‖f y‖ₑ ^ p * (C * W y) := by
        gcongr with y
        exact p1b hR hE c K y
    _ = M ^ (p - 1) * C * ∫⁻ y, ‖f y‖ₑ ^ p * W y := by
        rw [mul_assoc, ← lintegral_const_mul C hm3]
        congr 1
        refine lintegral_congr fun y => ?_
        ring

theorem lpw_eq {n : ℕ} {p R E : ℝ} (c : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    (∫⁻ x, ‖g x‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) =
      eLpNorm' g p (volume.withDensity
        fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) := by
  rw [eLpNorm', lintegral_withDensity_eq_lintegral_mul_non_measurable _ (wmeas R E c)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, mul_comm]

theorem tilde_meas {n : ℕ} (f K : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Measurable f) (hK : Measurable K) :
    Measurable fun x => ∫ y, f y * K (x - y) := by
  have hm : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) => f y * K (x - y)) :=
    (hf.comp measurable_snd).mul (hK.comp (measurable_fst.sub measurable_snd))
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hm.stronglyMeasurable).measurable

theorem tilde_bound {n : ℕ} {p R E : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hE : 0 ≤ E)
    (c : EuclideanSpace ℝ (Fin n)) (f K : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Measurable f) (hK : Measurable K) (M₁ M₂ : ENNReal)
    (hM₁ : ∫⁻ z, ‖K z‖ₑ ≤ M₁)
    (hM₂ : ∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E) ≤ M₂) :
    (∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p)
      ≤ M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) *
        (∫⁻ x, ‖f x‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; exact hp
  calc _ ≤ ((∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
        (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
        ∫⁻ y, ‖f y‖ₑ ^ p * ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (p2 hp hR hE c f K hf hK) (by positivity)
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (1 - 1 / p) *
        (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) ^ (1 / p) *
        (∫⁻ y, ‖f y‖ₑ ^ p * ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E))) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        congr 3
        field_simp
    _ ≤ _ := by
        gcongr

theorem cs_sum {N : ℕ} (t : Fin N → ENNReal) :
    ∑ j, t j ^ ((1 : ℝ) / 2) ≤ (N : ENNReal) ^ ((1 : ℝ) / 2) * (∑ j, t j) ^ ((1 : ℝ) / 2) := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
    (f := fun j => t j ^ ((1 : ℝ) / 2)) (p := 2) (by norm_num)
  have hsq : ∀ j, (t j ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = t j := by
    intro j; rw [← ENNReal.rpow_mul]; norm_num
  simp only [hsq, Finset.card_univ, Fintype.card_fin] at h
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  calc ∑ j, t j ^ ((1 : ℝ) / 2) = ((∑ j, t j ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ ((N : ENNReal) * ∑ j, t j) ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem p3 {n N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
      {p R E : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hE : 0 ≤ E)
      (c : EuclideanSpace ℝ (Fin n))
      (P : Fin N → Finset ι)
      (_hcover : ∀ θ : ι, ∃ j : Fin N, θ ∈ P j)
      (hdisj : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
      (f K : ι → EuclideanSpace ℝ (Fin n) → ℂ)
      (hf : ∀ θ, Measurable (f θ)) (hK : ∀ θ, Measurable (K θ))
      (K₂ M₁ M₂ : ENNReal)
      (hM₁ : ∀ θ, ∫⁻ z, ‖K θ z‖ₑ ≤ M₁)
      (hM₂ : ∀ θ, ∫⁻ z, ‖K θ z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E) ≤ M₂)
      (hsum : ∀ x, ∑ θ : ι, f θ x = ∑ j : Fin N, ∑ θ ∈ P j, ∫ y, f θ y * K θ (x - y))
      (hloc : ∀ j : Fin N,
        (∫⁻ x, ‖∑ θ ∈ P j, ∫ y, f θ y * K θ (x - y)‖ₑ ^ p *
          ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) ≤
          K₂ * (∑ θ ∈ P j, ((∫⁻ x, ‖∫ y, f θ y * K θ (x - y)‖ₑ ^ p *
            ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :
      (∫⁻ x, ‖∑ θ : ι, f θ x‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) ≤
        (N : ENNReal) ^ ((1 : ℝ) / 2) * M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) * K₂ *
          (∑ θ : ι, ((∫⁻ x, ‖f θ x‖ₑ ^ p *
            ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  set μw := volume.withDensity
    fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
  set L : ι → ENNReal := fun θ => (∫⁻ x, ‖f θ x‖ₑ ^ p *
            ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) with hLdef
  set cc : ENNReal := M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) with hcc
  set G : Fin N → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun j x => ∑ θ ∈ P j, ∫ y, f θ y * K θ (x - y) with hG
  set T : Fin N → ENNReal := fun j => ∑ θ ∈ P j, L θ ^ (2 : ℝ) with hT
  have hGm : ∀ j, Measurable (G j) := fun j =>
    Finset.measurable_sum _ fun θ _ => tilde_meas (f θ) (K θ) (hf θ) (hK θ)
  have hfun : (fun x => ∑ θ : ι, f θ x) = ∑ j, G j := by
    funext x; rw [hsum x, Finset.sum_apply]
  have step1 : (∫⁻ x, ‖∑ θ : ι, f θ x‖ₑ ^ p *
      ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) ≤
      ∑ j, (∫⁻ x, ‖G j x‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) := by
    rw [lpw_eq c (fun x => ∑ θ : ι, f θ x), hfun]
    refine (eLpNorm'_sum_le (fun j _ => (hGm j).aestronglyMeasurable) hp).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lpw_eq c (G j)]
  have step2 : ∀ j, (∫⁻ x, ‖G j x‖ₑ ^ p *
      ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) ≤ K₂ * (cc * T j ^ ((1 : ℝ) / 2)) := by
    intro j
    refine (hloc j).trans ?_
    gcongr
    calc (∑ θ ∈ P j, ((∫⁻ x, ‖∫ y, f θ y * K θ (x - y)‖ₑ ^ p *
            ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ (∑ θ ∈ P j, (cc * L θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          gcongr with θ hθ
          exact tilde_bound hp hR hE c (f θ) (K θ) (hf θ) (hK θ) M₁ M₂ (hM₁ θ) (hM₂ θ)
      _ = (cc ^ (2 : ℝ) * T j) ^ ((1 : ℝ) / 2) := by
          rw [hT, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      _ = cc * T j ^ ((1 : ℝ) / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
  have step3 : ∑ j, T j ≤ ∑ θ : ι, L θ ^ (2 : ℝ) := by
    rw [hT, ← Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc _ ≤ ∑ j, K₂ * (cc * T j ^ ((1 : ℝ) / 2)) := step1.trans (Finset.sum_le_sum fun j _ => step2 j)
    _ = K₂ * cc * ∑ j, T j ^ ((1 : ℝ) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ K₂ * cc * ((N : ENNReal) ^ ((1 : ℝ) / 2) * (∑ j, T j) ^ ((1 : ℝ) / 2)) := by
        gcongr
        exact cs_sum T
    _ ≤ K₂ * cc * ((N : ENNReal) ^ ((1 : ℝ) / 2) * (∑ θ : ι, L θ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
        gcongr
    _ = _ := by
        rw [hcc]
        ring

end OMA.X242530

theorem OMA.solution : type_of% @OMA.S_mo_242530.main :=
  ⟨fun hR hE c K => ⟨fun x y => OMA.X242530.p1a hR hE c x y,
      fun y => OMA.X242530.p1b hR hE c K y⟩,
    fun hp hR hE c f K hf hK => OMA.X242530.p2 hp hR hE c f K hf hK,
    fun hp hR hE c P hcover hdisj f K hf hK K₂ M₁ M₂ hM₁ hM₂ hsum hloc =>
      OMA.X242530.p3 hp hR hE c P hcover hdisj f K hf hK K₂ M₁ M₂ hM₁ hM₂ hsum hloc⟩
