import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of Erdős Problem 114 Step R1.H2.R1.H1.R1.H2.R1.H3
(Rescaled Line-Deficit Circular Average Lower Bound, `n ≥ 3`, `eq:circle-mean-28`)

For every non-exceptional direction `t ∈ (0, 2π)` (missing the finite set of critical directions
where `e^{it} p(x) = 1`), the Möbius-deformed polynomial `F t` is monic of degree `n` and its
critical-value diameter `2 * s` bounds `‖p(x₁) - p(x₂)‖ / (‖1 - e^{it} p(x₁)‖ * ‖1 - e^{it} p(x₂)‖)`.
Translating and rescaling `F t` by `s^(-1/n)` gives a centered monic polynomial `F₂` of degree `n`
with critical-value diameter `2`. Choosing affine target parameters `w₀` and `ψ` identifies the
line-crossing count of `e^{it} (F t)` on `Re = -1/2` with that of `e^{-iψ} (F₂ - w₀)` on `Im = 0`
up to a line shift and `s^(1/n)` dilation in `h`. Applying the affine line-deficit hypothesis yields
`D t > s^(1/n) * μ ≥ μ * (‖p(x₁) - p(x₂)‖ / 2)^(1/n) * ‖1 - e^{it} p(x₁)‖^(-1/n) * ‖1 - e^{it} p(x₂)‖^(-1/n)`
a.e. on `(0, 2π)`, and integrating over `(0, 2π)` yields `eq:circle-mean-28`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H3

open Polynomial Complex MeasureTheory Filter Set Topology

section ExceptionalAndCentering

private lemma derivative_ne_zero_of_monic_pos {q : ℂ[X]} (hq : q.Monic) (hpos : 0 < q.natDegree) :
    q.derivative ≠ 0 := by
  intro h0
  have hlc : q.derivative.coeff (q.natDegree - 1) = (q.natDegree : ℂ) := by
    rw [coeff_derivative, show q.natDegree - 1 + 1 = q.natDegree by omega, hq.coeff_natDegree,
      one_mul]
    exact_mod_cast (Nat.sub_add_cancel hpos)
  rw [h0, coeff_zero] at hlc
  exact (Nat.cast_ne_zero.mpr hpos.ne') hlc.symm

private lemma finite_exceptional_dirs {n : ℕ} (hn : 3 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) :
    ({t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      ∃ x : ℂ, p.derivative.IsRoot x ∧ Complex.exp ((t : ℂ) * Complex.I) * p.eval x = 1}).Finite := by
  have hp'_ne : p.derivative ≠ 0 := derivative_ne_zero_of_monic_pos hp (hdp ▸ by omega)
  have hroots : ({x : ℂ | p.derivative.IsRoot x}).Finite := by
    refine (p.derivative.roots.toFinset.finite_toSet).subset ?_
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp'_ne]
    exact hx
  have hsub : {t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      ∃ x : ℂ, p.derivative.IsRoot x ∧ Complex.exp ((t : ℂ) * Complex.I) * p.eval x = 1} ⊆
      ⋃ x ∈ ({x : ℂ | p.derivative.IsRoot x}),
        {t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | Complex.exp ((t : ℂ) * Complex.I) * p.eval x = 1} := by
    intro t ⟨ht, x, hx, h1⟩
    exact Set.mem_biUnion hx ⟨ht, h1⟩
  refine (hroots.biUnion fun x _ => ?_).subset hsub
  refine Set.Subsingleton.finite ?_
  intro t₁ ⟨ht₁, h1⟩ t₂ ⟨ht₂, h2⟩
  have hv_ne : p.eval x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
    mul_right_cancel₀ hv_ne (h1.trans h2.symm)
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hdiff : t₁ - t₂ = (k : ℝ) * (2 * Real.pi) := by
    have hI : ((t₁ - t₂ : ℝ) : ℂ) * Complex.I = ((k : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    have hC : ((t₁ - t₂ : ℝ) : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul] using mul_right_cancel₀ Complex.I_ne_zero hI
    exact Complex.ofReal_injective hC
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_lt : (k : ℝ) < 1 := by
    have : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [← hdiff, one_mul]
      linarith [ht₁.2, ht₂.1]
    exact lt_of_mul_lt_mul_right this hpi.le
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    have : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by
      rw [← hdiff]
      linarith [ht₁.1, ht₂.2]
    exact lt_of_mul_lt_mul_right this hpi.le
  have hk0 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast hk_lt
    have h2' : -1 < k := by exact_mod_cast hk_gt
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hdiff
  linarith

private lemma coeff_X_sub_C_pow_pred (c : ℂ) :
    ∀ n : ℕ, 1 ≤ n → ((X - C c) ^ n).coeff (n - 1) = -(n : ℂ) * c := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hm : 1 ≤ k + 1 := by omega
      have hmon : ((X - C c) ^ (k + 1)).Monic := (monic_X_sub_C c).pow (k + 1)
      have hdeg : ((X - C c) ^ (k + 1)).natDegree = k + 1 := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      have hlead : ((X - C c) ^ (k + 1)).coeff (k + 1) = 1 := by
        simpa [hdeg] using hmon.coeff_natDegree
      have hih : ((X - C c) ^ (k + 1)).coeff k = -(k + 1 : ℂ) * c := by
        simpa using ih hm
      simp only [Nat.add_sub_cancel]
      rw [pow_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, hih, hlead]
      push_cast
      ring

private lemma coeff_comp_C_mul_X (q : ℂ[X]) (a : ℂ) (k : ℕ) :
    (q.comp (C a * X)).coeff k = q.coeff k * a ^ k := by
  induction q using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [add_comp, coeff_add, coeff_add, ihf, ihg, add_mul]
  | monomial m b =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma normalize_diam_poly {n : ℕ} (hn : 3 ≤ n) {G : ℂ[X]}
    (hG : G.Monic) (hdG : G.natDegree = n)
    (hmulti : ∃ y₁ y₂ : ℂ, G.derivative.IsRoot y₁ ∧ G.derivative.IsRoot y₂ ∧ G.eval y₁ ≠ G.eval y₂) :
    ∃ (F₂ : ℂ[X]) (c₀ : ℂ) (s : ℝ),
      0 < s ∧ F₂.Monic ∧ F₂.natDegree = n ∧ F₂.coeff (n - 1) = 0 ∧
      (∃ z₁ z₂ : ℂ, F₂.derivative.IsRoot z₁ ∧ F₂.derivative.IsRoot z₂ ∧
        ‖F₂.eval z₁ - F₂.eval z₂‖ = 2) ∧
      (∀ z₁ z₂ : ℂ, F₂.derivative.IsRoot z₁ → F₂.derivative.IsRoot z₂ →
        ‖F₂.eval z₁ - F₂.eval z₂‖ ≤ 2) ∧
      (∀ y₁ y₂ : ℂ, G.derivative.IsRoot y₁ → G.derivative.IsRoot y₂ →
        ‖G.eval y₁ - G.eval y₂‖ / 2 ≤ s) ∧
      (∀ w : ℂ, F₂.eval w = (s : ℂ)⁻¹ * G.eval (((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * w - c₀)) := by
  classical
  have hdne : G.derivative ≠ 0 := derivative_ne_zero_of_monic_pos hG (hdG ▸ by omega)
  let S : Finset ℂ := G.derivative.roots.toFinset
  have hmemS : ∀ x : ℂ, x ∈ S ↔ G.derivative.IsRoot x := by
    intro x; simp [S, Multiset.mem_toFinset, Polynomial.mem_roots hdne]
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := hmulti
  have hneS : (S ×ˢ S).Nonempty :=
    ⟨(y₁, y₂), Finset.mem_product.mpr ⟨(hmemS y₁).mpr hy₁, (hmemS y₂).mpr hy₂⟩⟩
  obtain ⟨⟨u₁, u₂⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun z : ℂ × ℂ => ‖G.eval z.1 - G.eval z.2‖) hneS
  have hu₁ : G.derivative.IsRoot u₁ := (hmemS u₁).mp (Finset.mem_product.mp hmem).1
  have hu₂ : G.derivative.IsRoot u₂ := (hmemS u₂).mp (Finset.mem_product.mp hmem).2
  have hle_all : ∀ a b : ℂ, G.derivative.IsRoot a → G.derivative.IsRoot b →
      ‖G.eval a - G.eval b‖ ≤ ‖G.eval u₁ - G.eval u₂‖ :=
    fun a b ha hb => hmax (a, b) (Finset.mem_product.mpr ⟨(hmemS a).mpr ha, (hmemS b).mpr hb⟩)
  let s : ℝ := ‖G.eval u₁ - G.eval u₂‖ / 2
  have hs0 : 0 < s := by
    have h0 : 0 < ‖G.eval y₁ - G.eval y₂‖ := norm_sub_pos_iff.mpr hne
    have h1 := hle_all y₁ y₂ hy₁ hy₂
    dsimp only [s]
    linarith
  let c₀ : ℂ := G.coeff (n - 1) / (n : ℂ)
  let F₁ : ℂ[X] := G.comp (X - C c₀)
  have hlin_mon : (X - C c₀).Monic := monic_X_sub_C c₀
  have hlin_deg : (X - C c₀).natDegree = 1 := natDegree_X_sub_C c₀
  have hF₁_mon : F₁.Monic := hG.comp hlin_mon (by rw [hlin_deg]; norm_num)
  have hF₁_deg : F₁.natDegree = n := by simp [F₁, natDegree_comp, hdG, hlin_deg]
  have hF₁_center : F₁.coeff (n - 1) = 0 := by
    have hsum : G = (∑ i ∈ Finset.range (n - 1), C (G.coeff i) * X ^ i) +
        C (G.coeff (n - 1)) * X ^ (n - 1) + X ^ n := by
      have h0 := G.as_sum_range_C_mul_X_pow
      rw [hdG, Finset.sum_range_succ, show n = (n - 1) + 1 by omega, Finset.sum_range_succ] at h0
      have hGn : G.coeff ((n - 1) + 1) = 1 := by
        rw [show (n - 1) + 1 = n by omega, ← hdG]; exact hG.coeff_natDegree
      rw [hGn, map_one, one_mul] at h0
      simpa [show (n - 1) + 1 = n by omega] using h0
    have hcomp : F₁ = (∑ i ∈ Finset.range (n - 1), C (G.coeff i) * (X - C c₀) ^ i) +
        C (G.coeff (n - 1)) * (X - C c₀) ^ (n - 1) + (X - C c₀) ^ n := by
      dsimp only [F₁]
      conv_lhs => rw [hsum]
      simp [add_comp, mul_comp, pow_comp, sum_comp]
    rw [hcomp, coeff_add, coeff_add, finsetSum_coeff]
    have hlow : ∑ i ∈ Finset.range (n - 1), (C (G.coeff i) * (X - C c₀) ^ i).coeff (n - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : (C (G.coeff i) * (X - C c₀) ^ i).natDegree ≤
          (C (G.coeff i)).natDegree + ((X - C c₀) ^ i).natDegree := natDegree_mul_le
      have h2 : ((X - C c₀) ^ i).natDegree = i := by rw [natDegree_pow, hlin_deg, mul_one]
      rw [natDegree_C, zero_add, h2] at h1
      omega
    have hmid : (C (G.coeff (n - 1)) * (X - C c₀) ^ (n - 1)).coeff (n - 1) = G.coeff (n - 1) := by
      rw [coeff_C_mul]
      have hmon' : ((X - C c₀) ^ (n - 1)).Monic := hlin_mon.pow (n - 1)
      have hdeg' : ((X - C c₀) ^ (n - 1)).natDegree = n - 1 := by rw [natDegree_pow, hlin_deg, mul_one]
      have hlead' : ((X - C c₀) ^ (n - 1)).coeff (n - 1) = 1 := by simpa [hdeg'] using hmon'.coeff_natDegree
      rw [hlead', mul_one]
    have htop : ((X - C c₀) ^ n).coeff (n - 1) = -(n : ℂ) * c₀ :=
      coeff_X_sub_C_pow_pred c₀ n (by omega)
    rw [hlow, hmid, htop, zero_add]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c₀]
    field_simp [hn_ne]
    ring
  let a : ℝ := s ^ ((n : ℝ)⁻¹)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_pow : a ^ n = s := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [inv_mul_cancel₀ hn0, Real.rpow_one]
  have ha_pow_c : (a : ℂ) ^ n = (s : ℂ) := by exact_mod_cast ha_pow
  have hs_ne_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have ha_ne_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  let F₂ : ℂ[X] := C ((s : ℂ)⁻¹) * F₁.comp (C (a : ℂ) * X)
  have hlin2_deg : (C (a : ℂ) * X).natDegree = 1 := by
    rw [natDegree_C_mul ha_ne_c, natDegree_X]
  have hlin2_lc : (C (a : ℂ) * X).leadingCoeff = (a : ℂ) := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
  have hcomp_deg : (F₁.comp (C (a : ℂ) * X)).natDegree = n := by
    rw [natDegree_comp, hF₁_deg, hlin2_deg, mul_one]
  have hcomp_lc : (F₁.comp (C (a : ℂ) * X)).leadingCoeff = (s : ℂ) := by
    rw [leadingCoeff_comp (by rw [hlin2_deg]; omega), hF₁_mon.leadingCoeff, one_mul,
      hlin2_lc, hF₁_deg, ha_pow_c]
  have hF₂_deg : F₂.natDegree = n := by
    rw [natDegree_C_mul (inv_ne_zero hs_ne_c), hcomp_deg]
  have hF₂_mon : F₂.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, inv_mul_cancel₀ hs_ne_c]
  have hF₂_center : F₂.coeff (n - 1) = 0 := by
    simp only [F₂, coeff_C_mul, coeff_comp_C_mul_X, hF₁_center, zero_mul, mul_zero]
  have hF₂_eval : ∀ w : ℂ, F₂.eval w = (s : ℂ)⁻¹ * G.eval (((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * w - c₀) := by
    intro w
    simp only [F₂, F₁, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
    rfl
  have hF₂_deriv : F₂.derivative =
      C ((s : ℂ)⁻¹ * (a : ℂ)) * (G.derivative.comp ((X - C c₀).comp (C (a : ℂ) * X))) := by
    simp only [F₂, F₁, derivative_C_mul, derivative_comp, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul]
    rw [mul_one, Polynomial.comp_assoc, Polynomial.C_mul]
    ring
  have hcrit_iff : ∀ w : ℂ, F₂.derivative.IsRoot w ↔ G.derivative.IsRoot ((a : ℂ) * w - c₀) := by
    intro w
    rw [IsRoot, hF₂_deriv, eval_mul, eval_C, eval_comp, eval_comp]
    have hca : (C (a : ℂ) * X).eval w = (a : ℂ) * w := by simp
    rw [hca]
    simp only [eval_sub, eval_X, eval_C, mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero]
    rw [or_iff_right (by rintro (h | h) <;> linarith)]
    rfl
  refine ⟨F₂, c₀, s, hs0, hF₂_mon, hF₂_deg, hF₂_center, ?_, ?_, ?_, hF₂_eval⟩
  · refine ⟨(a : ℂ)⁻¹ * (u₁ + c₀), (a : ℂ)⁻¹ * (u₂ + c₀), ?_, ?_, ?_⟩
    · rw [hcrit_iff]; simpa [mul_inv_cancel_left₀ ha_ne_c] using hu₁
    · rw [hcrit_iff]; simpa [mul_inv_cancel_left₀ ha_ne_c] using hu₂
    · have h1 : F₂.eval ((a : ℂ)⁻¹ * (u₁ + c₀)) = (s : ℂ)⁻¹ * G.eval u₁ := by
        rw [hF₂_eval]
        change (s : ℂ)⁻¹ * G.eval ((a : ℂ) * ((a : ℂ)⁻¹ * (u₁ + c₀)) - c₀) = (s : ℂ)⁻¹ * G.eval u₁
        congr 2; field_simp [ha_ne_c]; ring
      have h2 : F₂.eval ((a : ℂ)⁻¹ * (u₂ + c₀)) = (s : ℂ)⁻¹ * G.eval u₂ := by
        rw [hF₂_eval]
        change (s : ℂ)⁻¹ * G.eval ((a : ℂ) * ((a : ℂ)⁻¹ * (u₂ + c₀)) - c₀) = (s : ℂ)⁻¹ * G.eval u₂
        congr 2; field_simp [ha_ne_c]; ring
      rw [h1, h2, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have hGeq : ‖G.eval u₁ - G.eval u₂‖ = 2 * s := by dsimp only [s]; ring
      rw [hGeq]
      field_simp [hs0.ne']
  · intro z₁ z₂ hz₁ hz₂
    have hca : (((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)) = (a : ℂ) := rfl
    rw [hF₂_eval, hF₂_eval, hca, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hs0.le]
    have hle := hle_all _ _ ((hcrit_iff z₁).mp hz₁) ((hcrit_iff z₂).mp hz₂)
    have hGeq : ‖G.eval u₁ - G.eval u₂‖ = 2 * s := by dsimp only [s]; ring
    rw [hGeq] at hle
    calc s⁻¹ * ‖G.eval ((a : ℂ) * z₁ - c₀) - G.eval ((a : ℂ) * z₂ - c₀)‖
        ≤ s⁻¹ * (2 * s) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 := by field_simp [hs0.ne']
  · intro y₁' y₂' hy₁' hy₂'
    have hle := hle_all y₁' y₂' hy₁' hy₂'
    dsimp only [s]
    linarith

end ExceptionalAndCentering

section IntegrabilityHelpers

private lemma norm_exp_I_sub_one (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (u / 2)| := by
  have hnn1 : 0 ≤ ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (u / 2)| := by positivity
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, add_zero,
      Complex.one_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, zero_add]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have h := Real.cos_two_mul' (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq u
    rw [mul_pow, sq_abs]
    nlinarith
  nlinarith

private lemma norm_exp_I_sub_exp_I (θ φ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((θ - φ) / 2)| := by
  have hfac : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_I_sub_one]

private lemma intervalIntegrable_abs_rpow_neg {α : ℝ} (hα : α < 1) :
    IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume (-Real.pi) Real.pi := by
  have hpos : IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume 0 Real.pi := by
    have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-α)) volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine h0.congr_ae ?_
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => by
      rw [Set.uIoc_of_le Real.pi_pos.le] at ht
      simp [abs_of_nonneg ht.1.le]
  have hneg : IntervalIntegrable (fun t : ℝ => |t| ^ (-α)) volume (-Real.pi) 0 := by
    simpa [zero_sub, abs_neg] using (hpos.comp_sub_left 0).symm
  exact hneg.trans hpos

private lemma circleIntegrable_norm_sub_rpow_neg {a : ℂ} (ha : ‖a‖ = 1) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    CircleIntegrable (fun ξ : ℂ => ‖ξ - a‖ ^ (-α)) 0 1 := by
  have ha_exp : Complex.exp ((a.arg : ℂ) * Complex.I) = a := by
    have h := Complex.norm_mul_exp_arg_mul_I a
    rw [ha, Complex.ofReal_one, one_mul] at h
    exact h
  let φ : ℝ := a.arg
  have hrew : (fun θ : ℝ => ‖circleMap 0 1 θ - a‖ ^ (-α)) =
      fun θ : ℝ => (2 * |Real.sin ((θ - φ) / 2)|) ^ (-α) := by
    ext θ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [← ha_exp, norm_exp_I_sub_exp_I]
  change IntervalIntegrable (fun θ : ℝ => ‖circleMap 0 1 θ - a‖ ^ (-α)) volume 0 (2 * Real.pi)
  rw [hrew]
  let g : ℝ → ℝ := fun t => (2 * |Real.sin (t / 2)|) ^ (-α)
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro t
    dsimp only [g]
    have hsin : Real.sin ((t + 2 * Real.pi) / 2) = -Real.sin (t / 2) := by
      rw [show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring, Real.sin_add_pi]
    rw [hsin, abs_neg]
  have hg_base : IntervalIntegrable g volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    have hdom : IntegrableOn (fun t : ℝ => (2 / Real.pi) ^ (-α) * |t| ^ (-α))
        (Set.Ioc (-Real.pi) Real.pi) volume :=
      (intervalIntegrable_abs_rpow_neg hα1).1.const_mul ((2 / Real.pi) ^ (-α))
    refine hdom.mono' ?_ ?_
    · exact (Measurable.aestronglyMeasurable (by dsimp only [g]; fun_prop))
    · have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
        rw [mem_ae_iff, compl_compl]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hzero] with t ht ht0
      have ht_ne : t ≠ 0 := by simpa using ht0
      have htabs_pos : 0 < |t| := abs_pos.mpr ht_ne
      have htabs_le : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hjord : (2 / Real.pi) * |t| ≤ 2 * |Real.sin (t / 2)| := by
        have hsin_abs : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
          rcases le_or_gt 0 t with hge | hlt
          · rw [abs_of_nonneg hge, abs_of_nonneg]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.2, Real.pi_pos])
          · have hsin_neg_nn : 0 ≤ Real.sin (-t / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.1, Real.pi_pos])
            have hsin_le : Real.sin (t / 2) ≤ 0 := by
              have h1 : Real.sin (-t / 2) = -Real.sin (t / 2) := by
                rw [show -t / 2 = -(t / 2) by ring, Real.sin_neg]
              linarith
            rw [abs_of_neg hlt, abs_of_nonpos hsin_le, show -t / 2 = -(t / 2) by ring, Real.sin_neg]
        rw [hsin_abs]
        have hm := Real.mul_le_sin (x := |t| / 2) (by linarith) (by linarith)
        linarith
      have hg_nonneg : 0 ≤ g t := Real.rpow_nonneg (by positivity) _
      rw [Real.norm_of_nonneg hg_nonneg]
      have h2pi_pos : 0 < 2 / Real.pi := by positivity
      calc g t = (2 * |Real.sin (t / 2)|) ^ (-α) := rfl
        _ ≤ ((2 / Real.pi) * |t|) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos h2pi_pos htabs_pos) hjord (by linarith)
        _ = (2 / Real.pi) ^ (-α) * |t| ^ (-α) :=
            Real.mul_rpow h2pi_pos.le htabs_pos.le
  have hg_base' : IntervalIntegrable g volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    convert hg_base using 1
    ring
  have hg_shift : IntervalIntegrable g volume (0 - φ) (2 * Real.pi - φ) :=
    hg_per.intervalIntegrable Real.two_pi_pos.ne' hg_base' (0 - φ) (2 * Real.pi - φ)
  simpa [g] using hg_shift.comp_sub_right φ

private lemma circleIntegrable_prod_inv_rpow {n : ℕ} (hn : 3 ≤ n) {v₁ v₂ : ℂ}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    IntegrableOn (fun θ : ℝ =>
      ‖1 - Complex.exp ((θ : ℂ) * Complex.I) * v₁‖ ^ (-(n : ℝ)⁻¹) *
      ‖1 - Complex.exp ((θ : ℂ) * Complex.I) * v₂‖ ^ (-(n : ℝ)⁻¹))
      (Set.Ioo 0 (2 * Real.pi)) volume := by
  let a₁ : ℂ := v₁⁻¹
  let a₂ : ℂ := v₂⁻¹
  have ha₁ : ‖a₁‖ = 1 := by simp [a₁, hv₁]
  have ha₂ : ‖a₂‖ = 1 := by simp [a₂, hv₂]
  have hv₁_ne : v₁ ≠ 0 := by intro h0; simp [h0] at hv₁
  have hv₂_ne : v₂ ≠ 0 := by intro h0; simp [h0] at hv₂
  have hnorm₁ : ∀ ξ : ℂ, ‖1 - ξ * v₁‖ = ‖ξ - a₁‖ := by
    intro ξ
    have h : 1 - ξ * v₁ = -(ξ - a₁) * v₁ := by dsimp only [a₁]; field_simp [hv₁_ne]; ring
    rw [h, norm_mul, norm_neg, hv₁, mul_one]
  have hnorm₂ : ∀ ξ : ℂ, ‖1 - ξ * v₂‖ = ‖ξ - a₂‖ := by
    intro ξ
    have h : 1 - ξ * v₂ = -(ξ - a₂) * v₂ := by dsimp only [a₂]; field_simp [hv₂_ne]; ring
    rw [h, norm_mul, norm_neg, hv₂, mul_one]
  let f : ℂ → ℝ := fun ξ => ‖ξ - a₁‖ ^ (-(n : ℝ)⁻¹) * ‖ξ - a₂‖ ^ (-(n : ℝ)⁻¹)
  have hfeq : (fun θ : ℝ =>
      ‖1 - Complex.exp ((θ : ℂ) * Complex.I) * v₁‖ ^ (-(n : ℝ)⁻¹) *
      ‖1 - Complex.exp ((θ : ℂ) * Complex.I) * v₂‖ ^ (-(n : ℝ)⁻¹)) =
      fun θ : ℝ => f (circleMap 0 1 θ) := by
    ext θ
    simp only [f, circleMap, zero_add, Complex.ofReal_one, one_mul, hnorm₁, hnorm₂]
  rw [hfeq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hα0 : 0 < 2 * (n : ℝ)⁻¹ := by positivity
  have hα1 : 2 * (n : ℝ)⁻¹ < 1 := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← div_eq_mul_inv, div_lt_one hn_pos]
    linarith
  have hint₁ : CircleIntegrable (fun ξ : ℂ => ‖ξ - a₁‖ ^ (-(2 * (n : ℝ)⁻¹))) 0 1 :=
    circleIntegrable_norm_sub_rpow_neg ha₁ hα0 hα1
  have hint₂ : CircleIntegrable (fun ξ : ℂ => ‖ξ - a₂‖ ^ (-(2 * (n : ℝ)⁻¹))) 0 1 :=
    circleIntegrable_norm_sub_rpow_neg ha₂ hα0 hα1
  have hf_int : IntegrableOn (fun θ : ℝ => f (circleMap 0 1 θ)) (Set.Ioc 0 (2 * Real.pi)) volume := by
    have hdom_ii : IntervalIntegrable (fun θ =>
        ((‖circleMap 0 1 θ - a₁‖ ^ (-(2 * (n : ℝ)⁻¹)) +
          ‖circleMap 0 1 θ - a₂‖ ^ (-(2 * (n : ℝ)⁻¹))) / 2)) volume 0 (2 * Real.pi) :=
      (hint₁.add hint₂).div_const 2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at hdom_ii
    refine hdom_ii.mono' ?_ ?_
    · exact Measurable.aestronglyMeasurable (by dsimp only [f]; fun_prop)
    · filter_upwards with θ
      have hf_nn : 0 ≤ f (circleMap 0 1 θ) := by dsimp only [f]; positivity
      rw [Real.norm_of_nonneg hf_nn]
      let x : ℝ := ‖circleMap 0 1 θ - a₁‖ ^ (-(n : ℝ)⁻¹)
      let y : ℝ := ‖circleMap 0 1 θ - a₂‖ ^ (-(n : ℝ)⁻¹)
      have hx2 : x ^ 2 = ‖circleMap 0 1 θ - a₁‖ ^ (-(2 * (n : ℝ)⁻¹)) := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      have hy2 : y ^ 2 = ‖circleMap 0 1 θ - a₂‖ ^ (-(2 * (n : ℝ)⁻¹)) := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      have hamgm : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
      simpa [f, x, y, hx2, hy2] using hamgm
  exact hf_int.mono_set Set.Ioo_subset_Ioc_self

end IntegrabilityHelpers

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro n hn μ hμ hLine p hp hdp hp_unit x₁ x₂ hx₁ hx₂ hne12 F D hD hF hint
  set v₁ : ℂ := p.eval x₁
  set v₂ : ℂ := p.eval x₂
  have hv₁ : ‖v₁‖ = 1 := hp_unit x₁ hx₁
  have hv₂ : ‖v₂‖ = 1 := hp_unit x₂ hx₂
  set J : Set ℝ := Set.Ioo 0 (2 * Real.pi)
  have hE_fin : ({t ∈ J | ∃ x : ℂ, p.derivative.IsRoot x ∧
      Complex.exp ((t : ℂ) * Complex.I) * p.eval x = 1}).Finite :=
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H3.finite_exceptional_dirs hn hp hdp
  have hzero : MeasureTheory.volume.restrict J {t ∈ J | ∃ x : ℂ, p.derivative.IsRoot x ∧
      Complex.exp ((t : ℂ) * Complex.I) * p.eval x = 1} = 0 :=
    nonpos_iff_eq_zero.mp ((MeasureTheory.Measure.restrict_apply_le J _).trans
      (hE_fin.measure_zero MeasureTheory.volume).le)
  have hae : ∀ᵐ (t : ℝ) ∂(MeasureTheory.volume.restrict J),
      μ * (‖v₁ - v₂‖ / 2) ^ ((n : ℝ)⁻¹) *
        (‖1 - Complex.exp ((t : ℂ) * Complex.I) * v₁‖ ^ (-(n : ℝ)⁻¹) *
         ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v₂‖ ^ (-(n : ℝ)⁻¹)) ≤ D t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo,
      MeasureTheory.compl_mem_ae_iff.mpr hzero] with t htJ htE
    have hnonexc : ∀ x : ℂ, p.derivative.IsRoot x →
        Complex.exp ((t : ℂ) * Complex.I) * p.eval x ≠ 1 :=
      fun x hx h1 => htE ⟨htJ, x, hx, h1⟩
    obtain ⟨hFm, hFd, hFcv⟩ := hF t hnonexc
    obtain ⟨y₁, hy₁, hval₁⟩ := hFcv x₁ hx₁
    obtain ⟨y₂, hy₂, hval₂⟩ := hFcv x₂ hx₂
    set ξ : ℂ := Complex.exp ((t : ℂ) * Complex.I)
    have hξ_norm : ‖ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hξ_ne : ξ ≠ 0 := Complex.exp_ne_zero _
    have hd₁ : 1 - ξ * v₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hnonexc x₁ hx₁))
    have hd₂ : 1 - ξ * v₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hnonexc x₂ hx₂))
    have hdiff : (F t).eval y₁ - (F t).eval y₂ = (v₁ - v₂) / ((1 - ξ * v₁) * (1 - ξ * v₂)) := by
      rw [hval₁, hval₂]
      change p.eval x₁ / (1 - ξ * v₁) - p.eval x₂ / (1 - ξ * v₂) =
        (v₁ - v₂) / ((1 - ξ * v₁) * (1 - ξ * v₂))
      field_simp [hd₁, hd₂]
      ring
    have hneF : (F t).eval y₁ ≠ (F t).eval y₂ := by
      rw [← sub_ne_zero, hdiff]
      exact div_ne_zero (sub_ne_zero.mpr hne12) (mul_ne_zero hd₁ hd₂)
    obtain ⟨F₂, c₀, s, hs0, hF₂m, hF₂d, hF₂c, hF₂diam, hF₂le, hs_max, hF₂_eval⟩ :=
      OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H3.normalize_diam_poly
        hn hFm hFd ⟨y₁, y₂, hy₁, hy₂, hneF⟩
    have hpt_le : μ * (‖v₁ - v₂‖ / 2) ^ ((n : ℝ)⁻¹) *
        (‖1 - ξ * v₁‖ ^ (-(n : ℝ)⁻¹) * ‖1 - ξ * v₂‖ ^ (-(n : ℝ)⁻¹)) ≤
        s ^ ((n : ℝ)⁻¹) * μ := by
      set δ : ℝ := ‖v₁ - v₂‖ / 2
      have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
      have hratio : δ / (‖1 - ξ * v₁‖ * ‖1 - ξ * v₂‖) ≤ s := by
        have h1 : δ / (‖1 - ξ * v₁‖ * ‖1 - ξ * v₂‖) =
            ‖(F t).eval y₁ - (F t).eval y₂‖ / 2 := by
          dsimp only [δ]
          rw [hdiff, norm_div, norm_mul]
          ring
        rw [h1]
        exact hs_max y₁ y₂ hy₁ hy₂
      have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      have hrpow := Real.rpow_le_rpow (by positivity) hratio hn0
      have hd1p : 0 ≤ ‖1 - ξ * v₁‖ := norm_nonneg _
      have hd2p : 0 ≤ ‖1 - ξ * v₂‖ := norm_nonneg _
      rw [Real.div_rpow hδ0 (mul_nonneg hd1p hd2p),
        Real.mul_rpow hd1p hd2p, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hd1p, ← Real.rpow_neg hd2p] at hrpow
      nlinarith [mul_le_mul_of_nonneg_left hrpow hμ.le]
    set a : ℝ := s ^ ((n : ℝ)⁻¹)
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have ha_ne_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
    set w₀ : ℂ := -(((2 * s : ℝ)⁻¹ : ℂ) * ξ⁻¹)
    set ψ : ℝ := -t + Real.pi / 2
    have hψ_exp : Complex.exp (-(ψ : ℂ) * Complex.I) = -Complex.I * ξ := by
      have harg : -(ψ : ℂ) * Complex.I = (t : ℂ) * Complex.I + -(Real.pi / 2 : ℂ) * Complex.I := by
        dsimp only [ψ]
        push_cast
        ring
      have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have hmpi2 : Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I) = -Complex.I := by
        have hpi2' : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
          simpa using hpi2
        rw [neg_mul, Complex.exp_neg, hpi2', Complex.inv_I]
      rw [harg, Complex.exp_add, hmpi2]
      simp [ξ, mul_comm]
    have hLine_F₂ := hLine F₂ hF₂m hF₂d hF₂c hF₂diam hF₂le w₀ ψ
    have hs_ne_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hca : (((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)) = (a : ℂ) := rfl
    have hDt_eq : D t = a * ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
          (F₂.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) := by
      rw [hD t]
      have htheta : ∀ θ : ℝ,
          ∫ h : ℝ, ((n : ℝ) - (({x : ℝ | (ξ * (F t).eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ)) =
          a * ∫ h : ℝ, ((n : ℝ) - (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (F₂.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ)) := by
        intro θ
        set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
        set uθ : ℂ := (a : ℂ)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I) * c₀
        have he_mul : eθ * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
          dsimp only [eθ]
          rw [← Complex.exp_add]
          simp
        have hncard_eq : ∀ h : ℝ,
            ({x : ℝ | (ξ * (F t).eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard =
            ({x' : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
              (F₂.eval (eθ * ((x' : ℂ) + ((a⁻¹ * h + uθ.im : ℝ) : ℂ) * Complex.I)) -
                w₀)).im = 0}).ncard := by
          intro h
          let φ : ℝ → ℝ := fun x => a⁻¹ * x + uθ.re
          have hφ_inj : Function.Injective φ := by
            intro x₁ x₂ h12
            dsimp only [φ] at h12
            exact mul_left_cancel₀ (inv_ne_zero ha_ne) (add_right_cancel h12)
          have hpt_iff : ∀ x : ℝ,
              (ξ * (F t).eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2 ↔
              (Complex.exp (-(ψ : ℂ) * Complex.I) *
                (F₂.eval (eθ * (((φ x : ℝ) : ℂ) + ((a⁻¹ * h + uθ.im : ℝ) : ℂ) * Complex.I)) -
                  w₀)).im = 0 := by
            intro x
            have harg_eq : (a : ℂ) * (eθ * (((φ x : ℝ) : ℂ) +
                ((a⁻¹ * h + uθ.im : ℝ) : ℂ) * Complex.I)) - c₀ =
                eθ * ((x : ℂ) + (h : ℂ) * Complex.I) := by
              have hu_eq : (uθ.re : ℂ) + (uθ.im : ℂ) * Complex.I = uθ := Complex.re_add_im uθ
              have hsum_c : ((φ x : ℝ) : ℂ) + ((a⁻¹ * h + uθ.im : ℝ) : ℂ) * Complex.I =
                  (a : ℂ)⁻¹ * ((x : ℂ) + (h : ℂ) * Complex.I) + uθ := by
                dsimp only [φ]
                push_cast
                linear_combination hu_eq
              rw [hsum_c, mul_add, mul_add]
              calc (a : ℂ) * (eθ * ((a : ℂ)⁻¹ * ((x : ℂ) + (h : ℂ) * Complex.I))) +
                    (a : ℂ) * (eθ * uθ) - c₀
                  = eθ * ((x : ℂ) + (h : ℂ) * Complex.I) +
                      (eθ * Complex.exp (-(θ : ℂ) * Complex.I)) * c₀ - c₀ := by
                    dsimp only [uθ]
                    field_simp [ha_ne_c]
                    try ring
                _ = eθ * ((x : ℂ) + (h : ℂ) * Complex.I) := by
                    rw [he_mul, one_mul, add_sub_cancel_right]
            have hval_eq : Complex.exp (-(ψ : ℂ) * Complex.I) *
                (F₂.eval (eθ * (((φ x : ℝ) : ℂ) + ((a⁻¹ * h + uθ.im : ℝ) : ℂ) * Complex.I)) -
                  w₀) =
                ((s⁻¹ : ℝ) : ℂ) * (-Complex.I *
                  (ξ * (F t).eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I)) + 1 / 2)) := by
              rw [hF₂_eval, hca, harg_eq, hψ_exp]
              dsimp only [w₀]
              push_cast
              field_simp [hs_ne_c, hξ_ne]
              try ring
            rw [hval_eq, Complex.im_ofReal_mul, mul_eq_zero]
            have hs_inv_ne : s⁻¹ ≠ 0 := inv_ne_zero hs0.ne'
            simp only [hs_inv_ne, false_or]
            have him_re : (-Complex.I * (ξ * (F t).eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I)) +
                1 / 2)).im =
                -(ξ * (F t).eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I)) + 1 / 2).re := by
              simp [Complex.mul_im]
            rw [him_re, neg_eq_zero, Complex.add_re,
              show (1 / 2 : ℂ).re = 1 / 2 by simp]
            constructor <;> intro hh <;> linarith
          have himg : φ '' {x : ℝ | (ξ * (F t).eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2} =
              {x' : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
                (F₂.eval (eθ * ((x' : ℂ) + ((a⁻¹ * h + uθ.im : ℝ) : ℂ) * Complex.I)) -
                  w₀)).im = 0} := by
            ext x'
            simp only [Set.mem_image, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact (hpt_iff x).mp hx
            · intro hx'
              refine ⟨a * (x' - uθ.re), ?_, ?_⟩
              · rw [hpt_iff]
                have hback : φ (a * (x' - uθ.re)) = x' := by
                  dsimp only [φ]
                  field_simp [ha_ne]
                  ring
                rwa [hback]
              · dsimp only [φ]
                field_simp [ha_ne]
                ring
          rw [← himg, Set.ncard_image_of_injective _ hφ_inj]
        let Gfn : ℝ → ℝ := fun h' => ((n : ℝ) -
          (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (F₂.eval (eθ * ((x : ℂ) + (h' : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))
        have hrew_int : (fun h : ℝ => ((n : ℝ) -
            (({x : ℝ | (ξ * (F t).eval (eθ * ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ))) =
            fun h : ℝ => (fun y : ℝ => Gfn (y + uθ.im)) (a⁻¹ * h) := by
          ext h
          simp only [Gfn, hncard_eq h]
        rw [hrew_int, MeasureTheory.Measure.integral_comp_inv_mul_left (fun y => Gfn (y + uθ.im)) a,
          MeasureTheory.integral_add_right_eq_self Gfn uθ.im, smul_eq_mul,
          abs_of_pos ha_pos]
      have houter : ∫ θ in Set.Ioo (0 : ℝ) Real.pi,
          ∫ h : ℝ, ((n : ℝ) - (({x : ℝ | (ξ * (F t).eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).re = -1 / 2}).ncard : ℝ)) =
          a * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
            (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
              (F₂.eval (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ)) := by
        simp_rw [htheta]
        exact MeasureTheory.integral_const_mul a _
      rw [houter]
      ring
    rw [hDt_eq]
    have hline_mul : a * μ < a * ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
          (F₂.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) :=
      mul_lt_mul_of_pos_left hLine_F₂ ha_pos
    exact hpt_le.trans hline_mul.le
  have hlhs_int : MeasureTheory.IntegrableOn (fun t : ℝ =>
      μ * (‖v₁ - v₂‖ / 2) ^ ((n : ℝ)⁻¹) *
        (‖1 - Complex.exp ((t : ℂ) * Complex.I) * v₁‖ ^ (-(n : ℝ)⁻¹) *
         ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v₂‖ ^ (-(n : ℝ)⁻¹))) J :=
    (OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H3.circleIntegrable_prod_inv_rpow
      hn hv₁ hv₂).const_mul _
  have hint_mono := MeasureTheory.integral_mono_ae hlhs_int hint hae
  have hlhs_rew : Real.circleAverage (fun ξ : ℂ =>
      ‖1 - ξ * v₁‖ ^ (-(n : ℝ)⁻¹) * ‖1 - ξ * v₂‖ ^ (-(n : ℝ)⁻¹)) 0 1 =
      (1 / (2 * Real.pi)) * ∫ t in J,
        ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v₁‖ ^ (-(n : ℝ)⁻¹) *
        ‖1 - Complex.exp ((t : ℂ) * Complex.I) * v₂‖ ^ (-(n : ℝ)⁻¹) := by
    rw [Real.circleAverage_def, smul_eq_mul, one_div,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp [circleMap, J]
  rw [hlhs_rew, ← mul_assoc,
    mul_comm (μ * (‖v₁ - v₂‖ / 2) ^ ((n : ℝ)⁻¹)) (1 / (2 * Real.pi)),
    mul_assoc, ← MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hint_mono (by positivity)

