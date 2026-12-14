import OMAStatements.S_mo_196453
import Mathlib

namespace OMA.Sol196453
open OMA.S_mo_196453 Complex

theorem RF (y : ℝ) (z w : ℂ) : riemannForm y z w = (z.im * w.re - z.re * w.im) / y := by
  simp [riemannForm, hermForm, Complex.div_ofReal_im]; ring

theorem LPre (τ : ℂ) (m k : ℤ) : (latticePt τ m k).re = m + k * τ.re := by simp [latticePt]
theorem LPim (τ : ℂ) (m k : ℤ) : (latticePt τ m k).im = k * τ.im := by simp [latticePt]

theorem AJ (τ P ω P' ω' : ℂ) (n : ℤ) (h : riemannForm τ.im P ω = riemannForm τ.im P' ω' + n) :
    ajChar τ P ω = ajChar τ P' ω' := by
  unfold ajChar; rw [h]; push_cast
  rw [show -2 * (Real.pi : ℂ) * I * ((riemannForm τ.im P' ω' : ℂ) + n) =
    -2 * (Real.pi : ℂ) * I * (riemannForm τ.im P' ω' : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem AJ1 (τ P ω : ℂ) (n : ℤ) (h : riemannForm τ.im P ω = n) : ajChar τ P ω = 1 := by
  unfold ajChar; rw [h]
  rw [show -2 * (Real.pi : ℂ) * I * ((n : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem Eint (τ : ℂ) (hy : τ.im ≠ 0) (m₁ k₁ m₂ k₂ : ℤ) :
    riemannForm τ.im (latticePt τ m₁ k₁) (latticePt τ m₂ k₂) = ((k₁ * m₂ - m₁ * k₂ : ℤ) : ℝ) := by
  rw [RF, LPre, LPre, LPim, LPim, div_eq_iff hy]; push_cast; ring

theorem ajPow (τ P ω : ℂ) (n : ℕ) : (ajChar τ P ω) ^ n = ajChar τ ((n : ℂ) * P) ω := by
  unfold ajChar; rw [← Complex.exp_nat_mul]; congr 1; rw [RF, RF]; simp; ring

theorem p1 : Part1 := by
  intro x y hy τ
  have hτr : τ.re = x := rfl
  have hτi : τ.im = y := rfl
  have hy0 : y ≠ 0 := hy.ne'
  refine ⟨fun z hz => ?_, fun m₁ k₁ m₂ k₂ => ?_, ?_, ?_, fun χ₀ hχ => ⟨?_, ?_⟩, fun P => ?_,
    fun P P' ω hP hω => ?_, fun n P ω hP hω => ?_⟩
  · simp only [hermForm, Complex.mul_conj, Complex.div_ofReal_re, Complex.ofReal_re]
    exact div_pos (Complex.normSq_pos.mpr hz) hy
  · rw [← hτi]; exact Eint τ (by rw [hτi]; exact hy0) _ _ _ _
  · rw [RF]; simp [hτr, hτi, hy0, neg_div]
  · rw [RF]; simp [hτr, hτi, hy0]
  · intro ω₁ ω₂ z h1 h2
    unfold ahFactor
    rw [hχ.2 ω₁ ω₂ h1 h2]
    have : Complex.exp (↑Real.pi * I * ↑(riemannForm τ.im ω₁ ω₂)) *
        Complex.exp (↑Real.pi * hermForm τ.im z (ω₁ + ω₂) +
          ↑Real.pi / 2 * hermForm τ.im (ω₁ + ω₂) (ω₁ + ω₂)) =
        Complex.exp (↑Real.pi * hermForm τ.im (z + ω₂) ω₁ + ↑Real.pi / 2 * hermForm τ.im ω₁ ω₁) *
        Complex.exp (↑Real.pi * hermForm τ.im z ω₂ + ↑Real.pi / 2 * hermForm τ.im ω₂ ω₂) := by
      obtain ⟨m₁, k₁, e1⟩ := h1
      obtain ⟨m₂, k₂, e2⟩ := h2
      have hE := Eint τ (by rw [hτi]; exact hy0) m₁ k₁ m₂ k₂
      rw [← e1, ← e2] at hE
      have key : ↑Real.pi * I * ↑(riemannForm τ.im ω₁ ω₂) +
          (↑Real.pi * hermForm τ.im z (ω₁ + ω₂) + ↑Real.pi / 2 * hermForm τ.im (ω₁ + ω₂) (ω₁ + ω₂)) =
          (↑Real.pi * hermForm τ.im (z + ω₂) ω₁ + ↑Real.pi / 2 * hermForm τ.im ω₁ ω₁ +
          (↑Real.pi * hermForm τ.im z ω₂ + ↑Real.pi / 2 * hermForm τ.im ω₂ ω₂)) +
          2 * ↑Real.pi * I * ↑(riemannForm τ.im ω₁ ω₂) := by
        rw [hτi, RF]
        apply Complex.ext <;> simp [hermForm, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
          field_simp <;> ring
      rw [← Complex.exp_add, ← Complex.exp_add, key, hE, Complex.exp_add]
      rw [show 2 * (Real.pi : ℂ) * I * (((k₁ * m₂ - m₁ * k₂ : ℤ) : ℝ) : ℂ) =
        ((k₁ * m₂ - m₁ * k₂ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    linear_combination (χ₀ ω₁ * χ₀ ω₂) * this
  · intro P ω z hω
    unfold ahFactor ajFactor
    rw [mul_div_mul_left _ _ (hχ.1 ω hω), ← Complex.exp_sub]
    congr 1
    simp only [hermForm, map_sub]; ring
  · refine ⟨fun z => Complex.exp (Real.pi * (starRingEnd ℂ P) * z / y), fun z => Complex.exp_ne_zero _,
      fun ω z _ => ?_⟩
    unfold ajFactor ajChar
    rw [← Complex.exp_sub, ← Complex.exp_add]
    beta_reduce
    congr 1
    rw [hτi, RF]
    apply Complex.ext <;> simp [hermForm, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
      field_simp <;> ring
  · obtain ⟨m, k, hm⟩ := hP
    obtain ⟨m₂, k₂, hm₂⟩ := hω
    apply AJ τ P ω P' ω (k * m₂ - m * k₂)
    rw [← Eint τ (by rw [hτi]; exact hy0), ← hm, ← hm₂, RF, RF, RF]
    simp only [Complex.sub_re, Complex.sub_im]
    field_simp; ring
  · obtain ⟨m, k, hm⟩ := hP
    obtain ⟨m₂, k₂, hm₂⟩ := hω
    rw [ajPow, hm, hm₂]
    exact AJ1 τ _ _ _ (Eint τ (by rw [hτi]; exact hy0) _ _ _ _)

theorem chiNat (χ : ℂ → ℂ) (hχ : ∀ w₁ w₂ : ℂ, χ (w₁ + w₂) = χ w₁ * χ w₂) (h0 : χ 0 = 1) (w : ℂ) :
    ∀ k : ℕ, χ ((k : ℂ) * w) = χ w ^ k := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hχ, ih, pow_succ]

theorem p2 : Part2 := by
  intro τ n χ hχ hl
  have h0 : χ 0 = 1 := by
    have := hl 0 ⟨0, 0, by simp [latticePt]⟩
    simpa using this
  refine ⟨fun x c s hc => ?_, fun x x' hx => ?_, fun x₁ x₂ => ?_, fun x hx => ?_⟩
  · unfold odaComposite odaPairing; field_simp
  · unfold odaPairing
    rw [show (n : ℂ) * x = (n : ℂ) * x' + (n : ℂ) * (x - x') by ring, hχ, hl _ hx, mul_one]
  · unfold odaPairing; rw [mul_add, hχ]
  · unfold odaPairing
    rw [← chiNat χ hχ h0, hl _ hx]

theorem p3 : Part3 := by
  intro x y hy τ n hn
  have hτr : τ.re = x := rfl
  have hτi : τ.im = y := rfl
  have hy0 : y ≠ 0 := hy.ne'
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have dre : ∀ z : ℂ, (z / (n : ℂ)).re = z.re / n := fun z => by
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
  have dim : ∀ z : ℂ, (z / (n : ℂ)).im = z.im / n := fun z => by
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
  refine ⟨fun a₁ b₁ a₂ b₂ => ?_, fun a b => ?_, fun a b => ?_⟩
  · unfold weilPairing odaPairing ajChar
    rw [mul_div_cancel₀ _ hn0]
    congr 1
    rw [RF, dre, dim]
    simp [hτr, hτi, map_ofNat]
    field_simp
    try ring
  · unfold weilPairing odaPairing ajChar
    rw [mul_div_cancel₀ _ hn0]
    congr 1
    rw [RF, mul_comm _ τ, mul_div_assoc', dre, dim]
    simp [hτr, hτi, map_ofNat]
    field_simp
    try ring
  · unfold weilPairing odaPairing ajChar
    rw [mul_div_cancel₀ _ hn0, ← Complex.exp_conj]
    congr 1
    rw [RF, RF, mul_comm _ τ, mul_div_assoc', neg_div', dre, dim]
    simp [hτr, hτi, map_ofNat]
    field_simp
    try ring

theorem p4 : Part4 := by
  intro x y hy τ n hn
  have hτr : τ.re = x := rfl
  have hτi : τ.im = y := rfl
  have hy0 : y ≠ 0 := hy.ne'
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have dre : ∀ z : ℂ, (z / (n : ℂ)).re = z.re / n := fun z => by
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
  have dim : ∀ z : ℂ, (z / (n : ℂ)).im = z.im / n := fun z => by
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
  have hW : ∀ P₁ P₂, weilPairing τ n P₁ P₂ = ajChar τ P₂ ((n : ℂ) * P₁) := fun _ _ => rfl
  refine ⟨fun P₁ P₁' P₂ => ?_, fun P₁ P₂ P₂' => ?_, fun P => ?_, fun P₁ P₂ => ?_,
    fun P₁ P₁' P₂ P₂' h1 h2 h3 h4 => ?_, fun P₁ P₂ h1 h2 => ?_, fun a b hab => ?_⟩
  · simp only [hW, ajChar]
    rw [← Complex.exp_add]; congr 1; rw [RF, RF, RF]; simp; push_cast; ring
  · simp only [hW, ajChar]
    rw [← Complex.exp_add]; congr 1; rw [RF, RF, RF]; simp; push_cast; ring
  · rw [hW]; apply AJ1 τ _ _ 0
    rw [RF]
    simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Int.cast_zero]
    ring
  · rw [hW, hW]
    unfold ajChar
    rw [← Complex.exp_add]
    rw [show -2 * (Real.pi : ℂ) * I * (riemannForm τ.im P₂ (↑n * P₁) : ℂ) +
      -2 * (Real.pi : ℂ) * I * (riemannForm τ.im P₁ (↑n * P₂) : ℂ) = 0 by
        rw [RF, RF]; simp; push_cast; ring]
    exact Complex.exp_zero
  · obtain ⟨m₁, k₁, e1⟩ := h1
    obtain ⟨m₂, k₂, e2⟩ := h2
    obtain ⟨u₁, v₁, e3⟩ := h3
    obtain ⟨u₂, v₂, e4⟩ := h4
    have r1 : (n : ℝ) * P₁.re = m₁ + k₁ * x := by
      have := congrArg Complex.re e1; simpa [LPre, hτr] using this
    have i1 : (n : ℝ) * P₁.im = k₁ * y := by
      have := congrArg Complex.im e1; simpa [LPim, hτi] using this
    have r2 : (n : ℝ) * P₂.re = m₂ + k₂ * x := by
      have := congrArg Complex.re e2; simpa [LPre, hτr] using this
    have i2 : (n : ℝ) * P₂.im = k₂ * y := by
      have := congrArg Complex.im e2; simpa [LPim, hτi] using this
    have f1 : P₁' = P₁ - latticePt τ u₁ v₁ := by rw [← e3]; ring
    have f2 : P₂' = P₂ - latticePt τ u₂ v₂ := by rw [← e4]; ring
    subst f1 f2
    rw [hW, hW]
    apply AJ τ _ _ _ _ (k₂ * u₁ - m₂ * v₁ + v₂ * (m₁ - n * u₁) - u₂ * (k₁ - n * v₁))
    rw [RF, RF, hτi, div_add' _ _ _ hy0, div_left_inj' hy0]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
      Complex.natCast_im, LPre, LPim, hτr, hτi]
    push_cast
    linear_combination (v₂ * y) * r1 + (-u₂ - v₂ * x) * i1 + (-v₁ * y) * r2 + (u₁ + v₁ * x) * i2
  · obtain ⟨m₁, k₁, e1⟩ := h1
    obtain ⟨m₂, k₂, e2⟩ := h2
    rw [hW, ajPow, e1, e2]
    exact AJ1 τ _ _ _ (Eint τ (by rw [hτi]; exact hy0) _ _ _ _)
  · have key : ∀ Q : ℂ, IsNTorsion τ n Q → ∃ t : ℤ,
        riemannForm τ.im Q ((a : ℂ) + (b : ℂ) * τ) = t := by
      intro Q hQ
      have h := hab Q hQ
      rw [hW, mul_div_cancel₀ _ hn0] at h
      unfold ajChar at h
      obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp h
      refine ⟨-t, ?_⟩
      have h2 : (riemannForm τ.im Q ((a : ℂ) + (b : ℂ) * τ) : ℂ) = ((-t : ℤ) : ℂ) := by
        apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
        push_cast
        linear_combination -ht
      exact_mod_cast h2
    obtain ⟨t, ht⟩ := key (1 / (n : ℂ)) ⟨1, 0, by field_simp; simp [latticePt]⟩
    obtain ⟨t', ht'⟩ := key (τ / (n : ℂ)) ⟨0, 1, by field_simp; simp [latticePt]⟩
    rw [RF, dre, dim] at ht ht'
    simp [hτr, hτi] at ht ht'
    field_simp at ht ht'
    have hb : b = -t * n := by
      have : ((b : ℤ) : ℝ) = ((-t * n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have ha : a = t' * n := by
      have : ((a : ℤ) : ℝ) = ((t' * n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨t', -t, ?_⟩
    unfold latticePt
    rw [ha, hb]
    push_cast
    field_simp

end OMA.Sol196453

theorem OMA.solution : type_of% @OMA.S_mo_196453.main :=
  ⟨OMA.Sol196453.p1, OMA.Sol196453.p2, OMA.Sol196453.p3, OMA.Sol196453.p4⟩
