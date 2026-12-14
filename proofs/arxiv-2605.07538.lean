import OMAStatements.S_arxiv_2605_07538

open OMA.S_arxiv_2605_07538

namespace OMA.P_arxiv_2605_07538

lemma cs2 (α β γ δ : ℝ) : (α * γ + δ * β) ^ 2 ≤ (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) := by
  nlinarith [sq_nonneg (α * δ - β * γ)]

lemma key (a b d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsq : (a - b) ^ 2 ≤ d ^ 2) (hsq' : d ^ 2 ≤ (a + b) ^ 2) :
    b * (d ^ 2 - (a - b) ^ 2) ≤ 4 * a * d ^ 2 := by
  rcases le_or_gt b (4 * a) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hsq) (sub_nonneg.2 h), mul_nonneg ha.le (sq_nonneg (a - b))]
  · have h4 : d ^ 2 - (a - b) ^ 2 ≤ 4 * a * b := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h.le), mul_pos (mul_pos ha ha) hb,
      pow_pos ha 3]

lemma core (x y z x' y' z' a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hA : a ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) (hB : b ^ 2 = x' ^ 2 + y' ^ 2 + z' ^ 2)
    (hD : d ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2) :
    |a⁻¹ - b⁻¹| ≤ d * a⁻¹ * b⁻¹ ∧ |a - b| ≤ d ∧
      |(-2 * x * y) / a ^ 2 - (-2 * x' * y') / b ^ 2| ≤ 4 * d / b := by
  have hP2 : 2 * (x * x' + y * y' + z * z') = a ^ 2 + b ^ 2 - d ^ 2 := by
    rw [hA, hB, hD]; ring
  have hL : (x * x' + y * y' + z * z') ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, hA, hB]
    nlinarith [sq_nonneg (x * y' - y * x'), sq_nonneg (x * z' - z * x'),
      sq_nonneg (y * z' - z * y')]
  have hab : 0 < a * b := mul_pos ha hb
  have hP : x * x' + y * y' + z * z' ≤ a * b := by nlinarith
  have hP' : -(a * b) ≤ x * x' + y * y' + z * z' := by nlinarith
  have hsq : (a - b) ^ 2 ≤ d ^ 2 := by nlinarith
  have hsq' : d ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have h2 : |a - b| ≤ d := by
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hd] at this
  refine ⟨?_, h2, ?_⟩
  · have e : a⁻¹ - b⁻¹ = (b - a) * (a⁻¹ * b⁻¹) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < a⁻¹ * b⁻¹), ← mul_assoc]
    have hba : |b - a| ≤ d := by rwa [abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (inv_nonneg.2 ha.le))
      (inv_nonneg.2 hb.le)
  · obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * ((a * x') * (a * y') - (b * x) * (b * y)) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = a * b * (d ^ 2 - (a - b) ^ 2) := ⟨_, rfl⟩
    have hE : (a * x' - b * x) ^ 2 + (a * y' - b * y) ^ 2 + (a * z' - b * z) ^ 2 = G := by
      have e : (a * x' - b * x) ^ 2 + (a * y' - b * y) ^ 2 + (a * z' - b * z) ^ 2
          = a ^ 2 * (x' ^ 2 + y' ^ 2 + z' ^ 2) + b ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
            - a * b * (2 * (x * x' + y * y' + z * z')) := by ring
      rw [e, hP2, ← hA, ← hB, hG]; ring
    have hF : (a * x' + b * x) ^ 2 + (a * y' + b * y) ^ 2 + (a * z' + b * z) ^ 2
        = 4 * a ^ 2 * b ^ 2 - G := by
      have e : (a * x' + b * x) ^ 2 + (a * y' + b * y) ^ 2 + (a * z' + b * z) ^ 2
          = a ^ 2 * (x' ^ 2 + y' ^ 2 + z' ^ 2) + b ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2)
            + a * b * (2 * (x * x' + y * y' + z * z')) := by ring
      rw [e, hP2, ← hA, ← hB, hG]; ring
    have hGnn : 0 ≤ G := by rw [hG]; exact mul_nonneg hab.le (by linarith)
    have hNcs : N ^ 2 ≤ ((a * x' - b * x) ^ 2 + (a * y' - b * y) ^ 2)
        * ((a * y' + b * y) ^ 2 + (a * x' + b * x) ^ 2) := by
      have h := cs2 (a * x' - b * x) (a * y' - b * y) (a * y' + b * y) (a * x' + b * x)
      have e : N = (a * x' - b * x) * (a * y' + b * y) + (a * x' + b * x) * (a * y' - b * y) := by
        rw [hN]; ring
      rw [e]; exact h
    have hE2 : (a * x' - b * x) ^ 2 + (a * y' - b * y) ^ 2 ≤ G := by
      linarith [sq_nonneg (a * z' - b * z)]
    have hF2 : (a * y' + b * y) ^ 2 + (a * x' + b * x) ^ 2 ≤ 4 * a ^ 2 * b ^ 2 - G := by
      linarith [sq_nonneg (a * z' + b * z)]
    have hprod : ((a * x' - b * x) ^ 2 + (a * y' - b * y) ^ 2)
        * ((a * y' + b * y) ^ 2 + (a * x' + b * x) ^ 2) ≤ G * (4 * a ^ 2 * b ^ 2 - G) :=
      mul_le_mul hE2 hF2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) hGnn
    have h5 : N ^ 2 ≤ G * (4 * a ^ 2 * b ^ 2 - G) := hNcs.trans hprod
    have e6 : G * (4 * a ^ 2 * b ^ 2 - G) = 4 * a ^ 2 * b ^ 2 * G - G ^ 2 := by ring
    have hN2 : N ^ 2 ≤ 4 * a ^ 2 * b ^ 2 * G := by
      rw [e6] at h5; linarith [sq_nonneg G]
    have hk := key a b d ha hb hsq hsq'
    have hX : (-2 * x * y) / a ^ 2 - (-2 * x' * y') / b ^ 2 = N / (a ^ 2 * b ^ 2) := by
      rw [hN]; field_simp; ring
    rw [hX]
    have hfinal : (N / (a ^ 2 * b ^ 2)) ^ 2 ≤ (4 * d / b) ^ 2 := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hN2 (sq_nonneg b)
      have h3 := mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 4 * a ^ 3 * b ^ 4)
      rw [hG] at h1
      calc N ^ 2 * b ^ 2 ≤ _ := h1
        _ = 4 * a ^ 3 * b ^ 4 * (b * (d ^ 2 - (a - b) ^ 2)) := by ring
        _ ≤ 4 * a ^ 3 * b ^ 4 * (4 * a * d ^ 2) := h3
        _ = (4 * d) ^ 2 * (a ^ 2 * b ^ 2) ^ 2 := by ring
    have := sq_le_sq.mp hfinal
    rwa [abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * d / b)] at this

end OMA.P_arxiv_2605_07538

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_07538.main := by
  intro t k k' η η' l l' hpos hk'
  have hnn : ∀ (k : ℤ) (η : ℝ) (l : ℤ), 0 ≤ symbol t k η l := by
    intro k η l; unfold symbol; positivity
  have hderiv : ∀ (k : ℤ) (η : ℝ) (l : ℤ), rate t k η l
      = (-2 * (k:ℝ) * (η - k * t)) / (Real.sqrt (symbol t k η l)) ^ 2 := by
    intro k η l
    have h0 : HasDerivAt (fun u : ℝ => η - (k:ℝ) * u) (-(k:ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (k:ℝ)).const_sub η
    have h1 : HasDerivAt (fun u => symbol u k η l) (2 * (η - k * t) * (-(k:ℝ))) t := by
      show HasDerivAt (fun u : ℝ => (k:ℝ) ^ 2 + (η - (k:ℝ) * u) ^ 2 + (l:ℝ) ^ 2) _ t
      have h2 := ((h0.fun_pow 2).const_add ((k:ℝ) ^ 2)).add_const ((l:ℝ) ^ 2)
      exact h2.congr_deriv (by norm_num)
    unfold rate
    rw [h1.deriv, Real.sq_sqrt (hnn k η l)]
    ring
  have hc : (k':ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk'
  have hB : 0 < symbol t k' η' l' := by
    unfold symbol
    have : (0:ℝ) < (k':ℝ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
    nlinarith [sq_nonneg (η' - k' * t), sq_nonneg (l':ℝ)]
  dsimp only
  rw [hderiv k η l, hderiv k' η' l']
  obtain ⟨h1, h2, h3⟩ := OMA.P_arxiv_2605_07538.core (k:ℝ) (η - k * t) l k' (η' - k' * t) l'
    (Real.sqrt (symbol t k η l)) (Real.sqrt (symbol t k' η' l'))
    (Real.sqrt (symbol t (k - k') (η - η') (l - l')))
    (Real.sqrt_pos.2 hpos) (Real.sqrt_pos.2 hB) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt hpos.le]; rfl) (by rw [Real.sq_sqrt hB.le]; rfl)
    (by rw [Real.sq_sqrt (hnn _ _ _)]; unfold symbol; push_cast; ring)
  refine ⟨h1, h2, h3.trans ?_⟩
  have hk0 : 0 < |(k':ℝ)| := abs_pos.mpr hc
  have hkb : |(k':ℝ)| ≤ Real.sqrt (symbol t k' η' l') := by
    rw [Real.le_sqrt (abs_nonneg _) hB.le, sq_abs]
    unfold symbol
    nlinarith [sq_nonneg (η' - k' * t), sq_nonneg (l':ℝ)]
  have hinv := inv_anti₀ hk0 hkb
  have hd := Real.sqrt_nonneg (symbol t (k - k') (η - η') (l - l'))
  rw [div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left hinv hd, mul_nonneg hd (inv_nonneg.2 (abs_nonneg (k':ℝ)))]
