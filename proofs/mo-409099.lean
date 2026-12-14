import OMAStatements.S_mo_409099

open OMA.S_mo_409099

namespace OMA.P_mo_409099

lemma d2_scale (g : ℝ → ℝ) (r A : ℝ) :
    deriv (deriv (fun t : ℝ => g (r * t) / A)) 0 = r ^ 2 / A * deriv (deriv g) 0 := by
  have h1 : deriv (fun t : ℝ => g (r * t) / A) = fun s => (r / A) * deriv g (r * s) := by
    funext s
    rw [deriv_div_const]
    have := deriv_comp_mul_left r g s
    simp only [smul_eq_mul] at this
    rw [this]; ring
  rw [h1, deriv_const_mul_field']
  show r / A * deriv (fun s => deriv g (r * s)) 0 = _
  have := deriv_comp_mul_left r (deriv g) 0
  simp only [smul_eq_mul, mul_zero] at this
  rw [this]; ring

lemma lap_scaled {N : ℕ} (f : Space N → ℝ) (z : Space N) (r A : ℝ) (x : Space N) :
    lap (scaled f z r A) x = r ^ 2 / A * lap f (zoom z r x) := by
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : (fun t : ℝ => scaled f z r A (x + t • Pi.single i 1))
      = fun t => (fun s : ℝ => f (zoom z r x + s • Pi.single i (1:ℝ))) (r * t) / A := by
    funext t
    simp only [scaled, zoom, smul_add, smul_smul, add_assoc]
  rw [h]
  exact d2_scale (fun s : ℝ => f (zoom z r x + s • Pi.single i (1:ℝ))) r A

lemma lap_const {N : ℕ} (c : ℝ) (x : Space N) : lap (fun _ : Space N => c) x = 0 := by
  unfold lap
  simp

end OMA.P_mo_409099

open OMA.P_mo_409099 in
theorem OMA.solution : type_of% @OMA.S_mo_409099.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N Ω u v p q s t hsol z r A B hr hA hB U V x hx
    obtain ⟨hu, hv, h1, h2⟩ := hsol _ hx
    have eU : U x = u (zoom z r x) / A := rfl
    have eV : V x = v (zoom z r x) / B := rfl
    have lU : lap U x = r ^ 2 / A * lap u (zoom z r x) := lap_scaled u z r A x
    have lV : lap V x = r ^ 2 / B * lap v (zoom z r x) := lap_scaled v z r B x
    rw [eU, eV, lU, lV]
    unfold coeff
    rw [Real.div_rpow hu.le hA.le, Real.div_rpow hv.le hB.le, Real.div_rpow hu.le hA.le,
      Real.div_rpow hv.le hB.le]
    have a1 : 0 < A ^ p := Real.rpow_pos_of_pos hA p
    have a2 : 0 < B ^ q := Real.rpow_pos_of_pos hB q
    have a3 : 0 < A ^ s := Real.rpow_pos_of_pos hA s
    have a4 : 0 < B ^ t := Real.rpow_pos_of_pos hB t
    constructor
    · calc -(r ^ 2 / A * lap u (zoom z r x)) = r ^ 2 / A * (-lap u (zoom z r x)) := by ring
        _ = r ^ 2 / A * (u (zoom z r x) ^ p * v (zoom z r x) ^ q) := by rw [h1]
        _ = _ := by field_simp
    · calc -(r ^ 2 / B * lap v (zoom z r x)) = r ^ 2 / B * (-lap v (zoom z r x)) := by ring
        _ = r ^ 2 / B * (u (zoom z r x) ^ s * v (zoom z r x) ^ t) := by rw [h2]
        _ = _ := by field_simp
  · intro p q s t hst T hT hTt r
    have key : ∀ m, coeff (r m) (T m) (T m) (T m) p q = 1 ∧
        coeff (r m) (T m) (T m) (T m) s t = T m ^ (s + t - (p + q)) := by
      intro m
      have h0 := hT m
      have hr2 : r m ^ 2 = T m ^ (-(p + q - 1)) := by
        show (T m ^ (-(p + q - 1) / 2)) ^ 2 = _
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        congr 1; push_cast; ring
      unfold coeff
      rw [hr2]
      have gen : ∀ a b c : ℝ, T m ^ a * T m ^ b * T m ^ c / T m = T m ^ (a + b + c - 1) := by
        intro a b c
        rw [Real.rpow_sub h0, Real.rpow_one, Real.rpow_add h0, Real.rpow_add h0]
      constructor
      · rw [gen, show -(p + q - 1) + p + q - 1 = (0:ℝ) by ring, Real.rpow_zero]
      · rw [gen]; congr 1; ring
    refine ⟨key, ?_⟩
    have hpos : 0 < p + q - (s + t) := by linarith
    have e : (fun m => coeff (r m) (T m) (T m) (T m) s t)
        = (fun y : ℝ => y ^ (-(p + q - (s + t)))) ∘ T := by
      funext m
      rw [(key m).2]
      simp only [Function.comp]
      congr 1; ring
    rw [e]
    exact (tendsto_rpow_neg_atTop hpos).comp hTt
  · intro N p q hp
    refine ⟨fun _ => 0, fun _ => 1, by norm_num, fun x => ?_⟩
    refine ⟨le_refl _, zero_le_one, by norm_num, ?_, ?_⟩
    · rw [lap_const, Real.zero_rpow (by linarith)]; simp
    · rw [lap_const]; simp
  · intro p q s t D hD a b M hM
    have ha : a * (p - 1) + b * q = 2 := by
      show 2 * (t - 1 - q) / D * (p - 1) + 2 * (p - 1 - s) / D * q = 2
      field_simp
      ring
    have hb : a * s + b * (t - 1) = 2 := by
      show 2 * (t - 1 - q) / D * s + 2 * (p - 1 - s) / D * (t - 1) = 2
      field_simp
      ring
    have hMa : ∀ c : ℝ, 0 < M ^ c := fun c => Real.rpow_pos_of_pos hM c
    have hM2 : M⁻¹ ^ 2 = M ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hM.le, ← Real.rpow_natCast]; norm_num
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold coeff
      rw [hM2, div_eq_iff (hMa a).ne', one_mul, ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le,
        ← Real.rpow_add hM, ← Real.rpow_add hM]
      congr 1; linarith
    · unfold coeff
      rw [hM2, div_eq_iff (hMa b).ne', one_mul, ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le,
        ← Real.rpow_add hM, ← Real.rpow_add hM]
      congr 1; linarith
    · intro ha0 hb0 u v hu hv
      rw [Real.div_rpow hu (hMa a).le, Real.div_rpow hv (hMa b).le,
        ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le,
        mul_one_div_cancel ha0.ne', mul_one_div_cancel hb0.ne', Real.rpow_one, add_div]
