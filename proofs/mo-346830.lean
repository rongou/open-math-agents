import OMAStatements.S_mo_346830
import Mathlib

open Complex UpperHalfPlane CongruenceSubgroup
open scoped BigOperators ModularForm MatrixGroups Pointwise Manifold Topology

namespace OMA.Aux346830

noncomputable def jf (z : ℍ) : ℂ := (ModularForm.E₄ z) ^ 3 / ModularForm.discriminant z

noncomputable def αN (N : ℕ) (hN : 0 < N) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(N:ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; exact_mod_cast hN.ne')

section L1
open ModularForm



def InJ {n : ℕ} (b : Fin n → ℍ → ℂ) (F : ℍ → ℂ) : Prop :=
  ∃ a : Fin n → Polynomial ℂ, ∀ z, F z = ∑ i, (a i).eval (jf z) * b i z

theorem InJ.add {n : ℕ} {b : Fin n → ℍ → ℂ} {F G : ℍ → ℂ} (hF : InJ b F) (hG : InJ b G) :
    InJ b (fun z => F z + G z) := by
  obtain ⟨a, ha⟩ := hF; obtain ⟨a', ha'⟩ := hG
  exact ⟨a + a', fun z => by
    simp [ha z, ha' z, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]⟩

theorem InJ.const_mul {n : ℕ} {b : Fin n → ℍ → ℂ} {F : ℍ → ℂ} (c : ℂ) (hF : InJ b F) :
    InJ b (fun z => c * F z) := by
  obtain ⟨a, ha⟩ := hF
  exact ⟨fun i => Polynomial.C c * a i, fun z => by
    simp [ha z, Finset.mul_sum, mul_assoc]⟩

theorem InJ.jf_mul {n : ℕ} {b : Fin n → ℍ → ℂ} {F : ℍ → ℂ} (hF : InJ b F) :
    InJ b (fun z => jf z * F z) := by
  obtain ⟨a, ha⟩ := hF
  exact ⟨fun i => Polynomial.X * a i, fun z => by
    simp [ha z, Finset.mul_sum, mul_assoc]⟩

theorem InJ.congr {n : ℕ} {b : Fin n → ℍ → ℂ} {F G : ℍ → ℂ} (hF : InJ b F)
    (h : ∀ z, G z = F z) : InJ b G := by
  obtain ⟨a, ha⟩ := hF
  exact ⟨a, fun z => by rw [h z, ha z]⟩

theorem InJ.zero {n : ℕ} {b : Fin n → ℍ → ℂ} : InJ b (fun _ => 0) :=
  ⟨0, fun z => by simp⟩

/-- multiply a level-one form by the discriminant -/
noncomputable def mulΔ {w : ℤ} (f : ModularForm 𝒮ℒ w) : ModularForm 𝒮ℒ (w + 12) :=
  CuspForm.toModularFormₗ (CuspForm.ofMulDiscriminant (k := w + 12) (mcast (by ring) f))

theorem mulΔ_apply {w : ℤ} (f : ModularForm 𝒮ℒ w) (z : ℍ) : mulΔ f z = ModularForm.discriminant z * f z := rfl

theorem coeff0_E4cubeE {w : ℕ} (h3 : 3 ≤ w) (hw : Even w) :
    (qExpansion 1 (((E₄.mul E₄).mul E₄).mul (E h3))).coeff 0 = 1 := by
  have h4 := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
  have hE := EisensteinSeries.E_qExpansion_coeff_zero h3 hw
  simp only [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] at *
  rw [h4, hE]; norm_num


theorem upStep {n : ℕ} {b : Fin n → ℍ → ℂ} (k : ℤ) (M : ℕ) (hM : 12 ≤ k + 12 * (M : ℤ))
    (IH : ∀ f : ModularForm 𝒮ℒ (k + 12 * (M : ℤ)), InJ b (fun z => f z / ModularForm.discriminant z ^ M))
    (f : ModularForm 𝒮ℒ (k + 12 * ((M + 1 : ℕ) : ℤ))) :
    InJ b (fun z => f z / ModularForm.discriminant z ^ (M + 1)) := by
  rcases Int.even_or_odd (k + 12 * ((M + 1 : ℕ) : ℤ)) with hev | hodd
  swap
  · have := ModularForm.levelOne_odd_weight_eq_zero hodd f
    subst this
    exact InJ.zero.congr (fun z => by simp)
  set w : ℕ := (k + 12 * (M : ℤ)).toNat with hwdef
  have hw : (w : ℤ) = k + 12 * (M : ℤ) := by rw [hwdef]; omega
  have h3 : 3 ≤ w := by omega
  have hwe : Even w := by
    have : Even (w : ℤ) := by
      rw [hw]; push_cast at hev
      have : k + 12 * ((M : ℤ) + 1) = (k + 12 * M) + 12 := by ring
      rw [this] at hev
      exact (Int.even_add.mp hev).mpr (by decide)
    exact_mod_cast this
  let E' : ModularForm 𝒮ℒ (k + 12 * (M : ℤ)) := mcast hw (E h3)
  let h0 := ((E₄.mul E₄).mul E₄).mul (E h3)
  let h : ModularForm 𝒮ℒ (k + 12 * ((M + 1 : ℕ) : ℤ)) := mcast (by push_cast; omega) h0
  have hh : (qExpansion 1 h).coeff 0 = 1 := coeff0_E4cubeE h3 hwe
  set c := (qExpansion 1 f).coeff 0
  let d := f - c • h
  have hd : (qExpansion 1 d).coeff 0 = 0 := by
    simp only [d]
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_sub,
      PowerSeries.coeff_smul, hh, smul_eq_mul, mul_one, sub_self]
  let g := CuspForm.discriminantEquiv (toCuspForm d hd)
  let g' : ModularForm 𝒮ℒ (k + 12 * (M : ℤ)) := mcast (by push_cast; ring) g
  have hg : ∀ z, ModularForm.discriminant z * g' z = f z - c * h z := by
    intro z
    have := ModularForm.discriminant_mul_discriminantEquiv_apply (toCuspForm d hd) z
    rw [toCuspForm_apply] at this
    show ModularForm.discriminant z * g z = _
    rw [this]
    simp [d]
  have hhz : ∀ z, h z = E₄ z ^ 3 * E' z := by
    intro z
    simp only [h, h0, E', mcast_apply, ModularForm.coe_mul, Pi.mul_apply]; ring
  have key : ∀ z, f z / ModularForm.discriminant z ^ (M + 1) =
      c * (jf z * (E' z / ModularForm.discriminant z ^ M)) + g' z / ModularForm.discriminant z ^ M := by
    intro z
    have hΔ := discriminant_ne_zero z
    have e1 : f z = ModularForm.discriminant z * g' z + c * (E₄ z ^ 3 * E' z) := by rw [hg z, hhz z]; ring
    rw [e1, jf]
    field_simp
    ring
  exact (((IH E').jf_mul.const_mul c).add (IH g')).congr key

theorem downStep {n : ℕ} {b : Fin n → ℍ → ℂ} (k : ℤ) (M : ℕ)
    (IH : ∀ f : ModularForm 𝒮ℒ (k + 12 * ((M + 1 : ℕ) : ℤ)), InJ b (fun z => f z / ModularForm.discriminant z ^ (M + 1)))
    (f : ModularForm 𝒮ℒ (k + 12 * (M : ℤ))) :
    InJ b (fun z => f z / ModularForm.discriminant z ^ M) := by
  let g : ModularForm 𝒮ℒ (k + 12 * ((M + 1 : ℕ) : ℤ)) := mcast (by push_cast; ring) (mulΔ f)
  refine (IH g).congr (fun z => ?_)
  have hΔ := discriminant_ne_zero z
  simp only [g, mcast_apply, mulΔ_apply]
  field_simp
  ring

theorem sum_apply_smul {w : ℤ} {n : ℕ} (c : Fin n → ℂ) (B : Fin n → ModularForm 𝒮ℒ w) (z : ℍ) :
    (∑ i, c i • B i) z = ∑ i, c i * B i z := by
  simp

theorem levelOne_fin (k : ℤ) : ∃ (n : ℕ) (b : Fin n → ℍ → ℂ), ∀ (M : ℕ)
    (f : ModularForm 𝒮ℒ (k + 12 * (M : ℤ))),
    ∃ a : Fin n → Polynomial ℂ, ∀ z,
      f z / (ModularForm.discriminant z) ^ M = ∑ i, (a i).eval (jf z) * b i z := by
  set M0 : ℕ := k.natAbs + 1 with hM0
  have hW0 : 12 ≤ k + 12 * (M0 : ℤ) := by
    rw [hM0]; push_cast
    have := neg_abs_le k
    have := abs_nonneg k
    linarith
  let B := Module.finBasis ℂ (ModularForm 𝒮ℒ (k + 12 * (M0 : ℤ)))
  let b : Fin (Module.finrank ℂ (ModularForm 𝒮ℒ (k + 12 * (M0 : ℤ)))) → ℍ → ℂ :=
    fun i z => B i z / ModularForm.discriminant z ^ M0
  refine ⟨_, b, ?_⟩
  have base : ∀ f : ModularForm 𝒮ℒ (k + 12 * (M0 : ℤ)), InJ b (fun z => f z / ModularForm.discriminant z ^ M0) := by
    intro f
    refine ⟨fun i => Polynomial.C (B.repr f i), fun z => ?_⟩
    have key : f z = ∑ x, B.repr f x * B x z := by
      have hf := congrArg (fun g : ModularForm 𝒮ℒ (k + 12 * (M0 : ℤ)) => g z) (B.sum_repr f)
      rw [← hf, sum_apply_smul]
    show f z / ModularForm.discriminant z ^ M0 = _
    rw [key, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [b]
    ring
  have up : ∀ t : ℕ, ∀ f : ModularForm 𝒮ℒ (k + 12 * ((M0 + t : ℕ) : ℤ)),
      InJ b (fun z => f z / ModularForm.discriminant z ^ (M0 + t)) := by
    intro t
    induction t with
    | zero => exact base
    | succ t ih =>
      intro f
      exact upStep k (M0 + t) (by push_cast; omega) ih f
  have down : ∀ t : ℕ, ∀ f : ModularForm 𝒮ℒ (k + 12 * ((M0 - t : ℕ) : ℤ)),
      InJ b (fun z => f z / ModularForm.discriminant z ^ (M0 - t)) := by
    intro t
    induction t with
    | zero => exact base
    | succ t ih =>
      by_cases ht : t + 1 ≤ M0
      · have e : M0 - (t + 1) + 1 = M0 - t := by omega
        intro f
        apply downStep k (M0 - (t + 1))
        rw [e]; exact ih
      · have e : M0 - (t + 1) = M0 - t := by omega
        rw [e]
        exact ih
  intro M f
  have : InJ b (fun z => f z / ModularForm.discriminant z ^ M) := by
    by_cases hM : M ≤ M0
    · obtain ⟨t, ht⟩ : ∃ t, M0 - t = M := ⟨M0 - M, by omega⟩
      subst ht
      exact down t f
    · obtain ⟨t, ht⟩ : ∃ t, M0 + t = M := ⟨M - M0, by omega⟩
      subst ht
      exact up t f
  exact this

end L1

section HB
open Filter Topology

lemma norm_disc (z : ℍ) : ‖ModularForm.discriminant z‖ =
    Real.exp (-2 * Real.pi * z.im) * ‖∏' n, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖ := by
  rw [ModularForm.discriminant_eq_q_prod, norm_mul, Function.Periodic.norm_qParam]
  simp

lemma key_asymp (s1 s2 C : ℝ) (hC : 0 < C) (z1 z2 : ℝ → ℍ)
    (h1 : ∀ y, 1 ≤ y → (z1 y).im = s1 * y) (h2 : ∀ y, 1 ≤ y → (z2 y).im = s2 * y)
    (hs1 : 0 < s1) (hs2 : 0 < s2)
    (H : ∀ y, 1 ≤ y → C * ‖ModularForm.discriminant (z1 y)‖ = ‖ModularForm.discriminant (z2 y)‖) :
    s1 = s2 := by
  have tend : ∀ (s : ℝ) (z : ℝ → ℍ), 0 < s → (∀ y, 1 ≤ y → (z y).im = s * y) →
      Tendsto (fun y => ‖∏' n, (1 - ModularForm.eta_q n ((z y : ℍ) : ℂ)) ^ 24‖) atTop (𝓝 1) := by
    intro s z hs hz
    have hz' : Tendsto z atTop atImInfty := by
      rw [atImInfty, tendsto_comap_iff]
      have : Tendsto (fun y : ℝ => s * y) atTop atTop := tendsto_id.const_mul_atTop hs
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with y hy
      simp [Function.comp, hz y hy]
    have := (continuous_norm.tendsto _).comp
      (ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp hz')
    simpa [Function.comp_def] using this
  set P1 := fun y => ‖∏' n, (1 - ModularForm.eta_q n ((z1 y : ℍ) : ℂ)) ^ 24‖
  set P2 := fun y => ‖∏' n, (1 - ModularForm.eta_q n ((z2 y : ℍ) : ℂ)) ^ 24‖
  have T1 : Tendsto P1 atTop (𝓝 1) := tend s1 z1 hs1 h1
  have T2 : Tendsto P2 atTop (𝓝 1) := tend s2 z2 hs2 h2
  -- C * exp(2π(s2-s1) y) * P1 y = P2 y
  have E : ∀ y, 1 ≤ y → C * Real.exp (2 * Real.pi * (s2 - s1) * y) * P1 y = P2 y := by
    intro y hy
    have := H y hy
    rw [norm_disc, norm_disc, h1 y hy, h2 y hy] at this
    have e1 : Real.exp (2 * Real.pi * (s2 - s1) * y) =
        Real.exp (-2 * Real.pi * (s1 * y)) * Real.exp (2 * Real.pi * (s2 * y)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-2 * Real.pi * (s2 * y)) * Real.exp (2 * Real.pi * (s2 * y)) = 1 := by
      rw [← Real.exp_add]; simp
    calc C * Real.exp (2 * Real.pi * (s2 - s1) * y) * P1 y
        = (C * (Real.exp (-2 * Real.pi * (s1 * y)) * P1 y)) * Real.exp (2 * Real.pi * (s2 * y)) := by
          rw [e1]; ring
      _ = (Real.exp (-2 * Real.pi * (s2 * y)) * P2 y) * Real.exp (2 * Real.pi * (s2 * y)) := by
          rw [this]
      _ = P2 y := by rw [mul_comm (Real.exp _) (P2 y), mul_assoc, e2, mul_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- s1 < s2 : LHS → ∞
    have hexp : Tendsto (fun y => C * Real.exp (2 * Real.pi * (s2 - s1) * y)) atTop atTop := by
      apply Tendsto.const_mul_atTop hC
      apply Real.tendsto_exp_atTop.comp
      exact tendsto_id.const_mul_atTop (by nlinarith [Real.pi_pos])
    have hL : Tendsto (fun y => C * Real.exp (2 * Real.pi * (s2 - s1) * y) * P1 y) atTop atTop :=
      hexp.atTop_mul_pos one_pos T1
    have hL' : Tendsto P2 atTop atTop := hL.congr' (by
      filter_upwards [eventually_ge_atTop 1] with y hy using E y hy)
    exact not_tendsto_atTop_of_tendsto_nhds T2 hL'
  · have hexp : Tendsto (fun y => C * Real.exp (2 * Real.pi * (s2 - s1) * y)) atTop (𝓝 0) := by
      have : Tendsto (fun y => Real.exp (2 * Real.pi * (s2 - s1) * y)) atTop (𝓝 0) := by
        apply Real.tendsto_exp_atBot.comp
        exact tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
      simpa using this.const_mul C
    have hL : Tendsto (fun y => C * Real.exp (2 * Real.pi * (s2 - s1) * y) * P1 y) atTop (𝓝 0) := by
      simpa using hexp.mul T1
    have hL' : Tendsto P2 atTop (𝓝 0) := hL.congr' (by
      filter_upwards [eventually_ge_atTop 1] with y hy using E y hy)
    exact one_ne_zero (tendsto_nhds_unique T2 hL')

lemma norm_slash_apply (f : ℍ → ℂ) (k : ℤ) (g : GL (Fin 2) ℝ) (τ : ℍ) :
    ‖(f ∣[k] g) τ‖ = ‖f (g • τ)‖ * |(g.det.val)| ^ (k - 1) * ‖denom g τ‖ ^ (-k) := by
  rw [ModularForm.slash_def]
  simp only [norm_mul, norm_zpow]
  congr 2
  · simp only [σ]; split_ifs <;> simp
  · simp

lemma im_smul_upper (G : GL (Fin 2) ℝ) (u v w : ℝ) (hu : 0 < u) (hw : 0 < w)
    (h00 : (G : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = u) (h01 : (G : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = v)
    (h10 : (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) (h11 : (G : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = w)
    (τ : ℍ) : (G • τ).im = u / w * τ.im ∧ denom G τ = w ∧ 0 < G.det.val ∧ G.det.val = u * w := by
  have hdet : G.det.val = u * w := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h01, h10, h11]; ring
  have hpos : 0 < G.det.val := by rw [hdet]; positivity
  have hden : denom G τ = w := by simp [denom, h10, h11]
  refine ⟨?_, hden, hpos, hdet⟩
  have := coe_smul_of_det_pos hpos τ
  rw [UpperHalfPlane.im, this, hden, num, h00, h01]
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [Complex.div_ofReal_im]
  simp [UpperHalfPlane.coe_im]
  ring

theorem mem_Gamma0_of_slash (N : ℕ) (hN : 0 < N) (h : SL(2, ℤ))
    (H : (ModularForm.discriminant ∣[(12:ℤ)]
      (αN N hN * Matrix.SpecialLinearGroup.mapGL ℝ h * (αN N hN)⁻¹)) = ModularForm.discriminant) :
    h ∈ Gamma0 N := by
  rw [Gamma0_mem]
  set a : ℤ := (h : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with ha
  set b : ℤ := (h : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hb
  set c : ℤ := (h : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hc
  set d : ℤ := (h : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hd
  have hdet : a * d - b * c = 1 := by
    have := h.det_coe; rw [Matrix.det_fin_two] at this; simpa [a, b, c, d] using this
  by_cases hc0 : c = 0
  · simp [← hc, hc0]
  set g : ℕ := Int.gcd ((N:ℤ) * a) c with hg
  have gpos : 0 < g := Int.gcd_pos_of_ne_zero_right _ hc0
  obtain ⟨x', hx'⟩ : (g:ℤ) ∣ (N:ℤ) * a := Int.gcd_dvd_left _ _
  obtain ⟨y', hy'⟩ : (g:ℤ) ∣ c := Int.gcd_dvd_right _ _
  set p := Int.gcdA ((N:ℤ) * a) c
  set q := Int.gcdB ((N:ℤ) * a) c
  have bez : (g:ℤ) = (N:ℤ) * a * p + c * q := Int.gcd_eq_gcd_ab _ _
  have gne : (g:ℤ) ≠ 0 := by exact_mod_cast gpos.ne'
  have hγdet : p * x' + q * y' = 1 := by
    apply mul_left_cancel₀ gne
    rw [mul_add, mul_one]
    calc (g:ℤ) * (p * x') + g * (q * y') = (g * x') * p + (g * y') * q := by ring
      _ = g := by rw [← hx', ← hy']; linarith [bez]
  let γ : SL(2, ℤ) := ⟨!![p, q; -y', x'], by rw [Matrix.det_fin_two_of]; linarith⟩
  set G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ * αN N hN *
    Matrix.SpecialLinearGroup.mapGL ℝ h with hGdef
  have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast gpos.ne'
  have hx'R : (g:ℝ) * x' = N * a := by exact_mod_cast hx'.symm
  have hy'R : (g:ℝ) * y' = c := by exact_mod_cast hy'.symm
  have bezR : (g:ℝ) = N * a * p + c * q := by exact_mod_cast bez
  have hdetR : (a:ℝ) * d - b * c = 1 := by exact_mod_cast hdet
  have hentry : ∀ i j, (G : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (!![(p:ℝ), q; -y', x'] * !![(N:ℝ), 0; 0, 1] * !![(a:ℝ), b; c, d]) i j := by
    intro i j
    have e1 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        = !![(p:ℝ), q; -y', x'] := by
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact Int.cast_neg y'
    have e2 : ((Matrix.SpecialLinearGroup.mapGL ℝ h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        = !![(a:ℝ), b; c, d] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d]
    have e3 : ((αN N hN : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(N:ℝ), 0; 0, 1] := rfl
    simp only [G, Matrix.GeneralLinearGroup.coe_mul, e1, e2, e3]
  have h00 : (G : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g := by
    rw [hentry]; simp [Matrix.mul_apply, Fin.sum_univ_two]; linarith
  have h10 : (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
    rw [hentry]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    apply mul_left_cancel₀ hgR
    linear_combination (-(a:ℝ) * N) * hy'R + c * hx'R
  have h11 : (G : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = N / g := by
    rw [hentry]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    linear_combination (-(b:ℝ) * N) * hy'R + d * hx'R + N * hdetR
  -- slash identity
  have HG : ModularForm.discriminant ∣[(12:ℤ)] G = ModularForm.discriminant ∣[(12:ℤ)] αN N hN := by
    have hγ : ModularForm.discriminant ∣[(12:ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ =
        ModularForm.discriminant :=
      SlashInvariantForm.slash_action_generators_SL2Z ModularForm.discriminant_S_invariant
        ModularForm.discriminant_T_invariant γ
    have h2 : ModularForm.discriminant ∣[(12:ℤ)] (αN N hN * Matrix.SpecialLinearGroup.mapGL ℝ h) =
        ModularForm.discriminant ∣[(12:ℤ)] αN N hN := by
      have : αN N hN * Matrix.SpecialLinearGroup.mapGL ℝ h =
          (αN N hN * Matrix.SpecialLinearGroup.mapGL ℝ h * (αN N hN)⁻¹) * αN N hN := by group
      rw [this, SlashAction.slash_mul, H]
    rw [hGdef, mul_assoc, SlashAction.slash_mul, hγ, h2]
  have Npos : (0:ℝ) < N := by exact_mod_cast hN
  have gposR : (0:ℝ) < g := by exact_mod_cast gpos
  obtain ⟨-, hdenG, -, hdetG⟩ := im_smul_upper G g (G 0 1) (N / g) gposR (by positivity) h00 rfl h10
    h11 (UpperHalfPlane.I)
  have hα00 : ((αN N hN : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = N := by simp [αN]
  have hα01 : ((αN N hN : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp [αN]
  have hα10 : ((αN N hN : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp [αN]
  have hα11 : ((αN N hN : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by simp [αN]
  let τ : ℝ → ℍ := fun y => ⟨Complex.I * ((max y 1 : ℝ) : ℂ), by
    show 0 < (Complex.I * ((max y 1 : ℝ) : ℂ)).im
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    have : (1:ℝ) ≤ max y 1 := le_max_right _ _
    linarith⟩
  have himτ : ∀ y, 1 ≤ y → (τ y).im = y := by
    intro y hy
    show (Complex.I * ((max y 1 : ℝ) : ℂ)).im = y
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [max_eq_left hy]; ring
  have hs : (g:ℝ) ^ 2 / N = N := by
    refine key_asymp ((g:ℝ) ^ 2 / N) N (((g:ℝ) / N) ^ 12) (by positivity)
      (fun y => G • τ y) (fun y => αN N hN • τ y) ?_ ?_ (by positivity) Npos ?_
    · intro y hy
      rw [(im_smul_upper G g (G 0 1) (N / g) gposR (by positivity) h00 rfl h10 h11 (τ y)).1,
        himτ y hy]
      field_simp
    · intro y hy
      rw [(im_smul_upper _ N 0 1 Npos one_pos hα00 hα01 hα10 hα11 (τ y)).1, himτ y hy]
      ring
    · intro y hy
      have e := congrArg (fun F => ‖F (τ y)‖) HG
      rw [norm_slash_apply, norm_slash_apply] at e
      obtain ⟨-, hdα, -, hdetα⟩ := im_smul_upper _ N 0 1 Npos one_pos hα00 hα01 hα10 hα11 (τ y)
      obtain ⟨-, hdG, -, hdG'⟩ :=
        im_smul_upper G g (G 0 1) (N / g) gposR (by positivity) h00 rfl h10 h11 (τ y)
      rw [hdα, hdG, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        hdetα, hdG'] at e
      have e1 : (g:ℝ) * (N / g) = N := by field_simp
      have hNg : (0:ℝ) < N / g := by positivity
      rw [e1, mul_one, abs_one, one_zpow, mul_one, abs_of_pos Npos, abs_of_pos hNg] at e
      have hz : ((N:ℝ) / g) ^ (-(12:ℤ)) = ((g:ℝ) / N) ^ 12 := by
        rw [zpow_neg, ← inv_zpow, inv_div]; norm_cast
      rw [hz] at e
      have hN11 : (N:ℝ) ^ ((12:ℤ) - 1) ≠ 0 := by positivity
      calc ((g:ℝ) / N) ^ 12 * ‖ModularForm.discriminant (G • τ y)‖
          = (‖ModularForm.discriminant (G • τ y)‖ * (N:ℝ) ^ ((12:ℤ) - 1) * ((g:ℝ) / N) ^ 12) /
              (N:ℝ) ^ ((12:ℤ) - 1) := by field_simp
        _ = ‖ModularForm.discriminant (αN N hN • τ y)‖ := by rw [e]; field_simp
  have : (g:ℝ) = N := by
    have h2 : (g:ℝ) ^ 2 = (N:ℝ) ^ 2 := by field_simp at hs; linarith
    nlinarith [sq_nonneg ((g:ℝ) - N), sq_nonneg ((g:ℝ) + N)]
  have gN : g = N := by exact_mod_cast this
  have : (N:ℤ) ∣ c := by rw [← gN]; exact Int.gcd_dvd_right _ _
  simpa [c] using (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mpr this

end HB


theorem lemmaZ (A G : ℍ → ℂ) (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hA0 : ∃ τ, A τ ≠ 0)
    (hG : Continuous G) (h : ∀ τ, A τ * G τ = 0) : ∀ τ, G τ = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨τ0, hτ0⟩ := hne
  obtain ⟨τ1, hτ1⟩ := hA0
  set U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hAd : DifferentiableOn ℂ (A ∘ ofComplex) U := UpperHalfPlane.mdifferentiable_iff.mp hA
  have hAn : AnalyticOnNhd ℂ (A ∘ ofComplex) U := hAd.analyticOnNhd hU
  have hpre : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  -- the open set where G ≠ 0
  set S : Set ℍ := {τ | G τ ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun hG continuous_const
  have hS' : IsOpen (((↑) : ℍ → ℂ) '' S) := isOpenEmbedding_coe.isOpenMap _ hS
  have hev : (A ∘ ofComplex) =ᶠ[𝓝 (τ0 : ℂ)] 0 := by
    filter_upwards [hS'.mem_nhds ⟨τ0, hτ0, rfl⟩] with z hz
    obtain ⟨τ, hτ, rfl⟩ := hz
    simp only [Function.comp_apply, ofComplex_apply, Pi.zero_apply]
    exact (mul_eq_zero.mp (h τ)).resolve_right hτ
  have := hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre τ0.im_pos hev
    (show (τ1 : ℂ) ∈ U from τ1.im_pos)
  simp only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] at this
  exact hτ1 this

theorem mdiff_div_disc (A : ℍ → ℂ) (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => A z / ModularForm.discriminant z) := by
  have hD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ModularForm.discriminant :=
    ModularFormClass.holo CuspForm.discriminant
  exact hA.div hD ModularForm.discriminant_ne_zero




abbrev G0 (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

/-- restriction of a modular form to a smaller group -/
noncomputable def restrictMF {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (h : Γ' ≤ Γ) {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) : ModularForm Γ' k where
  toFun := f
  slash_action_eq' γ hγ := SlashInvariantFormClass.slash_action_eq f γ (h hγ)
  holo' := ModularFormClass.holo f
  bdd_at_cusps' hc := ModularFormClass.bdd_at_cusps f (hc.mono h)

@[simp] theorem coe_restrictMF {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (h : Γ' ≤ Γ) {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k] (f : F) :
    ⇑(restrictMF h f) = ⇑f := rfl

theorem G0_le (N : ℕ) : G0 N ≤ 𝒮ℒ := by
  rintro _ ⟨g, -, rfl⟩; exact ⟨g, rfl⟩

theorem disc_slash_SL (γ : SL(2, ℤ)) :
    ModularForm.discriminant ∣[(12:ℤ)] γ = ModularForm.discriminant := by
  have := SlashInvariantFormClass.slash_action_eq CuspForm.discriminant
    (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
  exact this

theorem disc_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.discriminant (γ • τ) = denom γ τ ^ 12 * ModularForm.discriminant τ := by
  have h := congrFun (disc_slash_SL γ) τ
  rw [ModularForm.SL_slash_apply] at h
  have hd : (denom γ τ) ≠ 0 := denom_ne_zero _ τ
  rw [← h]; field_simp

theorem E4_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.E₄ (γ • τ) = denom γ τ ^ 4 * ModularForm.E₄ τ := by
  have h := congrFun (SlashInvariantFormClass.slash_action_eq ModularForm.E₄
    (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩) τ
  change (⇑ModularForm.E₄ ∣[(4:ℤ)] γ) τ = _ at h
  rw [ModularForm.SL_slash_apply] at h
  have hd : (denom γ τ) ≠ 0 := denom_ne_zero _ τ
  rw [← h]; field_simp

theorem jf_smul (γ : SL(2, ℤ)) (τ : ℍ) : jf (γ • τ) = jf τ := by
  have hd : (denom γ τ) ≠ 0 := denom_ne_zero _ τ
  have h0 := ModularForm.discriminant_ne_zero τ
  simp only [jf, disc_smul, E4_smul]
  field_simp

/-- slash by SL(2,Z) of a quotient by a power of Δ -/
theorem slash_div_disc (A : ℍ → ℂ) (k : ℤ) (m : ℕ) (γ : SL(2, ℤ)) :
    (fun z => A z / ModularForm.discriminant z ^ m) ∣[k] γ =
      fun z => (A ∣[k + 12 * (m:ℤ)] γ) z / ModularForm.discriminant z ^ m := by
  ext τ
  rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply, disc_smul]
  have hd : (denom γ τ) ≠ 0 := denom_ne_zero _ τ
  have h0 := ModularForm.discriminant_ne_zero τ
  rw [mul_pow, ← pow_mul, ← zpow_natCast (denom γ τ) (12 * m), neg_add, zpow_add₀ hd]
  field_simp
  rw [mul_assoc, ← zpow_add₀ hd]; push_cast; simp

theorem slash_mul_SL (A B : ℍ → ℂ) (k1 k2 : ℤ) (γ : SL(2, ℤ)) :
    (A * B) ∣[k1 + k2] γ = (A ∣[k1] γ) * (B ∣[k2] γ) := by
  ext τ
  simp only [ModularForm.SL_slash_apply, Pi.mul_apply]
  have hd : (denom γ τ) ≠ 0 := denom_ne_zero _ τ
  rw [neg_add, zpow_add₀ hd]; ring

theorem slash_jmul (P : Polynomial ℂ) (F : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) :
    (fun z => P.eval (jf z) * F z) ∣[k] γ = fun z => P.eval (jf z) * (F ∣[k] γ) z := by
  ext τ; simp only [ModularForm.SL_slash_apply, jf_smul]; ring

theorem mem_SL_iff (g : GL (Fin 2) ℝ) : g ∈ 𝒮ℒ ↔ ∃ γ : SL(2, ℤ), Matrix.SpecialLinearGroup.mapGL ℝ γ = g :=
  Iff.rfl

theorem mapGL_apply' (x : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = ((x i j : ℤ) : ℝ) := rfl

theorem mapR_apply (x : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) x : Matrix (Fin 2) (Fin 2) ℝ)) i j = ((x i j : ℤ) : ℝ) := rfl

theorem G0_le_conj (N : ℕ) (hN : 0 < N) :
    G0 N ≤ ConjAct.toConjAct (αN N hN)⁻¹ • 𝒮ℒ := by
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
    ConjAct.toConjAct_smul]
  rw [SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
  obtain ⟨c, hc⟩ := hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rw [Matrix.det_fin_two] at this; exact this
  let γ : SL(2, ℤ) := ⟨!![g 0 0, N * g 0 1; c, g 1 1], by
    rw [Matrix.det_fin_two_of, hc] at *; rw [hc] at hdet; linear_combination hdet⟩
  refine ⟨γ, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  simp only [Units.val_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [αN, Matrix.mul_apply, Fin.sum_univ_two] <;> simp [γ, hc] <;> ring


section Cosets
variable (N : ℕ) [NeZero N]

noncomputable def DeltaN : ModularForm (G0 N) 12 :=
  restrictMF (G0_le_conj N (NeZero.pos N))
    (ModularForm.translate CuspForm.discriminant (αN N (NeZero.pos N)))

theorem coe_DeltaN : ⇑(DeltaN N) =
    ModularForm.discriminant ∣[(12:ℤ)] αN N (NeZero.pos N) := rfl

abbrev Qt := 𝒮ℒ ⧸ ((G0 N).subgroupOf 𝒮ℒ)

noncomputable instance : Fintype (Qt N) := Fintype.ofFinite _

noncomputable def rep (q : Qt N) : SL(2, ℤ) := (q.out.2).choose

theorem rep_spec (q : Qt N) :
    Matrix.SpecialLinearGroup.mapGL ℝ (rep N q) = (q.out : GL (Fin 2) ℝ) := (q.out.2).choose_spec

noncomputable def uq (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  (⇑(DeltaN N) ∣[(12:ℤ)] γ) z / ModularForm.discriminant z

noncomputable def Phi (k : ℤ) (i : ℕ) (F : ℍ → ℂ) : ℍ → ℂ :=
  ∑ q : Qt N, (F ∣[k] (rep N q)⁻¹) * (uq N (rep N q)⁻¹) ^ i

theorem slash_pow_SL (A : ℍ → ℂ) (w : ℤ) (γ : SL(2, ℤ)) (i : ℕ) :
    (A ^ i) ∣[(i:ℤ) * w] γ = (A ∣[w] γ) ^ i := by
  induction i with
  | zero =>
    ext τ; simp [ModularForm.SL_slash_apply]
  | succ n ih =>
    have := slash_mul_SL (A ^ n) A ((n:ℤ) * w) w γ
    rw [pow_succ, pow_succ, ← ih, ← this]; congr 1; push_cast; ring

theorem Phi_eq (k : ℤ) (m i : ℕ) (f : ModularForm (G0 N) (k + 12 * (m:ℤ))) :
    Phi N k i (fun z => f z / ModularForm.discriminant z ^ m) =
      fun z => (ModularForm.trace 𝒮ℒ (f.mul ((DeltaN N).pow i))) z /
        ModularForm.discriminant z ^ (m + i) := by
  ext z
  rw [ModularForm.coe_trace]
  simp only [Phi, Finset.sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_rhs => rw [← Quotient.out_eq q]
  rw [SlashInvariantForm.quotientFunc_mk]
  have h1 : ((q.out : 𝒮ℒ) : GL (Fin 2) ℝ)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℝ (rep N q)⁻¹ := by
    rw [map_inv, rep_spec]
  rw [h1]
  show _ = ((⇑(f.mul ((DeltaN N).pow i)) ∣[k + 12 * (m:ℤ) + (i:ℤ) * 12] (rep N q)⁻¹) z) / _
  rw [ModularForm.coe_mul, ModularForm.coe_pow, slash_mul_SL, slash_pow_SL, slash_div_disc]
  simp only [Pi.mul_apply, Pi.pow_apply, uq]
  have h0 := ModularForm.discriminant_ne_zero z
  rw [div_pow, pow_add]
  field_simp

end Cosets



section Final
variable (N : ℕ) [NeZero N]

theorem rep_q0_mem : rep N (⟦1⟧ : Qt N) ∈ Gamma0 N := by
  have h1 : ((⟦1⟧ : Qt N).out : 𝒮ℒ) ∈ (G0 N).subgroupOf 𝒮ℒ := by
    have := Quotient.out_eq (⟦1⟧ : Qt N)
    have h2 := (QuotientGroup.eq (s := (G0 N).subgroupOf 𝒮ℒ)).mp this
    simpa using h2
  rw [Subgroup.mem_subgroupOf, ← rep_spec] at h1
  obtain ⟨g, hg, hge⟩ := h1
  have := Matrix.SpecialLinearGroup.mapGL_injective (R := ℤ) (S := ℝ) hge
  rw [← this]; exact hg

theorem uq_ne (q1 q2 : Qt N) (hq : q1 ≠ q2) :
    ∃ τ, uq N (rep N q2)⁻¹ τ - uq N (rep N q1)⁻¹ τ ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hq
  have hD : (⇑(DeltaN N) ∣[(12:ℤ)] (rep N q1)⁻¹) = (⇑(DeltaN N) ∣[(12:ℤ)] (rep N q2)⁻¹) := by
    ext τ
    have := hall τ
    simp only [uq, sub_eq_zero] at this
    have h0 := ModularForm.discriminant_ne_zero τ
    rw [div_left_inj' h0] at this
    exact this.symm
  rw [ModularForm.SL_slash, ModularForm.SL_slash, coe_DeltaN, ← SlashAction.slash_mul,
    ← SlashAction.slash_mul] at hD
  set α := αN N (NeZero.pos N)
  set h : SL(2, ℤ) := (rep N q1)⁻¹ * rep N q2
  have key : ModularForm.discriminant ∣[(12:ℤ)]
      (α * Matrix.SpecialLinearGroup.mapGL ℝ h * α⁻¹) = ModularForm.discriminant := by
    have e : α * Matrix.SpecialLinearGroup.mapGL ℝ h * α⁻¹ =
        (α * Matrix.SpecialLinearGroup.mapGL ℝ (rep N q1)⁻¹) *
          (Matrix.SpecialLinearGroup.mapGL ℝ (rep N q2)⁻¹)⁻¹ * α⁻¹ := by
      simp only [h, map_mul, map_inv, inv_inv]; group
    have hD' : ModularForm.discriminant ∣[(12:ℤ)] (α * Matrix.SpecialLinearGroup.mapGL ℝ (rep N q1)⁻¹)
        = ModularForm.discriminant ∣[(12:ℤ)] (α * Matrix.SpecialLinearGroup.mapGL ℝ (rep N q2)⁻¹) := hD
    rw [e, SlashAction.slash_mul, SlashAction.slash_mul, hD', ← SlashAction.slash_mul,
      ← SlashAction.slash_mul]
    rw [show α * Matrix.SpecialLinearGroup.mapGL ℝ (rep N q2)⁻¹ *
        ((Matrix.SpecialLinearGroup.mapGL ℝ (rep N q2)⁻¹)⁻¹ * α⁻¹) = 1 by group,
      SlashAction.slash_one]
  have hh := mem_Gamma0_of_slash N (NeZero.pos N) h key
  rw [← Quotient.out_eq q1, ← Quotient.out_eq q2]
  apply (QuotientGroup.eq (s := (G0 N).subgroupOf 𝒮ℒ)).mpr
  rw [Subgroup.mem_subgroupOf]
  refine ⟨h, hh, ?_⟩
  simp only [h, map_mul, map_inv, rep_spec, Subgroup.coe_mul, Subgroup.coe_inv]

theorem uq_mdiff (γ : SL(2, ℤ)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (uq N γ) := by
  apply mdiff_div_disc
  exact (ModularForm.translate (DeltaN N) (Matrix.SpecialLinearGroup.mapGL ℝ γ)).holo'

def Good (k : ℤ) (F : ℍ → ℂ) : Prop :=
  Continuous F ∧ ∀ γ ∈ Gamma0 N, F ∣[k] γ = F

theorem Zprod {ι : Type*} (s : Finset ι) (A : ι → ℍ → ℂ)
    (hA : ∀ i ∈ s, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (A i) ∧ ∃ τ, A i τ ≠ 0) :
    ∀ G : ℍ → ℂ, Continuous G → (∀ τ, (∏ i ∈ s, A i τ) * G τ = 0) → ∀ τ, G τ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro G _ h τ; simpa using h τ
  | insert a s ha ih =>
    intro G hG h
    have hAa := hA a (Finset.mem_insert_self a s)
    have hcont : Continuous (fun τ => (∏ i ∈ s, A i τ) * G τ) := by
      refine Continuous.mul ?_ hG
      refine continuous_finsetProd s fun i hi => ?_
      exact (hA i (Finset.mem_insert_of_mem hi)).1.continuous
    have h1 := lemmaZ (A a) _ hAa.1 hAa.2 hcont (fun τ => by
      have := h τ; rw [Finset.prod_insert ha] at this; rw [← this]; ring)
    exact ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)) G hG h1

theorem inj_pointwise (k : ℤ) (F : ℍ → ℂ) (hF : Good N k F)
    (h0 : ∀ i : Fin (Fintype.card (Qt N)), Phi N k i F = 0) : F = 0 := by
  classical
  set d := Fintype.card (Qt N)
  let e : Qt N ≃ Fin d := Fintype.equivFin _
  let v : ℍ → Fin d → ℂ := fun τ r => uq N (rep N (e.symm r))⁻¹ τ
  let a : ℍ → Fin d → ℂ := fun τ r => (F ∣[k] (rep N (e.symm r))⁻¹) τ
  have hpt : ∀ τ, F τ * (Matrix.vandermonde (v τ)).det = 0 := by
    intro τ
    by_cases hdet : (Matrix.vandermonde (v τ)).det = 0
    · rw [hdet, mul_zero]
    · have hvec : Matrix.vecMul (a τ) (Matrix.vandermonde (v τ)) = 0 := by
        funext i
        have := congrFun (h0 i) τ
        simp only [Phi, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
        show (∑ r, a τ r * Matrix.vandermonde (v τ) r i) = 0
        simp only [Matrix.vandermonde_apply]
        rw [← this]
        exact Fintype.sum_equiv e.symm _ _ (fun r => rfl)
      have ha := Matrix.eq_zero_of_vecMul_eq_zero hdet hvec
      have := congrFun ha (e ⟦1⟧)
      simp only [a, Equiv.symm_apply_apply, Pi.zero_apply] at this
      have hinv : (rep N (⟦1⟧ : Qt N))⁻¹ ∈ Gamma0 N := inv_mem (rep_q0_mem N)
      rw [hF.2 _ hinv] at this
      rw [this, zero_mul]
  have hW : ∀ τ, (Matrix.vandermonde (v τ)).det =
      ∏ x ∈ Finset.univ.sigma (fun i : Fin d => Finset.Ioi i), (v τ x.2 - v τ x.1) := by
    intro τ; rw [Matrix.det_vandermonde, Finset.prod_sigma]
  funext τ
  refine Zprod (Finset.univ.sigma (fun i : Fin d => Finset.Ioi i))
    (fun x τ => v τ x.2 - v τ x.1) ?_ F hF.1 (fun τ => by rw [mul_comm, ← hW]; exact hpt τ) τ
  intro x hx
  refine ⟨(uq_mdiff N _).sub (uq_mdiff N _), ?_⟩
  have hlt : x.1 < x.2 := by simpa using hx
  exact uq_ne N (e.symm x.1) (e.symm x.2) (fun h => (ne_of_lt hlt) (e.symm.injective h))

end Final


section ModuleSec
open Polynomial

def V : Type := ℍ → ℂ

noncomputable instance : AddCommGroup V := inferInstanceAs (AddCommGroup (ℍ → ℂ))

noncomputable instance : Module ℂ[X] V :=
  Module.compHom (ℍ → ℂ) ((Polynomial.aeval jf : ℂ[X] →ₐ[ℂ] (ℍ → ℂ)) : ℂ[X] →+* (ℍ → ℂ))

def ofV : (ℍ → ℂ) ≃+ V := AddEquiv.refl _

theorem smul_ofV (p : ℂ[X]) (F : ℍ → ℂ) :
    p • ofV F = ofV (fun z => p.eval (jf z) * F z) := by
  show (Polynomial.aeval jf p : ℍ → ℂ) * F = _
  funext z
  simp [ofV, Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval]
  rfl

theorem symm_smul (p : ℂ[X]) (v : V) :
    ofV.symm (p • v) = fun z => p.eval (jf z) * ofV.symm v z := by
  conv_lhs => rw [← ofV.apply_symm_apply v, smul_ofV]
  simp

variable (N : ℕ) [NeZero N] (k : ℤ)

theorem Phi_add (i : ℕ) (F G : ℍ → ℂ) : Phi N k i (F + G) = Phi N k i F + Phi N k i G := by
  simp only [Phi, SlashAction.add_slash, add_mul, Finset.sum_add_distrib]

theorem Phi_zero (i : ℕ) : Phi N k i 0 = 0 := by
  simp [Phi, SlashAction.zero_slash]

theorem Phi_jmul (i : ℕ) (p : ℂ[X]) (F : ℍ → ℂ) :
    Phi N k i (fun z => p.eval (jf z) * F z) = fun z => p.eval (jf z) * Phi N k i F z := by
  funext z
  simp only [Phi, slash_jmul, Finset.sum_apply, Pi.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

def WH (F : ℍ → ℂ) : Prop :=
  ∃ (m : ℕ) (f : ModularForm (G0 N) (k + 12 * (m : ℤ))),
    ∀ z, F z = f z / (ModularForm.discriminant z) ^ m

noncomputable def SS : Submodule ℂ[X] V := Submodule.span ℂ[X] (ofV '' {F | WH N k F})

theorem disc_cont : Continuous ModularForm.discriminant :=
  (ModularFormClass.holo CuspForm.discriminant).continuous

theorem jf_cont : Continuous jf := by
  unfold jf
  exact ((ModularFormClass.holo ModularForm.E₄).continuous.pow 3).div (disc_cont)
    ModularForm.discriminant_ne_zero

theorem PhiS (n : ℕ) (b : Fin n → ℍ → ℂ)
    (hb : ∀ (M : ℕ) (f : ModularForm 𝒮ℒ (k + 12 * (M : ℤ))),
      ∃ a : Fin n → Polynomial ℂ, ∀ z,
        f z / (ModularForm.discriminant z) ^ M = ∑ i, (a i).eval (jf z) * b i z) :
    ∀ v ∈ SS N k, ∀ i : ℕ, ofV (Phi N k i (ofV.symm v)) ∈
      Submodule.span ℂ[X] (Set.range (fun l => ofV (b l))) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, ⟨m, f, hf⟩, rfl⟩ := hx
    intro i
    rw [AddEquiv.symm_apply_apply]
    have hF : F = fun z => f z / ModularForm.discriminant z ^ m := funext hf
    subst hF
    rw [Phi_eq]
    have hw : k + 12 * (m:ℤ) + (i:ℤ) * 12 = k + 12 * ((m + i : ℕ) : ℤ) := by push_cast; ring
    obtain ⟨a, ha⟩ := hb (m + i) (ModularForm.mcast hw (ModularForm.trace 𝒮ℒ (f.mul ((DeltaN N).pow i))))
    have : (fun z => (ModularForm.trace 𝒮ℒ (f.mul ((DeltaN N).pow i))) z /
        ModularForm.discriminant z ^ (m + i)) = ∑ l, (fun z => (a l).eval (jf z) * b l z) := by
      funext z
      rw [Finset.sum_apply]
      exact ha z
    rw [this, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [← smul_ofV]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  | zero => intro i; simp [Phi_zero]
  | add x y _ _ hx hy =>
    intro i; rw [map_add, Phi_add, map_add]; exact Submodule.add_mem _ (hx i) (hy i)
  | smul p x _ hx =>
    intro i; rw [symm_smul, Phi_jmul, ← smul_ofV]; exact Submodule.smul_mem _ _ (hx i)

theorem GoodS : ∀ v ∈ SS N k, Good N k (ofV.symm v) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, ⟨m, f, hf⟩, rfl⟩ := hx
    rw [AddEquiv.symm_apply_apply]
    have hF : F = fun z => f z / ModularForm.discriminant z ^ m := funext hf
    subst hF
    refine ⟨(ModularFormClass.holo f).continuous.div (disc_cont.pow m)
      (fun z => pow_ne_zero _ (ModularForm.discriminant_ne_zero z)), fun γ hγ => ?_⟩
    rw [slash_div_disc]
    have := SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ γ)
      ⟨γ, hγ, rfl⟩
    have h2 : (⇑f ∣[k + 12 * (m:ℤ)] γ) = ⇑f := this
    rw [h2]
  | zero =>
    simp only [map_zero]
    exact ⟨continuous_const, fun γ _ => SlashAction.zero_slash _ _⟩
  | add x y _ _ hx hy =>
    rw [map_add]
    exact ⟨hx.1.add hy.1, fun γ hγ => by rw [SlashAction.add_slash, hx.2 γ hγ, hy.2 γ hγ]⟩
  | smul p x _ hx =>
    rw [symm_smul]
    refine ⟨((Polynomial.continuous p).comp jf_cont).mul hx.1, fun γ hγ => ?_⟩
    rw [slash_jmul, hx.2 γ hγ]

theorem SS_fg : (SS N k).FG := by
  obtain ⟨n, b, hb⟩ := levelOne_fin k
  set Q := Submodule.span ℂ[X] (Set.range fun l => ofV (b l))
  haveI : IsNoetherian ℂ[X] Q :=
    isNoetherian_of_fg_of_noetherian Q (Submodule.fg_span (Set.finite_range _))
  let d := Fintype.card (Qt N)
  let Ψ : SS N k →ₗ[ℂ[X]] (Fin d → Q) :=
    { toFun := fun v i => ⟨ofV (Phi N k i (ofV.symm v.1)), PhiS N k n b hb v.1 v.2 i⟩
      map_add' := by
        intro x y; funext i; apply Subtype.ext
        simp [Phi_add]
      map_smul' := by
        intro p x; funext i; apply Subtype.ext
        simp only [Submodule.coe_smul, symm_smul, Phi_jmul, RingHom.id_apply, Pi.smul_apply,
          SetLike.val_smul, smul_ofV] }
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).mpr ?_
    intro v hv
    have h0 : ∀ i : Fin d, Phi N k i (ofV.symm v.1) = 0 := fun i => by
      have h1 := congrArg Subtype.val (congrFun hv i)
      simpa [Ψ] using h1
    have := inj_pointwise N k _ (GoodS N k v.1 v.2) h0
    apply Subtype.ext
    simpa using this
  haveI : IsNoetherian ℂ[X] (Fin d → Q) := isNoetherian_pi
  haveI : IsNoetherian ℂ[X] (SS N k) := isNoetherian_of_injective Ψ hinj
  exact (Submodule.fg_top _).mp (IsNoetherian.noetherian ⊤)

end ModuleSec


section Assembly
open Polynomial

noncomputable def DeltaG0 (N : ℕ) : ModularForm (G0 N) 12 :=
  restrictMF (G0_le N) CuspForm.discriminant

theorem coe_DeltaG0 (N : ℕ) : ⇑(DeltaG0 N) = ModularForm.discriminant := rfl

theorem main_W (N : ℕ) (hN : 0 < N) (k : ℤ) :
    ∃ (m n : ℕ) (g : Fin n → ModularForm (G0 N) (k + 12 * (m : ℤ))),
      ∀ F : ℍ → ℂ, WH N k F →
        ∃ a : Fin n → Polynomial ℂ, ∀ z,
          F z = ∑ i, (a i).eval (jf z) * (g i z / (ModularForm.discriminant z) ^ m) := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨s, hs⟩ := SS_fg N k
  have hx : ∀ x ∈ s, ∃ T : Finset V, ↑T ⊆ ofV '' {F | WH N k F} ∧
      x ∈ Submodule.span ℂ[X] (↑T : Set V) := by
    intro x hxs
    have : x ∈ SS N k := hs ▸ Submodule.subset_span hxs
    exact Submodule.mem_span_finite_of_mem_span this
  choose! Tf hTf using hx
  set T := s.biUnion Tf with hTdef
  have hTsub : ∀ t ∈ T, ∃ F, WH N k F ∧ ofV F = t := by
    intro t ht
    rw [Finset.mem_biUnion] at ht
    obtain ⟨x, hxs, htx⟩ := ht
    obtain ⟨F, hF, hFt⟩ := (hTf x hxs).1 htx
    exact ⟨F, hF, hFt⟩
  choose! Ft hFt1 hFt2 using hTsub
  have hWH : ∀ t ∈ T, ∃ (m : ℕ) (f : ModularForm (G0 N) (k + 12 * (m : ℤ))),
      ∀ z, Ft t z = f z / (ModularForm.discriminant z) ^ m := fun t ht => hFt1 t ht
  choose! mt ft hft using hWH
  set m := ∑ t ∈ T, mt t with hm
  have hle : ∀ t ∈ T, mt t ≤ m := fun t ht => Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
  let e := T.equivFin
  let n := T.card
  have hw : ∀ i : Fin n, (k + 12 * ((mt (e.symm i).1 : ℕ) : ℤ)) +
      ((m - mt (e.symm i).1 : ℕ) : ℤ) * 12 = k + 12 * (m : ℤ) := by
    intro i
    have := hle _ (e.symm i).2
    rw [Nat.cast_sub this]; ring
  let g : Fin n → ModularForm (G0 N) (k + 12 * (m : ℤ)) := fun i =>
    ModularForm.mcast (hw i) ((ft (e.symm i).1).mul ((DeltaG0 N).pow (m - mt (e.symm i).1)))
  refine ⟨m, n, g, fun F hF => ?_⟩
  have hFS : ofV F ∈ Submodule.span ℂ[X] (↑T : Set V) := by
    have h1 : ofV F ∈ SS N k := Submodule.subset_span ⟨F, hF, rfl⟩
    rw [← hs] at h1
    refine (Submodule.span_le.mpr ?_) h1
    intro x hxs
    refine Submodule.span_mono ?_ (hTf x hxs).2
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨x, hxs, hy⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hFS
  refine ⟨fun i => c (e.symm i).1, fun z => ?_⟩
  have hF' : F = ofV.symm (∑ t ∈ T, c t • t) := by rw [hc, AddEquiv.symm_apply_apply]
  have hterm : ∀ t ∈ T, ofV.symm (c t • t) z =
      (c t).eval (jf z) * (ft t z / ModularForm.discriminant z ^ mt t) := by
    intro t ht
    have hs' : ofV.symm t = Ft t := (AddEquiv.symm_apply_eq ofV).mpr (hFt2 t ht).symm
    rw [symm_smul]
    simp only
    rw [hs', hft t ht]
  rw [hF', map_sum, Finset.sum_apply, ← Finset.sum_coe_sort T]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm _ (e.symm i).2]
  congr 1
  simp only [g, ModularForm.coe_mcast, ModularForm.coe_mul, ModularForm.coe_pow, Pi.mul_apply,
    Pi.pow_apply, coe_DeltaG0]
  have h0 := ModularForm.discriminant_ne_zero z
  have hl := hle _ (e.symm i).2
  rw [eq_div_iff (pow_ne_zero _ h0)]
  have hm' : ModularForm.discriminant z ^ m = ModularForm.discriminant z ^ (m - mt (e.symm i).1) *
      ModularForm.discriminant z ^ mt (e.symm i).1 := by rw [← pow_add, Nat.sub_add_cancel hl]
  rw [hm']
  field_simp

end Assembly

end OMA.Aux346830

theorem OMA.solution : type_of% @OMA.S_mo_346830.main := by
  intro N hN k
  obtain ⟨m, n, g, h⟩ := OMA.Aux346830.main_W N hN k
  exact ⟨m, n, g, fun F hF => h F hF⟩
