import OMAStatements.S_mo_511602

/-
Crux (weight-zero CM evaluation). For every Γ : Subgroup SL2Z, H : ℂ → ℂ,
and τ : UpperHalfPlane, assume that:

* There is N : ℕ with N ≠ 0 and Gamma N ≤ Γ.
* H is meromorphic on {z : ℂ | 0 < z.im} and analytic at (τ : ℂ).
* For every γ : SL2Z in Γ, the weight-zero slash translate of H equals H.
* For every γ : SL2Z, its weight-zero slash translate has a cusp fraction
  as described below.
* H itself has a cusp fraction for which every coefficient of both
  Laurent series is algebraic over ℚ.
* There exist a b c : ℤ with 0 < a and
  (a : ℂ) * (τ : ℂ)^2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0.

Then IsAlgebraic ℚ (H (τ : ℂ)).

A cusp fraction of J is a choice of u v : UpperHalfPlane → ℂ,
a b : ℕ → ℂ and n : ℕ, with J z = (u z / v z)^n for every z,
where u and v have Laurent expansions with coefficients a and b.
For each of the two expansions, there are w : ℚ with 0 < w, m : ℤ,
and Y : ℝ such that, for every z : UpperHalfPlane with Y < z.im,
the sequence indexed by i : ℕ with terms equal to its i-th coefficient
times (qParam w z)^(m + i) sums to the value of u or v at z.

Numerical checks used (j(L z) + 1) / (j(L z) - 2) at z = (τ + t) / L
for six quadratic points τ, 1 ≤ L ≤ 10, and -5 ≤ t ≤ 5. The largest
normalized residual against the known j-values was below 1.4 × 10⁻¹⁶.
-/

open Polynomial
open OMA.S_mo_511602
open Filter UpperHalfPlane FormalMultilinearSeries
open scoped ComplexConjugate Topology BigOperators Manifold ModularForm MatrixGroups Modular

open Function.Periodic (qParam invQParam qParam_ne_zero qParam_right_inv invQParam_tendsto)

noncomputable section

private theorem cm_real_part {τ : UpperHalfPlane} (h : IsCMPoint τ) :
    ∃ t : ℚ, (t : ℝ) = 2 * τ.re := by
  obtain ⟨a, b, c, ha, h⟩ := h
  refine ⟨-(b : ℚ) / a, ?_⟩
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_im] at hi
  have hh : ((a : ℝ) * (2 * τ.re) + (b : ℝ)) * τ.im = 0 := by
    calc
      _ = (a : ℝ) * (τ.re * τ.im + τ.im * τ.re) + (b : ℝ) * τ.im := by ring
      _ = 0 := hi
  have hlin := (mul_eq_zero.mp hh).resolve_right τ.im_pos.ne'
  push_cast
  apply (div_eq_iff haR).2
  linarith

private theorem phase_of_power_ratio {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ≠ 0)
    (h : IsAlgebraic ℚ (z ^ n / (conj z) ^ n)) :
    IsAlgebraic ℚ (z / (‖z‖ : ℂ)) := by
  have hnorm : (‖z‖ : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.sq_norm]
  have hsq : (z / (‖z‖ : ℂ)) ^ 2 = z / conj z := by
    rw [div_pow, hnorm, pow_two, mul_div_mul_left _ _ hz]
  rw [← div_pow, ← hsq, ← pow_mul] at h
  exact isAlgebraic_iff_isIntegral.mpr
    (IsIntegral.of_pow (Nat.mul_pos (by decide) hn) (isAlgebraic_iff_isIntegral.mp h))

private def reflectedValue (t : ℝ) (z : ℂ) : ℂ := (t : ℂ) - conj z

private theorem reflectedValue_im (t : ℝ) (z : ℂ) :
    (reflectedValue t z).im = z.im := by simp [reflectedValue, Complex.sub_im]

private theorem reflectedValue_fixed {t : ℝ} {z : UpperHalfPlane}
    (ht : t = 2 * z.re) : reflectedValue t z = z := by
  apply Complex.ext
  · simp [reflectedValue, Complex.sub_re, ht]
    ring
  · exact reflectedValue_im t z

private theorem analyticAt_reflection {f : ℂ → ℂ} {t : ℝ} {z : ℂ}
    (hf : AnalyticAt ℂ f (reflectedValue t z)) :
    AnalyticAt ℂ (fun x => conj (f (reflectedValue t x))) z := by
  have hsub : AnalyticAt ℂ (fun x : ℂ => (t : ℂ) - x) (conj z) :=
    analyticAt_const.sub analyticAt_id
  have h : AnalyticAt ℂ (fun x : ℂ => f ((t : ℂ) - x)) (conj z) :=
    AnalyticAt.comp hf hsub
  have he : ∀ᶠ x in 𝓝 z, AnalyticAt ℂ (fun x : ℂ => f ((t : ℂ) - x)) (conj x) :=
    Complex.continuous_conj.continuousAt.eventually h.eventually_analyticAt
  apply DifferentiableOn.analyticAt _ he
  intro x hx
  exact (differentiableAt_conj_conj_iff.mpr hx.differentiableAt).differentiableWithinAt

private theorem meromorphicAt_reflection {f : ℂ → ℂ} {t : ℝ} {z : ℂ}
    (hf : MeromorphicAt f (reflectedValue t z)) :
    MeromorphicAt (fun x => conj (f (reflectedValue t x))) z := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, ?_⟩
  have hc := analyticAt_reflection hn
  have hh := (analyticAt_const (v := (-1 : ℂ) ^ n)).fun_mul hc
  refine hh.congr (Eventually.of_forall ?_)
  intro x
  simp only [smul_eq_mul, map_mul, map_pow, reflectedValue, map_sub, Complex.conj_ofReal,
    Complex.conj_conj]
  rw [← mul_assoc, ← mul_pow]
  congr 1
  ring

private def affineReflection (t : ℚ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, t; 0, 1] (by simp)

private theorem affineReflection_smul (t : ℚ) (z : UpperHalfPlane) :
    ↑((affineReflection t).map (Rat.castHom ℝ) • z) = reflectedValue t z := by
  norm_num [UpperHalfPlane.coe_smul, UpperHalfPlane.smulAux', UpperHalfPlane.σ,
    UpperHalfPlane.num, UpperHalfPlane.denom, affineReflection, reflectedValue, Matrix.det_fin_two]
  ring

private theorem slash_affineReflection (t : ℚ) (k : ℤ) (F : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    SlashAction.map k ((affineReflection t).map (Rat.castHom ℝ)) F z =
      conj (F ((affineReflection t).map (Rat.castHom ℝ) • z)) := by
  rw [ModularForm.slash_apply]
  norm_num [UpperHalfPlane.σ, UpperHalfPlane.denom, affineReflection, Matrix.det_fin_two]

private theorem conjGL_slash_invariant {Γ : Subgroup SL2Z} {k : ℤ}
    {F : UpperHalfPlane → ℂ} (hF : ∀ γ ∈ Γ, SlashAction.map k γ F = F)
    (g : GL (Fin 2) ℝ) :
    ∀ γ ∈ CongruenceSubgroup.conjGL Γ g,
      SlashAction.map k γ (SlashAction.map k g F) = SlashAction.map k g F := by
  intro γ hγ
  obtain ⟨y, hy, hy'⟩ := CongruenceSubgroup.mem_conjGL.mp hγ
  have hh : (y : GL (Fin 2) ℝ) * g = g * (γ : GL (Fin 2) ℝ) := by
    calc
      _ = (g * (γ : GL (Fin 2) ℝ) * g⁻¹) * g := by rw [← hy']
      _ = _ := by simp [mul_assoc]
  calc
    _ = SlashAction.map k (g * (γ : GL (Fin 2) ℝ)) F :=
      (SlashAction.slash_mul k g (γ : GL (Fin 2) ℝ) F).symm
    _ = SlashAction.map k ((y : GL (Fin 2) ℝ) * g) F := by rw [hh]
    _ = _ := by rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF y hy]

private theorem rational_triangular_factorization (g : GL (Fin 2) ℚ) :
    ∃ γ : SL2Z, ∃ b : GL (Fin 2) ℚ, b 1 0 = 0 ∧
      g = Matrix.SpecialLinearGroup.mapGL ℚ γ * b := by
  let a : ℚ := g 0 0
  let c : ℚ := g 1 0
  let x : ℤ := a.num * c.den
  let y : ℤ := c.num * a.den
  let d : ℚ := (a.den : ℚ) * c.den
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hx : (x : ℚ) = d * a := by
    dsimp [x, d]
    push_cast
    conv_rhs => rhs; rw [← Rat.num_div_den a]
    have : (a.den : ℚ) ≠ 0 := by positivity
    field_simp
  have hy : (y : ℚ) = d * c := by
    dsimp [y, d]
    push_cast
    conv_rhs => rhs; rw [← Rat.num_div_den c]
    have : (c.den : ℚ) ≠ 0 := by positivity
    field_simp
  have hdet : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have hgcd : 0 < x.gcd y := by
    by_contra! hh
    obtain ⟨h₁, h₂⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hh)
    have ha : a = 0 := by simpa [h₁, hd, eq_comm] using hx
    have hc : c = 0 := by simpa [h₂, hd, eq_comm] using hy
    apply hdet
    rw [Matrix.det_fin_two]
    change a * g 1 1 - g 0 1 * c = 0
    simp [ha, hc]
  obtain ⟨u, v, huv, hxu, hyv⟩ := Int.exists_gcd_one hgcd
  let γ : SL2Z :=
    ⟨!![Int.gcdA u v, Int.gcdB u v; -v, u], by
      have hb := Int.gcd_eq_gcd_ab u v
      rw [huv] at hb
      simpa [Matrix.det_fin_two, mul_comm, sub_eq_add_neg] using hb.symm⟩
  refine ⟨γ⁻¹, Matrix.SpecialLinearGroup.mapGL ℚ γ * g, ?_, by simp⟩
  have hxuQ : (x : ℚ) = (u : ℚ) * (x.gcd y : ℚ) := by exact_mod_cast hxu
  have hyvQ : (y : ℚ) = (v : ℚ) * (x.gcd y : ℚ) := by exact_mod_cast hyv
  have hvu : (- (v : ℚ)) * (d * a) + (u : ℚ) * (d * c) = 0 := by
    rw [← hx, ← hy, hxuQ, hyvQ]
    ring
  have hvu' : d * (-(v : ℚ) * a + (u : ℚ) * c) = 0 := by linear_combination hvu
  have heq := (mul_eq_zero.mp hvu').resolve_left hd
  have h10 : (Matrix.SpecialLinearGroup.mapGL ℚ γ) 1 0 = -(v : ℚ) := by
    change ((-v : ℤ) : ℚ) = _
    norm_cast
  have h11 : (Matrix.SpecialLinearGroup.mapGL ℚ γ) 1 1 = (u : ℚ) := rfl
  simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    h10, h11, a, c] using heq

private def RationalLaurent (F : UpperHalfPlane → ℂ) (a : ℕ → ℂ) : Prop :=
  ∃ (w : ℚ) (m : ℤ) (Y : ℝ), 0 < w ∧
    ∀ z : UpperHalfPlane, Y < z.im →
      HasSum (fun n : ℕ => a n * Function.Periodic.qParam (w : ℝ) (z : ℂ) ^
        (m + (n : ℤ))) (F z)

private theorem rationalLaurent_of_laurent {F : UpperHalfPlane → ℂ} {a : ℕ → ℂ}
    (h : HasLaurentExpansion F a) : RationalLaurent F a := by
  obtain ⟨w, m, Y, hw, h⟩ := h
  refine ⟨w, m, Y, by exact_mod_cast hw, ?_⟩
  simpa using h

private theorem isAlgebraic_conj {z : ℂ} (h : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (conj z) := by
  apply isAlgebraic_iff_isIntegral.mpr
  exact IsIntegral.map_of_comp_eq (RingHom.id ℚ) (starRingEnd ℂ)
    (by ext q; simp) (isAlgebraic_iff_isIntegral.mp h)

private theorem isAlgebraic_qParam_rat (t w : ℚ) :
    IsAlgebraic ℚ (Function.Periodic.qParam (w : ℝ) ((t : ℝ) : ℂ)) := by
  let u := t / w
  have he : Function.Periodic.qParam (w : ℝ) ((t : ℝ) : ℂ) =
      Complex.exp ((u : ℂ) * (2 * Real.pi * Complex.I)) := by
    simp [Function.Periodic.qParam, u, div_eq_mul_inv]
    ring
  rw [he]
  apply isAlgebraic_iff_isIntegral.mpr
  refine IsIntegral.of_pow u.den_pos ?_
  rw [← Complex.exp_nat_mul, ← mul_assoc]
  have hu : (u.den : ℂ) * (u : ℂ) = (u.num : ℂ) := by
    have h := Rat.num_div_den u
    have hd : (u.den : ℚ) ≠ 0 := by positivity
    have hh := (div_eq_iff hd).mp h
    exact_mod_cast (by simpa [mul_comm] using hh.symm : (u.den : ℚ) * u = u.num)
  rw [hu, Complex.exp_int_mul_two_pi_mul_I]
  exact isIntegral_one

private theorem qParam_affine (w s t : ℚ) (z : ℂ) :
    Function.Periodic.qParam (w : ℝ) (((s : ℝ) : ℂ) * z + ((t : ℝ) : ℂ)) =
      Function.Periodic.qParam ((w / s : ℚ) : ℝ) z *
        Function.Periodic.qParam (w : ℝ) ((t : ℝ) : ℂ) := by
  simp only [Function.Periodic.qParam, Rat.cast_div, Complex.ofReal_div]
  rw [← Complex.exp_add]
  congr 1
  rw [div_div_eq_mul_div]
  ring

private theorem conj_qParam_conj (w : ℝ) (z : ℂ) :
    conj (Function.Periodic.qParam w (conj z)) = Function.Periodic.qParam w (-z) := by
  rw [Function.Periodic.qParam, ← Complex.exp_conj, Function.Periodic.qParam]
  congr 1
  simp [div_eq_mul_inv, show conj (2 : ℂ) = 2 from map_ofNat (starRingEnd ℂ) 2]

private theorem rationalLaurent_triangular {F : UpperHalfPlane → ℂ} {a : ℕ → ℂ}
    (ha : RationalLaurent F a) (k : ℤ) (g : GL (Fin 2) ℚ) (hg : g 1 0 = 0) :
    ∃ b : ℕ → ℂ, RationalLaurent (SlashAction.map k (g.map (Rat.castHom ℝ)) F) b ∧
      ((∀ n, IsAlgebraic ℚ (a n)) → ∀ n, IsAlgebraic ℚ (b n)) := by
  obtain ⟨w, m, Y, hw, ha⟩ := ha
  let G := g.map (Rat.castHom ℝ)
  let A : ℚ := g 0 0
  let B : ℚ := g 0 1
  let D : ℚ := g 1 1
  have had : g.val.det = A * D := by simp [Matrix.det_fin_two, A, D, hg]
  have hn : A * D ≠ 0 := had ▸ Matrix.GeneralLinearGroup.det_ne_zero g
  have hd : D ≠ 0 := (mul_ne_zero_iff.mp hn).2
  let s : ℚ := |A / D|
  have hs : 0 < s := abs_pos.mpr (div_ne_zero (mul_ne_zero_iff.mp hn).1 hd)
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let t : ℚ := if 0 < A * D then B / D else -(B / D)
  let C : ℚ := |A * D| ^ (k - 1) * D ^ (-k)
  let e := Function.Periodic.qParam (w : ℝ) ((t : ℝ) : ℂ)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hGdet : G.det.val = ((A * D : ℚ) : ℝ) := by
    change ((Rat.castHom ℝ).mapMatrix g.val).det = _
    rw [← RingHom.map_det, had]
    rfl
  have hden (z : ℂ) : denom G z = ((D : ℝ) : ℂ) := by
    change ((↑(g 1 0) : ℝ) : ℂ) * z + ((D : ℝ) : ℂ) = _
    simp [hg]
  have hmob (z : ℂ) : num G z / denom G z =
      ((((A / D : ℚ) : ℝ) : ℂ) * z + (((B / D : ℚ) : ℝ) : ℂ)) := by
    rw [hden]
    change (((A : ℝ) : ℂ) * z + ((B : ℝ) : ℂ)) / ((D : ℝ) : ℂ) = _
    push_cast
    ring
  have hpos : 0 < G.det.val ↔ 0 < A * D := by rw [hGdet]; exact_mod_cast Iff.rfl
  have hsign : 0 < A / D ↔ 0 < A * D := by
    rw [div_pos_iff, mul_pos_iff]
  have hqim (z : UpperHalfPlane) : (G • z).im = (s : ℝ) * z.im ∧
      σ G (Function.Periodic.qParam (w : ℝ) ↑(G • z)) =
        Function.Periodic.qParam ((w / s : ℚ) : ℝ) (z : ℂ) * e := by
    have hact : (↑(G • z) : ℂ) = σ G (num G z / denom G z) := rfl
    rw [← UpperHalfPlane.coe_im, hact, hmob]
    by_cases hp : 0 < A * D
    · have hsl : s = A / D := abs_of_pos (hsign.mpr hp)
      simp only [σ, hpos, hp, if_true, ContinuousAlgEquiv.refl_apply]
      constructor
      · rw [← hsl]
        simp [Complex.add_im, Complex.mul_im]
      · have ht' : t = B / D := if_pos hp
        rw [← hsl, ← ht', qParam_affine]
    · have hsl : s = -(A / D) := abs_of_nonpos (le_of_not_gt (mt hsign.mp hp))
      have hs' : A / D = -s := by rw [hsl, neg_neg]
      simp only [σ, hpos, hp, if_false, Complex.conjCAE_apply, Complex.star_def,
        Complex.conj_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        mul_zero, add_zero, hs', Rat.cast_neg]
      constructor
      · simp only [UpperHalfPlane.coe_im, Complex.ofReal_neg]
        ring
      · rw [conj_qParam_conj, ← qParam_affine]
        congr 1
        simp [e, t, hp]
        ring
  have hC (z : UpperHalfPlane) :
      (↑|G.det.val| : ℂ) ^ (k - 1) * denom G z ^ (-k) = ((C : ℝ) : ℂ) := by
    rw [hGdet, hden]
    simp [C, Rat.cast_abs]
  refine ⟨fun n => σ G (a n) * e ^ (m + (n : ℤ)) * ((C : ℝ) : ℂ),
    ⟨w / s, m, Y / (s : ℝ), div_pos hw hs, ?_⟩, ?_⟩
  · intro z hz
    have hy : Y < (G • z).im := by
      rw [(hqim z).1]
      simpa [mul_comm] using (div_lt_iff₀ hsR).mp hz
    have hsum := (ha (G • z) hy).map (σ G).toAlgEquiv.toRingEquiv.toAddMonoidHom
      (σ G).continuous
    have hsum' := hsum.mul_right (((C : ℝ) : ℂ))
    change HasSum _ (SlashAction.map k G F z)
    rw [ModularForm.slash_apply, mul_assoc, hC]
    refine hsum'.congr_fun ?_
    intro n
    change _ = σ G (a n * Function.Periodic.qParam (w : ℝ) ↑(G • z) ^
      (m + (n : ℤ))) * ((C : ℝ) : ℂ)
    simp only [map_mul, map_zpow₀,
      (hqim z).2, mul_zpow]
    ring
  · intro halg n
    apply mem_algebraicClosure_iff.mp
    refine mul_mem (mul_mem ?_ (zpow_mem (mem_algebraicClosure_iff.mpr
      (isAlgebraic_qParam_rat t w)) _)) ?_
    · apply mem_algebraicClosure_iff.mpr
      by_cases hp : 0 < G.det.val
      · simpa only [σ, hp, if_true, ContinuousAlgEquiv.refl_apply] using halg n
      · simpa only [σ, hp, if_false, Complex.conjCAE_apply, Complex.star_def] using
          isAlgebraic_conj (halg n)
    · apply mem_algebraicClosure_iff.mpr
      simpa using (isAlgebraic_ratCast ℚ (A := ℂ) C)


private theorem gamma_antitone {m n : ℕ} (h : m ∣ n) :
    CongruenceSubgroup.Gamma n ≤ CongruenceSubgroup.Gamma m := by
  intro γ hγ
  obtain ⟨h00, h01, h10, h11⟩ := CongruenceSubgroup.Gamma_mem.mp hγ
  let g := ZMod.castHom h (ZMod m)
  exact CongruenceSubgroup.Gamma_mem.mpr
    ⟨by simpa only [map_intCast, map_one] using congrArg g h00,
      by simpa only [map_intCast, map_zero] using congrArg g h01,
      by simpa only [map_intCast, map_zero] using congrArg g h10,
      by simpa only [map_intCast, map_one] using congrArg g h11⟩

private theorem congruence_inf {Γ' Γ'' : Subgroup SL2Z}
    (hΓ' : CongruenceSubgroup.IsCongruenceSubgroup Γ')
    (hΓ'' : CongruenceSubgroup.IsCongruenceSubgroup Γ'') :
    CongruenceSubgroup.IsCongruenceSubgroup (Γ' ⊓ Γ'') := by
  obtain ⟨m, hm, hΓ'⟩ := hΓ'
  obtain ⟨n, hn, hΓ''⟩ := hΓ''
  exact ⟨m * n, mul_ne_zero hm hn, le_inf
    ((gamma_antitone (dvd_mul_right m n)).trans hΓ')
    ((gamma_antitone (dvd_mul_left n m)).trans hΓ'')⟩

private theorem rationalLaurent_slash_rat {F : UpperHalfPlane → ℂ} {k : ℤ}
    (h : ∀ γ : SL2Z, ∃ a, HasLaurentExpansion (SlashAction.map k γ F) a)
    (g : GL (Fin 2) ℚ) :
    ∃ a, RationalLaurent (SlashAction.map k (g.map (Rat.castHom ℝ)) F) a := by
  obtain ⟨γ, b, hb, hg⟩ := rational_triangular_factorization g
  obtain ⟨a, ha⟩ := h γ
  obtain ⟨c, hc, _⟩ := rationalLaurent_triangular (rationalLaurent_of_laurent ha) k b hb
  have hg' : g.map (Rat.castHom ℝ) = (γ : GL (Fin 2) ℝ) * b.map (Rat.castHom ℝ) := by
    rw [hg, Matrix.GeneralLinearGroup.map_mul]
    congr 1
    exact Matrix.SpecialLinearGroup.map_mapGL γ
  exact ⟨c, by simpa only [hg', SlashAction.slash_mul, ← ModularForm.SL_slash] using hc⟩

private def CuspFraction (F : UpperHalfPlane → ℂ) (P : ℂ → Prop) : Prop :=
  ∃ (u v : UpperHalfPlane → ℂ) (a b : ℕ → ℂ) (n : ℕ),
    RationalLaurent u a ∧ RationalLaurent v b ∧ (∀ i, P (a i) ∧ P (b i)) ∧
      ∀ z, F z = (u z / v z) ^ n

/-! Convergent series in a common cusp parameter -/

private theorem common_positive_period {u v : ℚ} (hu : 0 < u) (hv : 0 < v) :
    ∃ (w : ℚ) (a b : ℕ), 0 < w ∧ 0 < a ∧ 0 < b ∧
      (a : ℚ) * u = w ∧ (b : ℚ) * v = w := by
  have hu' : 0 < u.num := Rat.num_pos.mpr hu
  have hv' : 0 < v.num := Rat.num_pos.mpr hv
  have huAbs : 0 < u.num.natAbs := Int.natAbs_pos.mpr hu'.ne'
  have hvAbs : 0 < v.num.natAbs := Int.natAbs_pos.mpr hv'.ne'
  refine ⟨(u.num.natAbs : ℚ) * v.num.natAbs,
    v.num.natAbs * u.den, u.num.natAbs * v.den, by positivity,
    Nat.mul_pos hvAbs u.pos, Nat.mul_pos huAbs v.pos, ?_, ?_⟩
  · have huEq : (u.num.natAbs : ℚ) = u.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hu'.le]
    have hden : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
    calc
      _ = (v.num.natAbs : ℚ) * u.den * (u.num / u.den) := by
        rw [Nat.cast_mul, Rat.num_div_den u]
      _ = _ := by rw [huEq]; field_simp <;> ring
  · have hvEq : (v.num.natAbs : ℚ) = v.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hv'.le]
    have hden : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
    calc
      _ = (u.num.natAbs : ℚ) * v.den * (v.num / v.den) := by
        rw [Nat.cast_mul, Rat.num_div_den v]
      _ = _ := by rw [hvEq]; field_simp

private theorem qParam_mul_width {u w : ℝ} {a : ℕ} (hu : 0 < u) (ha : 0 < a)
    (h : (a : ℝ) * u = w) (z : ℂ) : qParam u z = qParam w z ^ a := by
  subst w
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  field_simp
  <;> ring

private theorem eventually_qParam_iff {w : ℝ} (hw : 0 < w) {P : ℂ → Prop} :
    (∀ᶠ z : UpperHalfPlane in atImInfty, P (qParam w (z : ℂ))) ↔
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), P q := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := (atImInfty_mem _).mp h
    have hq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), max 0 A < (invQParam w q).im :=
      (tendsto_comap_iff.mp (invQParam_tendsto hw)).eventually (eventually_gt_atTop (max 0 A))
    filter_upwards [hq, self_mem_nhdsWithin] with q hq hq0
    let z : UpperHalfPlane := ⟨invQParam w q, (le_max_left 0 A).trans_lt hq⟩
    have hz : qParam w (z : ℂ) = q := qParam_right_inv hw.ne' hq0
    rw [← hz]
    exact hA z ((le_max_right 0 A).trans hq.le)
  · intro h
    have ht : Tendsto (fun z : UpperHalfPlane => qParam w (z : ℂ)) atImInfty (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨qParam_tendsto_atImInfty hw, Eventually.of_forall fun z => qParam_ne_zero _⟩
    exact ht.eventually h

private theorem rationalLaurent_germ {f : UpperHalfPlane → ℂ} {a : ℕ → ℂ}
    (h : RationalLaurent f a) :
    ∃ (w : ℚ) (m : ℤ) (g : ℂ → ℂ), 0 < w ∧
      HasFPowerSeriesAt g (ofScalars ℂ a) 0 ∧
      ∀ᶠ z in atImInfty, f z = qParam (w : ℝ) (z : ℂ) ^ m * g (qParam (w : ℝ) (z : ℂ)) := by
  obtain ⟨w, m, Y, hw, hf⟩ := h
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  let g := ofScalarsSum (E := ℂ) a
  have hs (z : UpperHalfPlane) (hz : Y < z.im) :
      let q := qParam (w : ℝ) (z : ℂ)
      HasSum (fun n : ℕ => q ^ n * a n) (q ^ (-m) * f z) := by
    let q := qParam (w : ℝ) (z : ℂ)
    have hq : q ≠ 0 := qParam_ne_zero _
    refine ((hf z hz).mul_left (q ^ (-m))).congr_fun fun n => ?_
    change q ^ n * a n = q ^ (-m) * (a n * q ^ (m + (n : ℤ)))
    rw [zpow_add₀ hq, zpow_natCast, zpow_neg]
    calc
      _ = (q ^ m)⁻¹ * q ^ m * (q ^ n * a n) := by
        rw [inv_mul_cancel₀ (zpow_ne_zero _ hq), one_mul]
      _ = _ := by ring
  refine ⟨w, m, g, hw, ?_, ?_⟩
  · have hY : ∀ᶠ q in 𝓝[≠] (0 : ℂ), max 0 Y < (invQParam (w : ℝ) q).im :=
      ((tendsto_comap_iff.mp (invQParam_tendsto hwR)).eventually (eventually_gt_atTop (max 0 Y)))
    have hZ := eventually_nhdsWithin_iff.mp hY
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hZ] with q hq
    simp only [coeff_ofScalars, smul_eq_mul, zero_add]
    by_cases hq0 : q = 0
    · subst q
      change HasSum (fun n : ℕ => (0 : ℂ) ^ n * a n) (ofScalarsSum (E := ℂ) a 0)
      rw [ofScalarsSum_zero]
      simpa using (hasSum_single (f := fun n : ℕ => (0 : ℂ) ^ n * a n) 0
        (fun i hi => by simp [hi]))
    · have hq' := hq (show q ∈ ({0} : Set ℂ)ᶜ by simpa using hq0)
      let z : UpperHalfPlane := ⟨invQParam (w : ℝ) q, (le_max_left 0 Y).trans_lt hq'⟩
      have hz : qParam (w : ℝ) (z : ℂ) = q := qParam_right_inv hwR.ne' hq0
      have hsum := hs z ((le_max_right 0 Y).trans_lt hq')
      dsimp only at hsum
      rw [hz] at hsum
      have hg : g q = q ^ (-m) * f z := by
        rw [show g q = ∑' n, a n * q ^ n by simp [g, ofScalars_sum_eq, smul_eq_mul]]
        simpa only [mul_comm] using hsum.tsum_eq
      rwa [hg]
  · have hY : ∀ᶠ z in atImInfty, Y < z.im := by
      exact (show Tendsto im atImInfty atTop from tendsto_comap).eventually (eventually_gt_atTop Y)
    filter_upwards [hY] with z hz
    let q := qParam (w : ℝ) (z : ℂ)
    change f z = q ^ m * g q
    have hg : g q = q ^ (-m) * f z := by
      rw [show g q = ∑' n, a n * q ^ n by simp [g, ofScalars_sum_eq, smul_eq_mul]]
      simpa only [mul_comm] using (hs z hz).tsum_eq
    rw [hg, ← mul_assoc, ← zpow_add₀ (qParam_ne_zero _), add_neg_cancel, zpow_zero, one_mul]

private abbrev AlgebraicNumbers := ↥(algebraicClosure ℚ ℂ)

private theorem hasSum_finite_linear_combination {ι : Type*} [Fintype ι]
    {f : ι → ℕ → ℂ} {F : ι → ℂ} (c : ι → ℂ) (h : ∀ i, HasSum (f i) (F i)) :
    HasSum (fun n => ∑ i, c i * f i n) (∑ i, c i * F i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using ((h i).mul_left (c i)).add ih

private theorem hasFPowerSeriesAt_finite_combination {ι : Type*} [Fintype ι]
    {F : ι → ℂ → ℂ} {a : ι → ℕ → ℂ} {c : ι → ℂ}
    (h : ∀ i, HasFPowerSeriesAt (F i) (ofScalars ℂ (a i)) 0) :
    HasFPowerSeriesAt (fun q => ∑ i, c i * F i q)
      (ofScalars ℂ (fun n => ∑ i, c i * a i n)) 0 := by
  have he : ∀ᶠ q in 𝓝 (0 : ℂ), ∀ i, HasSum (fun n => q ^ n * a i n) (F i q) := by
    rw [eventually_all]
    intro i
    simpa only [coeff_ofScalars, smul_eq_mul, zero_add] using hasFPowerSeriesAt_iff.mp (h i)
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [he] with q hq
  simp only [coeff_ofScalars, smul_eq_mul, zero_add, Finset.mul_sum]
  simpa only [mul_left_comm] using hasSum_finite_linear_combination c hq

private theorem arithmetic_relation_of_series {ι : Type*} [Fintype ι]
    {F : ι → ℂ → ℂ} {a : ι → ℕ → AlgebraicNumbers}
    (hF : ∀ i, HasFPowerSeriesAt (F i) (ofScalars ℂ (fun n => (a i n : ℂ))) 0)
    (h : ∃ c : ι → ℂ, (∃ i, c i ≠ 0) ∧
      ∀ᶠ q in 𝓝[≠] (0 : ℂ), (∑ i, c i * F i q) = 0) :
    ∃ c : ι → AlgebraicNumbers, (∃ i, c i ≠ 0) ∧
      ∀ᶠ q in 𝓝 (0 : ℂ), (∑ i, (c i : ℂ) * F i q) = 0 := by
  obtain ⟨c, ⟨j, hj⟩, hz⟩ := h
  have hp := hasFPowerSeriesAt_finite_combination (c := c) hF
  have hzero : (∑ i, c i * F i 0) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      (hp.continuousAt.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hz
  have hz' : (fun q => ∑ i, c i * F i q) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have he := eventually_nhdsWithin_iff.mp hz
    filter_upwards [he] with q hq
    by_cases hq0 : q = 0
    · subst q
      exact hzero
    · exact hq (by simp [hq0])
  have ha : (fun n => ∑ i, c i * (a i n : ℂ)) = 0 :=
    (ofScalars_series_eq_zero (E := ℂ)).mp (hp.eq_zero_of_eventually hz')
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one AlgebraicNumbers hj
  refine ⟨fun i => L (c i), ⟨j, by simp [hL]⟩, ?_⟩
  have hcoeff (n : ℕ) : (∑ i, (L (c i) : ℂ) * (a i n : ℂ)) = 0 := by
    have hh := congrArg (fun b : ℕ → ℂ => L (b n)) ha
    change L (∑ i, c i * (a i n : ℂ)) = L 0 at hh
    simp only [map_sum, map_zero] at hh
    have hlin (i : ι) : L (c i * (a i n : ℂ)) = a i n * L (c i) := by
      simpa [Algebra.smul_def, mul_comm] using L.map_smul (a i n) (c i)
    rw [show (∑ i, (L (c i) : ℂ) * (a i n : ℂ)) =
      (algebraMap AlgebraicNumbers ℂ) (∑ i, a i n * L (c i)) by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]; rfl]
    rw [← Finset.sum_congr rfl (fun i _ => hlin i), hh, map_zero]
  have hfin := hasFPowerSeriesAt_finite_combination (c := fun i => (L (c i) : ℂ)) hF
  rw [hasFPowerSeriesAt_iff] at hfin
  filter_upwards [hfin] with q hq
  have hzsum : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ i, (L (c i) : ℂ) * F i q) := by
    simpa [hcoeff] using hq
  exact hzsum.unique hasSum_zero

private theorem hasFPowerSeriesAt_scalar_mul {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (ofScalars ℂ a) 0)
    (hg : HasFPowerSeriesAt g (ofScalars ℂ b) 0) :
    HasFPowerSeriesAt (fun q => f q * g q)
      (ofScalars ℂ (fun n => ∑ i ∈ Finset.range (n + 1), a i * b (n - i))) 0 := by
  obtain ⟨rf, hrf⟩ := hf
  obtain ⟨rg, hrg⟩ := hg
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hrf.r_pos,
    Metric.eball_mem_nhds (0 : ℂ) hrg.r_pos] with q hqf hqg
  have hfn := (ofScalars ℂ a).summable_norm_apply (hrf.r_le.trans_lt' hqf)
  have hgn := (ofScalars ℂ b).summable_norm_apply (hrg.r_le.trans_lt' hqg)
  have hfs := hrf.hasSum hqf
  have hgs := hrg.hasSum hqg
  simp only [zero_add] at hfs hgs
  simp only [coeff_ofScalars, smul_eq_mul, zero_add, Finset.mul_sum]
  have hprod := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [hfs.tsum_eq, hgs.tsum_eq] at hprod
  refine hprod.congr_fun ?_
  intro n
  apply Finset.sum_congr rfl
  intro i hi
  have hni : i + (n - i) = n := by have := Finset.mem_range.mp hi; omega
  simp only [ofScalars_apply_eq, smul_eq_mul]
  calc
    _ = (q ^ i * q ^ (n - i)) * (a i * b (n - i)) := by rw [← pow_add, hni]
    _ = _ := by ring

private theorem hasFPowerSeriesAt_scalar_comp_pow {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (ofScalars ℂ a) 0) {d : ℕ} (hd : 0 < d) :
    HasFPowerSeriesAt (fun q => f (q ^ d))
      (ofScalars ℂ (Function.extend (fun n : ℕ => d * n) a 0)) 0 := by
  let ι (n : ℕ) := d * n
  have hi : Function.Injective ι := mul_right_injective₀ hd.ne'
  have hq : Tendsto (fun q : ℂ => q ^ d) (𝓝 0) (𝓝 0) := by
    have := (continuous_pow d : Continuous (fun q : ℂ => q ^ d)).continuousAt (x := 0)
    change Tendsto (fun q : ℂ => q ^ d) (𝓝 0) (𝓝 ((0 : ℂ) ^ d)) at this
    simpa [show d ≠ 0 from hd.ne'] using this
  rw [hasFPowerSeriesAt_iff] at hf ⊢
  filter_upwards [hq.eventually hf] with q hs
  simp only [coeff_ofScalars, smul_eq_mul, zero_add, ← pow_mul] at hs
  simp only [coeff_ofScalars, smul_eq_mul, zero_add]
  change HasSum (fun n => q ^ n * Function.extend ι a 0 n) (f (q ^ d))
  refine (hasSum_extend_zero hi).mpr hs |>.congr_fun ?_
  intro n
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    simp [hi.extend_apply, ι]
  · simp [Function.extend_apply' _ _ _ hn]

private def HasScalarSeries (S : Subring ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, (∀ n, a n ∈ S) ∧ HasFPowerSeriesAt f (ofScalars ℂ a) 0

private theorem HasScalarSeries.const (S : Subring ℂ) {c : ℂ} (hc : c ∈ S) :
    HasScalarSeries S (fun _ => c) := by
  let a (n : ℕ) := if n = 0 then c else 0
  refine ⟨a, fun n => by by_cases h : n = 0 <;> simp [a, h, hc], ?_⟩
  rw [hasFPowerSeriesAt_iff]
  filter_upwards with q
  simp only [coeff_ofScalars, smul_eq_mul, zero_add]
  simpa [a] using hasSum_single (f := fun n : ℕ => q ^ n * a n) 0
    (fun n hn => by simp [a, hn])

private theorem HasScalarSeries.id (S : Subring ℂ) : HasScalarSeries S (fun q => q) := by
  let a (n : ℕ) : ℂ := if n = 1 then 1 else 0
  refine ⟨a, fun n => by by_cases h : n = 1 <;> simp [a, h], ?_⟩
  rw [hasFPowerSeriesAt_iff]
  filter_upwards with q
  simp only [coeff_ofScalars, smul_eq_mul, zero_add]
  simpa [a] using hasSum_single (f := fun n : ℕ => q ^ n * a n) 1
    (fun n hn => by simp [a, hn])

private theorem HasScalarSeries.mul {S : Subring ℂ} {f g : ℂ → ℂ}
    (hf : HasScalarSeries S f) (hg : HasScalarSeries S g) :
    HasScalarSeries S (fun q => f q * g q) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  exact ⟨_, fun _ => sum_mem fun n _ => mul_mem (ha n) (hb _),
    hasFPowerSeriesAt_scalar_mul hf hg⟩

private theorem HasScalarSeries.pow {S : Subring ℂ} {f : ℂ → ℂ}
    (hf : HasScalarSeries S f) (n : ℕ) : HasScalarSeries S (fun q => f q ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using HasScalarSeries.const S S.one_mem
  | succ n hn => simpa only [pow_succ] using hn.mul hf

private theorem HasScalarSeries.comp_pow {S : Subring ℂ} {f : ℂ → ℂ}
    (hf : HasScalarSeries S f) {n : ℕ} (hn : 0 < n) :
    HasScalarSeries S (fun q => f (q ^ n)) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨_, ?_, hasFPowerSeriesAt_scalar_comp_pow hf hn⟩
  intro k
  by_cases hk : k ∈ Set.range (fun j : ℕ => n * j)
  · obtain ⟨j, rfl⟩ := hk
    rw [(mul_right_injective₀ hn.ne').extend_apply]
    exact ha _
  · rw [Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact S.zero_mem

private def CuspChart (S : Subring ℂ) (F : UpperHalfPlane → ℂ) (w : ℚ) : Prop :=
  ∃ U V : ℂ → ℂ, HasScalarSeries S U ∧ HasScalarSeries S V ∧
    (∀ᶠ q in 𝓝[≠] (0 : ℂ), V q ≠ 0) ∧
    ∀ᶠ z in atImInfty, F z = U (qParam (w : ℝ) z) / V (qParam (w : ℝ) z)

private theorem analyticAt_of_scalarSeries {S : Subring ℂ} {f : ℂ → ℂ}
    (h : HasScalarSeries S f) : AnalyticAt ℂ f 0 := by
  obtain ⟨a, _, h⟩ := h
  exact h.analyticAt

private theorem cuspFraction_chart {S : Subring ℂ} {F : UpperHalfPlane → ℂ}
    (h : CuspFraction F (fun c => c ∈ S)) :
    ∃ w : ℚ, 0 < w ∧ CuspChart S F w := by
  obtain ⟨u, v, a, b, n, hu, hv, hab, hF⟩ := h
  obtain ⟨wu, mu, U, hwu, hU, hu⟩ := rationalLaurent_germ hu
  obtain ⟨wv, mv, V, hwv, hV, hv⟩ := rationalLaurent_germ hv
  obtain ⟨w, d, e, hw, hd, he, hdw, hew⟩ := common_positive_period hwu hwv
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hwuR : (0 : ℝ) < wu := by exact_mod_cast hwu
  have hwvR : (0 : ℝ) < wv := by exact_mod_cast hwv
  have hdwR : (d : ℝ) * (wu : ℝ) = (w : ℝ) := by exact_mod_cast hdw
  have hewR : (e : ℝ) * (wv : ℝ) = (w : ℝ) := by exact_mod_cast hew
  have hU' : HasScalarSeries S (fun q => U (q ^ d)) :=
    HasScalarSeries.comp_pow ⟨a, fun k => (hab k).1, hU⟩ hd
  have hV' : HasScalarSeries S (fun q => V (q ^ e)) :=
    HasScalarSeries.comp_pow ⟨b, fun k => (hab k).2, hV⟩ he
  simp_rw [qParam_mul_width hwuR hd hdwR, qParam_mul_width hwvR he hewR] at hu hv
  refine ⟨w, hw, ?_⟩
  rcases (analyticAt_of_scalarSeries hV').eventually_eq_zero_or_eventually_ne_zero with
    hzero | hne
  · refine ⟨fun _ => (0 : ℂ) ^ n, fun _ => 1,
      HasScalarSeries.const _ (pow_mem S.zero_mem _), HasScalarSeries.const _ S.one_mem,
      Eventually.of_forall fun _ => one_ne_zero, ?_⟩
    have hvz := (eventually_qParam_iff hwR).mpr (hzero.filter_mono nhdsWithin_le_nhds)
    filter_upwards [hv, hvz] with z hz hz'
    rw [hF, hz, show V (qParam (w : ℝ) (z : ℂ) ^ e) = 0 from hz']
    simp
  · let m : ℤ := (d : ℤ) * mu - (e : ℤ) * mv
    let A (q : ℂ) := (q ^ m.toNat * U (q ^ d)) ^ n
    let B (q : ℂ) := (q ^ (-m).toNat * V (q ^ e)) ^ n
    have hA : HasScalarSeries S A :=
      (((HasScalarSeries.id S).pow _).mul hU').pow _
    have hB : HasScalarSeries S B :=
      (((HasScalarSeries.id S).pow _).mul hV').pow _
    have hnB : ∀ᶠ q in 𝓝[≠] (0 : ℂ), B q ≠ 0 := by
      filter_upwards [hne, self_mem_nhdsWithin] with q hq hq0
      exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hq0) hq)
    refine ⟨A, B, hA, hB, hnB, ?_⟩
    filter_upwards [hu, hv] with z hzu hzv
    let q := qParam (w : ℝ) (z : ℂ)
    have hq : q ≠ 0 := qParam_ne_zero _
    rw [hF, hzu, hzv]
    change ((q ^ d) ^ mu * U (q ^ d) / ((q ^ e) ^ mv * V (q ^ e))) ^ n = A q / B q
    dsimp only [A, B]
    have hpower : (q ^ d) ^ mu / (q ^ e) ^ mv = q ^ m.toNat / q ^ (-m).toNat := by
      calc
        _ = q ^ m := by rw [← zpow_natCast q d, ← zpow_natCast q e,
          ← zpow_mul, ← zpow_mul, ← zpow_sub₀ hq]
        _ = _ := by
          rw [← zpow_natCast q m.toNat, ← zpow_natCast q (-m).toNat, ← zpow_sub₀ hq]
          congr 1
          omega
    rw [← div_pow, mul_div_mul_comm, mul_div_mul_comm, hpower]

private theorem cuspChart_change_width {S : Subring ℂ} {F : UpperHalfPlane → ℂ}
    {u w : ℚ} {d : ℕ} (hu : 0 < u) (hd : 0 < d) (hdu : (d : ℚ) * u = w)
    (h : CuspChart S F u) : CuspChart S F w := by
  obtain ⟨U,V,hU,hV,hne,hF⟩ := h
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hduR : (d : ℝ) * (u : ℝ) = (w : ℝ) := by exact_mod_cast hdu
  have hdq : Tendsto (fun q : ℂ => q ^ d) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa [hd.ne'] using
        ((continuous_pow d : Continuous fun q : ℂ => q ^ d).continuousAt (x := 0)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with q hq using pow_ne_zero d hq
  exact ⟨_, _, hU.comp_pow hd, hV.comp_pow hd, hdq.eventually hne,
    by simpa only [qParam_mul_width huR hd hduR] using hF⟩

private theorem pair_cuspChart {S : Subring ℂ} {F G : UpperHalfPlane → ℂ}
    (hF : ∃ w : ℚ, 0 < w ∧ CuspChart S F w)
    (hG : ∃ w : ℚ, 0 < w ∧ CuspChart S G w) :
    ∃ w : ℚ, 0 < w ∧ CuspChart S F w ∧ CuspChart S G w := by
  obtain ⟨u, hu, hU⟩ := hF
  obtain ⟨v, hv, hV⟩ := hG
  obtain ⟨w, d, e, hw, hd, he, hdw, hew⟩ := common_positive_period hu hv
  exact ⟨w, hw, cuspChart_change_width hu hd hdw hU, cuspChart_change_width hv he hew hV⟩

/-! Möbius transformations and meromorphic normal form -/

private abbrev UHP := UpperHalfPlane.upperHalfPlaneSet

private def mob (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ := num g z / denom g z

private theorem sl_det_pos (g : SL2Z) : 0 < (g : GL (Fin 2) ℝ).det.val := by
  simp [Matrix.SpecialLinearGroup.det_mapGL]

private theorem mob_eq_smul {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : UpperHalfPlane) : mob g z = (↑(g • z) : ℂ) :=
  (coe_smul_of_det_pos hg z).symm

private theorem mob_mem {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    {z : ℂ} (hz : z ∈ UHP) : mob g z ∈ UHP := by
  rw [show mob g z = ↑(g • (⟨z, hz⟩ : UpperHalfPlane)) from mob_eq_smul hg ⟨z, hz⟩]
  exact (g • (⟨z, hz⟩ : UpperHalfPlane)).im_pos

private theorem analyticAt_mob (g : GL (Fin 2) ℝ) {z : ℂ} (hz : z ∈ UHP) :
    AnalyticAt ℂ (mob g) z := by
  apply AnalyticAt.div _ _ (denom_ne_zero g ⟨z, hz⟩)
  · change AnalyticAt ℂ (fun t : ℂ => ((g 0 0 : ℝ) : ℂ) * t + ((g 0 1 : ℝ) : ℂ)) z
    fun_prop
  · change AnalyticAt ℂ (fun t : ℂ => ((g 1 0 : ℝ) : ℂ) * t + ((g 1 1 : ℝ) : ℂ)) z
    fun_prop

private theorem eventually_mem_UHP {z : ℂ} (hz : z ∈ UHP) : ∀ᶠ w in 𝓝 z, w ∈ UHP :=
  isOpen_upperHalfPlaneSet.mem_nhds hz

private theorem mob_tendsto_nhdsNE {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    {z : ℂ} (hz : z ∈ UHP) :
    Tendsto (mob g) (𝓝[≠] z) (𝓝[≠] mob g z) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(analyticAt_mob g hz).continuousAt.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [(eventually_mem_UHP hz).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hwne
  intro h
  have h' : g • (⟨w, hw⟩ : UpperHalfPlane) = g • ⟨z, hz⟩ := by
    apply UpperHalfPlane.ext
    rw [← mob_eq_smul hg, ← mob_eq_smul hg]
    exact h
  exact hwne (congrArg UpperHalfPlane.coe (smul_left_cancel g h'))

private theorem mob_inv_mob {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (hgi : 0 < g⁻¹.det.val) {z : ℂ} (hz : z ∈ UHP) :
    mob g⁻¹ (mob g z) = z := by
  have he : mob g z = ↑(g • (⟨z, hz⟩ : UpperHalfPlane)) := mob_eq_smul hg ⟨z, hz⟩
  rw [he, mob_eq_smul hgi, inv_smul_smul]

private theorem sl_mob_inv_mob (g : SL2Z) {z : ℂ} (hz : z ∈ UHP) :
    mob (↑g⁻¹ : GL (Fin 2) ℝ) (mob (↑g : GL (Fin 2) ℝ) z) = z := by
  simpa only [map_inv] using mob_inv_mob (sl_det_pos g)
    (by simpa only [map_inv] using sl_det_pos g⁻¹) hz

private theorem slash_zero_sl (g : SL2Z) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    SlashAction.map (0 : ℤ) g F z = F (g • z) := by
  rw [ModularForm.SL_slash_apply]
  simp

private theorem mob_invariant {Γ : Subgroup SL2Z} {F : ℂ → ℂ}
    (hinv : ∀ g ∈ Γ, SlashAction.map (0 : ℤ) g (fun z : UpperHalfPlane => F z) =
      (fun z : UpperHalfPlane => F z))
    {g : SL2Z} (hg : g ∈ Γ) {z : ℂ} (hz : z ∈ UHP) :
    F (mob (↑g : GL (Fin 2) ℝ) z) = F z := by
  have he := congrFun (hinv g hg) (⟨z, hz⟩ : UpperHalfPlane)
  rw [slash_zero_sl] at he
  change F (↑((↑g : GL (Fin 2) ℝ) • (⟨z, hz⟩ : UpperHalfPlane))) = F z at he
  rw [← mob_eq_smul (sl_det_pos g)] at he
  exact he

private theorem normalize_analytic {F G : ℂ → ℂ}
    (hF : MeromorphicOn F UHP) {z : ℂ} (hz : z ∈ UHP)
    (hG : AnalyticAt ℂ G z) (he : F =ᶠ[𝓝[≠] z] G) :
    AnalyticAt ℂ (toMeromorphicNFOn F UHP) z := by
  have hNF := meromorphicNFOn_toMeromorphicNFOn F UHP hz
  have hFG := (hNF.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hG.meromorphicNFAt).mp
    ((hF.toMeromorphicNFOn_eq_self_on_nhdsNE hz).trans he)
  exact hG.congr hFG.symm

private theorem normalization_eq_of_analytic {F : ℂ → ℂ}
    (hF : MeromorphicOn F UHP) {z : ℂ} (hz : z ∈ UHP)
    (h : AnalyticAt ℂ F z) : toMeromorphicNFOn F UHP z = F z :=
  ((meromorphicNFOn_toMeromorphicNFOn F UHP hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    h.meromorphicNFAt).mp (hF.toMeromorphicNFOn_eq_self_on_nhdsNE hz) |>.eq_of_nhds

private theorem normalize_invariant {Γ : Subgroup SL2Z} {F : ℂ → ℂ}
    (hF : MeromorphicOn F UHP)
    (hinv : ∀ g ∈ Γ, SlashAction.map (0 : ℤ) g (fun z : UpperHalfPlane => F z) =
      (fun z : UpperHalfPlane => F z)) :
    ∀ g ∈ Γ, SlashAction.map (0 : ℤ) g
      (fun z : UpperHalfPlane => toMeromorphicNFOn F UHP z) =
      (fun z : UpperHalfPlane => toMeromorphicNFOn F UHP z) := by
  intro g hg
  funext z
  rw [slash_zero_sl]
  let f := toMeromorphicNFOn F UHP
  let m := mob (↑g : GL (Fin 2) ℝ)
  have hz : (z : ℂ) ∈ UHP := z.im_pos
  have hnf : MeromorphicNFAt f (z : ℂ) := meromorphicNFOn_toMeromorphicNFOn F UHP hz
  have hcomp : MeromorphicNFAt (f ∘ m) (z : ℂ) := by
    exact (meromorphicNFOn_toMeromorphicNFOn F UHP (mob_mem (sl_det_pos g) hz)).comp_analyticAt
      (analyticAt_mob _ hz)
  have he : f ∘ m =ᶠ[𝓝[≠] (z : ℂ)] f := by
    filter_upwards [(mob_tendsto_nhdsNE (sl_det_pos g) hz).eventually
      (hF.toMeromorphicNFOn_eq_self_on_nhdsNE (mob_mem (sl_det_pos g) hz)),
      hF.toMeromorphicNFOn_eq_self_on_nhdsNE hz,
      (eventually_mem_UHP hz).filter_mono nhdsWithin_le_nhds] with w hw hw' hwu
    exact hw.trans ((mob_invariant hinv hg hwu).trans hw'.symm)
  have h := ((hcomp.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnf).mp he).eq_of_nhds
  change f (↑((↑g : GL (Fin 2) ℝ) • z)) = f z
  rw [← mob_eq_smul (sl_det_pos g)]
  exact h

private theorem analytic_holomorphic {F : ℂ → ℂ} (hF : ∀ z ∈ UHP, AnalyticAt ℂ F z) :
    MDiff (fun z : UpperHalfPlane => F z) := by
  intro z
  exact (hF z z.im_pos).differentiableAt.mdifferentiableAt.comp z
    mdifferentiable_coe.mdifferentiableAt

private theorem fd_subset_compact (Y : ℝ) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ UHP ∧
      ∀ z : UpperHalfPlane, z ∈ ModularGroup.fd → z.im ≤ Y → (z : ℂ) ∈ K := by
  let K := Complex.re ⁻¹' Set.Icc (-1 / 2) (1 / 2) ∩
    Complex.im ⁻¹' Set.Icc (1 / 2) Y
  refine ⟨K, ?_, ?_, ?_⟩
  · have h := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  · intro z hz
    exact lt_of_lt_of_le (by norm_num) hz.2.1
  · intro z hz hy
    have hre : -(1 / 2) ≤ z.re ∧ z.re ≤ 1 / 2 := abs_le.mp hz.2
    refine ⟨⟨?_, hre.2⟩, ⟨?_, hy⟩⟩
    · change (-1 : ℝ) / 2 ≤ z.re
      linarith [hre.1]
    change (1 : ℝ) / 2 ≤ z.im
    have hn := hz.1
    change 1 ≤ z.re * z.re + z.im * z.im at hn
    by_contra! hi
    nlinarith [mul_nonneg (sub_nonneg.mpr hre.2) (show 0 ≤ z.re + 1 / 2 by linarith [hre.1]),
      mul_pos (sub_pos.mpr hi) (add_pos_of_nonneg_of_pos z.im_pos.le (by norm_num : (0 : ℝ) < 1 / 2))]

private theorem finite_nonanalytic_on_compact {H : ℂ → ℂ}
    (hH : MeromorphicOn H UpperHalfPlane.upperHalfPlaneSet)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    (K \ {z | AnalyticAt ℂ H z}).Finite := by
  apply hK.finite_sdiff_of_mem_codiscreteWithin
  exact codiscreteWithin_mono hKU (MeromorphicOn.eventually_codiscreteWithin_analyticAt H hH)

private theorem meromorphic_eq_near_everywhere_or_eventually_ne {H G : ℂ → ℂ} {z : ℂ}
    (h : MeromorphicOn (fun w => H w - G w) UpperHalfPlane.upperHalfPlaneSet)
    (hz : 0 < z.im) :
    (∀ w : ℂ, 0 < w.im → H =ᶠ[𝓝[≠] w] G) ∨ ∀ᶠ w in 𝓝[≠] z, H w ≠ G w := by
  have hp : IsPreconnected UpperHalfPlane.upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isPreconnected
  by_cases ht : meromorphicOrderAt (fun w => H w - G w) z = ⊤
  · left
    intro w hw
    have ht' : meromorphicOrderAt (fun u => H u - G u) w = ⊤ := by
      by_contra hne
      exact (h.meromorphicOrderAt_ne_top_of_isPreconnected hp hw hz hne) ht
    simpa only [EventuallyEq, Pi.zero_apply, sub_eq_zero] using
      (meromorphicOrderAt_eq_top_iff.mp ht')
  · right
    simpa only [sub_ne_zero] using
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h z hz)).mp ht

private theorem weight_zero_eq_zero_of_holomorphic {Γ : Subgroup SL2Z} [Γ.FiniteIndex]
    {F : UpperHalfPlane → ℂ} (hF : MDiff F)
    (hinv : ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ F = F)
    (hcusp : ∀ γ : SL2Z, IsBoundedAtImInfty (SlashAction.map (0 : ℤ) γ F))
    (hzero : Tendsto F atImInfty (𝓝 0)) : F = 0 := by
  let f : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0 := {
    toFun := F
    holo' := hF
    slash_action_eq' := by
      rintro _ ⟨g, hg, rfl⟩
      change SlashAction.map (0 : ℤ) g F = F
      exact hinv g hg
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
      obtain ⟨g, rfl⟩ := hc
      rw [OnePoint.IsBoundedAt.smul_iff, OnePoint.isBoundedAt_infty_iff]
      change IsBoundedAtImInfty (SlashAction.map (0 : ℤ) g F)
      exact hcusp g }
  obtain ⟨c, hc⟩ := f.eq_const_of_weight_zero
  change F = Function.const UpperHalfPlane c at hc
  have hc0 : c = 0 := by
    rw [hc] at hzero
    exact tendsto_nhds_unique tendsto_const_nhds hzero
  rw [hc, hc0]
  rfl

/-! Polynomial relations by imposing finite vanishing conditions -/

private theorem shift_meromorphic_monomial {F G : ℂ → ℂ} {x : ℂ}
    {r s i j K : ℕ} (hF : AnalyticAt ℂ (fun z => (z - x)^r * F z) x)
    (hG : AnalyticAt ℂ (fun z => (z - x)^s * G z) x) (hK : r * i + s * j ≤ K) :
    AnalyticAt ℂ (fun z => (z - x)^K * (F z ^ i * G z ^ j)) x := by
  have hA : AnalyticAt ℂ (fun z => (z - x) ^ (K - (r * i + s * j))) x := by fun_prop
  have he (w : ℂ) : w ^ K = w ^ (K - (r * i + s * j)) * (w ^ (r * i) * w ^ (s * j)) := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hK]
  have hf : (fun z => (z - x)^K * (F z ^ i * G z ^ j)) = fun z =>
      (z - x) ^ (K - (r * i + s * j)) * (((z - x)^r * F z)^i * ((z - x)^s * G z)^j) := by
    funext z
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, he (z - x)]
    ring
  rw [hf]
  exact hA.mul ((hF.pow i).mul (hG.pow j))

private theorem simultaneous_analytic_divisibility
    {I P : Type*} [Fintype I] [Fintype P] (x : P → ℂ) (n : P → ℕ)
    (F : P → I → ℂ → ℂ) (hF : ∀ p i, AnalyticAt ℂ (F p i) (x p))
    (hcard : (∑ p, n p) < Fintype.card I) :
    ∃ c : I → ℂ, (∃ i, c i ≠ 0) ∧ ∀ p, ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G (x p) ∧
      ∀ᶠ z in 𝓝 (x p), (∑ i, c i * F p i z) = (z - x p) ^ n p * G z := by
  let D := Σ p, Fin (n p)
  let v (i : I) (r : D) := iteratedDeriv r.2.val (F r.1 i) (x r.1)
  have hdep : ¬ LinearIndependent ℂ v := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at hle
    simp [D] at hle
    omega
  obtain ⟨c, hc, hne⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, hne, fun p => ?_⟩
  have han (i : I) : AnalyticAt ℂ (fun z => c i * F p i z) (x p) :=
    analyticAt_const.mul (hF p i)
  have hA : AnalyticAt ℂ (fun z => ∑ i, c i * F p i z) (x p) :=
    by
      have he : (fun z => ∑ i, c i * F p i z) = ∑ i, (fun z => c i * F p i z) := by
        funext z
        rw [Finset.sum_apply]
      rw [he]
      exact Finset.analyticAt_sum Finset.univ (fun i _ => han i)
  apply (natCast_le_analyticOrderAt hA).mp
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
  intro k hk
  rw [iteratedDeriv_fun_sum (fun i _ => (han i).contDiffAt)]
  simp_rw [iteratedDeriv_const_mul_field]
  simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
    congrFun hc (⟨p, ⟨k, hk⟩⟩ : D)

private def powerCombination {d : ℕ} (c : Fin d × Fin d → ℂ) (x y : ℂ) : ℂ :=
  ∑ i, c i * (x ^ i.1.val * y ^ i.2.val)

private theorem powerCombination_analytic
    {d : ℕ} (c : Fin d × Fin d → ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => powerCombination c (f w) (g w)) z := by
  unfold powerCombination
  rw [show (fun w => ∑ i, c i * (f w ^ i.1.val * g w ^ i.2.val)) =
      ∑ i : Fin d × Fin d, (fun w => c i * (f w ^ i.1.val * g w ^ i.2.val)) from
      funext fun w => (Finset.sum_apply w Finset.univ
        (fun i : Fin d × Fin d => fun w => c i * (f w ^ i.1.val * g w ^ i.2.val))).symm]
  exact Finset.analyticAt_sum _ fun i _ =>
    analyticAt_const.mul ((hf.pow _).mul (hg.pow _))

private theorem powerCombination_meromorphic
    {d : ℕ} (c : Fin d × Fin d → ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) :
    MeromorphicAt (fun w => powerCombination c (f w) (g w)) z := by
  unfold powerCombination
  rw [show (fun w => ∑ i, c i * (f w ^ i.1.val * g w ^ i.2.val)) =
      ∑ i : Fin d × Fin d, (fun w => c i * (f w ^ i.1.val * g w ^ i.2.val)) from
      funext fun w => (Finset.sum_apply w Finset.univ
        (fun i : Fin d × Fin d => fun w => c i * (f w ^ i.1.val * g w ^ i.2.val))).symm]
  exact MeromorphicAt.sum fun i _ =>
    analyticAt_const.meromorphicAt.fun_mul ((hf.fun_pow _).fun_mul (hg.fun_pow _))

private theorem simultaneous_vanishing {P : Type*} [Fintype P]
    (x : P → ℂ) (f g : P → ℂ → ℂ)
    (hf : ∀ p, MeromorphicAt (f p) (x p))
    (hg : ∀ p, MeromorphicAt (g p) (x p)) :
    ∃ (d : ℕ) (c : Fin d × Fin d → ℂ), (∃ i, c i ≠ 0) ∧
      ∀ p, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (x p) ∧ G (x p) = 0 ∧
        (fun w => powerCombination c (f p w) (g p w)) =ᶠ[𝓝[≠] x p] G := by
  classical
  choose a ha using hf
  choose b hb using hg
  simp only [smul_eq_mul] at ha hb
  let d := (∑ p, (a p + b p + 1)) + 1
  let N (p : P) := (a p + b p) * d
  let F (p : P) (i : Fin d × Fin d) (w : ℂ) :=
    (w - x p) ^ N p * (f p w ^ i.1.val * g p w ^ i.2.val)
  have han (p : P) (i : Fin d × Fin d) : AnalyticAt ℂ (F p i) (x p) := by
    apply shift_meromorphic_monomial (ha p) (hb p)
    calc
      a p * i.1.val + b p * i.2.val ≤ a p * d + b p * d :=
        Nat.add_le_add (Nat.mul_le_mul_left _ i.1.isLt.le) (Nat.mul_le_mul_left _ i.2.isLt.le)
      _ = N p := (Nat.add_mul ..).symm
  have hd : 0 < d := by simp [d]
  have hcard : (∑ p, (N p + 1)) < Fintype.card (Fin d × Fin d) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc
      (∑ p, (N p + 1)) ≤ ∑ p, ((a p + b p + 1) * d) := by
        gcongr with p
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left hd _
      _ = (∑ p, (a p + b p + 1)) * d := (Finset.sum_mul ..).symm
      _ < d * d := Nat.mul_lt_mul_of_pos_right (by simp [d]) hd
  obtain ⟨c, hc, hG⟩ := simultaneous_analytic_divisibility x (fun p => N p + 1) F han hcard
  refine ⟨d, c, hc, fun p => ?_⟩
  obtain ⟨G, hG, he⟩ := hG p
  refine ⟨fun w => (w - x p) * G w, (analyticAt_id.sub analyticAt_const).mul hG,
    by simp, ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwne
  apply mul_left_cancel₀ (pow_ne_zero (N p) (sub_ne_zero.mpr hwne))
  rw [← mul_assoc, ← pow_succ, powerCombination, Finset.mul_sum, ← hw]
  exact Finset.sum_congr rfl fun i _ => by dsimp [F]; ring

private theorem eventually_high (Y : ℝ) : ∀ᶠ z : UpperHalfPlane in atImInfty, Y < z.im :=
  (show Tendsto im atImInfty atTop from tendsto_comap).eventually (eventually_gt_atTop Y)

private theorem eventually_atImInfty_analytic {S : Subring ℂ} {f : ℂ → ℂ} {w : ℚ}
    (hw : 0 < w) (h : CuspChart S (fun z : UpperHalfPlane => f z) w) :
    ∀ᶠ z : UpperHalfPlane in atImInfty, AnalyticAt ℂ f (z : ℂ) := by
  obtain ⟨U, V, hU, hV, hn, he⟩ := h
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hu := analyticAt_of_scalarSeries hU
  have hv := analyticAt_of_scalarSeries hV
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp he
  have hq := qParam_tendsto_atImInfty hwR
  filter_upwards [eventually_high Y, hq.eventually hu.eventually_analyticAt,
    hq.eventually hv.eventually_analyticAt, (eventually_qParam_iff hwR).mpr hn] with z hz hUz hVz hnz
  have hqa : AnalyticAt ℂ (qParam (w : ℝ)) (z : ℂ) := by
    unfold qParam
    fun_prop
  have ha := ((hUz.div hVz hnz).comp hqa)
  refine ha.congr ?_
  have hp : ∀ᶠ t : ℂ in 𝓝 (z : ℂ), Y < t.im ∧ 0 < t.im := by
    exact (continuousAt_const.eventually_lt Complex.continuous_im.continuousAt
      (by exact hz : Y < ((z : ℂ)).im)).and
      (continuousAt_const.eventually_lt Complex.continuous_im.continuousAt
        (show 0 < ((z : ℂ)).im from z.im_pos))
  filter_upwards [hp] with t ht
  exact (hY ⟨t, ht.2⟩ ht.1.le).symm

private theorem cuspChart_model {S : Subring ℂ} {F : UpperHalfPlane → ℂ} {w : ℚ}
    (h : CuspChart S F w) :
    ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧
      ∀ᶠ z in atImInfty, F z = f (qParam (w : ℝ) z) := by
  obtain ⟨U, V, hU, hV, _, he⟩ := h
  exact ⟨fun q => U q / V q, (analyticAt_of_scalarSeries hU).meromorphicAt.fun_div
    (analyticAt_of_scalarSeries hV).meromorphicAt, he⟩

private theorem meromorphic_zero_everywhere {F : ℂ → ℂ}
    (hF : MeromorphicOn F UHP) {z : ℂ} (hz : z ∈ UHP)
    (he : F =ᶠ[𝓝[≠] z] 0) :
    ∀ w ∈ UHP, F =ᶠ[𝓝[≠] w] 0 := by
  have hp : IsPreconnected UHP := (convex_halfSpace_im_gt 0).isPreconnected
  intro w hw
  apply meromorphicOrderAt_eq_top_iff.mp
  by_contra hn
  exact (hF.meromorphicOrderAt_ne_top_of_isPreconnected hp hw hz hn)
    (meromorphicOrderAt_eq_top_iff.mpr he)

private theorem meromorphic_zero_from_cusp {F : ℂ → ℂ}
    (hF : MeromorphicOn F UHP)
    (he : ∀ᶠ z : UpperHalfPlane in atImInfty, F z = 0) :
    ∀ w ∈ UHP, F =ᶠ[𝓝[≠] w] 0 := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp he
  let z : ℂ := (max 0 Y + 1 : ℝ) * Complex.I
  have him : z.im = max 0 Y + 1 := by simp [z, Complex.mul_im]
  have hz : z ∈ UHP := by
    change 0 < z.im
    rw [him]
    linarith [le_max_left 0 Y]
  apply meromorphic_zero_everywhere hF hz
  refine (show F =ᶠ[𝓝 z] 0 from ?_).filter_mono nhdsWithin_le_nhds
  have h : max 0 Y < z.im := by rw [him]; linarith
  filter_upwards [continuousAt_const.eventually_lt Complex.continuous_im.continuousAt h]
    with t ht
  exact hY ⟨t, (le_max_left 0 Y).trans_lt ht⟩ ((le_max_right 0 Y).trans ht.le)

private theorem powerCombination_invariant {Γ : Subgroup SL2Z}
    {d : ℕ} (c : Fin d × Fin d → ℂ) {F G : ℂ → ℂ}
    (hF : ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => F z) =
      (fun z : UpperHalfPlane => F z))
    (hG : ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => G z) =
      (fun z : UpperHalfPlane => G z)) :
    ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ
      (fun z : UpperHalfPlane => powerCombination c (F z) (G z)) =
      (fun z : UpperHalfPlane => powerCombination c (F z) (G z)) := by
  intro γ hγ
  funext z
  rw [slash_zero_sl]
  have heF := congrFun (hF γ hγ) z
  have heG := congrFun (hG γ hγ) z
  rw [slash_zero_sl] at heF heG
  exact congrArg₂ (powerCombination c) heF heG

private theorem analyticAt_transfer_sl {f : ℂ → ℂ} (g : SL2Z) {z : ℂ} (hz : z ∈ UHP)
    (h : AnalyticAt ℂ (f ∘ mob (↑g : GL (Fin 2) ℝ)) z) :
    AnalyticAt ℂ f (mob (↑g : GL (Fin 2) ℝ) z) := by
  have hm := mob_mem (sl_det_pos g) hz
  have he := (sl_mob_inv_mob g hz)
  have ha := (he.symm ▸ h).comp (analyticAt_mob (↑g⁻¹ : GL (Fin 2) ℝ) hm)
  apply ha.congr
  filter_upwards [eventually_mem_UHP hm] with w hw
  change f (mob (↑g : GL (Fin 2) ℝ) (mob (↑g⁻¹ : GL (Fin 2) ℝ) w)) = f w
  rw [show (↑g : GL (Fin 2) ℝ) = (↑(g⁻¹)⁻¹ : GL (Fin 2) ℝ) by simp,
    sl_mob_inv_mob g⁻¹ hw]

private theorem cusp_chart_analytic_sl {S : Subring ℂ} {f : ℂ → ℂ} {w : ℚ} (g : SL2Z)
    (hw : 0 < w) (h : CuspChart S (fun z : UpperHalfPlane => f (g • z : UpperHalfPlane)) w) :
    ∀ᶠ z : UpperHalfPlane in atImInfty, AnalyticAt ℂ f (↑(g • z : UpperHalfPlane)) := by
  have he : (fun z : UpperHalfPlane => f (g • z : UpperHalfPlane)) =
      (fun z : UpperHalfPlane => (f ∘ mob (↑g : GL (Fin 2) ℝ)) z) := by
    funext z
    change f (↑((↑g : GL (Fin 2) ℝ) • z)) = _
    rw [Function.comp_apply, mob_eq_smul (sl_det_pos g)]
  rw [he] at h
  filter_upwards [eventually_atImInfty_analytic hw h] with z hz
  have ha := analyticAt_transfer_sl g z.im_pos hz
  change AnalyticAt ℂ f (↑((↑g : GL (Fin 2) ℝ) • z))
  rwa [← mob_eq_smul (sl_det_pos g)]

private theorem subgroup_left_coset_representatives (Γ : Subgroup SL2Z) [Γ.FiniteIndex] :
    ∃ R : Finset SL2Z, ∀ g : SL2Z, ∃ r : R, ∃ γ ∈ Γ, g = γ * (r : SL2Z) := by
  classical
  letI : Fintype (SL2Z ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex
  let R : Finset SL2Z := (Finset.univ : Finset (SL2Z ⧸ Γ)).image (fun q => q.out⁻¹)
  refine ⟨R, fun g => ?_⟩
  let r : SL2Z := (QuotientGroup.mk g⁻¹ : SL2Z ⧸ Γ).out
  have hr : r⁻¹ ∈ R := Finset.mem_image.mpr ⟨QuotientGroup.mk g⁻¹, Finset.mem_univ _, rfl⟩
  have hre : QuotientGroup.mk r = (QuotientGroup.mk g⁻¹ : SL2Z ⧸ Γ) := Quotient.out_eq _
  have hrg : r⁻¹ * g⁻¹ ∈ Γ := QuotientGroup.eq.mp hre
  exact ⟨⟨r⁻¹, hr⟩, (r⁻¹ * g⁻¹)⁻¹, inv_mem hrg, by simp [mul_assoc]⟩

private theorem analytic_translate_of_invariant {Γ : Subgroup SL2Z} {f : ℂ → ℂ}
    (hinv : ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => f z) =
      (fun z : UpperHalfPlane => f z))
    {γ : SL2Z} (hγ : γ ∈ Γ) (z : UpperHalfPlane) (h : AnalyticAt ℂ f (z : ℂ)) :
    AnalyticAt ℂ f (↑(γ • z : UpperHalfPlane)) := by
  change AnalyticAt ℂ f (↑((↑γ : GL (Fin 2) ℝ) • z))
  rw [← mob_eq_smul (sl_det_pos γ)]
  apply analyticAt_transfer_sl γ z.im_pos
  apply h.congr
  filter_upwards [eventually_mem_UHP z.im_pos] with w hw
  exact (mob_invariant hinv hγ hw).symm

private theorem modular_power_relation {Γ : Subgroup SL2Z} [Γ.FiniteIndex] {F G : ℂ → ℂ}
    (hF : MeromorphicOn F UHP) (hG : MeromorphicOn G UHP)
    (hf : ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => F z) =
      (fun z : UpperHalfPlane => F z))
    (hg : ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => G z) =
      (fun z : UpperHalfPlane => G z))
    (hcF : ∀ γ : SL2Z, ∃ w : ℚ, 0 < w ∧
      CuspChart ⊤ (fun z : UpperHalfPlane => F (γ • z : UpperHalfPlane)) w)
    (hcG : ∀ γ : SL2Z, ∃ w : ℚ, 0 < w ∧
      CuspChart ⊤ (fun z : UpperHalfPlane => G (γ • z : UpperHalfPlane)) w) :
    ∃ (d : ℕ) (c : Fin d × Fin d → ℂ), (∃ i, c i ≠ 0) ∧
      ∀ z ∈ UHP, (fun w => powerCombination c (F w) (G w)) =ᶠ[𝓝[≠] z] 0 := by
  classical
  obtain ⟨R, hR⟩ := subgroup_left_coset_representatives Γ
  choose width hwidth hchartF hchartG using
    fun r : R => pair_cuspChart (hcF r) (hcG r)
  have han (r : R) : ∀ᶠ z : UpperHalfPlane in atImInfty,
      AnalyticAt ℂ F (↑((r : SL2Z) • z)) ∧ AnalyticAt ℂ G (↑((r : SL2Z) • z)) :=
    (cusp_chart_analytic_sl r (hwidth r) (hchartF r)).and
      (cusp_chart_analytic_sl r (hwidth r) (hchartG r))
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (eventually_all.mpr han)
  obtain ⟨K, hK, hKU, hfd⟩ := fd_subset_compact Y
  let L := ⋃ r : R, mob (↑(r : SL2Z) : GL (Fin 2) ℝ) '' K
  have hL : IsCompact L := by
    apply isCompact_iUnion
    intro r
    exact hK.image_of_continuousOn fun z hz => (analyticAt_mob _ (hKU hz)).continuousAt.continuousWithinAt
  have hLU : L ⊆ UHP := by
    intro z hz
    obtain ⟨r, x, hx, rfl⟩ := Set.mem_iUnion.mp hz
    exact mob_mem (sl_det_pos r) (hKU hx)
  let E := L \ {z | AnalyticAt ℂ F z ∧ AnalyticAt ℂ G z}
  have hE : E.Finite := by
    refine ((finite_nonanalytic_on_compact hF hL hLU).union
      (finite_nonanalytic_on_compact hG hL hLU)).subset ?_
    intro z hz
    change z ∈ L ∧ ¬ (AnalyticAt ℂ F z ∧ AnalyticAt ℂ G z) at hz
    rcases not_and_or.mp hz.2 with hfz | hgz
    · exact Or.inl ⟨hz.1, hfz⟩
    · exact Or.inr ⟨hz.1, hgz⟩
  letI : Fintype E := hE.fintype
  choose cf hcf hcfq using fun r => cuspChart_model (hchartF r)
  choose cg hcg hcgq using fun r => cuspChart_model (hchartG r)
  let x : E ⊕ R → ℂ := Sum.elim Subtype.val (fun _ => 0)
  let f : E ⊕ R → ℂ → ℂ := Sum.elim (fun _ => F) cf
  let g : E ⊕ R → ℂ → ℂ := Sum.elim (fun _ => G) cg
  have hmF : ∀ p, MeromorphicAt (f p) (x p) := by
    rintro (p | r)
    · exact hF p (hLU p.property.1)
    · exact hcf r
  have hmG : ∀ p, MeromorphicAt (g p) (x p) := by
    rintro (p | r)
    · exact hG p (hLU p.property.1)
    · exact hcg r
  obtain ⟨d, c, hc, hcancel⟩ := simultaneous_vanishing x f g hmF hmG
  let P (z : ℂ) := powerCombination c (F z) (G z)
  let N := toMeromorphicNFOn P UHP
  have hmP : MeromorphicOn P UHP := fun z hz => powerCombination_meromorphic c (hF z hz) (hG z hz)
  have hp := powerCombination_invariant c hf hg
  have hn := normalize_invariant hmP hp
  have hAn (z : ℂ) (h : AnalyticAt ℂ F z ∧ AnalyticAt ℂ G z) (hz : z ∈ UHP) :
      AnalyticAt ℂ N z :=
    normalize_analytic hmP hz (powerCombination_analytic c h.1 h.2) EventuallyEq.rfl
  have hrAn (r : R) (z : UpperHalfPlane) (hz : z ∈ ModularGroup.fd) :
      AnalyticAt ℂ N (↑((r : SL2Z) • z)) := by
    by_cases hhigh : Y ≤ z.im
    · exact hAn _ (hY z hhigh r) ((r : SL2Z) • z).im_pos
    · let u : UpperHalfPlane := (r : SL2Z) • z
      have huL : (u : ℂ) ∈ L := Set.mem_iUnion.mpr
        ⟨r, z, hfd z hz (le_of_not_ge hhigh), mob_eq_smul (sl_det_pos r) z⟩
      by_cases hue : (u : ℂ) ∈ E
      · obtain ⟨A, ha, _, he⟩ := hcancel (Sum.inl ⟨u, hue⟩)
        exact normalize_analytic hmP u.im_pos ha he
      · apply hAn _ _ u.im_pos
        by_contra h
        exact hue ⟨huL, h⟩
  have hNanalytic (z : ℂ) (hz : z ∈ UHP) : AnalyticAt ℂ N z := by
    let u : UpperHalfPlane := ⟨z, hz⟩
    obtain ⟨δ, hδ⟩ := ModularGroup.exists_smul_mem_fd u
    obtain ⟨r, γ, hγ, hrep⟩ := hR δ⁻¹
    have he : γ • ((r : SL2Z) • (δ • u)) = u := by rw [← mul_smul, ← hrep, inv_smul_smul]
    have h := analytic_translate_of_invariant hn hγ _ (hrAn r _ hδ)
    simpa only [he] using h
  have hrZ (r : R) : Tendsto (fun z : UpperHalfPlane => N ((r : SL2Z) • z : UpperHalfPlane))
      atImInfty (𝓝 0) := by
    obtain ⟨A, hA, hA0, hAeq⟩ := hcancel (Sum.inr r)
    have hwR : (0 : ℝ) < width r := by exact_mod_cast hwidth r
    have hAlim := hA.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hwR)
    rw [hA0] at hAlim
    apply hAlim.congr'
    have he := (eventually_qParam_iff hwR).mpr hAeq
    filter_upwards [hcfq r, hcgq r, han r, he] with z hzf hzg hza hze
    dsimp only [N]
    rw [normalization_eq_of_analytic hmP ((r : SL2Z) • z).im_pos
      (powerCombination_analytic c hza.1 hza.2)]
    change A (qParam (width r : ℝ) z) = powerCombination c (F ((r : SL2Z) • z : UpperHalfPlane))
      (G ((r : SL2Z) • z : UpperHalfPlane))
    rw [hzf, hzg]
    exact hze.symm
  have hZ (γ : SL2Z) : Tendsto (SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => N z))
      atImInfty (𝓝 0) := by
    obtain ⟨r, δ, hδ, hγ⟩ := hR γ
    convert hrZ r using 1
    funext z
    rw [slash_zero_sl, hγ, mul_smul]
    have he := congrFun (hn δ hδ) ((r : SL2Z) • z)
    rw [slash_zero_sl] at he
    exact he
  have hbdd (γ : SL2Z) : IsBoundedAtImInfty
      (SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => N z)) :=
    IsZeroAtImInfty.isBoundedAtImInfty (hZ γ)
  have hZ1 : Tendsto (fun z : UpperHalfPlane => N z) atImInfty (𝓝 0) := by
    simpa using hZ 1
  have he := weight_zero_eq_zero_of_holomorphic (analytic_holomorphic hNanalytic) hn hbdd hZ1
  refine ⟨d, c, hc, fun z hz => ?_⟩
  filter_upwards [(hmP.toMeromorphicNFOn_eq_self_on_nhdsNE hz).symm,
    (eventually_mem_UHP hz).filter_mono nhdsWithin_le_nhds] with w hw hwu
  exact hw.trans (congrFun he ⟨w, hwu⟩)

/-! Descent of the relation to algebraic coefficients -/

private abbrev algebraicSubring : Subring ℂ := (algebraicClosure ℚ ℂ).toSubalgebra.toSubring

private theorem clear_power_denominator {u v : ℂ} (hv : v ≠ 0) {a d : ℕ} (ha : a ≤ d) :
    v ^ d * (u / v) ^ a = u ^ a * v ^ (d - a) := by
  nth_rw 1 [← Nat.sub_add_cancel ha]
  rw [pow_add, mul_assoc, ← mul_pow, mul_div_cancel₀ _ hv, mul_comm]

private theorem arithmetic_power_relation {F G : UpperHalfPlane → ℂ} {d : ℕ}
    {w : ℚ} (hw : 0 < w) (hF : CuspChart algebraicSubring F w)
    (hG : CuspChart algebraicSubring G w)
    (h : ∃ c : Fin d × Fin d → ℂ, (∃ i, c i ≠ 0) ∧
      ∀ᶠ z in atImInfty, powerCombination c (F z) (G z) = 0) :
    ∃ c : Fin d × Fin d → AlgebraicNumbers, (∃ i, c i ≠ 0) ∧
      ∀ᶠ z in atImInfty, powerCombination (fun i => c i) (F z) (G z) = 0 := by
  obtain ⟨U, V, hU, hV, hnV, heF⟩ := hF
  obtain ⟨A, B, hA, hB, hnB, heG⟩ := hG
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  let q (z : UpperHalfPlane) := qParam (w : ℝ) z
  let Q (i : Fin d × Fin d) (t : ℂ) :=
    (U t ^ i.1.val * V t ^ (d - i.1.val)) * (A t ^ i.2.val * B t ^ (d - i.2.val))
  have hQ (i : Fin d × Fin d) : HasScalarSeries algebraicSubring (Q i) :=
    ((hU.pow _).mul (hV.pow _)).mul ((hA.pow _).mul (hB.pow _))
  choose a ha hQa using hQ
  let b (i : Fin d × Fin d) (n : ℕ) : AlgebraicNumbers := ⟨a i n, ha i n⟩
  have hclear (c : Fin d × Fin d → ℂ) (t : ℂ) (hv : V t ≠ 0) (hb : B t ≠ 0) :
      (∑ i, c i * Q i t) = (V t ^ d * B t ^ d) *
        powerCombination c (U t / V t) (A t / B t) := by
    rw [powerCombination, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Q]
    rw [← clear_power_denominator hv i.1.isLt.le, ← clear_power_denominator hb i.2.isLt.le]
    ring
  have hv := (eventually_qParam_iff hwR).mpr hnV
  have hb := (eventually_qParam_iff hwR).mpr hnB
  have hzero : ∃ c : Fin d × Fin d → ℂ, (∃ i, c i ≠ 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), (∑ i, c i * Q i t) = 0 := by
    obtain ⟨c, hc, hz⟩ := h
    refine ⟨c, hc, (eventually_qParam_iff hwR).mp ?_⟩
    filter_upwards [hz, heF, heG, hv, hb] with z hz hzf hzg hzv hzb
    rw [hclear c (q z) hzv hzb, ← hzf, ← hzg, hz, mul_zero]
  obtain ⟨c, hc, hzc⟩ :=
    arithmetic_relation_of_series (a := b) (fun i => hQa i) hzero
  refine ⟨c, hc, ?_⟩
  have he := (qParam_tendsto_atImInfty hwR).eventually hzc
  filter_upwards [he, heF, heG, hv, hb] with z hz hzf hzg hzv hzb
  rw [hclear _ (q z) hzv hzb, ← hzf, ← hzg] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (pow_ne_zero _ hzv) (pow_ne_zero _ hzb))

private theorem algebraic_of_cusp_constant {F : UpperHalfPlane → ℂ}
    {w : ℚ} (hw : 0 < w) (hF : CuspChart algebraicSubring F w)
    {c : ℂ} (hc : ∀ᶠ z in atImInfty, F z = c) : IsAlgebraic ℚ c := by
  obtain ⟨U, V, ⟨a, ha, hU⟩, ⟨b, hb, hV⟩, hnV, heF⟩ := hF
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have he : ∀ᶠ q in 𝓝[≠] (0 : ℂ), U q - c * V q = 0 := by
    apply (eventually_qParam_iff hwR).mp
    filter_upwards [heF, hc, (eventually_qParam_iff hwR).mpr hnV] with z hz hcz hnv
    exact sub_eq_zero.mpr ((div_eq_iff hnv).mp (hz.symm.trans hcz))
  have hp : HasFPowerSeriesAt (fun q => U q - c * V q)
      (ofScalars ℂ (fun n => a n - c * b n)) 0 := by
    rw [hasFPowerSeriesAt_iff] at hU hV ⊢
    filter_upwards [hU, hV] with q hqu hqv
    simp only [coeff_ofScalars, smul_eq_mul, zero_add] at hqu hqv ⊢
    apply (hqu.sub (hqv.mul_left c)).congr_fun
    intro n
    ring
  have hzero0 : U 0 - c * V 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    (hp.continuousAt.mono_left nhdsWithin_le_nhds) tendsto_const_nhds he
  have hzero : (fun q => U q - c * V q) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp he] with q hq
    by_cases h : q = 0
    · simpa [h] using hzero0
    · exact hq h
  have hcoeff := (ofScalars_series_eq_zero (E := ℂ)).mp (hp.eq_zero_of_eventually hzero)
  obtain ⟨n, hn⟩ : ∃ n, b n ≠ 0 := by
    by_contra! hh
    have hvz : ∀ᶠ q in 𝓝 (0 : ℂ), V q = 0 := by
      rw [hasFPowerSeriesAt_iff] at hV
      filter_upwards [hV] with q hq
      exact (show HasSum (fun _ : ℕ => (0 : ℂ)) (V q) by simpa [hh] using hq).unique hasSum_zero
    have hfalse := hnV.and (hvz.filter_mono nhdsWithin_le_nhds)
    exact hfalse.exists.elim fun q hq => hq.1 hq.2
  have hh : c = a n / b n := by
    have h := congrFun hcoeff n
    exact (eq_div_iff hn).mpr (sub_eq_zero.mp h).symm
  rw [hh, ← mem_algebraicClosure_iff]
  exact div_mem (ha n) (hb n)

/-! Rational transformations of cusp expansions -/

private theorem gl_slash_zero_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    SlashAction.map (0 : ℤ) g F z = F (g • z) * ((g.det.val : ℝ) : ℂ) ^ (-1 : ℤ) := by
  rw [ModularForm.slash_apply]
  change 0 < g.val.det at hg
  simp [σ, hg, abs_of_pos hg]

private theorem cuspFraction_comp_triangular (arith : Bool) {F : UpperHalfPlane → ℂ}
    {g : GL (Fin 2) ℚ} (hg : g 1 0 = 0)
    (hpos : 0 < (g.map (Rat.castHom ℝ)).det.val)
    (hF : CuspFraction F (fun c => if arith then IsAlgebraic ℚ c else True)) :
    CuspFraction (fun z => F (g.map (Rat.castHom ℝ) • z))
      (fun c => if arith then IsAlgebraic ℚ c else True) := by
  obtain ⟨u, v, a, b, n, hu, hv, hab, hF⟩ := hF
  obtain ⟨a', ha', ha⟩ := rationalLaurent_triangular hu 0 g hg
  obtain ⟨b', hb', hb⟩ := rationalLaurent_triangular hv 0 g hg
  let G := g.map (Rat.castHom ℝ)
  refine ⟨SlashAction.map (0 : ℤ) G u, SlashAction.map (0 : ℤ) G v, a', b',
    n, ha', hb', ?_, ?_⟩
  · cases arith
    · simp
    · simp only [Bool.true_eq, if_true] at hab ⊢
      exact fun i => ⟨ha (fun j => (hab j).1) i, hb (fun j => (hab j).2) i⟩
  · intro z
    have hc : ((G.det.val : ℝ) : ℂ) ^ (-1 : ℤ) ≠ 0 :=
      zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hpos.ne')
    change F (G • z) = _
    rw [hF, gl_slash_zero_pos hpos, gl_slash_zero_pos hpos, mul_div_mul_right _ _ hc]

private theorem rational_map_det (g : GL (Fin 2) ℚ) :
    (g.map (Rat.castHom ℝ)).det.val = (g.det.val : ℝ) := by
  change ((Rat.castHom ℝ).mapMatrix g.val).det = _
  rw [← RingHom.map_det]
  rfl

private theorem cuspFraction_comp_rat {F : UpperHalfPlane → ℂ}
    (hF : ∀ γ : SL2Z, CuspFraction (fun z => F (γ • z : UpperHalfPlane)) (fun _ => True))
    (g : GL (Fin 2) ℚ) (hpos : 0 < (g.map (Rat.castHom ℝ)).det.val) :
    CuspFraction (fun z => F (g.map (Rat.castHom ℝ) • z)) (fun _ => True) := by
  obtain ⟨γ, b, hb, hgb⟩ := rational_triangular_factorization g
  have he : g.map (Rat.castHom ℝ) = (γ : GL (Fin 2) ℝ) * b.map (Rat.castHom ℝ) := by
    rw [hgb, Matrix.GeneralLinearGroup.map_mul]
    congr 1
    exact Matrix.SpecialLinearGroup.map_mapGL γ
  have hbpos : 0 < (b.map (Rat.castHom ℝ)).det.val := by
    rw [he, map_mul, Units.val_mul, show (γ : GL (Fin 2) ℝ).det.val = 1 by
      simp [Matrix.SpecialLinearGroup.det_mapGL], one_mul] at hpos
    exact hpos
  have h := cuspFraction_comp_triangular false hb hbpos (hF γ)
  rw [he]
  simp_rw [mul_smul]
  exact h

private theorem cuspFraction_rat_sl {F : UpperHalfPlane → ℂ}
    (hF : ∀ γ : SL2Z, CuspFraction (fun z => F (γ • z : UpperHalfPlane)) (fun _ => True))
    (g : GL (Fin 2) ℚ) (hpos : 0 < (g.map (Rat.castHom ℝ)).det.val) (γ : SL2Z) :
    CuspFraction (fun z => F (g.map (Rat.castHom ℝ) • (γ • z : UpperHalfPlane)))
      (fun _ => True) := by
  let gγ := g * Matrix.SpecialLinearGroup.mapGL ℚ γ
  have hmap : gγ.map (Rat.castHom ℝ) = g.map (Rat.castHom ℝ) * (γ : GL (Fin 2) ℝ) := by
    rw [show gγ = g * Matrix.SpecialLinearGroup.mapGL ℚ γ from rfl, Matrix.GeneralLinearGroup.map_mul]
    congr 1
    exact Matrix.SpecialLinearGroup.map_mapGL γ
  have hdet : 0 < (gγ.map (Rat.castHom ℝ)).det.val := by
    rw [hmap, map_mul, Units.val_mul]
    exact mul_pos hpos (sl_det_pos γ)
  have h := cuspFraction_comp_rat hF gγ hdet
  rw [hmap] at h
  simp_rw [mul_smul] at h
  exact h

private theorem composition_invariant {Γ : Subgroup SL2Z} {F : UpperHalfPlane → ℂ}
    (hF : ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ F = F)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    ∀ γ ∈ CongruenceSubgroup.conjGL Γ g,
      SlashAction.map (0 : ℤ) γ (fun z => F (g • z)) = (fun z => F (g • z)) := by
  intro γ hγ
  funext z
  rw [slash_zero_sl]
  have he := congrFun (conjGL_slash_invariant hF g γ hγ) z
  rw [slash_zero_sl, gl_slash_zero_pos hg, gl_slash_zero_pos hg] at he
  exact mul_right_cancel₀ (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg.ne')) he

private theorem triangular_mob {g : GL (Fin 2) ℚ} (h00 : g 0 0 = 1) (h10 : g 1 0 = 0)
    (z : ℂ) :
    mob (g.map (Rat.castHom ℝ)) z =
      (z + (((g 0 1 : ℚ) : ℝ) : ℂ)) / (((g 1 1 : ℚ) : ℝ) : ℂ) := by
  change ((((g 0 0 : ℚ) : ℝ) : ℂ) * z + (((g 0 1 : ℚ) : ℝ) : ℂ)) /
    ((((g 1 0 : ℚ) : ℝ) : ℂ) * z + (((g 1 1 : ℚ) : ℝ) : ℂ)) = _
  simp [h00, h10]

/-! The case of equality with the triangular translate -/

private theorem qParam_add_self (w : ℝ) (hw : 0 < w) (z : ℂ) :
    qParam w (z + (w : ℂ)) = qParam w z := by
  have hn : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  simp only [qParam]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (z + (w : ℂ)) / (w : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * z / (w : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
    field_simp
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem cusp_analytic_pointwise {F : ℂ → ℂ} {w : ℚ}
    (hw : 0 < w) (h : CuspChart algebraicSubring (fun z : UpperHalfPlane => F z) w)
    (hF : MeromorphicOn F UHP) {b d : ℝ} (hd : 1 < d)
    (he : ∀ z ∈ UHP, F =ᶠ[𝓝[≠] z] (fun x => F ((x + (b : ℂ)) / (d : ℂ)))) :
    ∀ τ ∈ UHP, AnalyticAt ℂ F τ → IsAlgebraic ℚ (F τ) := by
  let L (z : ℂ) := (d : ℂ) * z - (b : ℂ)
  have hd0 : 0 < d := by linarith
  have hdn : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
  have hL (z : ℂ) : (L z).im = d * z.im := by simp [L, Complex.sub_im, Complex.mul_im]
  have hi (z : ℂ) : ((L z + (b : ℂ)) / (d : ℂ)) = z := by
    dsimp [L]
    rw [sub_add_cancel, mul_div_cancel_left₀ _ hdn]
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hchart := h
  obtain ⟨U, V, _, _, _, hq⟩ := h
  obtain ⟨Y1, hY1⟩ := (atImInfty_mem _).mp hq
  obtain ⟨Y2, hY2⟩ := (atImInfty_mem _).mp (eventually_atImInfty_analytic hw hchart)
  let Y := max 0 (max Y1 Y2)
  have hy1 : Y1 ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hy2 : Y2 ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
  have hy0 : 0 ≤ Y := le_max_left _ _
  have hAn (z : ℂ) (hz : Y < z.im) : AnalyticAt ℂ F z :=
    hY2 ⟨z, hy0.trans_lt hz⟩ (hy2.trans hz.le)
  have hPeriod (z : ℂ) (hz : Y < z.im) : F (z + ((w : ℝ) : ℂ)) = F z := by
    have hz' : (z + ((w : ℝ) : ℂ)).im = z.im := by simp [Complex.add_im]
    have h₁ := hY1 ⟨z, hy0.trans_lt hz⟩ (hy1.trans hz.le)
    have h₂ := hY1 ⟨z + ((w : ℝ) : ℂ), by rw [hz']; exact hy0.trans_lt hz⟩
      (by rw [← UpperHalfPlane.coe_im, hz']; exact hy1.trans hz.le)
    change F z = U (qParam (w : ℝ) z) / V (qParam (w : ℝ) z) at h₁
    change F (z + ((w : ℝ) : ℂ)) = U (qParam (w : ℝ) (z + ((w : ℝ) : ℂ))) /
      V (qParam (w : ℝ) (z + ((w : ℝ) : ℂ))) at h₂
    rw [qParam_add_self _ hwR] at h₂
    exact h₂.trans h₁.symm
  have hhigh (z : ℂ) (hz : Y < z.im) : Y < (L z).im := by
    rw [hL]
    exact hz.trans (lt_mul_of_one_lt_left (hy0.trans_lt hz) hd)
  have hInvar (z : ℂ) (hz : Y < z.im) : F (L z) = F z := by
    have ha : AnalyticAt ℂ (fun x : ℂ => (x + (b : ℂ)) / (d : ℂ)) (L z) := by
      fun_prop
    have hb := AnalyticAt.comp (hi z ▸ hAn z hz) ha
    have hh := he (L z) (hy0.trans_lt (hhigh z hz))
    have hl := tendsto_nhds_unique_of_eventuallyEq
      ((hAn (L z) (hhigh z hz)).continuousAt.mono_left nhdsWithin_le_nhds)
      (hb.continuousAt.mono_left nhdsWithin_le_nhds) hh
    simpa only [Function.comp_apply, hi] using hl
  let Δ (n : ℕ) : ℝ := (w : ℝ) / d ^ n
  have hΔ (n : ℕ) : 0 < Δ n := div_pos hwR (pow_pos hd0 _)
  have hΔlim : Tendsto Δ atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hd0.le)
      (inv_lt_one_of_one_lt₀ hd)).const_mul (w : ℝ)
    simpa [Δ, inv_pow, div_eq_mul_inv] using h
  have hΔim (z : ℂ) (n : ℕ) : (z + (Δ n : ℂ)).im = z.im := by simp [Complex.add_im]
  have hSmall (n : ℕ) (z : ℂ) (hz : Y < z.im) : F (z + (Δ n : ℂ)) = F z := by
    induction n generalizing z with
    | zero => simpa [Δ] using hPeriod z hz
    | succ n ih =>
      have hdΔ : (d : ℂ) * (Δ (n + 1) : ℂ) = (Δ n : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        dsimp [Δ]
        rw [pow_succ]
        field_simp
      have hLΔ : L (z + (Δ (n + 1) : ℂ)) = L z + (Δ n : ℂ) := by
        dsimp [L]
        rw [mul_add, hdΔ]
        ring
      rw [← hInvar (z + (Δ (n + 1) : ℂ)) (by rwa [hΔim]),
        hLΔ, ih (L z) (hhigh z hz), hInvar z hz]
  let z : ℂ := (Y + 1 : ℝ) * Complex.I
  have hz : Y < z.im := by simp [z, Complex.mul_im]
  let C := F z
  have ht : Tendsto (fun n : ℕ => z + (Δ n : ℂ)) atTop (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have hconst : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
      have hlim := hconst.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hΔlim)
      simpa using hlim
    · intro hn
      have heq := Set.mem_singleton_iff.mp hn
      exact (Complex.ofReal_ne_zero.mpr (hΔ n).ne') (add_left_cancel (heq.trans (add_zero z).symm))
  have hloc : (fun t => F t - C) =ᶠ[𝓝[≠] z] 0 := by
    rcases ((hAn z hz).sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero with hz0 | hzn
    · exact hz0.filter_mono nhdsWithin_le_nhds
    · exfalso
      obtain ⟨n, hn⟩ := (ht.eventually hzn).exists
      exact hn (sub_eq_zero.mpr (hSmall n z hz))
  have hg := meromorphic_zero_everywhere
    (fun t ht => (hF t ht).sub analyticAt_const.meromorphicAt) (hy0.trans_lt hz) hloc
  have hval (t : ℂ) (ht : t ∈ UHP) (ha : AnalyticAt ℂ F t) : F t = C := by
    have he : F =ᶠ[𝓝[≠] t] (fun _ => C) :=
      (hg t ht).mono fun x hx => sub_eq_zero.mp hx
    exact tendsto_nhds_unique_of_eventuallyEq
      (ha.continuousAt.mono_left nhdsWithin_le_nhds) tendsto_const_nhds he
  have hC : IsAlgebraic ℚ C := by
    apply algebraic_of_cusp_constant hw hchart
    filter_upwards [eventually_atImInfty_analytic hw hchart] with t ht
    exact hval t t.im_pos ht
  intro τ hτ hτan
  rw [hval τ hτ hτan]
  exact hC

/-! A rational matrix fixing the CM point -/

private theorem cm_exists_triangular_self_map
    {Γ : Subgroup SL2Z} (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ)
    {τ : UpperHalfPlane} (hCM : IsCMPoint τ) :
    ∃ γ ∈ Γ, ∃ B : GL (Fin 2) ℚ, B 0 0 = 1 ∧ B 1 0 = 0 ∧ 1 < B 1 1 ∧
      ((γ : GL (Fin 2) ℝ) * B.map (Rat.castHom ℝ)) • τ = τ := by
  obtain ⟨N, hN, hΓ⟩ := hΓ
  obtain ⟨a, b, c, ha, h⟩ := hCM
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_im] at hi
  have hh : ((a : ℝ) * (2 * τ.re) + (b : ℝ)) * τ.im = 0 := by
    calc
      _ = (a : ℝ) * (τ.re * τ.im + τ.im * τ.re) + (b : ℝ) * τ.im := by ring
      _ = 0 := hi
  have hlin := (mul_eq_zero.mp hh).resolve_right τ.im_pos.ne'
  have hRe := congrArg Complex.re h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hRe
  have hcR : (c : ℝ) = (a : ℝ) * (τ.re ^ 2 + τ.im ^ 2) := by
    linear_combination hRe - τ.re * hlin
  have hc : 0 < c := by
    have : (0 : ℝ) < c := by rw [hcR]; positivity
    exact_mod_cast this
  let l : ℤ := (b * b + 2) * N
  have hNp : (1 : ℤ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hlb : b * b + 2 ≤ l := by
    dsimp [l]
    nlinarith [mul_nonneg (show 0 ≤ b * b + 2 by nlinarith [sq_nonneg b])
      (sub_nonneg.mpr hNp)]
  have hl : 0 < l := by nlinarith [sq_nonneg b]
  have hac : 1 ≤ a * c := by
    have := mul_pos ha hc
    omega
  have hp : 0 < a * c * l + b := by
    have hlb' : 0 < l + b := by nlinarith [sq_nonneg (2 * b + 1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) hl.le]
  let d : ℤ := 1 + l * (a * c * l + b)
  have hd : 1 < d := by
    dsimp [d]
    linarith [mul_pos hl hp]
  let γ : SL2Z := ⟨!![1, 0; a * l, 1], by simp⟩
  have hγ : γ ∈ CongruenceSubgroup.Gamma N := by
    apply CongruenceSubgroup.Gamma_mem.mpr
    refine ⟨by simp [γ], by simp [γ], ?_, by simp [γ]⟩
    change ((a * l : ℤ) : ZMod N) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨a * (b * b + 2), by dsimp [l]; ring⟩
  let B : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, -(c * l : ℤ); 0, (d : ℚ)] (by
      have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      simpa using hd')
  refine ⟨γ, hΓ hγ, B, rfl, rfl, ?_, ?_⟩
  · change (1 : ℚ) < (d : ℚ)
    exact_mod_cast hd
  · let G := (γ : GL (Fin 2) ℝ) * B.map (Rat.castHom ℝ)
    change G • τ = τ
    have hγR : ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, 0; (↑(a * l) : ℝ), 1] := by
      change (Matrix.SpecialLinearGroup.mapGL ℝ γ).val = _
      rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      ext i j
      change (algebraMap ℤ ℝ) (!![1, 0; a * l, 1] i j) = _
      fin_cases i <;> fin_cases j <;> simp [algebraMap_int_eq]
    have hBR : (B.map (Rat.castHom ℝ)).val = !![1, -(↑(c * l) : ℝ); 0, (d : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B]
    have hG : G.val = !![1, -(↑(c * l) : ℝ); (↑(a * l) : ℝ), (1 + ↑b * ↑l : ℝ)] := by
      rw [show G.val = (γ : GL (Fin 2) ℝ).val * (B.map (Rat.castHom ℝ)).val from rfl,
        hγR, hBR]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, d] <;> ring
    have hGdet : G.det.val = (d : ℝ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hG, Matrix.det_fin_two]
      simp [d]
      ring
    have hGpos : 0 < G.det.val := by rw [hGdet]; exact_mod_cast (by omega : 0 < d)
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hGpos]
    apply (div_eq_iff (denom_ne_zero G τ)).2
    change ((G.val 0 0 : ℂ) * (τ : ℂ) + (G.val 0 1 : ℂ)) =
      (τ : ℂ) * ((G.val 1 0 : ℂ) * (τ : ℂ) + (G.val 1 1 : ℂ))
    rw [hG]
    change ((1 : ℝ) : ℂ) * (τ : ℂ) + ((-(↑(c * l) : ℝ) : ℝ) : ℂ) =
      (τ : ℂ) * (((↑(a * l) : ℝ) : ℂ) * (τ : ℂ) + ((1 + ↑b * ↑l : ℝ) : ℂ))
    push_cast
    linear_combination -(l : ℂ) * h

private def evalBivariate (p : Polynomial (Polynomial AlgebraicNumbers)) (x y : ℂ) : ℂ :=
  p.eval₂ (eval₂RingHom (algebraMap AlgebraicNumbers ℂ) x) y

private theorem bivariate_of_coefficients {d : ℕ} {c : Fin d × Fin d → AlgebraicNumbers}
    (hc : ∃ i, c i ≠ 0) :
    ∃ p : Polynomial (Polynomial AlgebraicNumbers), p ≠ 0 ∧ ∀ x y : ℂ,
      evalBivariate p x y = ∑ i, (c i : ℂ) * x ^ i.1.val * y ^ i.2.val := by
  classical
  let p := ∑ i : Fin d × Fin d, monomial i.2.val (monomial i.1.val (c i))
  obtain ⟨j, hj⟩ := hc
  have hcoeff : (p.coeff j.2.val).coeff j.1.val = c j := by
    simp only [p, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      by_cases h₂ : i.2.val = j.2.val
      · have h₁ : i.1.val ≠ j.1.val := by
          intro hh
          exact hi (Prod.ext (Fin.ext hh) (Fin.ext h₂))
        simp [h₂, coeff_monomial, h₁, Ne.symm h₁]
      · simp [h₂, Ne.symm h₂]
    · simp
  refine ⟨p, fun hp => hj ?_, fun x y => ?_⟩
  · simpa [hp] using hcoeff.symm
  · simp [evalBivariate, p, eval₂_finsetSum, eval₂_monomial]

private theorem continuousAt_evalBivariate
    (p : Polynomial (Polynomial AlgebraicNumbers)) {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) :
    ContinuousAt (fun w => evalBivariate p (f w) (g w)) z := by
  simp only [evalBivariate, eval₂_eq_sum_range]
  have hc (i : ℕ) : ContinuousAt
      (fun w => (eval₂RingHom (algebraMap AlgebraicNumbers ℂ) (f w)) (p.coeff i) * g w ^ i) z :=
    (((p.coeff i).continuous_eval₂ _).continuousAt.comp hf).mul (hg.pow i)
  generalize Finset.range (p.natDegree + 1) = s
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y := (0 : ℂ)))
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    change ContinuousAt
      ((fun w => (eval₂RingHom (algebraMap AlgebraicNumbers ℂ) (f w)) (p.coeff i) * g w ^ i) +
        fun w => ∑ j ∈ t, (eval₂RingHom (algebraMap AlgebraicNumbers ℂ) (f w)) (p.coeff j) * g w ^ j) z
    exact (hc i).add ih

private theorem algebraic_of_bivariate_relation
    {f g : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hfix : f z = g z) (hne : ∀ᶠ w in 𝓝[≠] z, f w ≠ g w)
    (h : ∃ p : Polynomial (Polynomial AlgebraicNumbers), p ≠ 0 ∧
      ∀ᶠ w in 𝓝[≠] z, evalBivariate p (f w) (g w) = 0) :
    IsAlgebraic ℚ (f z) := by
  classical
  let R (n : ℕ) := ∃ p : Polynomial (Polynomial AlgebraicNumbers), p ≠ 0 ∧
    p.natDegree = n ∧ ∀ᶠ w in 𝓝[≠] z, evalBivariate p (f w) (g w) = 0
  have hR : ∃ n, R n := by
    obtain ⟨p, hp, hz⟩ := h
    exact ⟨p.natDegree, p, hp, rfl, hz⟩
  obtain ⟨p, hp, hpdeg, hpz⟩ := Nat.find_spec hR
  have hd : p.eval X ≠ 0 := by
    intro hdiag
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p X from hdiag)
    have hqne : q ≠ 0 := by
      intro hzero
      exact hp (by simp [hq, hzero])
    have hqdeg : q.natDegree < Nat.find hR := by
      rw [← hpdeg, hq, natDegree_mul (X_sub_C_ne_zero _) hqne, natDegree_X_sub_C]
      omega
    apply (Nat.find_min hR hqdeg)
    refine ⟨q, hqne, rfl, ?_⟩
    filter_upwards [hpz, hne] with w hw hfw
    rw [hq, evalBivariate, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at hw
    have hyx : g w - f w ≠ 0 := sub_ne_zero.mpr hfw.symm
    exact (mul_eq_zero.mp hw).resolve_left (by simpa using hyx)
  have hz : evalBivariate p (f z) (g z) = 0 := by
    have hc := continuousAt_evalBivariate p hf hg
    exact tendsto_nhds_unique_of_eventuallyEq
      (hc.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hpz
  apply isAlgebraic_iff_isIntegral.mpr
  letI : Algebra.IsIntegral ℚ AlgebraicNumbers :=
    IsIntegralClosure.isIntegral_algebra ℚ (A := algebraicClosure ℚ ℂ) ℂ
  refine isIntegral_trans (A := AlgebraicNumbers) (f z) (isAlgebraic_iff_isIntegral.mp ?_)
  refine ⟨p.eval X, hd, ?_⟩
  rw [evalBivariate, ← hfix] at hz
  rw [aeval_def]
  let e := eval₂RingHom (algebraMap AlgebraicNumbers ℂ) (f z)
  have he : e X = f z := eval₂_X _ _
  calc
    _ = e (p.eval X) := rfl
    _ = p.eval₂ e (e X) := (eval₂_hom e X).symm
    _ = 0 := by rwa [he]

private theorem cuspFraction_mono {F : UpperHalfPlane → ℂ} {P Q : ℂ → Prop}
    (h : ∀ c, P c → Q c) (hF : CuspFraction F P) : CuspFraction F Q := by
  obtain ⟨u, v, a, b, n, hu, hv, hab, he⟩ := hF
  exact ⟨u, v, a, b, n, hu, hv, fun i => ⟨h _ (hab i).1, h _ (hab i).2⟩, he⟩

private theorem weight_zero_cm
    (Γ : Subgroup SL2Z) (H : ℂ → ℂ) (τ : UpperHalfPlane)
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ)
    (hH : MeromorphicOn H UpperHalfPlane.upperHalfPlaneSet)
    (hτ : AnalyticAt ℂ H (τ : ℂ))
    (hinv : ∀ γ ∈ Γ, SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => H z) =
      (fun z : UpperHalfPlane => H z))
    (hcusp : ∀ γ : SL2Z, CuspFraction
      (SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => H z)) (fun _ => True))
    (hinfty : CuspFraction (fun z : UpperHalfPlane => H z) (IsAlgebraic ℚ))
    (hCM : IsCMPoint τ) : IsAlgebraic ℚ (H (τ : ℂ)) := by
  obtain ⟨γ, hγ, B, h00, h10, h11, hfix⟩ := cm_exists_triangular_self_map hΓ hCM
  let b := B.map (Rat.castHom ℝ)
  have hdet : 0 < b.det.val := by
    change 0 < (B.map (Rat.castHom ℝ)).det.val
    rw [rational_map_det, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h10]
    simpa using (show (0 : ℝ) < (B 1 1 : ℝ) from by exact_mod_cast (zero_lt_one.trans h11))
  let G : ℂ → ℂ := H ∘ mob b
  have hG : MeromorphicOn G UHP := fun z hz =>
    (hH _ (mob_mem hdet hz)).comp_analyticAt (analyticAt_mob b hz)
  have hfix' : γ • (b • τ) = τ := by
    change (γ : GL (Fin 2) ℝ) • (b • τ) = τ
    rw [← mul_smul]
    exact hfix
  have hBτ : b • τ = γ⁻¹ • τ := by
    calc
      _ = γ⁻¹ • (γ • (b • τ)) := (inv_smul_smul γ (b • τ)).symm
      _ = _ := congrArg (fun z : UpperHalfPlane => γ⁻¹ • z) hfix'
  have hGτ : AnalyticAt ℂ G (τ : ℂ) := by
    apply AnalyticAt.comp _ (analyticAt_mob b τ.im_pos)
    rw [mob_eq_smul hdet, hBτ]
    exact analytic_translate_of_invariant hinv (inv_mem hγ) τ hτ
  have heτ : H (τ : ℂ) = G (τ : ℂ) := by
    have h := congrFun (hinv γ hγ) (b • τ)
    rw [slash_zero_sl, hfix'] at h
    change H (τ : ℂ) = H (mob b (τ : ℂ))
    rwa [mob_eq_smul hdet]
  have hcf (δ : SL2Z) :
      CuspFraction (fun z : UpperHalfPlane => H (δ • z : UpperHalfPlane)) (fun _ => True) := by
    have h := hcusp δ
    rwa [show SlashAction.map (0 : ℤ) δ (fun z : UpperHalfPlane => H z) =
      (fun z : UpperHalfPlane => H (δ • z : UpperHalfPlane)) from funext (slash_zero_sl δ _)] at h
  have hcg (δ : SL2Z) :
      CuspFraction (fun z : UpperHalfPlane => G (δ • z : UpperHalfPlane)) (fun _ => True) := by
    have h := cuspFraction_rat_sl (F := fun z : UpperHalfPlane => H z) hcf B hdet δ
    have he : (fun z : UpperHalfPlane => G (δ • z : UpperHalfPlane)) =
        (fun z : UpperHalfPlane => H (b • (δ • z : UpperHalfPlane) : UpperHalfPlane)) := by
      funext z
      change H (mob b (↑(δ • z : UpperHalfPlane))) = _
      rw [mob_eq_smul hdet]
    rw [he]
    exact h
  have caH : ∃ w : ℚ, 0 < w ∧ CuspChart algebraicSubring (fun z : UpperHalfPlane => H z) w := by
    apply cuspFraction_chart
    exact cuspFraction_mono (fun c hc => mem_algebraicClosure_iff.mpr hc) hinfty
  rcases meromorphic_eq_near_everywhere_or_eventually_ne (hH.sub hG) τ.im_pos with he | hne
  · obtain ⟨w, hw, hc⟩ := caH
    apply cusp_analytic_pointwise hw hc hH (b := (B 0 1 : ℝ)) (d := (B 1 1 : ℝ))
      (by exact_mod_cast h11) _ (τ : ℂ) τ.im_pos hτ
    intro z hz
    simpa only [G, Function.comp_def, b, triangular_mob h00 h10] using he z hz
  · let Δ := Γ ⊓ CongruenceSubgroup.conjGL Γ b
    have hΔ : CongruenceSubgroup.IsCongruenceSubgroup Δ :=
      congruence_inf hΓ (hΓ.conjGL B)
    letI : Δ.FiniteIndex := hΔ.finiteIndex
    have hfΔ (δ : SL2Z) (hδ : δ ∈ Δ) :
        SlashAction.map (0 : ℤ) δ (fun z : UpperHalfPlane => H z) =
          (fun z : UpperHalfPlane => H z) := hinv δ hδ.1
    have hgΔ (δ : SL2Z) (hδ : δ ∈ Δ) :
        SlashAction.map (0 : ℤ) δ (fun z : UpperHalfPlane => G z) =
          (fun z : UpperHalfPlane => G z) := by
      have e : (fun z : UpperHalfPlane => G z) = fun z : UpperHalfPlane => H (b • z : UpperHalfPlane) := by
        funext z
        exact congrArg H (mob_eq_smul hdet z)
      rw [e]
      exact composition_invariant hinv hdet δ hδ.2
    have caG : ∃ w : ℚ, 0 < w ∧ CuspChart algebraicSubring (fun z : UpperHalfPlane => G z) w := by
      have h := cuspFraction_comp_triangular true h10 hdet hinfty
      apply cuspFraction_chart
      have e : (fun z : UpperHalfPlane => G z) = fun z : UpperHalfPlane => H (b • z : UpperHalfPlane) := by
        funext z
        exact congrArg H (mob_eq_smul hdet z)
      rw [e]
      exact cuspFraction_mono (fun c hc => mem_algebraicClosure_iff.mpr hc) h
    obtain ⟨w, hw, chH, chG⟩ := pair_cuspChart caH caG
    have wholeH (δ : SL2Z) : ∃ u : ℚ, 0 < u ∧ CuspChart ⊤
        (fun z : UpperHalfPlane => H (δ • z : UpperHalfPlane)) u :=
      cuspFraction_chart (cuspFraction_mono (fun _ _ => Subring.mem_top _) (hcf δ))
    have wholeG (δ : SL2Z) : ∃ u : ℚ, 0 < u ∧ CuspChart ⊤
        (fun z : UpperHalfPlane => G (δ • z : UpperHalfPlane)) u :=
      cuspFraction_chart (cuspFraction_mono (fun _ _ => Subring.mem_top _) (hcg δ))
    obtain ⟨d, c, hc, hrel⟩ := modular_power_relation hH hG hfΔ hgΔ wholeH wholeG
    have hrelInf : ∀ᶠ z : UpperHalfPlane in atImInfty, powerCombination c (H z) (G z) = 0 := by
      filter_upwards [eventually_atImInfty_analytic hw chH, eventually_atImInfty_analytic hw chG]
        with z hz hz'
      exact tendsto_nhds_unique_of_eventuallyEq
        ((powerCombination_analytic c hz hz').continuousAt.mono_left nhdsWithin_le_nhds)
        tendsto_const_nhds (hrel z z.im_pos)
    obtain ⟨a, ha, haInf⟩ := arithmetic_power_relation hw chH chG ⟨c, hc, hrelInf⟩
    have haMer : MeromorphicOn (fun z => powerCombination (fun i => a i) (H z) (G z)) UHP :=
      fun z hz => powerCombination_meromorphic _ (hH z hz) (hG z hz)
    have haτ := meromorphic_zero_from_cusp haMer haInf τ τ.im_pos
    obtain ⟨p, hp, hpval⟩ := bivariate_of_coefficients ha
    apply algebraic_of_bivariate_relation hτ.continuousAt hGτ.continuousAt heτ hne
    refine ⟨p, hp, ?_⟩
    filter_upwards [haτ] with z hz
    rw [hpval]
    simpa only [powerCombination, mul_assoc, Pi.zero_apply] using hz

theorem OMA.solution : type_of% @OMA.S_mo_511602.main := by
  intro Γ k f τ hΓ hf hq hCM hval
  obtain ⟨hmer, r, hr, hinv, hcusp⟩ := hf
  obtain ⟨a, ha, halg⟩ := hq
  obtain ⟨t, ht⟩ := cm_real_part hCM
  let g := affineReflection t
  let G := g.map (Rat.castHom ℝ)
  let Γ' := Γ ⊓ CongruenceSubgroup.conjGL Γ G
  let N := 2 * r
  let K := k * (r : ℤ)
  let F : UpperHalfPlane → ℂ := fun z => f z ^ N
  let V : UpperHalfPlane → ℂ := SlashAction.map K G F
  let H : ℂ → ℂ := fun z => f z ^ N / (conj (f (reflectedValue t z))) ^ N
  have hΓ' : CongruenceSubgroup.IsCongruenceSubgroup Γ' :=
    congruence_inf hΓ (hΓ.conjGL g)
  have hV (z : UpperHalfPlane) : V z = (conj (f (reflectedValue t z))) ^ N := by
    rw [show V z = SlashAction.map K G F z from rfl, slash_affineReflection]
    simp only [F, affineReflection_smul, map_pow]
  have hH : (fun z : UpperHalfPlane => H z) = F / V := by
    funext z
    rw [Pi.div_apply, hV]
  have hHmer : MeromorphicOn H UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have hz' : reflectedValue t z ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (reflectedValue t z).im
      rwa [reflectedValue_im]
    exact ((hmer hz).meromorphicAt.fun_pow N).fun_div
      ((meromorphicAt_reflection (hmer hz').meromorphicAt).fun_pow N)
  have hfix : reflectedValue t τ = τ := reflectedValue_fixed ht
  have hfan : AnalyticAt ℂ f (τ : ℂ) := by
    rcases meromorphicNFAt_iff_analyticAt_or.mp (hmer τ.im_pos) with han | hpol
    · exact han
    · exact (hval hpol.2.2).elim
  have hreflect : AnalyticAt ℂ (fun z => conj (f (reflectedValue t z))) (τ : ℂ) :=
    analyticAt_reflection (hfix.symm ▸ hfan)
  have hHan : AnalyticAt ℂ H (τ : ℂ) := by
    refine (hfan.pow N).div (hreflect.pow N) (pow_ne_zero _ ?_)
    rw [hfix]
    simpa using hval
  have hsl (γ : SL2Z) :
      SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => H z) =
        SlashAction.map K γ F / SlashAction.map K γ V := by
    rw [hH]
    simpa only [sub_self] using ModularForm.div_slash_SL2 K K γ F V
  have hInvH : ∀ γ ∈ Γ', SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => H z) =
      (fun z : UpperHalfPlane => H z) := by
    intro γ hγ
    rw [hsl, hH, hinv γ hγ.1, conjGL_slash_invariant hinv G γ hγ.2]
  have hCuspH : ∀ γ : SL2Z, CuspFraction
      (SlashAction.map (0 : ℤ) γ (fun z : UpperHalfPlane => H z)) (fun _ => True) := by
    intro γ
    obtain ⟨b, hb⟩ := hcusp γ
    let gγ := g * Matrix.SpecialLinearGroup.mapGL ℚ γ
    obtain ⟨c, hc⟩ := rationalLaurent_slash_rat hcusp gγ
    have hGγ : gγ.map (Rat.castHom ℝ) = G * (γ : GL (Fin 2) ℝ) := by
      rw [show gγ = g * Matrix.SpecialLinearGroup.mapGL ℚ γ from rfl,
        Matrix.GeneralLinearGroup.map_mul]
      congr 1
      exact Matrix.SpecialLinearGroup.map_mapGL γ
    rw [hGγ, SlashAction.slash_mul, ← ModularForm.SL_slash] at hc
    exact ⟨_, _, b, c, 1, rationalLaurent_of_laurent hb, hc,
      fun _ => ⟨trivial, trivial⟩, fun z => by rw [hsl, pow_one, Pi.div_apply]⟩
  have hInfH : CuspFraction (fun z : UpperHalfPlane => H z) (IsAlgebraic ℚ) := by
    have hg : g 1 0 = 0 := rfl
    obtain ⟨c, hc, hcalg⟩ :=
      rationalLaurent_triangular (rationalLaurent_of_laurent ha) 0 g hg
    refine ⟨_, _, a, c, N, rationalLaurent_of_laurent ha, hc,
      fun n => ⟨halg n, hcalg halg n⟩, ?_⟩
    intro z
    rw [slash_affineReflection, affineReflection_smul, div_pow]
  have hAlg := weight_zero_cm Γ' H τ hΓ' hHmer hHan hInvH hCuspH hInfH hCM
  have hN : 0 < N := Nat.mul_pos (by decide) hr
  apply phase_of_power_ratio hN hval
  simpa only [H, hfix] using hAlg
