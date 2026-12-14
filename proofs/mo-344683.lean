import OMAStatements.S_mo_344683

/-
Crux. For every universe u, every H : Type u with a normed additive
commutative group structure, a complex inner product and completeness,
every M : VonNeumannAlgebra H, every s : TracialStandardForm M and every
x : M.toStarSubalgebra, let Φₓ : M.toStarSubalgebra →L[ℂ] ℂ be the
operator-norm bounded functional defined for every y : M.toStarSubalgebra
by Φₓ y = vectorFunctional s.Ω (↑y * ↑x).
Then ‖Φₓ‖ = (vectorFunctional s.Ω (CFC.abs ↑x)).re.
-/

open OMA.S_mo_344683
open scoped ComplexConjugate

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev Op (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

private theorem mem_of_commutes {M : VonNeumannAlgebra H} {x : Op H}
    (h : ∀ y ∈ M.commutant, Commute x y) : x ∈ M := by
  rw [← M.commutant_commutant]
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy => (h y hy).symm.eq

private theorem commutes_of_mem {M : VonNeumannAlgebra H} {x y : Op H}
    (hx : x ∈ M) (hy : y ∈ M.commutant) : Commute x y :=
  VonNeumannAlgebra.mem_commutant_iff.mp hy x hx

private theorem abs_mem {M : VonNeumannAlgebra H} {x : Op H} (hx : x ∈ M) :
    CFC.abs x ∈ M :=
  mem_of_commutes fun y hy =>
    (commutes_of_mem hx hy).cfcAbs_left (commutes_of_mem hx (star_mem hy))

private theorem sqrt_mem {M : VonNeumannAlgebra H} {x : Op H} (hx : x ∈ M) :
    CFC.sqrt x ∈ M :=
  mem_of_commutes fun y hy => (commutes_of_mem hx hy).cfcₙ_nnreal _

-- Regularize the polar factor by inverting |x| + ε inside M.
private theorem reg_polar {M : VonNeumannAlgebra H} {x : Op H} (hx : x ∈ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ M, ∃ q : Op H, ‖v‖ ≤ 1 ∧ ‖q‖ ≤ 1 ∧
      v * (CFC.abs x + ε • 1) = x ∧ star v * x + ε • q = CFC.abs x := by
  let a := CFC.abs x
  have ha : 0 ≤ a := CFC.abs_nonneg x
  have ha' := IsSelfAdjoint.of_nonneg ha
  have ham : a ∈ M := abs_mem hx
  let f : ℝ → ℝ := fun t => ε + t
  have hf : ContinuousOn f (spectrum ℝ a) := (continuous_const.add continuous_id).continuousOn
  have hfpos (t : ℝ) (ht : t ∈ spectrum ℝ a) : 0 < f t :=
    add_pos_of_pos_of_nonneg hε (spectrum_nonneg_of_nonneg ha ht)
  let w := cfcUnits f a (fun t ht => (hfpos t ht).ne') hf ha'
  let b : Op H := ↑w⁻¹
  have hb : b = cfc (fun t => (f t)⁻¹) a := rfl
  have hbm : b ∈ M := by
    rw [hb]
    exact mem_of_commutes fun y hy => (commutes_of_mem ham hy).cfc_real _
  have hbs : star b = b := hb ▸ cfc_predicate (fun t => (f t)⁻¹) a
  have hw : (w : Op H) = a + ε • 1 := by
    change cfc (fun t : ℝ => ε + t) a = _
    rw [cfc_const_add ε (fun t : ℝ => t) a continuousOn_id ha',
      cfc_id' ℝ a ha', Algebra.algebraMap_eq_smul_one, add_comm]
  have hbw : b * (a + ε • 1) = 1 := by rw [← hw]; exact w.inv_val
  have hba : b * a = a * b := by
    rw [hb]
    exact ((Commute.refl a).cfc_real (fun t => (f t)⁻¹)).eq
  have hqn : ‖b * a‖ ≤ 1 := by
    have hfi : ContinuousOn (fun t => (f t)⁻¹) (spectrum ℝ a) :=
      hf.inv₀ fun t ht => (hfpos t ht).ne'
    have heq : cfc (fun t => (f t)⁻¹ * t) a = b * a := by
      rw [cfc_mul (fun t => (f t)⁻¹) (fun t => t) a hfi continuousOn_id,
        cfc_id' ℝ a ha', ← hb]
    rw [← heq]
    apply norm_cfc_le zero_le_one
    intro t ht
    have ht0 := spectrum_nonneg_of_nonneg ha ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hfpos t ht).le) ht0),
      mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (hfpos t ht)).mpr (by dsimp [f]; linarith)
  have hvn : ‖x * b‖ ≤ 1 := by
    have heq : star (x * b) * (x * b) = star (a * b) * (a * b) := by
      calc
        _ = star b * (star x * x) * b := by simp only [star_mul, mul_assoc]
        _ = _ := by
          rw [← CFC.abs_mul_abs x, star_mul, ha'.star_eq]
          change star b * (a * a) * b = (star b * a) * (a * b)
          simp only [mul_assoc]
    rw [← hba] at heq
    have hs : ‖x * b‖ ^ 2 = ‖b * a‖ ^ 2 := by
      simpa only [CStarRing.norm_star_mul_self, pow_two] using congrArg norm heq
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs).le.trans hqn
  refine ⟨x * b, mul_mem hx hbm, b * a, hvn, hqn, ?_, ?_⟩
  · rw [mul_assoc, hbw, mul_one]
  · calc
      star (x * b) * x + ε • (b * a) = (b * (a + ε • 1)) * a := by
        rw [star_mul, hbs, mul_assoc, ← CFC.abs_mul_abs x]
        simp only [show CFC.abs x = a from rfl, mul_add, add_mul, mul_smul_comm,
          smul_mul_assoc, mul_one, mul_assoc]
      _ = a := by rw [hbw, one_mul]

private noncomputable def traceLinear (Ω : H) : Op H →ₗ[ℂ] ℂ where
  toFun := vectorFunctional Ω
  map_add' x y := by simp [vectorFunctional, inner_add_right]
  map_smul' c x := by simp [vectorFunctional, inner_smul_right]

private theorem traceLinear_apply (Ω : H) (x : Op H) :
    traceLinear Ω x = vectorFunctional Ω x := rfl

private theorem norm_traceLinear_le {Ω : H} (hΩ : ‖Ω‖ = 1) (x : Op H) :
    ‖traceLinear Ω x‖ ≤ ‖x‖ := by
  calc
    ‖traceLinear Ω x‖ = ‖inner ℂ Ω (x Ω)‖ := rfl
    _ ≤ ‖Ω‖ * ‖x Ω‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ := by simpa only [hΩ, one_mul, mul_one] using x.le_opNorm Ω

private theorem traceLinear_one {Ω : H} (hΩ : ‖Ω‖ = 1) :
    traceLinear Ω 1 = 1 := by
  change inner ℂ Ω Ω = 1
  simp [inner_self_eq_norm_sq_to_K, hΩ]

private theorem traceLinear_star (Ω : H) (x : Op H) :
    traceLinear Ω (star x) = star (traceLinear Ω x) := by
  change inner ℂ Ω ((star x) Ω) = star (inner ℂ Ω (x Ω))
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

private theorem traceLinear_sq (Ω : H) {k : Op H} (hk : IsSelfAdjoint k) :
    traceLinear Ω (k * k) = (‖k Ω‖ ^ 2 : ℝ) := by
  change inner ℂ Ω (k (k Ω)) = _
  have hka : k.adjoint = k := hk.star_eq
  calc
    _ = inner ℂ Ω (k.adjoint (k Ω)) := by rw [hka]
    _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl

private theorem traceLinear_nonneg (Ω : H) {a : Op H} (ha : 0 ≤ a) :
    0 ≤ (traceLinear Ω a).re := by
  rw [← CFC.sqrt_mul_sqrt_self a ha, traceLinear_sq Ω (.of_nonneg (CFC.sqrt_nonneg a)),
    Complex.ofReal_re]
  positivity

private theorem traceLinear_mul_le {M : VonNeumannAlgebra H} (s : TracialStandardForm M)
    {h z : Op H} (hh : h ∈ M) (hz : z ∈ M) (hh0 : 0 ≤ h) :
    ‖traceLinear s.Ω (z * h)‖ ≤ (traceLinear s.Ω h).re * ‖z‖ := by
  let k := CFC.sqrt h
  have hk : k ∈ M := sqrt_mem hh
  have hks : IsSelfAdjoint k := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg h)
  have hs : k * k = h := CFC.sqrt_mul_sqrt_self h hh0
  have htr : traceLinear s.Ω (z * h) = traceLinear s.Ω (k * (z * k)) := by
    rw [← hs, ← mul_assoc]
    exact s.tracial (z * k) (mul_mem hz hk) k hk
  have happ : traceLinear s.Ω (k * (z * k)) = inner ℂ (k s.Ω) (z (k s.Ω)) := by
    change inner ℂ s.Ω (k (z (k s.Ω))) = _
    have hka : k.adjoint = k := hks.star_eq
    simpa only [hka] using k.adjoint_inner_right s.Ω (z (k s.Ω))
  rw [htr, happ, ← hs, traceLinear_sq _ hks, Complex.ofReal_re]
  calc
    ‖inner ℂ (k s.Ω) (z (k s.Ω))‖ ≤ ‖k s.Ω‖ * ‖z (k s.Ω)‖ := norm_inner_le_norm _ _
    _ ≤ ‖k s.Ω‖ ^ 2 * ‖z‖ := by
      calc
        _ ≤ ‖k s.Ω‖ * (‖z‖ * ‖k s.Ω‖) :=
          mul_le_mul_of_nonneg_left (z.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring

private noncomputable def traceDual {M : VonNeumannAlgebra H} (s : TracialStandardForm M) :
    M.toStarSubalgebra →ₗ[ℂ] (M.toStarSubalgebra →L[ℂ] ℂ) where
  toFun x :=
    LinearMap.mkContinuous
      { toFun := fun y => traceLinear s.Ω ((y : Op H) * (x : Op H))
        map_add' := fun u v => by
          change traceLinear s.Ω (((u : Op H) + (v : Op H)) * (x : Op H)) = _
          rw [add_mul, map_add]
        map_smul' := fun c y => by
          change traceLinear s.Ω ((c • (y : Op H)) * (x : Op H)) = _
          rw [smul_mul_assoc, map_smul]; rfl }
      ‖x‖ (fun y => by
        change ‖traceLinear s.Ω ((y : Op H) * (x : Op H))‖ ≤ ‖(x : Op H)‖ * ‖(y : Op H)‖
        rw [mul_comm]
        exact (norm_traceLinear_le s.unit_vector _).trans (norm_mul_le _ _))
  map_add' x z := by
    ext y
    change traceLinear s.Ω ((y : Op H) * ((x : Op H) + (z : Op H))) = _
    rw [mul_add, map_add]
    rfl
  map_smul' c x := by
    ext y
    change traceLinear s.Ω ((y : Op H) * (c • (x : Op H))) = _
    rw [mul_smul_comm, map_smul]
    rfl

private theorem traceDual_apply {M : VonNeumannAlgebra H} (s : TracialStandardForm M)
    (x y : M.toStarSubalgebra) :
    traceDual s x y = traceLinear s.Ω ((y : Op H) * (x : Op H)) := rfl

private theorem traceDual_norm {M : VonNeumannAlgebra H} (s : TracialStandardForm M)
    (x : M.toStarSubalgebra) :
    ‖traceDual s x‖ = (traceLinear s.Ω (CFC.abs (x : Op H))).re := by
  let a := CFC.abs (x : Op H)
  have ha := CFC.abs_nonneg (x : Op H)
  have ham : a ∈ M := abs_mem x.property
  have hp : 0 ≤ (traceLinear s.Ω a).re := traceLinear_nonneg _ ha
  apply le_antisymm <;> apply le_of_forall_pos_le_add
  · intro ε hε
    obtain ⟨v, hvm, q, hvn, hqn, hv, hq⟩ := reg_polar (M := M) x.property hε
    let h : Op H := a + ε • 1
    have hhm : h ∈ M := by
      change a + (ε : ℂ) • (1 : Op H) ∈ M
      exact add_mem ham (M.toStarSubalgebra.smul_mem (one_mem _) _)
    have hh0 : 0 ≤ h := add_nonneg ha (smul_nonneg hε.le zero_le_one)
    have htr : (traceLinear s.Ω h).re = (traceLinear s.Ω a).re + ε := by
      change (traceLinear s.Ω (a + (ε : ℂ) • (1 : Op H))).re = _
      simp [map_add, map_smul, traceLinear_one s.unit_vector]
    apply (traceDual s x).opNorm_le_bound (add_nonneg hp hε.le)
    intro y
    rw [traceDual_apply, ← hv, ← mul_assoc]
    calc
      _ ≤ (traceLinear s.Ω h).re * ‖(y : Op H) * v‖ :=
        traceLinear_mul_le s hhm (mul_mem y.property hvm) hh0
      _ ≤ ((traceLinear s.Ω a).re + ε) * ‖y‖ := by
        rw [htr]
        apply mul_le_mul_of_nonneg_left _ (add_nonneg hp hε.le)
        calc
          ‖(y : Op H) * v‖ ≤ ‖(y : Op H)‖ * ‖v‖ := norm_mul_le _ _
          _ ≤ ‖y‖ := by
            change ‖(y : Op H)‖ * ‖v‖ ≤ ‖(y : Op H)‖
            simpa only [mul_one] using (mul_le_mul_of_nonneg_left hvn (norm_nonneg (y : Op H)))
  · intro ε hε
    obtain ⟨v, hvm, q, hvn, hqn, hv, hq⟩ := reg_polar (M := M) x.property hε
    let y : M.toStarSubalgebra := ⟨star v, star_mem hvm⟩
    have hyn : ‖y‖ ≤ 1 := by change ‖star v‖ ≤ 1; simpa using hvn
    have htr : traceLinear s.Ω a = traceDual s x y + (ε : ℂ) * traceLinear s.Ω q := by
      rw [traceDual_apply]
      have heq : star v * (x : Op H) + (ε : ℂ) • q = a := hq
      rw [← heq, map_add, map_smul, smul_eq_mul]
    have herror : ‖(ε : ℂ) * traceLinear s.Ω q‖ ≤ ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      calc
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((norm_traceLinear_le s.unit_vector q).trans hqn) hε.le
        _ = ε := mul_one ε
    calc
      (traceLinear s.Ω a).re ≤ ‖traceLinear s.Ω a‖ := Complex.re_le_norm _
      _ ≤ ‖traceDual s x y‖ + ‖(ε : ℂ) * traceLinear s.Ω q‖ := by
        rw [htr]; exact norm_add_le _ _
      _ ≤ ‖traceDual s x‖ + ε := add_le_add ((traceDual s x).unit_le_opNorm y hyn) herror

private theorem traceDual_star_norm {M : VonNeumannAlgebra H} (s : TracialStandardForm M)
    (x : M.toStarSubalgebra) : ‖traceDual s (star x)‖ = ‖traceDual s x‖ := by
  have hle (a : M.toStarSubalgebra) : ‖traceDual s (star a)‖ ≤ ‖traceDual s a‖ := by
    apply (traceDual s (star a)).opNorm_le_bound (norm_nonneg _)
    intro y
    calc
      ‖traceDual s (star a) y‖ = ‖traceDual s a (star y)‖ := by
        change ‖traceLinear s.Ω ((y : Op H) * star (a : Op H))‖ =
          ‖traceLinear s.Ω (star (y : Op H) * (a : Op H))‖
        rw [← norm_star (traceLinear s.Ω (star (y : Op H) * (a : Op H))),
          ← traceLinear_star, star_mul, star_star]
        exact congrArg (fun z : ℂ => ‖z‖)
          (s.tracial (y : Op H) y.property (star (a : Op H)) (star_mem a.property))
      _ ≤ ‖traceDual s a‖ * ‖y‖ := by
        simpa only [norm_star] using (traceDual s a).le_opNorm (star y)
  exact (hle x).antisymm (by simpa only [star_star] using hle (star x))

private theorem conj_apply (J : H ≃ₗᵢ⋆[ℂ] H) (x : Op H) (ξ : H) :
    conjugate J x ξ = J (x (J ξ)) := rfl

private theorem conj_add (J : H ≃ₗᵢ⋆[ℂ] H) (x y : Op H) :
    conjugate J (x + y) = conjugate J x + conjugate J y := by
  ext ξ
  simp only [conj_apply, ContinuousLinearMap.add_apply, map_add]

private theorem conj_smul (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (x : Op H) :
    conjugate J (c • x) = star c • conjugate J x := by
  ext ξ
  simp only [conj_apply, ContinuousLinearMap.smul_apply, map_smulₛₗ, Complex.star_def]

private theorem conjugate_mul_eq (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (x y : Op H) :
    conjugate J (x * y) = conjugate J x * conjugate J y := by
  ext ξ
  simp only [conj_apply, ContinuousLinearMap.mul_apply, show ∀ z, J (J z) = z from hJ]

private theorem conj_invol (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (x : Op H) :
    conjugate J (conjugate J x) = x := by
  ext ξ
  simp only [conj_apply, show ∀ z, J (J z) = z from hJ]

private theorem conj_star (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (x : Op H) :
    conjugate J (star x) = star (conjugate J x) := by
  have hinner (ξ η : H) : (inner ℂ (J ξ) (J η)).re = (inner ℂ ξ η).re := by
    change RCLike.re (inner ℂ (J ξ) (J η)) = RCLike.re (inner ℂ ξ η)
    simp only [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      ← map_add J, ← map_sub J, J.norm_map]
  have hflip (ξ η : H) : (inner ℂ ξ (J η)).re = (inner ℂ (J ξ) η).re := by
    simpa only [show J (J ξ) = ξ from hJ ξ] using hinner (J ξ) η
  ext ξ
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  apply ext_inner_left ℝ
  intro η
  change (inner ℂ η (J ((star x) (J ξ)))).re =
    (inner ℂ η ((star (conjugate J x)) ξ)).re
  rw [hflip, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    conj_apply, hflip]

private theorem conj_nonneg (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J)
    {a : Op H} (ha : 0 ≤ a) : 0 ≤ conjugate J a := by
  let b := CFC.sqrt a
  have hs : star b * b = a := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq]
    exact CFC.sqrt_mul_sqrt_self a ha
  rw [← hs, conjugate_mul_eq J hJ, conj_star J hJ]
  exact star_mul_self_nonneg _

private theorem conj_abs (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : Function.Involutive J) (x : Op H) :
    conjugate J (CFC.abs x) = CFC.abs (conjugate J x) := by
  symm
  apply CFC.sqrt_unique (hb := conj_nonneg J hJ (CFC.abs_nonneg x))
  rw [← conjugate_mul_eq J hJ, CFC.abs_mul_abs, conjugate_mul_eq J hJ, conj_star J hJ]

private noncomputable def commutantEquiv {M : VonNeumannAlgebra H}
    (s : TracialStandardForm M) : M.commutant.toStarSubalgebra ≃ₗ[ℂ] M.toStarSubalgebra where
  toFun x := ⟨conjugate s.J (star (x : Op H)),
    (s.conjugates_commutant _).mp (star_mem x.property)⟩
  invFun x := ⟨conjugate s.J (star (x : Op H)), (s.conjugates_commutant _).mpr
    (by rw [conj_invol s.J s.involution]; exact star_mem x.property)⟩
  left_inv x := by
    apply Subtype.ext
    change conjugate s.J (star (conjugate s.J (star (x : Op H)))) = _
    rw [← conj_star s.J s.involution, star_star, conj_invol s.J s.involution]
  right_inv x := by
    apply Subtype.ext
    change conjugate s.J (star (conjugate s.J (star (x : Op H)))) = _
    rw [← conj_star s.J s.involution, star_star, conj_invol s.J s.involution]
  map_add' x y := by
    apply Subtype.ext
    change conjugate s.J (star ((x : Op H) + (y : Op H))) =
      conjugate s.J (star (x : Op H)) + conjugate s.J (star (y : Op H))
    rw [star_add, conj_add]
  map_smul' c x := by
    apply Subtype.ext
    change conjugate s.J (star (c • (x : Op H))) = c • conjugate s.J (star (x : Op H))
    rw [star_smul, conj_smul, star_star]

private theorem traceDual_commutant_norm {M : VonNeumannAlgebra H} (s : TracialStandardForm M)
    (x : M.commutant.toStarSubalgebra) :
    ‖traceDual s (commutantEquiv s x)‖ =
      (vectorFunctional s.Ω (conjugate s.J (star (CFC.abs (x : Op H))))).re := by
  let y : M.toStarSubalgebra := ⟨conjugate s.J (x : Op H),
    (s.conjugates_commutant _).mp x.property⟩
  have hy : commutantEquiv s x = star y := by
    apply Subtype.ext
    exact conj_star s.J s.involution _
  rw [hy, traceDual_star_norm, traceDual_norm, traceLinear_apply,
    (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg (x : Op H))).star_eq]
  change (vectorFunctional s.Ω (CFC.abs (conjugate s.J (x : Op H)))).re = _
  rw [conj_abs s.J s.involution]

private theorem traceDual_injective {M : VonNeumannAlgebra H} (s : TracialStandardForm M) :
    Function.Injective (traceDual s) := by
  apply (injective_iff_map_eq_zero (traceDual s)).mpr
  intro x hx
  have hz : traceDual s x (star x) = 0 := by rw [hx]; rfl
  rw [traceDual_apply] at hz
  change inner ℂ s.Ω ((star (x : Op H)) ((x : Op H) s.Ω)) = 0 at hz
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at hz
  apply s.separating
  change (x : Op H) s.Ω = 0
  exact inner_self_eq_zero.mp hz

theorem OMA.solution : type_of% @OMA.S_mo_344683.main := by
  intro H _ _ _ M _ s mass hmass
  dsimp only
  let L := (mass : ℂ) • traceDual s
  have hL : Function.Injective L := by
    intro x y h
    apply traceDual_injective s
    have hm : (mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmass.ne'
    change (mass : ℂ) • traceDual s x = (mass : ℂ) • traceDual s y at h
    exact smul_right_injective _ hm h
  -- Both embeddings have dense range in the same closed subspace of the dual.
  let S := L.range.topologicalClosure
  let i : M.toStarSubalgebra →ₗ[ℂ] S := L.codRestrict S
    (fun x => L.range.le_topologicalClosure (LinearMap.mem_range_self L x))
  have hi : Function.Injective i := fun x y h => hL (congrArg Subtype.val h)
  have hd : DenseRange i := by
    let j : L.range → S := Set.inclusion L.range.le_topologicalClosure
    have hj : DenseRange j :=
      (denseRange_inclusion_iff _).2 (Submodule.topologicalClosure_coe L.range).le
    have hr : Function.Surjective L.rangeRestrict := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
    exact hj.comp hr.denseRange (continuous_inclusion _)
  have hn (x : M.toStarSubalgebra) : ‖i x‖ = mass * ‖traceDual s x‖ := by
    change ‖(mass : ℂ) • traceDual s x‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmass]
  refine ⟨S, inferInstance, inferInstance, inferInstance,
    S, inferInstance, inferInstance, inferInstance, ?_, ?_, ⟨LinearIsometryEquiv.refl ℂ S⟩⟩
  · refine ⟨i, hi, hd, fun x => ?_⟩
    rw [hn, traceDual_norm, traceLinear_apply]
    simp [traceNorm, Complex.mul_re]
  · let e := commutantEquiv s
    refine ⟨i.comp e.toLinearMap, hi.comp e.injective, ?_, fun x => ?_⟩
    · change DenseRange ((i : M.toStarSubalgebra → S) ∘
        (e : M.commutant.toStarSubalgebra → M.toStarSubalgebra))
      simpa only [DenseRange, e.surjective.range_comp] using hd
    · change ‖i (e x)‖ = _
      rw [hn, traceDual_commutant_norm]
      simp [traceNorm, Complex.mul_re]
