import OMAStatements.S_mo_295949

/-
Crux. For every m r : ℕ, every k : Fin r → ℕ, and every ξ : ℝ with 0 < ξ,
put s(y) = √(ξ + ∑ j : Fin r, (k j : ℝ) * ‖y j‖ ^ 2) for every y : Fin r → ℂ.
The map sending each (x, y) in the ξ-level of weightedMomentMap m r k to
(s(y)⁻¹ • x, y) is a homeomorphism onto WeightedSphereBundle m r k, with
inverse (u, y) ↦ (s(y) • u, y). For every z : UnitCircle, each map commutes
with the action of z on every point of its domain, so it descends to a
homeomorphism of the corresponding orbit quotients.
-/

open OMA.S_mo_295949

noncomputable section

private def quotientHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Setoid X} {t : Setoid Y} (e : X ≃ₜ Y)
    (forward : ∀ ⦃x x' : X⦄, s.r x x' → t.r (e x) (e x'))
    (backward : ∀ ⦃y y' : Y⦄, t.r y y' → s.r (e.symm y) (e.symm y')) :
    Quotient s ≃ₜ Quotient t where
  toFun := Quotient.map e forward
  invFun := Quotient.map e.symm backward
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk s (e.symm (e x)) = Quotient.mk s x
      rw [e.symm_apply_apply]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h y =>
      change Quotient.mk t (e (e.symm y)) = Quotient.mk t y
      rw [e.apply_symm_apply]
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp e.continuous)
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp e.symm.continuous)

private def firstMass {m : ℕ} (x : Fin m → ℂ) : ℝ :=
  ∑ i, ‖x i‖ ^ 2

private def secondMass {r : ℕ} (k : Fin r → ℕ) (y : Fin r → ℂ) : ℝ :=
  ∑ j, (k j : ℝ) * ‖y j‖ ^ 2

private def rescale {m r : ℕ} {k : Fin r → ℕ} (a b : ℝ)
    (p : WeightedSpace m r k) : WeightedSpace m r k :=
  (fun i => (a : ℂ) * p.1 i, fun j => (b : ℂ) * p.2 j)

private theorem continuous_rescale {X : Type*} [TopologicalSpace X]
    {m r : ℕ} {k : Fin r → ℕ} {a b : X → ℝ} {p : X → WeightedSpace m r k}
    (ha : Continuous a) (hb : Continuous b) (hp : Continuous p) :
    Continuous fun x => rescale (a x) (b x) (p x) := by
  change Continuous fun x => ((fun i => (a x : ℂ) * (p x).1 i),
    (fun j => (b x : ℂ) * (p x).2 j))
  exact (continuous_pi fun i => (Complex.continuous_ofReal.comp ha).mul
    ((continuous_apply i).comp hp.fst)).prodMk
    (continuous_pi fun j => (Complex.continuous_ofReal.comp hb).mul
      ((continuous_apply j).comp hp.snd))

private theorem rescale_one {m r : ℕ} {k : Fin r → ℕ} (p : WeightedSpace m r k) :
    rescale 1 1 p = p := by
  apply Prod.ext <;> funext i <;> simp [rescale]

private theorem rescale_comp {m r : ℕ} {k : Fin r → ℕ} (a b c d : ℝ)
    (p : WeightedSpace m r k) :
    rescale a b (rescale c d p) = rescale (a * c) (b * d) p := by
  apply Prod.ext <;> funext i <;> simp [rescale, Complex.ofReal_mul, mul_assoc]

private theorem rescale_equivariant {m r : ℕ} {k : Fin r → ℕ} (a b : ℝ)
    (z : UnitCircle) (p : WeightedSpace m r k) :
    rescale a b (z • p) = z • rescale a b p := by
  apply Prod.ext <;> funext i
  · change (a : ℂ) * (z.1⁻¹ * p.1 i) = z.1⁻¹ * ((a : ℂ) * p.1 i)
    rw [mul_left_comm]
  · change (b : ℂ) * (z.1 ^ k i * p.2 i) = z.1 ^ k i * ((b : ℂ) * p.2 i)
    rw [mul_left_comm]

private theorem firstMass_rescale {m r : ℕ} {k : Fin r → ℕ} (a b : ℝ)
    (p : WeightedSpace m r k) : firstMass (rescale a b p).1 = a ^ 2 * firstMass p.1 := by
  simp only [firstMass, rescale, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Finset.mul_sum]

private theorem secondMass_rescale {m r : ℕ} {k : Fin r → ℕ} (a b : ℝ)
    (p : WeightedSpace m r k) :
    secondMass k (rescale a b p).2 = b ^ 2 * secondMass k p.2 := by
  simp only [secondMass, rescale, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem secondMass_nonneg {r : ℕ} (k : Fin r → ℕ) (y : Fin r → ℂ) :
    0 ≤ secondMass k y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem continuous_secondMass {r : ℕ} (k : Fin r → ℕ) : Continuous (secondMass k) :=
  continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).norm.pow 2)

private theorem secondMass_invariant {m r : ℕ} {k : Fin r → ℕ} (z : UnitCircle)
    (p : WeightedSpace m r k) : secondMass k (z • p).2 = secondMass k p.2 := by
  change (∑ j : Fin r, (k j : ℝ) * ‖z.1 ^ k j * p.2 j‖ ^ 2) = _
  simp [secondMass, norm_pow, z.2]

private def positiveLevelBundle (m r : ℕ) (k : Fin r → ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    SymplecticReduction UnitCircle (weightedMomentMap m r k) ξ ≃ₜ
      WeightedBundleQuotient m r k := by
  let s (p : WeightedSpace m r k) := √(ξ + secondMass k p.2)
  have hpos (p : WeightedSpace m r k) : 0 < s p :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hξ (secondMass_nonneg k p.2))
  have hsq (p : WeightedSpace m r k) : s p ^ 2 = ξ + secondMass k p.2 :=
    Real.sq_sqrt (add_nonneg hξ.le (secondMass_nonneg k p.2))
  have hs : Continuous s :=
    (continuous_const.add ((continuous_secondMass k).comp continuous_snd)).sqrt
  have hfixed (a : ℝ) (p : WeightedSpace m r k) : s (rescale a 1 p) = s p := by
    simp [s, secondMass_rescale]
  have hinvariant (z : UnitCircle) (p : WeightedSpace m r k) : s (z • p) = s p := by
    dsimp [s]
    rw [secondMass_invariant]
  let f (p : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ}) :
      WeightedSphereBundle m r k :=
    ⟨rescale (s p.1)⁻¹ 1 p.1, by
      have hp : firstMass p.1.1 = s p.1 ^ 2 := by
        have hp := p.2
        change firstMass p.1.1 - secondMass k p.1.2 = ξ at hp
        rw [hsq]
        exact sub_eq_iff_eq_add.mp hp
      change firstMass (rescale (s p.1)⁻¹ 1 p.1).1 = 1
      rw [firstMass_rescale, hp, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hpos p.1).ne')]⟩
  let g (p : WeightedSphereBundle m r k) :
      {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ} :=
    ⟨rescale (s p.1) 1 p.1, by
      have hp : firstMass p.1.1 = 1 := p.2
      change firstMass (rescale (s p.1) 1 p.1).1 - secondMass k (rescale (s p.1) 1 p.1).2 = ξ
      rw [firstMass_rescale, secondMass_rescale, hp, hsq]
      ring⟩
  let e : {p : WeightedSpace m r k // weightedMomentMap m r k p = ξ} ≃ₜ
      WeightedSphereBundle m r k :=
    { toFun := f
      invFun := g
      left_inv := by
        intro p
        apply Subtype.ext
        change rescale (s (rescale (s p.1)⁻¹ 1 p.1)) 1 (rescale (s p.1)⁻¹ 1 p.1) = p.1
        rw [hfixed, rescale_comp, mul_inv_cancel₀ (hpos p.1).ne', mul_one, rescale_one]
      right_inv := by
        intro p
        apply Subtype.ext
        change rescale (s (rescale (s p.1) 1 p.1))⁻¹ 1 (rescale (s p.1) 1 p.1) = p.1
        rw [hfixed, rescale_comp, inv_mul_cancel₀ (hpos p.1).ne', mul_one, rescale_one]
      continuous_toFun := (continuous_rescale
        ((hs.comp continuous_subtype_val).inv₀ fun p => (hpos p.1).ne')
        continuous_const continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_rescale (hs.comp continuous_subtype_val)
        continuous_const continuous_subtype_val).subtype_mk _ }
  refine quotientHomeomorph e ?_ ?_
  · rintro p q ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change z • rescale (s p.1)⁻¹ 1 p.1 = rescale (s q.1)⁻¹ 1 q.1
    rw [← hz, hinvariant, rescale_equivariant]
  · rintro p q ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change z • rescale (s p.1) 1 p.1 = rescale (s q.1) 1 q.1
    rw [← hz, hinvariant, rescale_equivariant]

private def conicReduction {G M E : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
    [AddCommGroup E] [Module ℝ E] (H : ConicHamiltonianSpace G M E) (ξ : E)
    {lam : ℝ} (hlam : 0 < lam) :
    SymplecticReduction G H.μ ξ ≃ₜ SymplecticReduction G H.μ (lam • ξ) := by
  let s : {s : ℝ // 0 < s} := ⟨lam ^ (1 / H.deg), Real.rpow_pos_of_pos hlam _⟩
  let t : {t : ℝ // 0 < t} := ⟨s.1⁻¹, inv_pos.mpr s.2⟩
  have hs : s.1 ^ H.deg = lam := by
    change (lam ^ (1 / H.deg)) ^ H.deg = lam
    rw [← Real.rpow_mul hlam.le, one_div_mul_cancel H.deg_pos.ne', Real.rpow_one]
  have ht : t.1 ^ H.deg = lam⁻¹ := by
    change s.1⁻¹ ^ H.deg = lam⁻¹
    rw [Real.inv_rpow s.2.le, hs]
  have hst : (⟨s.1 * t.1, mul_pos s.2 t.2⟩ : {u : ℝ // 0 < u}) = ⟨1, zero_lt_one⟩ :=
    Subtype.ext (mul_inv_cancel₀ s.2.ne')
  have hts : (⟨t.1 * s.1, mul_pos t.2 s.2⟩ : {u : ℝ // 0 < u}) = ⟨1, zero_lt_one⟩ :=
    Subtype.ext (inv_mul_cancel₀ s.2.ne')
  let f (p : {p : M // H.μ p = ξ}) : {p : M // H.μ p = lam • ξ} :=
    ⟨H.scale s p.1, by rw [H.μ_homog, hs, p.2]⟩
  let g (p : {p : M // H.μ p = lam • ξ}) : {p : M // H.μ p = ξ} :=
    ⟨H.scale t p.1, by rw [H.μ_homog, ht, p.2, inv_smul_smul₀ hlam.ne']⟩
  let e : {p : M // H.μ p = ξ} ≃ₜ {p : M // H.μ p = lam • ξ} :=
    { toFun := f
      invFun := g
      left_inv := by
        intro p
        apply Subtype.ext
        change H.scale t (H.scale s p.1) = p.1
        rw [← H.scale_mul, hts, H.scale_one]
      right_inv := by
        intro p
        apply Subtype.ext
        change H.scale s (H.scale t p.1) = p.1
        rw [← H.scale_mul, hst, H.scale_one]
      continuous_toFun := ((H.scale_continuous s).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((H.scale_continuous t).comp continuous_subtype_val).subtype_mk _ }
  refine quotientHomeomorph e ?_ ?_
  · rintro p q ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change a • H.scale s p.1 = H.scale s q.1
    rw [← H.scale_equivariant, ha]
  · rintro p q ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change a • H.scale t p.1 = H.scale t q.1
    rw [← H.scale_equivariant, ha]

private def weightedConic (m r : ℕ) (k : Fin r → ℕ) :
    ConicHamiltonianSpace UnitCircle (WeightedSpace m r k) ℝ where
  μ := weightedMomentMap m r k
  μ_inv := by
    intro z p
    change firstMass (z • p).1 - secondMass k (z • p).2 =
      firstMass p.1 - secondMass k p.2
    rw [secondMass_invariant]
    change (∑ i : Fin m, ‖z.1⁻¹ * p.1 i‖ ^ 2) - secondMass k p.2 = _
    simp [firstMass, norm_inv, z.2]
  scale s := rescale s.1 s.1
  scale_continuous s := continuous_rescale continuous_const continuous_const continuous_id
  scale_one := rescale_one
  scale_mul s t p := (rescale_comp s.1 s.1 t.1 t.1 p).symm
  scale_equivariant s z p := rescale_equivariant s.1 s.1 z p
  deg := 2
  deg_pos := by norm_num
  μ_homog := by
    intro s p
    change firstMass (rescale s.1 s.1 p).1 - secondMass k (rescale s.1 s.1 p).2 =
      s.1 ^ (2 : ℝ) * (firstMass p.1 - secondMass k p.2)
    rw [firstMass_rescale, secondMass_rescale, Real.rpow_two, mul_sub]

private theorem punctured_free (z : UnitCircle) (p : PuncturedC2) (h : z • p = p) : z = 1 := by
  apply Subtype.ext
  change z.1 = (1 : ℂ)
  have h₁ : z.1 * p.1.1 = p.1.1 := congrArg (fun q : PuncturedC2 => q.1.1) h
  have h₂ : z.1 * p.1.2 = p.1.2 := congrArg (fun q : PuncturedC2 => q.1.2) h
  by_cases hp : p.1.1 = 0
  · have hp' : p.1.2 ≠ 0 := fun hzero => p.2 (Prod.ext hp hzero)
    exact mul_right_cancel₀ hp' (h₂.trans (one_mul _).symm)
  · exact mul_right_cancel₀ hp (h₁.trans (one_mul _).symm)

private theorem shifted_invariant (z : UnitCircle) (p : PuncturedC2) :
    shiftedMomentMap (z • p) = shiftedMomentMap p := by
  change ‖z.1 * p.1.1‖ ^ 2 + ‖z.1 * p.1.2‖ ^ 2 - 2 = _
  simp [shiftedMomentMap, z.2]

private def shiftedWitness : SymplecticReduction UnitCircle shiftedMomentMap (-1) :=
  Quotient.mk _ ⟨⟨(1, 0), by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)⟩, by norm_num [shiftedMomentMap]⟩

private theorem shifted_empty : IsEmpty (SymplecticReduction UnitCircle shiftedMomentMap (-2)) := by
  constructor
  intro q
  induction q using Quotient.inductionOn with
  | h p =>
    have hp : ‖p.1.1.1‖ ^ 2 + ‖p.1.1.2‖ ^ 2 - 2 = -2 := p.2
    have h₁ : ‖p.1.1.1‖ ^ 2 = 0 := by
      linarith only [hp, sq_nonneg ‖p.1.1.1‖, sq_nonneg ‖p.1.1.2‖]
    have h₂ : ‖p.1.1.2‖ ^ 2 = 0 := by
      linarith only [hp, sq_nonneg ‖p.1.1.1‖, sq_nonneg ‖p.1.1.2‖]
    have hz₁ : ‖p.1.1.1‖ = 0 := mul_self_eq_zero.mp (by simpa only [pow_two] using h₁)
    have hz₂ : ‖p.1.1.2‖ = 0 := mul_self_eq_zero.mp (by simpa only [pow_two] using h₂)
    exact p.1.2 (Prod.ext (norm_eq_zero.mp hz₁) (norm_eq_zero.mp hz₂))

theorem OMA.solution : type_of% @OMA.S_mo_295949.main := by
  refine ⟨?_, ?_, punctured_free, shifted_invariant, ?_⟩
  · intro G M E _ _ _ _ _ H ξ lam hlam
    exact ⟨conicReduction H ξ hlam⟩
  · intro m r k
    constructor
    · intro ξ lam hlam
      exact ⟨conicReduction (weightedConic m r k) ξ hlam⟩
    · intro ξ hξ
      exact ⟨positiveLevelBundle m r k hξ⟩
  · refine ⟨-1, 2, by norm_num, ⟨shiftedWitness⟩, ?_⟩
    rw [show (2 : ℝ) * (-1) = -2 by norm_num]
    exact ⟨shifted_empty, ⟨fun e => shifted_empty.false (e shiftedWitness)⟩⟩

end
