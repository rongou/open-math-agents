import OMAStatements.S_mo_393891

namespace OMA.R_mo_393891_R1

open scoped unitInterval
open OMA.S_mo_393891 (Sphere BasedMaps identityMap rotatedVector rotationPath rotationClass
  rotationFamily sphereBase)
open Metric Real

-- Credit: @bigdegenenergy.

/-- Axial loops are classified, in the ambient mapping space, by integer turns. -/
def H1 : Prop :=
  ∀ p : Path identityMap identityMap,
    (∀ t : I, ∃ θ : ℝ, ∀ x : Sphere, ((p t).val x).val = rotatedVector θ x.val) →
    ∃ n : ℤ, rotationClass ^ n = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

/-- Open geometric step: deform a loop with a nonaxial slice, rel endpoints,
to a loop of axial rotations. No choice of winding number is required here. -/
def H2 : Prop :=
  ∀ p : Path identityMap identityMap,
    (∃ t : I, ∀ θ : ℝ, ∃ x : Sphere, ((p t).val x).val ≠ rotatedVector θ x.val) →
    ∃ q : Path identityMap identityMap, p.Homotopic q ∧
      ∀ t : I, ∃ θ : ℝ, ∀ x : Sphere, ((q t).val x).val = rotatedVector θ x.val

/-- The axial rotation at angle `θ` depends continuously on `exp (θ i)`. -/
lemma exists_axial_map : ∃ F : C(Circle, BasedMaps),
    ∀ θ : ℝ, ∀ x : Sphere, ((F (Circle.exp θ)).val x).val = rotatedVector θ x.val := by
  let v : Circle × Sphere → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[q.2.val 0, (q.1 : ℂ).re * q.2.val 1 - (q.1 : ℂ).im * q.2.val 2,
       (q.1 : ℂ).im * q.2.val 1 + (q.1 : ℂ).re * q.2.val 2]
  have hv (q : Circle × Sphere) : v q ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    have hp := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp q.2.property)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hp ⊢
    have hz := Circle.normSq_coe q.1
    rw [Complex.normSq_apply] at hz
    let a := (q.1 : ℂ).re
    let b := (q.1 : ℂ).im
    change q.2.val 0 ^ 2 + (a * q.2.val 1 - b * q.2.val 2) ^ 2 +
      (b * q.2.val 1 + a * q.2.val 2) ^ 2 = (1 : ℝ) ^ 2
    have hab : a ^ 2 + b ^ 2 = 1 := by simpa only [pow_two] using hz
    calc
      _ = q.2.val 0 ^ 2 + (a ^ 2 + b ^ 2) * (q.2.val 1 ^ 2 + q.2.val 2 ^ 2) := by ring
      _ = _ := by rw [hab, one_mul]; linarith
  have hcont : Continuous v := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have h (j : Fin 3) : Continuous (fun q : Circle × Sphere => q.2.val j) :=
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd)
    have ha : Continuous (fun q : Circle × Sphere => (q.1 : ℂ).re) :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    have hb : Continuous (fun q : Circle × Sphere => (q.1 : ℂ).im) :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    fin_cases i
    · exact h 0
    · exact (ha.mul (h 1)).sub (hb.mul (h 2))
    · exact (hb.mul (h 1)).add (ha.mul (h 2))
  let A : C(Circle × Sphere, Sphere) := ⟨fun q => ⟨v q, hv q⟩, hcont.subtype_mk hv⟩
  have hbase (z : Circle) : A.curry z sphereBase = sphereBase := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [A, v, sphereBase]
  refine ⟨⟨fun z => ⟨A.curry z, hbase z⟩, continuous_induced_rng.2 A.curry.continuous⟩, ?_⟩
  intro θ x
  apply PiLp.ext
  intro i
  have hr : ((Circle.exp θ : Circle) : ℂ).re = cos θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hi : ((Circle.exp θ : Circle) : ℂ).im = sin θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  fin_cases i
  · rfl
  · simp [A, v, rotatedVector, hr, hi]
  · simp [A, v, rotatedVector, hr, hi]

/-- One turn of the circle lifts to a path from zero to the deck generator `2π`. -/
private lemma circle_one_turn (c : Path (1 : Circle) 1)
    (hc : ∀ t : I, c t = Circle.exp (2 * π * (t : ℝ)))
    (g : FundamentalGroup Circle 1) :
    ∃ n : ℤ, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) ^ n = g := by
  let hp := Circle.isAddQuotientCoveringMap_exp
  let e : Circle.exp ⁻¹' ({1} : Set Circle) := ⟨0, Circle.exp_zero⟩
  let E := hp.fundamentalGroupEquiv e
  let a : AddSubgroup.zmultiples (2 * π) := ⟨2 * π, AddSubgroup.mem_zmultiples _⟩
  let k : FundamentalGroup Circle 1 := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)
  have hmon : (hp.isCoveringMap.monodromy k e : ℝ) = 2 * π := by
    let L : I → ℝ := fun t => 2 * π * (t : ℝ)
    have hstart : c 0 = Circle.exp (0 : ℝ) := by rw [c.source, Circle.exp_zero]
    have hL : L = hp.isCoveringMap.liftPath c.toContinuousMap 0 hstart := by
      apply (hp.isCoveringMap.eq_liftPath_iff hstart).2
      refine ⟨?_, funext fun t => (hc t).symm, ?_⟩
      · exact continuous_const.mul continuous_subtype_val
      · simp [L]
    change (hp.isCoveringMap.liftPath c.toContinuousMap 0 hstart) 1 = 2 * π
    rw [← hL]
    simp [L]
  have hEa : E k = MulOpposite.op (Multiplicative.ofAdd a) := by
    change hp.fundamentalGroupToMulOpposite e k = _
    apply hp.fundamentalGroupToMulOpposite_apply_eq_Iff.2
    change (a : ℝ) + 0 = _
    simpa [a] using hmon.symm
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (E g).unop.toAdd.property
  refine ⟨n, E.injective ?_⟩
  rw [map_zpow, hEa]
  apply MulOpposite.unop_injective
  change ((MulOpposite.op (Multiplicative.ofAdd a)) ^ n).unop = (E g).unop
  rw [MulOpposite.unop_zpow, MulOpposite.unop_op]
  change Multiplicative.ofAdd (n • a) = (E g).unop
  exact congrArg Multiplicative.ofAdd (Subtype.ext hn)

/-- The proved special case, using the circle's winding number. -/
theorem axial_case : H1 := by
  intro p hp
  obtain ⟨F, hF⟩ := exists_axial_map
  let y : Sphere := ⟨!₂[0, 1, 0], mem_sphere_zero_iff_norm.mpr <| by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two]⟩
  have hinj : Function.Injective F := by
    intro z w he
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
    have hy := congrArg (fun f : BasedMaps => (f.val y).val) he
    change ((F (Circle.exp θ)).val y).val = ((F (Circle.exp φ)).val y).val at hy
    rw [hF, hF] at hy
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hy
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hy
    apply Subtype.ext
    apply Complex.ext
    · simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, rotatedVector, y] using hr
    · simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, rotatedVector, y] using hi
  have hone : F 1 = identityMap := by
    rw [← Circle.exp_zero]
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rw [hF]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rotatedVector, identityMap]
  have hf (t : I) : p t ∈ Set.range F := by
    obtain ⟨θ, hθ⟩ := hp t
    refine ⟨Circle.exp θ, ?_⟩
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext ((hF θ x).trans (hθ x).symm)
  let D := (F.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  let b : I → Circle := fun t => D.symm ⟨p t, hf t⟩
  have hb (t : I) : F (b t) = p t := by
    exact congrArg Subtype.val (D.apply_symm_apply ⟨p t, hf t⟩)
  let q : Path (1 : Circle) 1 :=
    { toFun := b
      continuous_toFun := D.symm.continuous.comp (p.continuous.subtype_mk hf)
      source' := hinj ((hb 0).trans (p.source.trans hone.symm))
      target' := hinj ((hb 1).trans (p.target.trans hone.symm)) }
  let c : Path (1 : Circle) 1 :=
    { toFun := fun t => Circle.exp (2 * π * (t : ℝ))
      continuous_toFun := Circle.isCoveringMap_exp.continuous.comp
        (continuous_const.mul continuous_subtype_val)
      source' := by simp
      target' := by
        change Circle.exp (2 * π * (1 : ℝ)) = 1
        rw [mul_one, Circle.exp_two_pi] }
  let f := FundamentalGroup.mapOfEq F hone
  have fmap (l : Path (1 : Circle) 1) (m : Path identityMap identityMap)
      (h : ∀ t, F (l t) = m t) :
      f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m) := by
    change FundamentalGroup.mapOfEq F hone _ = _
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    exact Path.ext (funext h)
  have hrot : f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) = rotationClass := by
    apply fmap c rotationPath
    intro t
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact hF _ _
  obtain ⟨n, hn⟩ := circle_one_turn c (fun _ => rfl)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  refine ⟨n, ?_⟩
  calc
    rotationClass ^ n = f ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) ^ n) := by
      rw [map_zpow, hrot]
    _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
      rw [hn, fmap q p hb]

/-- Represent a fundamental group element by a loop, and use the axial
classification either directly or after the geometric deformation. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_393891.main := by
  classical
  intro h₁ h₂ g
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = g at hp
  rw [← hp]
  by_cases ha : ∀ t : I, ∃ θ : ℝ, ∀ x : Sphere, ((p t).val x).val = rotatedVector θ x.val
  · exact h₁ p ha
  · push Not at ha
    obtain ⟨q, hpq, hq⟩ := h₂ p ha
    obtain ⟨n, hn⟩ := h₁ q hq
    have he : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := Quotient.sound hpq
    exact ⟨n, hn.trans (congrArg FundamentalGroup.fromPath he).symm⟩

end OMA.R_mo_393891_R1
