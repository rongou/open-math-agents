import OMAStatements.S_mo_426368

open Module OMA.S_mo_426368
noncomputable section

private theorem q0 (p : ℕ) [Fact p.Prime] : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem q1 (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem q2 (p : ℕ) [Fact p.Prime] (x : ℤ_[p])
    (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← q1]

private def q3 (p : ℕ) [Fact p.Prime] (a : ℤ_[p]ˣ) (b : ℤ_[p]) :
    Tate p ≃ₗ[ℤ_[p]] Tate p where
  toFun v := ![((↑a⁻¹ : ℤ_[p]) * (v 0 - b * v 1)), v 1]
  invFun v := ![(a : ℤ_[p]) * v 0 + b * v 1, v 1]
  left_inv v := by
    funext i
    fin_cases i <;> simp [← mul_assoc]
  right_inv v := by
    funext i
    fin_cases i <;> simp [← mul_assoc]
  map_add' v w := by
    funext i
    fin_cases i <;> simp
    ring
  map_smul' r v := by
    funext i
    fin_cases i <;> simp [smul_eq_mul]
    ring

private def q4 (p : ℕ) [Fact p.Prime] : Tate p ≃ₗ[ℤ_[p]] Tate p where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by
    funext i
    fin_cases i <;> simp
  right_inv v := by
    funext i
    fin_cases i <;> simp
  map_add' v w := by
    funext i
    fin_cases i <;> simp
  map_smul' r v := by
    funext i
    fin_cases i <;> simp

private theorem q5 (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) (h0 : h 0 ≠ 0) :
    ∃ B : Tate p ≃ₗ[ℤ_[p]] Tate p, ∀ v, residuePair p h (B v) = PadicInt.toZMod (v 0) := by
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (h 0)
  obtain ⟨b, hb⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (h 1)
  obtain ⟨aUnit, rfl⟩ := q2 p a (ha.symm ▸ h0)
  refine ⟨q3 p aUnit b, fun v => ?_⟩
  change h 0 *
    PadicInt.toZMod ((↑aUnit⁻¹ : ℤ_[p]) * (v 0 - b * v 1)) +
    h 1 * PadicInt.toZMod (v 1) = PadicInt.toZMod (v 0)
  rw [← ha, ← hb, map_mul, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, map_sub, map_mul]
  ring

private theorem q6 (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p) (hh : h ≠ 0) :
    ∃ B : Tate p ≃ₗ[ℤ_[p]] Tate p, ∀ v, residuePair p h (B v) = PadicInt.toZMod (v 0) := by
  by_cases h0 : h 0 = 0
  · have h1 : h 1 ≠ 0 := by
      intro h1
      apply hh
      funext i
      fin_cases i
      · exact h0
      · exact h1
    obtain ⟨B, hB⟩ := q5 p (![h 1, h 0]) h1
    refine ⟨B.trans (q4 p), fun v => ?_⟩
    change h 0 * PadicInt.toZMod ((B v) 1) + h 1 * PadicInt.toZMod ((B v) 0) =
      PadicInt.toZMod (v 0)
    rw [add_comm]
    exact hB v
  · exact q5 p h h0

private def q7 (p : ℕ) [Fact p.Prime] : Tate p →ₗ[ℤ_[p]] Tate p where
  toFun v := ![(p : ℤ_[p]) * v 0, v 1]
  map_add' v w := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' r v := by
    funext i
    fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

private def q8 (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p)
    (B : Tate p ≃ₗ[ℤ_[p]] Tate p)
    (hB : ∀ v, residuePair p h (B v) = PadicInt.toZMod (v 0)) :
    Tate p →ₗ[ℤ_[p]] multNumerators p h :=
  (B.toLinearMap.comp (q7 p)).codRestrict _ (by
    intro v
    change residuePair p h (B (q7 p v)) = 0
    rw [hB]
    change PadicInt.toZMod ((p : ℤ_[p]) * v 0) = 0
    simp)

private theorem q9 (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p)
    (B : Tate p ≃ₗ[ℤ_[p]] Tate p)
    (hB : ∀ v, residuePair p h (B v) = PadicInt.toZMod (v 0)) :
    Function.Bijective (q8 p h B hB) := by
  constructor
  · intro u v huv
    have hscaled : q7 p u = q7 p v := B.injective (congrArg Subtype.val huv)
    funext i
    fin_cases i
    · exact mul_left_cancel₀ (q0 p) (congrFun hscaled 0)
    · exact congrFun hscaled 1
  · intro y
    let v := B.symm (y : Tate p)
    have hy : residuePair p h (B v) = 0 := by
      have hmem : residuePair p h (y : Tate p) = 0 := y.property
      simpa [v] using hmem
    obtain ⟨a, ha⟩ := (q1 p (v 0)).mp ((hB v).symm.trans hy)
    refine ⟨![a, v 1], Subtype.ext ?_⟩
    change B (q7 p ![a, v 1]) = (y : Tate p)
    calc
      _ = B v := by
        apply congrArg B
        funext i
        fin_cases i
        · exact ha.symm
        · rfl
      _ = y := B.apply_symm_apply _

private theorem q10 (p : ℕ) [Fact p.Prime] (h : Fin 2 → ZMod p)
    (x : Dual ℤ_[p] (Tate p)) :
    etaleQuotient p h x = (p : ℤ_[p]) • etaleCoordinates p h x := by
  rw [← (etaleCoordinates p h).map_smul]
  rfl

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_426368.main := by
  intro p hp h hh
  obtain ⟨B, hB⟩ := q6 p h hh
  let C := LinearEquiv.ofBijective _ (q9 p h B hB)
  let std := Pi.basisFun ℤ_[p] (Fin 2)
  let b := std.map B
  let c := std.map C
  have hscale (i : Fin 2) :
      (c i : Tate p) = (if i = 0 then (p : ℤ_[p]) else 1) • b i := by
    change B (q7 p (std i)) = (if i = 0 then (p : ℤ_[p]) else 1) • b i
    rw [show b i = B (std i) from Basis.map_apply std B i, ← B.map_smul]
    apply congrArg B
    funext j
    fin_cases i <;> fin_cases j <;> simp [std, q7, Pi.basisFun_apply]
  have hright (i : Fin 2) :
      multQuotient p h (b i) = (if i = 0 then 1 else (p : ℤ_[p])) • c i := by
    apply Subtype.ext
    change (p : ℤ_[p]) • b i = (if i = 0 then 1 else (p : ℤ_[p])) • (c i : Tate p)
    rw [hscale]
    split <;> simp
  have hpol (i : Fin 2) :
      descendedPolarization p h (etaleCoordinates p h (b.dualBasis i)) =
        (if i = 0 then (p : ℤ_[p]) else 1) • c.dualBasis i := by
    apply c.ext
    intro j
    have happly :
        descendedPolarization p h (etaleCoordinates p h (b.dualBasis i)) (c j) =
          b.dualBasis i (c j : Tate p) := by
      simp [descendedPolarization, LinearMap.dualMap_apply]
    rw [happly, hscale, map_smul, LinearMap.smul_apply, Basis.dualBasis_apply_self,
      Basis.dualBasis_apply_self]
    by_cases hij : j = i
    · subst j
      rfl
    · simp [hij]
  have hdual (j : Fin 2) :
      (multQuotient p h).dualMap (c.dualBasis j) =
        (if j = 0 then 1 else (p : ℤ_[p])) • b.dualBasis j := by
    apply b.ext
    intro i
    rw [LinearMap.dualMap_apply, hright, map_smul, LinearMap.smul_apply,
      Basis.dualBasis_apply_self, Basis.dualBasis_apply_self]
    by_cases hij : i = j
    · subst i
      rfl
    · simp [hij]
  have hdesc (x : Dual ℤ_[p] (Tate p)) (v : Tate p) :
      descendedPolarization p h (etaleQuotient p h x) (multQuotient p h v) =
        (p : ℤ_[p]) ^ 2 * x v := by
    rw [q10]
    simp [descendedPolarization, LinearMap.dualMap_apply, multQuotient,
      smul_eq_mul, pow_two, mul_assoc]
  refine ⟨b, c, fun i => q10 p h _, hright, hdesc, ?_, hpol, ?_⟩
  · intro P hP
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    let z := (etaleCoordinates p h).symm x
    have hz : etaleQuotient p h z = (p : ℤ_[p]) • x := by
      rw [q10]
      simp [z]
    have hv : multQuotient p h (v : Tate p) = (p : ℤ_[p]) • v := rfl
    have hcomp := (hP z v).trans (hdesc z v).symm
    rw [hz, hv] at hcomp
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hcomp
    exact mul_left_cancel₀ (q0 p) (mul_left_cancel₀ (q0 p) hcomp)
  · intro M instAdd instModule q q' hsym hsym' hcomm
    let bE := b.dualBasis
    let cE (i : Fin 2) := etaleCoordinates p h (bE i)
    let cD := c.dualBasis
    have hUpper : q (bE 1) (bE 0) = q (bE 0) (bE 1) := hsym _ _
    have hBottom : q' (cE 0) (cD 1) = (p : ℤ_[p]) • q' (cE 1) (cD 0) := by
      have hs := hsym' (cE 0) (cE 1)
      change q' (cE 0) (descendedPolarization p h (etaleCoordinates p h (b.dualBasis 1))) =
        q' (cE 1) (descendedPolarization p h (etaleCoordinates p h (b.dualBasis 0))) at hs
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simpa only [hpol, h10, if_false, if_true, one_smul,
        map_smul, bE, cE, cD, eq_self] using hs
    refine ⟨q (bE 0) (bE 0), q (bE 1) (bE 1), q (bE 0) (bE 1),
      q' (cE 0) (cD 0), q' (cE 1) (cD 1), q' (cE 1) (cD 0), ?_, ?_, ?_⟩
    · funext i j
      fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · exact hUpper
      · rfl
    · funext i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hBottom
      · rfl
      · rfl
    · intro i j
      have hc := hcomm (bE i) (cD j)
      change q' (etaleQuotient p h (b.dualBasis i)) (c.dualBasis j) =
        q (b.dualBasis i) ((multQuotient p h).dualMap (c.dualBasis j)) at hc
      rw [q10, hdual, map_smul, map_smul, LinearMap.smul_apply] at hc
      exact hc

end
