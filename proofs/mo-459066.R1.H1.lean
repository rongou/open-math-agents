import OMAReductions.R_mo_459066_R1

/- Credit: @bigdegenenergy. -/

open NumberField IsDedekindDomain Polynomial
open scoped TensorProduct

private theorem baseChange_isField {K F : Type*} [Field K] [Field F] [Algebra K F]
    (p : K[X]) (hp : Irreducible (p.map (algebraMap K F))) :
    IsField (F ⊗[K] AdjoinRoot p) := by
  let e := Algebra.TensorProduct.rid K F F
  let q := p.map (Algebra.TensorProduct.includeRight : K →ₐ[K] F ⊗[K] K).toRingHom
  have hcomp : e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : K →ₐ[K] F ⊗[K] K).toRingHom =
      algebraMap K F := by
    ext x
    change e (1 ⊗ₜ[K] x) = algebraMap K F x
    simp [e, Algebra.smul_def]
  have hq : q.map e.toRingEquiv.toRingHom = p.map (algebraMap K F) := by
    simp only [q, Polynomial.map_map, hcomp]
  let iso := (AdjoinRoot.tensorAlgEquiv p q rfl).trans
    (AdjoinRoot.mapAlgEquiv e q (p.map (algebraMap K F)) (by
      change Associated (q.map e.toRingEquiv.toRingHom) (p.map (algebraMap K F))
      rw [hq]))
  letI : Fact (Irreducible (p.map (algebraMap K F))) := ⟨hp⟩
  exact iso.toRingEquiv.toMulEquiv.isField (Field.toIsField _)

theorem OMA.solution : OMA.R_mo_459066_R1.H1 := by
  classical
  intro K _ _ v
  let F := v.adicCompletion K
  obtain ⟨a, ha⟩ := v.valuation_exists_uniformizer K
  -- The valuation exponent of a square cannot be −1.
  have hlocal : ∀ b : F, b ^ 2 ≠ algebraMap K F a := by
    intro b hb
    let w : Valuation F (WithZero (Multiplicative ℤ)) := Valued.v
    have hval : w (algebraMap K F a) = WithZero.exp (-1 : ℤ) := by
      change Valued.v (a : v.adicCompletion K) = _
      rw [IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe, ha]
    have hpow := congrArg w hb
    rw [map_pow, hval] at hpow
    have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hpow
    rw [WithZero.log_pow, WithZero.log_exp, two_nsmul] at hlog
    omega
  have hglobal : ∀ b : K, b ^ 2 ≠ a := by
    intro b hb
    exact hlocal (algebraMap K F b) (by rw [← map_pow, hb])
  let p : K[X] := X ^ 2 - C a
  letI : Fact (Irreducible p) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two hglobal⟩
  letI : Module.Finite K (AdjoinRoot p) :=
    (monic_X_pow_sub_C a (by decide : 2 ≠ 0)).finite_adjoinRoot
  let f : AdjoinRoot p →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let L := f.fieldRange
  let e : AdjoinRoot p ≃ₐ[K] L := f.equivFieldRange
  have hdim : Module.finrank K L = 2 := by
    rw [← e.toLinearEquiv.finrank_eq]
    exact finrank_quotient_span_eq_natDegree.trans natDegree_X_pow_sub_C
  letI : Algebra.IsQuadraticExtension K L := ⟨hdim⟩
  refine ⟨L, hdim, inferInstance, ?_⟩
  have hirr : Irreducible (p.map (algebraMap K F)) := by
    simpa [p] using X_pow_sub_C_irreducible_of_prime Nat.prime_two hlocal
  let iso := (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : F ≃ₐ[K] F)).trans
    (Algebra.TensorProduct.comm K (AdjoinRoot p) F)
  exact iso.toRingEquiv.toMulEquiv.isField (baseChange_isField p hirr)
