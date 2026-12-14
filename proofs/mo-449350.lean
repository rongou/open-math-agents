import OMAStatements.S_mo_449350
import Mathlib

open OMA.S_mo_449350

theorem OMA.solution : type_of% @OMA.S_mo_449350.main := by
  classical
  intro I hI
  letI : I.IsPrime := hI
  let R := TargetCoordinates ⧸ I
  let F := FractionRing R
  let K := AlgebraicClosure F
  letI : Algebra ℂ F := ((algebraMap R F).comp (algebraMap ℂ R)).toAlgebra
  letI : Algebra ℂ K := ((algebraMap F K).comp (algebraMap ℂ F)).toAlgebra
  let j : R →+* K := (algebraMap F K).comp (algebraMap R F)
  have hj : Function.Injective j :=
    (algebraMap F K).injective.comp (IsFractionRing.injective R F)
  let x : Fin 3 → K := fun i => j (Ideal.Quotient.mk I (MvPolynomial.X i))
  have hy (i : Fin 3) : ∃ y : K, y ^ 2 = x i ^ 3 - x i :=
    IsAlgClosed.exists_pow_nat_eq _ (by decide)
  choose y hy using hy
  let e : ProductCoordinates →ₐ[ℂ] K := MvPolynomial.aeval (Sum.elim x y)
  let J : Ideal ProductCoordinates := RingHom.ker e.toRingHom
  refine ⟨J, RingHom.ker_isPrime _, ?_, ?_⟩
  · intro i
    change e (weierstrass i) = 0
    simp [e, weierstrass, hy i]
  · let q : TargetCoordinates →ₐ[ℂ] K :=
      { j.comp (Ideal.Quotient.mk I) with
        commutes' := fun c => rfl }
    have he' : e.comp xPullback = q := by
      ext i
      simp [xPullback, e, q, x]
    ext p
    change e (xPullback p) = 0 ↔ p ∈ I
    have hep : e (xPullback p) = j (Ideal.Quotient.mk I p) :=
      DFunLike.congr_fun he' p
    rw [hep, ← map_zero j, hj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

