import OMAStatements.S_mo_273981
import Mathlib

open Matrix Polynomial MvPolynomial
open OMA.S_mo_273981

namespace OMA
open Matrix Polynomial MvPolynomial OMA.S_mo_273981

private abbrev R := MvPolynomial (CoeffIdx 1 1) ℂ

private abbrev D := TrivSqZeroExt ℂ ℂ

private noncomputable def a : R := MvPolynomial.X (0,0,0)

private noncomputable def b : R := MvPolynomial.X (0,0,1)

private def e : D := ⟨0,1⟩

private noncomputable def f : R →+* D :=
  MvPolynomial.eval₂Hom (algebraMap ℂ D) (fun k => if k.2.2 = 0 then 1 else e)

private lemma entry (i j : Fin 1) : involutionEq 1 1 i j =
    Polynomial.C (a^2-1) - Polynomial.monomial 2 (b^2) := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i; subst j
  simp [involutionEq, genericMatrix, Matrix.mul_apply, Fin.sum_univ_two,
    ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.add_comp,
    Polynomial.mul_comp, a, b]
  ring

private lemma square_mem : b^2 ∈ involutionIdeal 1 1 := by
  have h : -(b^2) ∈ involutionIdeal 1 1 := by
    apply Ideal.subset_span
    refine ⟨0,0,2,?_⟩
    rw [entry, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_monomial]
    simp
  simpa using (involutionIdeal 1 1).neg_mem h

private lemma vanishes : involutionIdeal 1 1 ≤ RingHom.ker f := by
  apply Ideal.span_le.mpr
  rintro z ⟨i,j,d,rfl⟩
  change f ((involutionEq 1 1 i j).coeff d) = 0
  rw [entry]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_monomial]
  have ha : f a = 1 := by simp [f,a]
  have hb : f b = e := by simp [f,b]
  have he : e^2 = 0 := by
    aesop
  grind

theorem disproof : ¬ (type_of% @OMA.S_mo_273981.main) := by
  intro h
  let q := Ideal.Quotient.mk (involutionIdeal 1 1)
  have hn : IsNilpotent (q b) := ⟨2, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr square_mem⟩
  have hz := (isReduced_iff _).mp (h 1 1) _ hn
  have hk := vanishes (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  change f b = 0 at hk
  have he : e = 0 := by simpa [f,b] using hk
  have := congrArg (fun x : D => x.snd) he
  simpa [e] using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273981.main) := by
  intro h
  let q := Ideal.Quotient.mk (involutionIdeal 1 1)
  have hn : IsNilpotent (q b) := ⟨2, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr square_mem⟩
  have hz := (isReduced_iff _).mp (h 1 1) _ hn
  have hk := vanishes (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  change f b = 0 at hk
  have he : e = 0 := by simpa [f,b] using hk
  have := congrArg (fun x : D => x.snd) he
  simpa [e] using this

end OMA
