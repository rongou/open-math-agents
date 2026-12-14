import OMAStatements.S_mo_210042
import Mathlib

open Polynomial in
theorem OMA.unit_210042 {K : Type*} [Field K] (c : K) :
    Function.Surjective (fun f : K[X] => (C c * X - 1) * f) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h 1
    have hu : IsUnit (C c * X - 1) := IsUnit.of_mul_eq_one _ hf
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 hu
    have := congrArg (fun p : K[X] => p.coeff 1) hr
    simpa [Polynomial.coeff_C, Polynomial.coeff_one] using this.symm
  · rintro rfl g
    refine ⟨-g, ?_⟩
    simp

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _ t locus
  have hloc : locus = {p | t ∈ p.asIdeal} := by
    ext p
    change Function.Surjective _ ↔ _
    rw [OMA.unit_210042, Ideal.algebraMap_residueField_eq_zero]
    rfl
  have hXp : (Ideal.span {(X : k[X])}).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X
  refine ⟨hloc, ⟨⟨Ideal.span {X}, hXp⟩, ?_⟩, ?_⟩
  · rw [hloc]; exact Ideal.subset_span (Set.mem_singleton _)
  · rw [hloc]
    intro hopen
    have hirr := (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum k[X])).isPreirreducible
    have h1 : (Set.univ ∩ {p : PrimeSpectrum k[X] | t ∈ p.asIdeal}).Nonempty :=
      ⟨⟨Ideal.span {X}, hXp⟩, trivial, Ideal.subset_span (Set.mem_singleton _)⟩
    have h2 : (Set.univ ∩ (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum k[X]))).Nonempty := by
      refine ⟨⟨⊥, Ideal.isPrime_bot⟩, trivial, ?_⟩
      simp [PrimeSpectrum.mem_basicOpen, t, Polynomial.X_ne_zero]
    obtain ⟨p, -, hp1, hp2⟩ := hirr _ _ hopen (PrimeSpectrum.basicOpen t).isOpen h1 h2
    exact hp2 hp1
