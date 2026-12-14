import OMAStatements.S_mo_130313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_130313.main := by
  have _ : Countable (PrimeSpectrum ℤ) := Function.Injective.countable
    (f := fun p : PrimeSpectrum ℤ => Submodule.IsPrincipal.generator p.asIdeal) fun p q h =>
      PrimeSpectrum.ext (by dsimp only at h; rw [← Ideal.span_singleton_generator p.asIdeal, ← Ideal.span_singleton_generator q.asIdeal, h])
  have _ : Subsingleton (PrimeSpectrum ℝ) := ⟨fun p q => PrimeSpectrum.ext <|
    ((Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top).trans
      ((Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top).symm⟩
  have _ : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  have _ : Infinite (PrimeSpectrum ℤ) := Infinite.of_injective
    (fun p : {p : ℕ // p.Prime} => (⟨Ideal.span {(p.1 : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast p.2.ne_zero)).2 (Nat.prime_iff_prime_int.1 p.2)⟩ : PrimeSpectrum ℤ))
    fun p q h => Subtype.ext <| by
      have h1 : Ideal.span {(p.1 : ℤ)} = Ideal.span {(q.1 : ℤ)} := congrArg PrimeSpectrum.asIdeal h
      simpa [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] using h1
  let e := PrimeSpectrum.primeSpectrumProd ℤ ℝ
  exact ⟨ℤ × ℝ, inferInstance,
    ⟨fun _ => not_countable (α := ℝ) (Function.Injective.countable (f := fun x : ℝ => ((0 : ℤ), x)) fun _ _ h => by simpa using h)⟩,
    Function.Injective.countable e.injective, Infinite.of_injective e.symm e.symm.injective⟩
