import OMAStatements.S_mo_383403

-- Problem: mo-383403 (statement written in this run, statements/mo-383403.lean)
-- Credit: @julianibarz

open scoped BigOperators
open OMA.S_mo_383403

theorem OMA.solution : type_of% @OMA.S_mo_383403.main := by
  intro C _ empty s hsum
  let f : ℕ → ℂ := fun n => (cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s)
  have hzero : f 0 = 0 := by simp [f, cycleCoefficient]
  have hone : f 1 = 1 := by simp [f, cycleCoefficient]
  have hmul : ∀ {x y : ℕ}, x.Coprime y → f (x * y) = f x * f y := by
    intro x y hxy
    by_cases hx : x = 0
    · simp [hx, hzero]
    by_cases hy : y = 0
    · simp [hy, hzero]
    have hcoeff : cycleCoefficient C (x * y) = cycleCoefficient C x * cycleCoefficient C y := by
      simp only [cycleCoefficient, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy)]
      rw [Nat.factorization_mul_of_coprime hxy]
      exact Finsupp.prod_add_index_of_disjoint hxy.disjoint_primeFactors _
    simp only [f, hcoeff, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hprime (p : Nat.Primes) (k : ℕ) :
      f ((p : ℕ) ^ k) = (Nat.card (C p k) : ℂ) * (p : ℕ) ^ (-(k : ℂ) * s) := by
    have hp : (p : ℕ).Prime := p.property
    have hcoeff : cycleCoefficient C ((p : ℕ) ^ k) = Nat.card (C p k) := by
      rw [cycleCoefficient, if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
        Finsupp.prod_single_index (empty p)]
    simpa only [f, hcoeff, Nat.cast_pow, neg_mul, mul_neg] using
      congrArg (fun z : ℂ => (Nat.card (C p k) : ℂ) * z)
        (Complex.natCast_cpow_natCast_mul p k (-s)).symm
  simpa only [hprime] using EulerProduct.eulerProduct_tprod hone hmul hsum hzero
