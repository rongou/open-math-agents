import OMAStatements.S_oeis_a249679

-- Reduction oeis-a249679.R1 of A249679: Terms of A007504 divisible by 3.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Route to Greathouse's asymptotic conjecture a(n) ~ 4.5 n^2 log n

Write `S m` for the sum of the first `m` primes (A007504, `S 0 = 0`) and let
`k n = Nat.nth (fun m => 3 ∣ S m) (n - 1)` be the index of the `n`-th partial sum
divisible by 3, so that `a n = S (k n)` by definition (`a` has offset 1 and its
first term is `S 0 = 0`).

The proof below composes two independent inputs.

* `H2` is the classical asymptotic for the sum of the first `m` primes,
  `S m ~ (1/2) m^2 log m`, proved from the prime number theorem and partial
  summation (`p_m ~ m log m` and `sum_{m' <= m} m' log m' ~ (1/2) m^2 log m`).
  This standard theorem is not in Mathlib.

* `H1` is the distributional input for the divisibility pattern: the index of the
  `n`-th partial sum divisible by 3 satisfies `k n ~ 3 n`.  Equivalently, the set
  `{m : 3 ∣ S m}` has natural density `1/3`; this is the genuinely open
  combinatorial part (the residues of the primes modulo 3 are not controlled in
  order by the prime number theorem in arithmetic progressions).

`main` is the analytic assembly: substituting `m = k n ~ 3 n` into `S m ~ 1/2 m^2 log m`
and using `log (3n) / log n → 1` gives the announced constant
`(1/2) * 3^2 = 4.5`.

The asymptotic is numerically consistent: for `n = 10^6` one has
`k n / n = 2.99888` and `a n / (4.5 n^2 log n) = 1.1663`, decreasing towards 1
as the `log (3n)/log n` correction predicts.
-/

namespace OMA.R_oeis_a249679_R1

open Filter Asymptotics
open scoped Topology

/-- A real sequence tending to `atTop` whose values are natural numbers gives a
natural-number sequence tending to `atTop`. -/
private theorem tendsto_nat_of_tendsto_real {u : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ => (u n : ℝ)) atTop atTop) : Tendsto u atTop atTop := by
  rw [tendsto_atTop] at h ⊢
  intro b
  filter_upwards [h b] with n hn
  exact_mod_cast hn

/-- `Real.log` of a positive constant multiple of `n` is asymptotic to `Real.log n`. -/
private theorem log_mul_const_equiv (c : ℝ) (hc : 0 < c) :
    (fun n : ℕ => Real.log (c * (n : ℝ))) ~[atTop] (fun n : ℕ => Real.log (n : ℝ)) := by
  have hcongr : (fun n : ℕ => Real.log (c * (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => Real.log c + Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      exact ne_of_gt this
    rw [Real.log_mul hc.ne' hn0]
  have hnorm : Tendsto (fun n : ℕ => ‖Real.log (n : ℝ)‖) atTop atTop := by
    apply Tendsto.congr' _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    simp [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h := IsEquivalent.const_add_of_norm_tendsto_atTop
    (u := fun n : ℕ => Real.log (n : ℝ)) (v := fun n : ℕ => Real.log (n : ℝ))
    (c := Real.log c) IsEquivalent.refl hnorm
  exact h.congr_left hcongr.symm


/-- The index of the `n`-th term of A007504 divisible by 3 grows like `3 n`
(equivalently, the set of such indices has density `1/3`). -/
def H1 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (Nat.nth (fun m => 3 ∣ OMA.S_oeis_a249679.S m) (n - 1) : ℝ))
    (fun n : ℕ => 3 * (n : ℝ))

/-- The sum of the first `m` primes is asymptotic to `(1/2) m^2 log m`
(a standard consequence of the prime number theorem). -/
def H2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun m : ℕ => (OMA.S_oeis_a249679.S m : ℝ))
    (fun m : ℕ => (1 / 2 : ℝ) * (m : ℝ) ^ 2 * Real.log (m : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249679.main := by
  intro h1 h2
  have ha : (fun n : ℕ => (OMA.S_oeis_a249679.a n : ℝ)) =
      (fun n : ℕ => (OMA.S_oeis_a249679.S
        (Nat.nth (fun m => 3 ∣ OMA.S_oeis_a249679.S m) (n - 1)) : ℝ)) := rfl
  have h3n : Tendsto (fun n : ℕ => 3 * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) tendsto_natCast_atTop_atTop
  have hkR : Tendsto
      (fun n : ℕ => (Nat.nth (fun m => 3 ∣ OMA.S_oeis_a249679.S m) (n - 1) : ℝ))
      atTop atTop := h1.symm.tendsto_atTop h3n
  have hk : Tendsto (fun n : ℕ => Nat.nth (fun m => 3 ∣ OMA.S_oeis_a249679.S m) (n - 1))
      atTop atTop := tendsto_nat_of_tendsto_real hkR
  have hcomp := h2.comp_tendsto hk
  have hsq : (fun n : ℕ =>
        ((Nat.nth (fun m => 3 ∣ OMA.S_oeis_a249679.S m) (n - 1) : ℝ)) ^ 2)
      ~[atTop] (fun n : ℕ => (9 : ℝ) * (n : ℝ) ^ 2) := by
    have h := h1.pow 2
    refine h.trans_eventuallyEq ?_
    filter_upwards with n
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  have hconst : (fun _ : ℕ => (1 / 2 : ℝ)) ~[atTop] (fun _ : ℕ => (1 / 2 : ℝ)) :=
    IsEquivalent.refl
  have hhalf : (fun n : ℕ =>
        (1 / 2 : ℝ) * ((Nat.nth (fun m => 3 ∣ OMA.S_oeis_a249679.S m) (n - 1) : ℝ)) ^ 2)
      ~[atTop] (fun n : ℕ => (9 / 2 : ℝ) * (n : ℝ) ^ 2) := by
    have h := hconst.mul hsq
    refine h.trans_eventuallyEq ?_
    filter_upwards with n
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  have hlog : (fun n : ℕ =>
        Real.log (Nat.nth (fun m => 3 ∣ OMA.S_oeis_a249679.S m) (n - 1) : ℝ))
      ~[atTop] (fun n : ℕ => Real.log (n : ℝ)) :=
    (h1.log h3n).trans (log_mul_const_equiv 3 (by norm_num))
  have hfin := hhalf.mul hlog
  rw [ha]
  exact hcomp.trans hfin

end OMA.R_oeis_a249679_R1
