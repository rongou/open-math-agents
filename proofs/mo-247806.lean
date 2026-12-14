import OMAStatements.S_mo_247806

open OMA.S_mo_247806

theorem OMA.solution : type_of% @OMA.S_mo_247806.main := by
  classical
  intro s hs
  let f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s
  let A : Set ℕ := {1}
  let B : Set ℕ := {n | 1 < n ∧ ¬ n.Prime}
  let C : Set ℕ := {n | n.Prime}
  have hf : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hA := hf.indicator A
  have hB := hf.indicator B
  have hC := hf.indicator C
  have hzero : f 0 = 0 := by
    simp [f, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
  have hone : f 1 = 1 := by simp [f]
  have hpart (n : ℕ) : f n =
      (A.indicator f n + B.indicator f n) + C.indicator f n := by
    by_cases h0 : n = 0
    · subst n
      simp [A, B, C, hzero, Nat.not_prime_zero]
    by_cases h1 : n = 1
    · subst n
      simp [A, B, C, Nat.not_prime_one]
    have hn : 1 < n := by omega
    by_cases hp : n.Prime <;> simp [A, B, C, h1, hn, hp]
  have hsingle : (∑' n, A.indicator f n) = 1 := by
    rw [tsum_eq_single 1]
    · simpa [A] using hone
    · intro n hn
      simp [A, hn]
  change 1 + (∑' n : B, f n) + (∑' n : C, f n) = riemannZeta s
  rw [tsum_subtype B f, tsum_subtype C f, ← hsingle,
    ← hA.tsum_add hB, ← (hA.add hB).tsum_add hC,
    zeta_eq_tsum_one_div_nat_cpow hs]
  exact tsum_congr (fun n => (hpart n).symm)
