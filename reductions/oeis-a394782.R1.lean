import OMAStatements.S_oeis_a394782

-- Reduction oeis-a394782.R1 of A394782: a(n) is the largest prime of the form prime(n)#/d + d where p# denotes the product of all primes <= p and d divides prime(n)#.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a394782_R1

open OMA.S_oeis_a394782

/-- Every greatest element at stage `n` is bounded by the primorial plus one. -/
def H1 : Prop :=
  ∀ n x : ℕ, IsGreatest (S n) x → x ≤ primorial (pr n) + 1

/-- A small divisor giving a prime at the next stage suffices for strict growth. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, d ∣ primorial (pr (n + 1)) ∧ d < pr (n + 1) ∧
    (primorial (pr (n + 1)) / d + d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394782.main := by
  intro hUpper hSmall n x y hn hx hy
  obtain ⟨d, hdvd, hdr, hprime⟩ := hSmall n hn
  have hpr : pr n < pr (n + 1) := by
    unfold pr
    simpa using (Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (show n - 1 < n by omega))
  have hrprime : (pr (n + 1)).Prime := by
    exact Nat.prime_nth_prime (n + 1 - 1)
  have hnot : ¬ pr (n + 1) ∣ primorial (pr n) := by
    intro h
    have := (hrprime.dvd_primorial_iff).mp h
    omega
  have hprodDvd : primorial (pr n) * pr (n + 1) ∣ primorial (pr (n + 1)) :=
    (hrprime.coprime_iff_not_dvd.mpr hnot).symm.mul_dvd_of_dvd_of_dvd
      (primorial_dvd_primorial hpr.le) hrprime.dvd_primorial
  have hprodLe : primorial (pr n) * pr (n + 1) ≤ primorial (pr (n + 1)) :=
    Nat.le_of_dvd (primorial_pos _) hprodDvd
  obtain ⟨k, hk⟩ := hdvd
  have hdpos : 0 < d := by
    by_contra h
    have hdzero : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    simp at hk
    have := primorial_pos (pr (n + 1))
    omega
  have hmul : d * primorial (pr n) < d * k := by
    calc
      d * primorial (pr n) < primorial (pr n) * pr (n + 1) := by
        simpa [Nat.mul_comm] using
          (Nat.mul_lt_mul_of_pos_right hdr (primorial_pos (pr n)))
      _ ≤ d * k := by rw [← hk]; exact hprodLe
  have hPk : primorial (pr n) < k := (Nat.mul_lt_mul_left hdpos).mp hmul
  have hdiv : primorial (pr (n + 1)) / d = k := by
    rw [hk, Nat.mul_div_right _ hdpos]
  have hmem : primorial (pr (n + 1)) / d + d ∈ S (n + 1) := by
    exact ⟨hprime, d, ⟨k, hk⟩, rfl⟩
  have hle := hy.2 hmem
  rw [hdiv] at hle
  have := hUpper n x hx
  omega

end OMA.R_oeis_a394782_R1
