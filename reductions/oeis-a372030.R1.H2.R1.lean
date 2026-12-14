import OMAReductions.R_oeis_a372030_R1

-- Reduction oeis-a372030.R1.H2.R1 of step oeis-a372030.R1.H2
-- Credit: @sn31122
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step asks for arbitrarily large values divisible by p, for every p ≥ 3. The proof splits
-- along the modulus.
--
-- H1 (small moduli 3..7): if no value at least T is divisible by p, the greedy rule forces every
-- new odd term a(2k+1) to lie less than p above an earlier value in the class of a(k). Block
-- counting then caps the growth of the running maximum, and the cap is incompatible with the
-- density of distinct non-multiples. For p ≤ 7 the counting closes.
--
-- H2 (moduli p ≥ 8, exact form): it suffices to refute the configuration in which, beyond a
-- threshold, exactly the multiples of p are missing and every non-multiple occurs. The reduction
-- theorem below derives the general statement by strong induction on p: a permanently missing
-- non-multiple v makes the range eventually closed under adding v, so large values avoid every
-- multiple of g = gcd(v, p), where 1 < g < p. Then the case g = 2 is excluded by parity
-- (a(2k+1) = a(2k) + a(k)) and the case g ≥ 3 by the induction hypothesis.

namespace OMA.R_oeis_a372030_R1_H2_R1

open OMA.S_oeis_a372030

/-- Small moduli: arbitrarily large values divisible by p, for each p from 3 to 7. -/
def H1 : Prop :=
  ∀ p : ℕ, 3 ≤ p → p ≤ 7 → ∀ T : ℕ, ∃ n : ℕ, 0 < n ∧ T ≤ a n ∧ p ∣ a n

/-- Moduli p ≥ 8: it is impossible that, beyond a threshold T, no value is divisible by p while
every positive non-multiple of p is a value. -/
def H2 : Prop :=
  ∀ p : ℕ, 8 ≤ p → ∀ T : ℕ,
    ¬ ((∀ n : ℕ, 0 < n → T ≤ a n → ¬ p ∣ a n) ∧
      (∀ v : ℕ, 0 < v → ¬ p ∣ v → ∃ n : ℕ, 0 < n ∧ a n = v))

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1.H2 := by
  intro h1 h2 p hp T
  by_contra hcon
  push Not at hcon
  have hinf : ∀ N, ∃ v ≥ N, ¬(v ∈ a '' Set.Ioi 0) := by
    intro N
    refine ⟨p * (N + T + 1), by nlinarith, ?_⟩
    rintro ⟨n, hn, hval⟩
    have hT : T ≤ a n := by rw [hval]; nlinarith
    exact hcon n hn hT (by rw [hval]; exact dvd_mul_right _ _)
  obtain ⟨q, hq3, hdiv, T', hT'⟩ := OMA.R_oeis_a372030_R1.missing_multiples hinf
  have hout : ∀ n : ℕ, 0 < n → T' ≤ a n → ¬ q ∣ a n := fun n hn hT hq =>
    (hT' (a n) hT).mpr hq ⟨n, hn, rfl⟩
  have hin : ∀ v : ℕ, 0 < v → ¬ q ∣ v → ∃ n : ℕ, 0 < n ∧ a n = v := by
    intro v hv hnq
    by_contra hne
    push Not at hne
    exact hnq (hdiv v hv (by rintro ⟨n, hn, hnv⟩; exact hne n hn hnv))
  by_cases hq7 : q ≤ 7
  · obtain ⟨n, hn, hT, hd⟩ := h1 q hq3 hq7 T'
    exact hout n hn hT hd
  · exact h2 q (by omega) T' ⟨hout, hin⟩

end OMA.R_oeis_a372030_R1_H2_R1
