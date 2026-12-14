import OMAReductions.R_oeis_a348514_R1

/-!
# Reduction of oeis-a348514.R1.H2 (large shift coefficient)

Target: `OMA.R_oeis_a348514_R1.H2`, the composite squarefree case of A348514.

We suppose `primeShift d * primeShift s ^ 2 = 2 * d * s ^ 2 + 1` with `1 < s`.
Since `primeShift s >= s` and `primeShift d` is odd, any composite squarefree `d`
with `2 * d < primeShift d` is impossible: from the equation `primeShift d * s ^ 2
<= 2 * d * s ^ 2 + 1`, while `(2 * d + 1) * s ^ 2 <= primeShift d * s ^ 2` and
`2 * d * s ^ 2 + 1 < (2 * d + 1) * s ^ 2` because `s >= 2`.

So the only surviving `d` are those with `primeShift d <= 2 * d`. We split this
residual by the parity of `d` into two hypotheses so that both cases can be
attacked independently. In particular `6 | d` (indeed `2 * 3 | d`) is removed
completely, since `primeShift d >= (3/2) * (5/3) * d = 5 * d / 2 > 2 * d`.
-/

namespace OMA.R_oeis_a348514_R1_H2_R1

open OMA.S_oeis_a348514

lemma odd_nextPrime {p : ℕ} (hp : 2 ≤ p) : Odd (nextPrime p) := by
  have hs := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have h3 : 3 ≤ nextPrime p := by
    change 3 ≤ Nat.find _
    have := hs.1
    omega
  have hne : nextPrime p ≠ 2 := by
    change Nat.find _ ≠ 2
    omega
  exact hs.2.odd_of_ne_two hne

lemma odd_prod_primeFactors (d : ℕ) : Odd (primeShift d) := by
  unfold primeShift
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one ?_
  intro p hp
  exact Odd.pow (odd_nextPrime (by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    omega))

/-- Size obstruction: the equation is impossible when `2 * d < primeShift d`. -/
lemma size_contra {d s : ℕ} (hd : 1 < d) (hs : 1 < s)
    (h : primeShift d * primeShift s ^ 2 = 2 * d * s ^ 2 + 1)
    (hgt : 2 * d < primeShift d) : False := by
  have hodd := odd_prod_primeFactors d
  have hc : 2 * d + 1 ≤ primeShift d := by
    have hmod : primeShift d % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hx4 : 4 ≤ s ^ 2 := by nlinarith
  have hge : s ≤ primeShift s := OMA.R_oeis_a348514_R1.shift_ge (by omega)
  have hy2 : s ^ 2 ≤ primeShift s ^ 2 := Nat.pow_le_pow_left hge 2
  have h1 : primeShift d * s ^ 2 ≤ 2 * d * s ^ 2 + 1 := by
    calc primeShift d * s ^ 2 ≤ primeShift d * primeShift s ^ 2 :=
          Nat.mul_le_mul_left _ hy2
      _ = 2 * d * s ^ 2 + 1 := h
  have h2 : 2 * d * s ^ 2 + 1 < (2 * d + 1) * s ^ 2 := by nlinarith
  have h3 : (2 * d + 1) * s ^ 2 ≤ primeShift d * s ^ 2 := Nat.mul_le_mul_right _ hc
  exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)) (lt_irrefl _)

/-- Residual case: `d` odd and `primeShift d <= 2 * d`. -/
def H1 : Prop := ∀ d s : ℕ, 1 < d → Squarefree d → ¬ d.Prime → 1 < s → s.Coprime 6 →
  primeShift d ≤ 2 * d → Odd d →
  ((primeShift d) % 8 = (2*d+1) % 8 ∧ IsSquare (primeShift d : ZMod (2*d)) ∧
    IsSquare (-(2*(d : ZMod (primeShift d))))) → primeShift d * primeShift s ^ 2 ≠ 2*d*s^2+1

/-- Residual case: `d` even and `primeShift d <= 2 * d`. -/
def H2 : Prop := ∀ d s : ℕ, 1 < d → Squarefree d → ¬ d.Prime → 1 < s → s.Coprime 6 →
  primeShift d ≤ 2 * d → ¬ Odd d →
  ((primeShift d) % 8 = (2*d+1) % 8 ∧ IsSquare (primeShift d : ZMod (2*d)) ∧
    IsSquare (-(2*(d : ZMod (primeShift d))))) → primeShift d * primeShift s ^ 2 ≠ 2*d*s^2+1

theorem main : H1 → H2 → OMA.R_oeis_a348514_R1.H2 := by
  intro h1 h2 d s hd hsf hnp hs hcop hloc
  by_cases hle : primeShift d ≤ 2 * d
  · by_cases hodd : Odd d
    · exact h1 d s hd hsf hnp hs hcop hle hodd hloc
    · exact h2 d s hd hsf hnp hs hcop hle hodd hloc
  · intro heq
    exact size_contra hd hs heq (by omega)

end OMA.R_oeis_a348514_R1_H2_R1
