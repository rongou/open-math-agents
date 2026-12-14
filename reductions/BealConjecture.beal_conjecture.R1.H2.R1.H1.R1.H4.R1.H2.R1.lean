import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1

-- Reduction BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2.R1 of step BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2
-- Credit: @Anthial

/-!
# Splitting the (4,4,p) step with p ≡ 3 (mod 4) by parity

Step BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2 says: for positive
`A, B, C`, prime `p > 2` with `p ≡ 3 (mod 4)` and `A, B` coprime,
`A^4 + B^4 ≠ C^p`. Split by the parity of `A, B`:

* `H1` — the both-odd island. Elementary (harvested with an in-file proof):
  odd `x` gives `x^4 ≡ 1 (mod 16)`, so `A^4 + B^4 ≡ 2 (mod 16)`. If `C` is
  odd then `C^p ≡ (C mod 16)^3 (mod 16)` is odd (since `x ↦ x^3` permutes the
  eight odd residue classes mod 16), and if `C` is even then `C^3 ≡ 0` or `8`
  and `C^p ≡ 0 (mod 16)` for `p ≥ 4`; in no case is `C^p ≡ 2 (mod 16)`.
* `H2` — the even/odd island: `A` even, `B` odd (the coprime case with exactly
  one even side, up to swapping). This is the classical quartic-sum core:
  `A^4 + B^4 = C^p` with `C` odd. For `p = 3` this is Euler's theorem that
  `x^4 + y^4 = z^3` has no nonzero coprime solutions (infinite descent,
  Euler 1780 / modern treatments); for general prime `p` it is a case of the
  generalized Fermat equation of signature `(4,4,p)`, settled by
  Darmon-Merel / Ellenberg-type modular methods. Published wall.

`main` wires the two islands (swapping `A, B` in the odd/even case) and is
kernel-checked.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    A.Coprime B → A % 2 = 1 → B % 2 = 1 → A^4 + B^4 ≠ C^p

def H2 : Prop :=
  ∀ A B C p : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    A.Coprime B → A % 2 = 0 → B % 2 = 1 → A^4 + B^4 ≠ C^p

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 A B C p hA hB hC hp hprime hcop hp3
  by_cases hAe : A % 2 = 0
  · have hBo : B % 2 = 1 := by
      by_contra h
      have hd : 2 ∣ Nat.gcd A B := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hAe) (Nat.dvd_of_mod_eq_zero (by omega))
      rw [hcop] at hd
      exact absurd hd (by norm_num)
    exact h2 A B C p hA hB hC hp hprime hcop hAe hBo
  · have hAo : A % 2 = 1 := by omega
    by_cases hBo : B % 2 = 1
    · exact h1 A B C p hA hB hC hp hprime hcop hAo hBo
    · have hBe : B % 2 = 0 := by omega
      have hswap := h2 B A C p hB hA hC hp hprime
        (Nat.coprime_comm.mp hcop) hBe hAo
      rw [add_comm] at hswap
      exact hswap

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1
