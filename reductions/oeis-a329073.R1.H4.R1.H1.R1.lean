import OMAReductions.R_oeis_a329073_R1_H4_R1

-- Reduction oeis-a329073.R1.H4.R1.H1.R1 of step oeis-a329073.R1.H4.R1.H1
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Step H1 is the conjunction of Sun's three congruences for sum_{n<p} A179524(n),
-- A179524(n) = sum_{k<=n} (-4)^k C(n,k)^2 C(n-k,k)^2 (formal-conjectures OeisA179524.conjecture1,
-- conjecture2, conjecture3, with the sequence written out). The three cases are split into H1, H2, H3,
-- each stated exactly as the corresponding conjecture, because their Lean proofs (on main as
-- proofs/OeisA179524.conjecture1-3.lean, ported to these steps) do not fit into one file of 512 KiB.

namespace OMA.R_oeis_a329073_R1_H4_R1_H1_R1

/-- `p = 1, 9 (mod 20)`, `p = x^2 + 5y^2`: `sum_{n<p} A179524(n) = 4x^2 - 2p (mod p^2)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ((p : ℤ) ≡ 1 [ZMOD 20] ∨ (p : ℤ) ≡ 9 [ZMOD 20]) →
    ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 ≡
        4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]

/-- `p = 3, 7 (mod 20)`, `2p = x^2 + 5y^2`: `sum_{n<p} A179524(n) = 2x^2 - 2p (mod p^2)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ((p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20]) →
    ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      ∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 ≡
        2 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]

/-- `p = 11, 13, 17, 19 (mod 20)`: `sum_{n<p} A179524(n) = 0 (mod p^2)`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → ((p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) →
      ∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 ≡
        0 [ZMOD (p : ℤ) ^ 2]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a329073_R1_H4_R1.H1 :=
  fun h1 h2 h3 => ⟨h1, h2, h3⟩

end OMA.R_oeis_a329073_R1_H4_R1_H1_R1
