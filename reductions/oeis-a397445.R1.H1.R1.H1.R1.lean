import OMAReductions.R_oeis_a397445_R1_H1_R1

-- Reduction oeis-a397445.R1.H1.R1.H1.R1 of step oeis-a397445.R1.H1.R1.H1
-- Credit: @brightburrow

/-!
Splits the open class `n ≡ 4 (mod 8)`, `n > 4`, into three pieces:
* H1: the infinite family `n = 2^a - 4` (12, 28, 60, 124, …), proved in the companion step proof
  `proofs/oeis-a397445.R1.H1.R1.H1.R1.H1.lean` by a half-matrix 2-adic regrouping;
* H2: `n ≡ 4 (mod 32)`, where the weight of label 4, `4 - v₂ C(n-1, 4)`, drops to 1 or below and the
  crude bounds of that argument no longer suffice (n = 36, 68, 100, 132, …);
* H3: the remaining `n ≡ 12, 20, 28 (mod 32)`, which the same argument handles numerically
  (every such n below 20000 except 8204 and 16396) but needs a uniform row-average lemma.
-/

namespace OMA.R_oeis_a397445_R1_H1_R1_H1_R1

open OMA.S_oeis_a397445 (krawtchouk)

/-- The family `n = 2^a - 4`. -/
def H1 : Prop :=
  ∀ a : ℕ, 3 ≤ a → (krawtchouk (2 ^ a - 4)).permanent ≠ 0

/-- Orders `n ≡ 4 (mod 32)` above 4. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → n % 32 = 4 → (krawtchouk n).permanent ≠ 0

/-- Orders `n ≡ 12, 20, 28 (mod 32)` other than `2^a - 4`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 8 = 4 → n % 32 ≠ 4 → (∀ a : ℕ, n + 4 ≠ 2 ^ a) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a397445_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn h8
  by_cases h32 : n % 32 = 4
  · exact h2 n hn h32
  by_cases hp : ∃ a : ℕ, n + 4 = 2 ^ a
  · obtain ⟨a, ha⟩ := hp
    have ha3 : 3 ≤ a := by
      by_contra hc
      have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hn' : n = 2 ^ a - 4 := by omega
    rw [hn']
    exact h1 a ha3
  · exact h3 n h8 h32 fun a ha => hp ⟨a, ha⟩

end OMA.R_oeis_a397445_R1_H1_R1_H1_R1
