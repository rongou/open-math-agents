import OMAReductions.R_mse_3897185_R2
import Mathlib

/-!
# Three proper-divisor tests

Sophie Germain's identity handles inputs 4b^4. The sum-of-odd-powers
identity handles inputs b^d when d is odd, at least three, and divides n.
For a prime q dividing n+1, compositeness follows whenever the actual
order of -2 modulo q divides n. This strengthens the p−1 test in R1,
and for n=531 it uses q=19 with order nine.

The remaining cases retain the split n≡0 or 3 modulo four.
-/

-- Credit: @Ho2ru.

namespace Mse3897185

/-- Test prime factors of n + 1 using the actual order of -2. -/
theorem nplusone_order_composite {n q : ℕ} (hn : 4 ≤ n) (hq : q.Prime)
    (hDiv : q ∣ n + 1) (hOrder : orderOf (-2 : ZMod q) ∣ n) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  have hZ : (n : ZMod q) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (n + 1) q).mpr hDiv
  have hN : (n : ZMod q) = -1 := eq_neg_of_add_eq_zero_left hZ
  have hBase : ((n - 1 : ℕ) : ZMod q) = -2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hN]
    ring
  have hPow : (-2 : ZMod q) ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp hOrder
  have hDvd : q ∣ (n - 1) ^ n + n := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_add, Nat.cast_pow, hBase, hPow, hN]
    simp
  have hLower : n - 1 ≤ (n - 1) ^ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n - 1) (by omega : 1 ≤ n)
  have hSmall : q ≤ n + 1 := Nat.le_of_dvd (by omega) hDiv
  intro hPrime
  rcases (Nat.dvd_prime hPrime).mp hDvd with h | h
  · exact hq.ne_one h
  · omega

end Mse3897185

namespace Mse3897185

/-- If an odd exponent dividing `n` makes `n` a perfect power, the sum is composite. -/
theorem odd_power_composite {n b d : ℕ} (hn : 4 ≤ n) (hd3 : 3 ≤ d)
    (hOdd : Odd d) (hd : d ∣ n) (h : n = b ^ d) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  have hnPos : 0 < n := by omega
  have hdPos : 0 < d := by omega
  have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnPos hd) hdPos
  let a := (n - 1) ^ (n / d)
  have ha : 1 < a := by
    have haBase : 1 < n - 1 := by omega
    have he : (n - 1) ^ 1 ≤ a :=
      Nat.pow_le_pow_right (by omega : 0 < n - 1) (by omega : 1 ≤ n / d)
    exact haBase.trans_le (by simpa only [pow_one] using he)
  have hb : 0 < b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    rw [hb0, zero_pow hdPos.ne'] at h
    omega
  have heq : a ^ d + b ^ d = (n - 1) ^ n + n := by
    dsimp [a]
    rw [← pow_mul, Nat.div_mul_cancel hd, ← h]
  have ha_lt : a < a ^ d := by
    simpa only [pow_one] using Nat.pow_lt_pow_right ha (by omega : 1 < d)
  have hb_le : b ≤ b ^ d := by
    simpa only [pow_one] using Nat.pow_le_pow_right hb (by omega : 1 ≤ d)
  intro hp
  rw [← heq] at hp
  have hdiv : a + b ∣ a ^ d + b ^ d := Odd.nat_add_dvd_pow_add_pow a b hOdd
  rcases (Nat.dvd_prime hp).mp hdiv with he | he
  · omega
  · exact (ne_of_lt (add_lt_add_of_lt_of_le ha_lt hb_le)) he

end Mse3897185

namespace Mse3897185

/-- Sophie Germain's identity supplies a proper factor when `n = 4b⁴`. -/
theorem sophie_composite {n b : ℕ} (hn : 4 ≤ n) (h : n = 4 * b ^ 4) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  have hb : 0 < b := by
    by_contra! hb
    have hbZero : b = 0 := by omega
    simp [hbZero] at h
    omega
  have hbPower : b ≤ b ^ 4 := calc
    b = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ 4 := Nat.pow_le_pow_right hb (by decide)
  have hbExponent : 0 < b ^ 4 := pow_pos hb _
  let a := (n - 1) ^ (b ^ 4)
  have ha : n - 1 ≤ a := calc
    n - 1 = (n - 1) ^ 1 := (pow_one (n - 1)).symm
    _ ≤ a := Nat.pow_le_pow_right (by omega) (by omega)
  have hseparation : b + 2 ≤ a := by omega
  let d := a - b
  have hd : 2 ≤ d := by
    dsimp [d]
    omega
  have haSplit : a = d + b := (Nat.sub_add_cancel (by omega : b ≤ a)).symm
  have hExp : (n - 1) ^ n = a ^ 4 := calc
    (n - 1) ^ n = (n - 1) ^ (b ^ 4 * 4) := by congr 1; omega
    _ = a ^ 4 := by rw [pow_mul]
  have hFactor : (n - 1) ^ n + n = (d ^ 2 + b ^ 2) * ((a + b) ^ 2 + b ^ 2) := calc
    (n - 1) ^ n + n = a ^ 4 + 4 * b ^ 4 := congrArg₂ (· + ·) hExp h
    _ = (d ^ 2 + b ^ 2) * ((a + b) ^ 2 + b ^ 2) := by
      rw [haSplit]
      ring
  have hleftSquare : 4 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hrightBase : 2 ≤ a + b := by omega
  have hrightSquare : 4 ≤ (a + b) ^ 2 := Nat.pow_le_pow_left hrightBase 2
  have hdiv : d ^ 2 + b ^ 2 ∣ (n - 1) ^ n + n := ⟨(a + b) ^ 2 + b ^ 2, hFactor⟩
  have hproper : d ^ 2 + b ^ 2 < (n - 1) ^ n + n := calc
    d ^ 2 + b ^ 2 = (d ^ 2 + b ^ 2) * 1 := (mul_one _).symm
    _ < (d ^ 2 + b ^ 2) * ((a + b) ^ 2 + b ^ 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ = (n - 1) ^ n + n := hFactor.symm
  exact Nat.not_prime_of_dvd_of_lt hdiv (by omega) hproper

end Mse3897185
namespace OMA.R_mse_3897185_R2_H1_R1

/-- The remaining `n ≡ 0 (mod 4)` cases after all three factorization tests. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 2 → (2 * n - 1).Prime → n % 4 = 0 →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) →
    (∀ b d : ℕ, 3 ≤ d → Odd d → d ∣ n → n ≠ b ^ d) →
    (∀ q : ℕ, q.Prime → q ∣ n + 1 → ¬ orderOf (-2 : ZMod q) ∣ n) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- The remaining `n ≡ 3 (mod 4)` cases after the odd-power and order tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 2 → (2 * n - 1).Prime → n % 4 = 3 →
    (∀ b d : ℕ, 3 ≤ d → Odd d → d ∣ n → n ≠ b ^ d) →
    (∀ q : ℕ, q.Prime → q ∣ n + 1 → ¬ orderOf (-2 : ZMod q) ∣ n) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

theorem main : H1 → H2 → OMA.R_mse_3897185_R2.H1 := by
  intro h0 h3 n hn hn3 hp hResidue
  by_cases hOrder : ∃ q : ℕ, q.Prime ∧ q ∣ n + 1 ∧ orderOf (-2 : ZMod q) ∣ n
  · obtain ⟨q, hq, hd, ho⟩ := hOrder
    exact Mse3897185.nplusone_order_composite hn hq hd ho
  have hNoOrder (q : ℕ) (hq : q.Prime) (hd : q ∣ n + 1) : ¬ orderOf (-2 : ZMod q) ∣ n :=
    fun ho => hOrder ⟨q, hq, hd, ho⟩
  by_cases hOddPower : ∃ b d : ℕ, 3 ≤ d ∧ Odd d ∧ d ∣ n ∧ n = b ^ d
  · obtain ⟨b, d, hd3, hOdd, hd, hEq⟩ := hOddPower
    exact Mse3897185.odd_power_composite hn hd3 hOdd hd hEq
  have hNoOddPower (b d : ℕ) (hd3 : 3 ≤ d) (hOdd : Odd d) (hd : d ∣ n) : n ≠ b ^ d :=
    fun hEq => hOddPower ⟨b, d, hd3, hOdd, hd, hEq⟩
  rcases hResidue with hResidue | hResidue
  · by_cases hSophie : ∃ b : ℕ, n = 4 * b ^ 4
    · obtain ⟨b, hEq⟩ := hSophie
      exact Mse3897185.sophie_composite hn hEq
    · exact h0 n hn hn3 hp hResidue (fun b hEq => hSophie ⟨b, hEq⟩) hNoOddPower hNoOrder
  · exact h3 n hn hn3 hp hResidue hNoOddPower hNoOrder

end OMA.R_mse_3897185_R2_H1_R1
