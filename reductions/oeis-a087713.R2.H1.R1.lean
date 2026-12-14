import OMAReductions.R_oeis_a087713_R2

-- Reduction oeis-a087713.R2.H1.R1 of step oeis-a087713.R2.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a087713_R2_H1_R1

open OMA.S_oeis_a087713
open OMA.R_oeis_a087713_R2

/-- If the prime just below `2 * q` exists, its largest neighbouring prime factor is `q`. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → (2 * q - 1).Prime →
    termAtPrime (2 * q - 1) = q

/-- If the prime just above `2 * q` exists, its largest neighbouring prime factor is `q`. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → (2 * q + 1).Prime →
    termAtPrime (2 * q + 1) = q

/-- The remaining case, when neither integer adjacent to `2 * q` is prime. -/
def H3 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ q → termAtPrime p = q →
    (∀ r < p, r.Prime → termAtPrime r < q) → q ∣ p + 1 →
    ¬ (2 * q - 1).Prime → ¬ (2 * q + 1).Prime → p + 1 = 2 * q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087713_R2.H1 := by
  intro hbelow habove residual p q hp hq hq5 hterm hrecord hdvd
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h <;> omega
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · subst p
      have hqle : q ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    · exact h
  by_contra hne
  have hfar : 4 * q ≤ p + 1 := by
    obtain ⟨k, hk⟩ := hdvd
    have hkmod : k % 2 = 0 := by
      have he := congrArg (· % 2) hk
      simpa [Nat.add_mod, Nat.mul_mod, hpodd, hqodd] using he.symm
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    have hk4 : 4 ≤ k := by
      by_contra! hsmall
      have hk2 : k = 2 := by omega
      apply hne
      rw [hk, hk2]
      ring
    nlinarith [hq.two_le]
  by_cases hlow : (2 * q - 1).Prime
  · have hrlt : 2 * q - 1 < p := by omega
    have older := hrecord (2 * q - 1) hrlt hlow
    rw [hbelow q hq hq5 hlow] at older
    omega
  by_cases hhigh : (2 * q + 1).Prime
  · have hrlt : 2 * q + 1 < p := by omega
    have older := hrecord (2 * q + 1) hrlt hhigh
    rw [habove q hq hq5 hhigh] at older
    omega
  exact hne (residual p q hp hq hq5 hterm hrecord hdvd hlow hhigh)

end OMA.R_oeis_a087713_R2_H1_R1
