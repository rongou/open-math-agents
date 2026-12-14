import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2
import Mathlib

/-! A cyclotomic size and divisibility criterion for primitive prime factors. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2_H1_R1

open Polynomial

-- The cyclotomic value exceeds every prime dividing the index.
def H1 : Prop :=
  ∀ q n p : ℕ, 3 ≤ q → 2 ≤ n → p.Prime → p ∣ n →
    p < ((cyclotomic n ℤ).eval (q : ℤ)).natAbs

-- If all cyclotomic prime factors already occur at smaller exponents,
-- the cyclotomic value divides a single prime factor of the index.
def H2 : Prop :=
  ∀ q n : ℕ, 2 ≤ q → 3 ≤ n →
    (∀ r : ℕ, r.Prime → r ∣ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ r ∣ q ^ k - 1) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ((cyclotomic n ℤ).eval (q : ℤ)).natAbs ∣ p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2.H1 := by
  intro hsize hold q e hq hne he _
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let v := ((cyclotomic (2 * e) ℤ).eval (q : ℤ)).natAbs
  have hex : ∃ r : ℕ, r.Prime ∧ r ∣ v ∧
      ∀ k : ℕ, 0 < k → k < 2 * e → ¬ r ∣ q ^ k - 1 := by
    by_contra! h
    obtain ⟨p, hp, hpn, hv⟩ := hold q (2 * e) (by omega) (by omega) h
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd hp.pos hv)) (hsize q _ p hq3 (by omega) hp hpn)
  obtain ⟨r, hr, hrv, hmin⟩ := hex
  have ha : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
  have hd := cyclotomic.dvd_X_pow_sub_one (2 * e) ℤ
  obtain ⟨g, hg⟩ := hd
  have hev := congrArg (Polynomial.eval (q : ℤ)) hg
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul] at hev
  have hrv' : (r : ℤ) ∣ (cyclotomic (2 * e) ℤ).eval (q : ℤ) := by
    exact Int.natCast_dvd.mpr hrv
  have hprod : (r : ℤ) ∣ ((q : ℤ)^e - 1) * ((q : ℤ)^e + 1) := by
    have hdiv : (r : ℤ) ∣ (q : ℤ)^(2 * e) - 1 := hrv'.trans ⟨_, hev⟩
    convert hdiv using 1 <;> rw [two_mul, pow_add] <;> ring
  have hleft : ¬ (r : ℤ) ∣ (q : ℤ)^e - 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub ha]
    exact_mod_cast hmin e (by omega) (by omega)
  have hplus := ((Nat.prime_iff_prime_int.mp hr).dvd_mul.mp hprod).resolve_left hleft
  have hrne : r ≠ 2 := by
    rintro rfl
    have hodd := hq.odd_of_ne_two hne
    obtain ⟨t, ht⟩ := hodd
    apply hmin 1 (by decide) (by omega)
    simp only [pow_one]
    exact ⟨t, by omega⟩
  refine ⟨r, hr, hrne, ?_, hmin⟩
  rw [add_comm]
  exact_mod_cast hplus

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2_H1_R1
