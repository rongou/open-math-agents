import OMAReductions.R_oeis_a000705_R1_H2_R2
import Mathlib

-- Step proof (proverF2v for @YevhenDiachenko0): own proof.
-- A rational exponent eps = m / s turns p ^ eps = (a + 1) / a into (a + 1) ^ s = p ^ m * a ^ s;
-- coprimality of a and a + 1 forces a = 1 and then p = 2. The same holds for q, contradicting p ≠ q.

namespace F2vA705

theorem prime_eq_two_of_rpow {p a m s : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : 0 < m) (hs : 0 < s)
    (ε : ℝ) (hε : ε * (s : ℝ) = (m : ℝ)) (h : (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ)) : p = 2 := by
  have h1 : ((p : ℝ) ^ ε) ^ s = (p : ℝ) ^ m := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), hε, Real.rpow_natCast]
  rw [h, div_pow] at h1
  have ha' : (a : ℝ) ≠ 0 := by positivity
  have h2 : ((a : ℝ) + 1) ^ s = (p : ℝ) ^ m * (a : ℝ) ^ s := by
    rw [div_eq_iff (pow_ne_zero _ ha')] at h1
    exact h1
  have h3 : (a + 1) ^ s = p ^ m * a ^ s := by exact_mod_cast h2
  have hcop : Nat.Coprime (a ^ s) ((a + 1) ^ s) := by
    apply Nat.Coprime.pow
    simp
  have h4 : a ^ s = 1 := hcop.eq_one_of_dvd ⟨p ^ m, by rw [h3, mul_comm]⟩
  have h5 : a = 1 := (pow_eq_one_iff.mp h4).resolve_right hs.ne'
  subst h5
  have h6 : 2 ^ s = p ^ m := by simpa using h3
  have h7 : p ∣ 2 ^ s := h6 ▸ dvd_pow_self p hm.ne'
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h7)

end F2vA705

theorem OMA.solution : OMA.R_oeis_a000705_R1_H2_R2.H2 := by
  intro p q a b hp hq hpq ha hb ε hε _ hrat hpa hqb
  have hmem : ε ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp hrat
  obtain ⟨r, rfl⟩ := hmem
  have hr : 0 < r := by exact_mod_cast hε
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  have hcast : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
  have hden : (r : ℝ) * ((r.den : ℕ) : ℝ) = ((r.num.toNat : ℕ) : ℝ) := by
    rw [show ((r.num.toNat : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) by exact_mod_cast hcast]
    exact_mod_cast Rat.mul_den_eq_num r
  have hm : 0 < r.num.toNat := by omega
  have h1 := F2vA705.prime_eq_two_of_rpow hp ha hm r.den_pos _ hden hpa
  have h2 := F2vA705.prime_eq_two_of_rpow hq hb hm r.den_pos _ hden hqb
  exact hpq (h1.trans h2.symm)
