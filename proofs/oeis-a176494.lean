import OMAStatements.S_oeis_a176494
import Mathlib

/-!
A176494 is false for p = 7629217, as in the earlier proof: every 2^m - p is divisible by one of
3, 5, 7, 13, 17, 241 (a covering system on m mod 24), and |2^m - p| > 241 since p lies strictly
between 2^22 + 241 and 2^23 - 241. `per` is the periodicity step: 2^m ≡ 2^(m mod P) when q ∣ 2^P - 1.
-/

namespace OMA.S_oeis_a176494

lemma per (q P r m : ℕ) (hm : m % P = r := by omega) (hP : (q : ℤ) ∣ (2:ℤ) ^ P - 1 := by norm_num)
    (hr : (q : ℤ) ∣ (2:ℤ) ^ r - 7629217 := by norm_num) : (q : ℤ) ∣ (2:ℤ) ^ m - 7629217 := by
  rw [← Int.modEq_iff_dvd] at *
  rw [← Nat.div_add_mod m P, hm, pow_add, pow_mul]
  exact hr.trans (by simpa using (hP.pow (m / P)).mul_right (2 ^ r))
lemma cover (m : ℕ) : ∃ q : ℕ, q ∈ [3, 5, 7, 13, 17, 241] ∧ (q : ℤ) ∣ (2:ℤ) ^ m - 7629217 := by
  rcases (by omega : m % 2 = 0 ∨ m % 4 = 1 ∨ m % 3 = 0 ∨ m % 12 = 7 ∨ m % 8 = 3 ∨ m % 24 = 23) with
    h | h | h | h | h | h
  exacts [⟨3, by simp, per 3 2 0 m⟩, ⟨5, by simp, per 5 4 1 m⟩, ⟨7, by simp, per 7 3 0 m⟩,
    ⟨13, by simp, per 13 12 7 m⟩, ⟨17, by simp, per 17 8 3 m⟩, ⟨241, by simp, per 241 24 23 m⟩]
end OMA.S_oeis_a176494

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a176494.main) := by
  intro h
  obtain ⟨m, hm, hp⟩ := h 7629217 (by norm_num) ⟨3814608, by norm_num⟩
  obtain ⟨q, hq, hd⟩ := OMA.S_oeis_a176494.cover m
  have hq' : 1 < q ∧ q ≤ 241 := by simp at hq; omega
  have hq1 := hp.eq_one_or_self_of_dvd q (by rw [← Int.natCast_dvd]; simpa using hd)
  have h2 : (2:ℤ) ^ m ≤ 2 ^ 22 ∨ (2:ℤ) ^ 23 ≤ 2 ^ m := by
    rcases Nat.lt_or_ge m 23 with h4 | h4
    exacts [.inl (pow_le_pow_right₀ (by norm_num) (by omega)), .inr (pow_le_pow_right₀ (by norm_num) h4)]
  norm_num at h2
  omega
