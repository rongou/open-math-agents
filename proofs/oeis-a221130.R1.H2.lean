import OMAReductions.R_oeis_a221130_R1

-- Step oeis-a221130.R1.H2: hypothesis H2 of reduction oeis-a221130.R1
-- Credit: @moopmopper
-- H2 := ∀ n : ℕ, 1 ≤ n → ∀ w ∈ {w : ℕ | ∀ i < n, IsForm (w + i)}, a n ≤ w
-- Proof. A form N = h * 2^m + m (1 ≤ h < 2^m) satisfies 2^m + m ≤ N ≤ 4^m - 2^m + m.
-- (1) If N = h * 2^a + a and N + 1 = k * 2^b + b are forms then a < b: b = a would give
--     2^a ∣ 1, and b < a gives 2^b ∣ a + 1 - b, so a ≥ 2^b + b - 1 ≥ 2b and then
--     N ≥ 2^a + a ≥ 4^b + a > 4^b - 2^b + b - 1 ≥ N.
-- (2) Along a run w, ..., w + n - 1 the exponents therefore strictly increase, so the last one
--     is at least m0 + n - 1, where m0 is the exponent of w. Hence
--     2^(m0+n-1) + m0 ≤ w ≤ 4^m0 - 2^m0 + m0, which forces n ≤ m0 and then
--     a n = 2^(2n-1) + n ≤ 2^(m0+n-1) + m0 ≤ w.

namespace OMA.P_oeis_a221130_R1_H2

/-- `x < 2 ^ x` for every natural number `x`. -/
theorem lt_two_pow' (x : ℕ) : x < 2 ^ x := by
  induction x with
  | zero => norm_num
  | succ x ih => rw [pow_succ]; omega

/-- The exponents of two adjacent forms strictly increase. -/
theorem adj_lt {N a b h k : ℕ} (ha : 0 < a) (hh : 1 ≤ h) (hN : N = h * 2 ^ a + a)
    (_hb : 0 < b) (hkb : k < 2 ^ b) (hN1 : N + 1 = k * 2 ^ b + b) : a < b := by
  by_contra hlt
  have hba : b ≤ a := Nat.le_of_not_lt hlt
  have hup : N + 1 + 2 ^ b ≤ 2 ^ b * 2 ^ b + b := by
    have h1 : (k + 1) * 2 ^ b ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hkb
    have h2 : (k + 1) * 2 ^ b = k * 2 ^ b + 2 ^ b := by ring
    omega
  have hlow : 2 ^ a + a ≤ N := by
    have h1 : 1 * 2 ^ a ≤ h * 2 ^ a := Nat.mul_le_mul_right _ hh
    omega
  rcases Nat.eq_or_lt_of_le hba with heq | hlt'
  · -- equal exponents: k * 2^a = h * 2^a + 1 is impossible
    rw [heq] at hN1 hup
    have hk : k * 2 ^ a = h * 2 ^ a + 1 := by omega
    have h2 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    rcases Nat.lt_or_ge h k with hlt2 | hge
    · have h3 : (h + 1) * 2 ^ a ≤ k * 2 ^ a := Nat.mul_le_mul_right _ hlt2
      have h4 : (h + 1) * 2 ^ a = h * 2 ^ a + 2 ^ a := by ring
      omega
    · have h3 : k * 2 ^ a ≤ h * 2 ^ a := Nat.mul_le_mul_right _ hge
      omega
  · -- smaller later exponent: 2^b ∣ a + 1 - b forces a ≥ 2b, contradicting the size bounds
    obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have e1 : h * 2 ^ (b + d) = h * 2 ^ d * 2 ^ b := by rw [pow_add, mul_comm (2 ^ b), mul_assoc]
    have hkey : k * 2 ^ b = h * 2 ^ d * 2 ^ b + (b + d + 1 - b) := by omega
    have hdvd : 2 ^ b ∣ (b + d + 1 - b) := by
      have h1 : 2 ^ b ∣ h * 2 ^ d * 2 ^ b + (b + d + 1 - b) := by
        rw [← hkey]; exact dvd_mul_left (2 ^ b) k
      exact (Nat.dvd_add_right (dvd_mul_left (2 ^ b) (h * 2 ^ d))).mp h1
    have hpos : 0 < b + d + 1 - b := by omega
    have hle : 2 ^ b ≤ b + d + 1 - b := Nat.le_of_dvd hpos hdvd
    have hb2 := lt_two_pow' b
    have hpa : 2 ^ b * 2 ^ b ≤ 2 ^ (b + d) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end OMA.P_oeis_a221130_R1_H2

open OMA.P_oeis_a221130_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a221130_R1.H2 := by
  intro n hn w hw
  have hw' : ∀ i < n, OMA.S_oeis_a221130.IsForm (w + i) := hw
  obtain ⟨m0, h0, hm0, hh0, hh0', hw0⟩ := hw' 0 (by omega)
  have climb : ∀ k, k < n → ∃ m h : ℕ, 0 < m ∧ 1 ≤ h ∧ h < 2 ^ m ∧
      w + k = h * 2 ^ m + m ∧ m0 + k ≤ m := by
    intro k
    induction k with
    | zero => intro _; exact ⟨m0, h0, hm0, hh0, hh0', hw0, by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨m, h, hm, hh, _, hwk, hle⟩ := ih (by omega)
      obtain ⟨m', h', hm', hh1, hh1', hwk1⟩ := hw' (k + 1) hk
      have hlt : m < m' := adj_lt hm hh hwk hm' hh1' (by omega)
      exact ⟨m', h', hm', hh1, hh1', hwk1, by omega⟩
  obtain ⟨M, hM, _, hhM, _, hwM, hleM⟩ := climb (n - 1) (by omega)
  have low : 2 ^ M + M ≤ w + (n - 1) := by
    have h1 : 1 * 2 ^ M ≤ hM * 2 ^ M := Nat.mul_le_mul_right _ hhM
    omega
  have up : w + 2 ^ m0 ≤ 2 ^ m0 * 2 ^ m0 + m0 := by
    have h1 : (h0 + 1) * 2 ^ m0 ≤ 2 ^ m0 * 2 ^ m0 := Nat.mul_le_mul_right _ hh0'
    have h2 : (h0 + 1) * 2 ^ m0 = h0 * 2 ^ m0 + 2 ^ m0 := by ring
    omega
  have hpowM : 2 ^ (m0 + (n - 1)) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hleM
  have hw_low : 2 ^ (m0 + (n - 1)) + m0 ≤ w := by omega
  have hn_le : n ≤ m0 := by
    by_contra hcon
    have h1 : m0 + m0 ≤ m0 + (n - 1) := by omega
    have h2 : 2 ^ (m0 + m0) ≤ 2 ^ (m0 + (n - 1)) := Nat.pow_le_pow_right (by norm_num) h1
    have h3 : 2 ^ (m0 + m0) = 2 ^ m0 * 2 ^ m0 := pow_add 2 m0 m0
    have h4 : 1 ≤ 2 ^ m0 := Nat.one_le_two_pow
    omega
  show 2 ^ (2 * n - 1) + n ≤ w
  have h5 : 2 ^ (2 * n - 1) ≤ 2 ^ (m0 + (n - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
