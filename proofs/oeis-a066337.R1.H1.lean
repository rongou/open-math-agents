import OMAReductions.R_oeis_a066337_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra
-- Credit: @charlesbreeze
-- H1 := ∀ n : ℕ, 28 < n → recurrence relation for a(n)

namespace OMA.S_oeis_a066337
def c (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 1 then 2 else if r = 2 then 5 else if r = 3 then 4
  else if r = 4 then 6 else if r = 5 then 9 else if r = 6 then 8 else if r = 7 then 10
  else if r = 8 then 13 else if r = 9 then 12 else if r = 10 then 14 else 17

def A (n : ℕ) : ℤ :=
  if 11 ≤ n % 16 ∧ n % 16 ≤ 14 then -1 else ((16 * (n / 16) + c (n % 16) : ℕ) : ℤ)

lemma gen (q s : ℕ) (hs : s < 16) : value (16 * q + s) = 16 * (q : ℤ) + low s := by
  unfold value
  rw [show (16 * q + s) / 16 = q by omega, show (16 * q + s) % 16 = s by omega]

lemma bad_none (q r : ℕ) (hr : r < 16) (hb : 11 ≤ r ∧ r ≤ 14) :
    ¬ ∃ m : ℕ, value m = ((16 * q + r : ℕ) : ℤ) := by
  rintro ⟨m, hm⟩
  obtain ⟨j, s, hs, rfl⟩ : ∃ j s, s < 16 ∧ m = 16 * j + s :=
    ⟨m / 16, m % 16, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 16).symm⟩
  rw [gen j s hs] at hm
  push_cast at hm
  obtain ⟨h1, h2⟩ := hb
  interval_cases s <;> simp [low] at hm <;> omega

set_option maxHeartbeats 8000000 in
lemma good_case (q r : ℕ) (hr : r < 16) (hb : ¬ (11 ≤ r ∧ r ≤ 14)) :
    a (16 * q + r) = ((16 * q + c r : ℕ) : ℤ) := by
  have hmin : ∀ k : ℕ, k < 16 * q + c r → value k ≠ ((16 * q + r : ℕ) : ℤ) := by
    intro k hk hv
    obtain ⟨j, s, hs, rfl⟩ : ∃ j s, s < 16 ∧ k = 16 * j + s :=
      ⟨k / 16, k % 16, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 16).symm⟩
    rw [gen j s hs] at hv
    push_cast at hv
    interval_cases r <;> interval_cases s <;> simp [low, c] at hv hk hb <;> omega
  have hval : value (16 * q + c r) = ((16 * q + r : ℕ) : ℤ) := by
    by_cases h15 : r = 15
    · subst h15
      have : 16 * q + c 15 = 16 * (q + 1) + 1 := by simp [c]; ring
      rw [this, gen (q + 1) 1 (by norm_num)]
      simp [low]; ring
    · have hc : c r < 16 := by
        interval_cases r <;> simp [c] at h15 hb ⊢
      rw [gen q (c r) hc]
      push_cast
      interval_cases r <;> simp [c, low] at h15 hb ⊢
  have hex : ∃ m : ℕ, value m = ((16 * q + r : ℕ) : ℤ) := ⟨_, hval⟩
  unfold a
  rw [dif_pos hex]
  have : Nat.find hex = 16 * q + c r := by
    rw [Nat.find_eq_iff]
    exact ⟨hval, fun k hk => hmin k hk⟩
  rw [this]

lemma A_qr (q r : ℕ) (hr : r < 16) :
    A (16 * q + r) = if 11 ≤ r ∧ r ≤ 14 then -1 else ((16 * q + c r : ℕ) : ℤ) := by
  unfold A
  rw [show (16 * q + r) % 16 = r by omega, show (16 * q + r) / 16 = q by omega]

lemma a_eq (n : ℕ) : a n = A n := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 16 ∧ n = 16 * q + r :=
    ⟨n / 16, n % 16, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 16).symm⟩
  rw [A_qr q r hr]
  by_cases hb : 11 ≤ r ∧ r ≤ 14
  · rw [if_pos hb]
    unfold a
    rw [dif_neg (bad_none q r hr hb)]
  · rw [if_neg hb]
    exact good_case q r hr hb

lemma Ed (m n : ℕ) (h : m + 16 = n) :
    A n - A m = if 11 ≤ n % 16 ∧ n % 16 ≤ 14 then 0 else 16 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 16 ∧ m = 16 * q + r :=
    ⟨m / 16, m % 16, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 16).symm⟩
  subst h
  have e : 16 * q + r + 16 = 16 * (q + 1) + r := by ring
  have e2 : (16 * q + r + 16) % 16 = r := by omega
  rw [e, A_qr (q + 1) r hr, A_qr q r hr, ← e, e2]
  by_cases hb : 11 ≤ r ∧ r ≤ 14
  · simp [hb]
  · simp only [hb, if_false]
    push_cast
    ring

set_option maxHeartbeats 16000000 in
lemma rec_ok (n : ℕ) (hn : 28 < n) :
    a n = a (n-1)-a (n-4)+a (n-5)-a (n-8)+a (n-9)-a (n-12)+a (n-13)+a (n-16)-
    a (n-17)+a (n-20)-a (n-21)+a (n-24)-a (n-25)+a (n-28)-a (n-29) := by
  simp only [a_eq]
  have E0 := Ed (n - 16) n (by omega)
  have E1 := Ed (n - 17) (n - 1) (by omega)
  have E2 := Ed (n - 20) (n - 4) (by omega)
  have E3 := Ed (n - 21) (n - 5) (by omega)
  have E4 := Ed (n - 24) (n - 8) (by omega)
  have E5 := Ed (n - 25) (n - 9) (by omega)
  have E6 := Ed (n - 28) (n - 12) (by omega)
  have E7 := Ed (n - 29) (n - 13) (by omega)
  split_ifs at E0 E1 E2 E3 E4 E5 E6 E7 <;> omega
end OMA.S_oeis_a066337

theorem OMA.solution : OMA.R_oeis_a066337_R1.H1 := by
  intro n hn
  exact OMA.S_oeis_a066337.rec_ok n hn
