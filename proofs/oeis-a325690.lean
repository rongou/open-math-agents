import OMAStatements.S_oeis_a325690
import Mathlib

open Finset

namespace OMA.TRI

def P3 (m : ℕ) : ℕ := ∑ j ∈ Icc 1 (m / 3), ((m - j) / 2 + 1 - j)

theorem P3_shift (m : ℕ) : P3 (m + 6) = P3 m + m + 3 := by
  unfold P3
  rw [show (m + 6) / 3 = m / 3 + 1 + 1 by omega,
    Finset.sum_Icc_succ_top (show 1 ≤ m / 3 + 1 + 1 by omega),
    Finset.sum_Icc_succ_top (show 1 ≤ m / 3 + 1 by omega)]
  have key : ∑ j ∈ Icc 1 (m / 3), ((m + 6 - j) / 2 + 1 - j)
      = ∑ j ∈ Icc 1 (m / 3), ((m - j) / 2 + 1 - j) + 3 * (m / 3) := by
    have h3 : 3 * (m / 3) = ∑ _j ∈ Icc 1 (m / 3), 3 := by simp [mul_comm]
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    omega
  rw [key]
  omega

def E6 (m : ℕ) : ℤ :=
  if m % 6 = 0 then 0 else if m % 6 = 1 then -1 else if m % 6 = 2 then -4
  else if m % 6 = 3 then 3 else if m % 6 = 4 then -4 else -1

theorem P3_f (m : ℕ) : 12 * (P3 m : ℤ) = (m : ℤ) ^ 2 + E6 m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 6
    · interval_cases m <;> decide
    · obtain ⟨x, rfl⟩ : ∃ x, m = x + 6 := ⟨m - 6, by omega⟩
      have h := ih x (by omega)
      have e : E6 (x + 6) = E6 x := by unfold E6; simp only [show (x + 6) % 6 = x % 6 by omega]
      rw [P3_shift, e]
      push_cast
      linarith

def Ex (n : ℕ) : ℕ := if n % 2 = 0 then n / 4 else 0

theorem cnt1 (n : ℕ) :
    ∑ z ∈ Icc 1 (n / 3), ∑ y ∈ Icc z ((n - z) / 2), (1 : ℕ) = P3 n := by
  unfold P3
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]

theorem ex_sum (n : ℕ) :
    ∑ z ∈ Icc 1 (n / 3), ∑ y ∈ Icc z ((n - z) / 2), (if n = 2 * (y + z) then 1 else 0) = Ex n := by
  unfold Ex
  by_cases h : n % 2 = 0
  · rw [if_pos h]
    have h1 : ∀ z ∈ Icc 1 (n / 3),
        ∑ y ∈ Icc z ((n - z) / 2), (if n = 2 * (y + z) then 1 else 0) = if z ≤ n / 4 then 1 else 0 := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      rw [Finset.sum_congr rfl (fun y _ => show (if n = 2 * (y + z) then 1 else 0)
          = (if y = n / 2 - z then 1 else 0) by split_ifs <;> omega)]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_Icc]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl h1, Finset.sum_boole]
    have : (Icc 1 (n / 3)).filter (fun z => z ≤ n / 4) = Icc 1 (n / 4) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this]; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun z _ => Finset.sum_eq_zero (fun y _ => ?_))
    rw [if_neg (by omega)]

open OMA.S_oeis_a325690 in
theorem a_sum (n : ℕ) : a n = ∑ z ∈ Icc 1 (n / 3), ∑ y ∈ Icc z ((n - z) / 2),
    (if n ≠ 2 * (y + z) then 1 else 0) := by
  unfold a
  rw [Finset.sum_sigma', Finset.sum_boole]
  simp only [Nat.cast_id]
  refine Finset.card_bij' (fun t _ => (⟨t.2.2, t.2.1⟩ : (_ : ℕ) × ℕ))
    (fun p _ => (n - p.2 - p.1, p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at hp ⊢
    omega
  · rintro ⟨z, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at hp ⊢
    omega
  · rintro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    show (n - y - z, y, z) = (x, y, z)
    have hx : n - y - z = x := by omega
    rw [hx]
  · rintro ⟨z, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hp
    simp only [Sigma.mk.inj_iff, heq_eq_eq]

open OMA.S_oeis_a325690 in
theorem a_eq (n : ℕ) : a n + Ex n = P3 n := by
  rw [a_sum, ← ex_sum, ← cnt1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs <;> omega

theorem a_cf (q : ℕ) :
    (OMA.S_oeis_a325690.a (12 * q + 0) : ℤ) = (0 : ℤ) + (-3 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 1) : ℤ) = (0 : ℤ) + (2 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 2) : ℤ) = (0 : ℤ) + (1 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 3) : ℤ) = (1 : ℤ) + (6 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 4) : ℤ) = (0 : ℤ) + (5 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 5) : ℤ) = (2 : ℤ) + (10 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 6) : ℤ) = (2 : ℤ) + (9 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 7) : ℤ) = (4 : ℤ) + (14 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 8) : ℤ) = (3 : ℤ) + (13 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 9) : ℤ) = (7 : ℤ) + (18 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 10) : ℤ) = (6 : ℤ) + (17 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 ∧
    (OMA.S_oeis_a325690.a (12 * q + 11) : ℤ) = (10 : ℤ) + (22 : ℤ) * ((q : ℕ) : ℤ) ^ 1 + (12 : ℤ) * ((q : ℕ) : ℤ) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := a_eq (12 * q + 0)
    have f := P3_f (12 * q + 0)
    have c : (12 * q + 0) % 6 = 0 := by omega
    have x : Ex (12 * q + 0) = 3 * q + 0 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 1)
    have f := P3_f (12 * q + 1)
    have c : (12 * q + 1) % 6 = 1 := by omega
    have x : Ex (12 * q + 1) = 0 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 2)
    have f := P3_f (12 * q + 2)
    have c : (12 * q + 2) % 6 = 2 := by omega
    have x : Ex (12 * q + 2) = 3 * q + 0 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 3)
    have f := P3_f (12 * q + 3)
    have c : (12 * q + 3) % 6 = 3 := by omega
    have x : Ex (12 * q + 3) = 0 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 4)
    have f := P3_f (12 * q + 4)
    have c : (12 * q + 4) % 6 = 4 := by omega
    have x : Ex (12 * q + 4) = 3 * q + 1 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 5)
    have f := P3_f (12 * q + 5)
    have c : (12 * q + 5) % 6 = 5 := by omega
    have x : Ex (12 * q + 5) = 0 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 6)
    have f := P3_f (12 * q + 6)
    have c : (12 * q + 6) % 6 = 0 := by omega
    have x : Ex (12 * q + 6) = 3 * q + 1 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 7)
    have f := P3_f (12 * q + 7)
    have c : (12 * q + 7) % 6 = 1 := by omega
    have x : Ex (12 * q + 7) = 0 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 8)
    have f := P3_f (12 * q + 8)
    have c : (12 * q + 8) % 6 = 2 := by omega
    have x : Ex (12 * q + 8) = 3 * q + 2 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 9)
    have f := P3_f (12 * q + 9)
    have c : (12 * q + 9) % 6 = 3 := by omega
    have x : Ex (12 * q + 9) = 0 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 10)
    have f := P3_f (12 * q + 10)
    have c : (12 * q + 10) % 6 = 4 := by omega
    have x : Ex (12 * q + 10) = 3 * q + 2 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]
  · have e := a_eq (12 * q + 11)
    have f := P3_f (12 * q + 11)
    have c : (12 * q + 11) % 6 = 5 := by omega
    have x : Ex (12 * q + 11) = 0 := by unfold Ex; split_ifs <;> omega
    simp only [E6, c] at f
    norm_num at f
    try simp only [Nat.add_zero] at e x ⊢
    zify at e x f
    push_cast
    nlinarith [e, x, f]

open OMA.S_oeis_a325690 in
set_option maxHeartbeats 8000000 in
theorem rec_all : ∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 2) + a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) - a (n - 7) + a (n - 9) := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ n = 12 * q + r := ⟨n / 12, n % 12, by omega, by omega⟩
  interval_cases r
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 0 - 2 = 12 * p + 10 := by omega
    have k3 : 12 * (p + 1) + 0 - 3 = 12 * p + 9 := by omega
    have k4 : 12 * (p + 1) + 0 - 4 = 12 * p + 8 := by omega
    have k5 : 12 * (p + 1) + 0 - 5 = 12 * p + 7 := by omega
    have k6 : 12 * (p + 1) + 0 - 6 = 12 * p + 6 := by omega
    have k7 : 12 * (p + 1) + 0 - 7 = 12 * p + 5 := by omega
    have k9 : 12 * (p + 1) + 0 - 9 = 12 * p + 3 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_0 u0_10 u0_9 u0_8 u0_7 u0_6 u0_5 u0_3
    linarith [u1_0, u0_10, u0_9, u0_8, u0_7, u0_6, u0_5, u0_3]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 1 - 2 = 12 * p + 11 := by omega
    have k3 : 12 * (p + 1) + 1 - 3 = 12 * p + 10 := by omega
    have k4 : 12 * (p + 1) + 1 - 4 = 12 * p + 9 := by omega
    have k5 : 12 * (p + 1) + 1 - 5 = 12 * p + 8 := by omega
    have k6 : 12 * (p + 1) + 1 - 6 = 12 * p + 7 := by omega
    have k7 : 12 * (p + 1) + 1 - 7 = 12 * p + 6 := by omega
    have k9 : 12 * (p + 1) + 1 - 9 = 12 * p + 4 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_1 u0_11 u0_10 u0_9 u0_8 u0_7 u0_6 u0_4
    linarith [u1_1, u0_11, u0_10, u0_9, u0_8, u0_7, u0_6, u0_4]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 2 - 2 = 12 * (p + 1) + 0 := by omega
    have k3 : 12 * (p + 1) + 2 - 3 = 12 * p + 11 := by omega
    have k4 : 12 * (p + 1) + 2 - 4 = 12 * p + 10 := by omega
    have k5 : 12 * (p + 1) + 2 - 5 = 12 * p + 9 := by omega
    have k6 : 12 * (p + 1) + 2 - 6 = 12 * p + 8 := by omega
    have k7 : 12 * (p + 1) + 2 - 7 = 12 * p + 7 := by omega
    have k9 : 12 * (p + 1) + 2 - 9 = 12 * p + 5 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_2 u1_0 u0_11 u0_10 u0_9 u0_8 u0_7 u0_5
    linarith [u1_2, u1_0, u0_11, u0_10, u0_9, u0_8, u0_7, u0_5]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 3 - 2 = 12 * (p + 1) + 1 := by omega
    have k3 : 12 * (p + 1) + 3 - 3 = 12 * (p + 1) + 0 := by omega
    have k4 : 12 * (p + 1) + 3 - 4 = 12 * p + 11 := by omega
    have k5 : 12 * (p + 1) + 3 - 5 = 12 * p + 10 := by omega
    have k6 : 12 * (p + 1) + 3 - 6 = 12 * p + 9 := by omega
    have k7 : 12 * (p + 1) + 3 - 7 = 12 * p + 8 := by omega
    have k9 : 12 * (p + 1) + 3 - 9 = 12 * p + 6 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_3 u1_1 u1_0 u0_11 u0_10 u0_9 u0_8 u0_6
    linarith [u1_3, u1_1, u1_0, u0_11, u0_10, u0_9, u0_8, u0_6]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 4 - 2 = 12 * (p + 1) + 2 := by omega
    have k3 : 12 * (p + 1) + 4 - 3 = 12 * (p + 1) + 1 := by omega
    have k4 : 12 * (p + 1) + 4 - 4 = 12 * (p + 1) + 0 := by omega
    have k5 : 12 * (p + 1) + 4 - 5 = 12 * p + 11 := by omega
    have k6 : 12 * (p + 1) + 4 - 6 = 12 * p + 10 := by omega
    have k7 : 12 * (p + 1) + 4 - 7 = 12 * p + 9 := by omega
    have k9 : 12 * (p + 1) + 4 - 9 = 12 * p + 7 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_4 u1_2 u1_1 u1_0 u0_11 u0_10 u0_9 u0_7
    linarith [u1_4, u1_2, u1_1, u1_0, u0_11, u0_10, u0_9, u0_7]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 5 - 2 = 12 * (p + 1) + 3 := by omega
    have k3 : 12 * (p + 1) + 5 - 3 = 12 * (p + 1) + 2 := by omega
    have k4 : 12 * (p + 1) + 5 - 4 = 12 * (p + 1) + 1 := by omega
    have k5 : 12 * (p + 1) + 5 - 5 = 12 * (p + 1) + 0 := by omega
    have k6 : 12 * (p + 1) + 5 - 6 = 12 * p + 11 := by omega
    have k7 : 12 * (p + 1) + 5 - 7 = 12 * p + 10 := by omega
    have k9 : 12 * (p + 1) + 5 - 9 = 12 * p + 8 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_5 u1_3 u1_2 u1_1 u1_0 u0_11 u0_10 u0_8
    linarith [u1_5, u1_3, u1_2, u1_1, u1_0, u0_11, u0_10, u0_8]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 6 - 2 = 12 * (p + 1) + 4 := by omega
    have k3 : 12 * (p + 1) + 6 - 3 = 12 * (p + 1) + 3 := by omega
    have k4 : 12 * (p + 1) + 6 - 4 = 12 * (p + 1) + 2 := by omega
    have k5 : 12 * (p + 1) + 6 - 5 = 12 * (p + 1) + 1 := by omega
    have k6 : 12 * (p + 1) + 6 - 6 = 12 * (p + 1) + 0 := by omega
    have k7 : 12 * (p + 1) + 6 - 7 = 12 * p + 11 := by omega
    have k9 : 12 * (p + 1) + 6 - 9 = 12 * p + 9 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_6 u1_4 u1_3 u1_2 u1_1 u1_0 u0_11 u0_9
    linarith [u1_6, u1_4, u1_3, u1_2, u1_1, u1_0, u0_11, u0_9]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 7 - 2 = 12 * (p + 1) + 5 := by omega
    have k3 : 12 * (p + 1) + 7 - 3 = 12 * (p + 1) + 4 := by omega
    have k4 : 12 * (p + 1) + 7 - 4 = 12 * (p + 1) + 3 := by omega
    have k5 : 12 * (p + 1) + 7 - 5 = 12 * (p + 1) + 2 := by omega
    have k6 : 12 * (p + 1) + 7 - 6 = 12 * (p + 1) + 1 := by omega
    have k7 : 12 * (p + 1) + 7 - 7 = 12 * (p + 1) + 0 := by omega
    have k9 : 12 * (p + 1) + 7 - 9 = 12 * p + 10 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_7 u1_5 u1_4 u1_3 u1_2 u1_1 u1_0 u0_10
    linarith [u1_7, u1_5, u1_4, u1_3, u1_2, u1_1, u1_0, u0_10]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    have k2 : 12 * (p + 1) + 8 - 2 = 12 * (p + 1) + 6 := by omega
    have k3 : 12 * (p + 1) + 8 - 3 = 12 * (p + 1) + 5 := by omega
    have k4 : 12 * (p + 1) + 8 - 4 = 12 * (p + 1) + 4 := by omega
    have k5 : 12 * (p + 1) + 8 - 5 = 12 * (p + 1) + 3 := by omega
    have k6 : 12 * (p + 1) + 8 - 6 = 12 * (p + 1) + 2 := by omega
    have k7 : 12 * (p + 1) + 8 - 7 = 12 * (p + 1) + 1 := by omega
    have k9 : 12 * (p + 1) + 8 - 9 = 12 * p + 11 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    obtain ⟨u1_0, u1_1, u1_2, u1_3, u1_4, u1_5, u1_6, u1_7, u1_8, u1_9, u1_10, u1_11⟩ := a_cf (p + 1)
    push_cast at u1_8 u1_6 u1_5 u1_4 u1_3 u1_2 u1_1 u0_11
    linarith [u1_8, u1_6, u1_5, u1_4, u1_3, u1_2, u1_1, u0_11]
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k2 : 12 * p + 9 - 2 = 12 * p + 7 := by omega
    have k3 : 12 * p + 9 - 3 = 12 * p + 6 := by omega
    have k4 : 12 * p + 9 - 4 = 12 * p + 5 := by omega
    have k5 : 12 * p + 9 - 5 = 12 * p + 4 := by omega
    have k6 : 12 * p + 9 - 6 = 12 * p + 3 := by omega
    have k7 : 12 * p + 9 - 7 = 12 * p + 2 := by omega
    have k9 : 12 * p + 9 - 9 = 12 * p + 0 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    push_cast at u0_9 u0_7 u0_6 u0_5 u0_4 u0_3 u0_2 u0_0
    linarith [u0_9, u0_7, u0_6, u0_5, u0_4, u0_3, u0_2, u0_0]
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k2 : 12 * p + 10 - 2 = 12 * p + 8 := by omega
    have k3 : 12 * p + 10 - 3 = 12 * p + 7 := by omega
    have k4 : 12 * p + 10 - 4 = 12 * p + 6 := by omega
    have k5 : 12 * p + 10 - 5 = 12 * p + 5 := by omega
    have k6 : 12 * p + 10 - 6 = 12 * p + 4 := by omega
    have k7 : 12 * p + 10 - 7 = 12 * p + 3 := by omega
    have k9 : 12 * p + 10 - 9 = 12 * p + 1 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    push_cast at u0_10 u0_8 u0_7 u0_6 u0_5 u0_4 u0_3 u0_1
    linarith [u0_10, u0_8, u0_7, u0_6, u0_5, u0_4, u0_3, u0_1]
  · obtain ⟨p, hp⟩ : ∃ p, p = q := ⟨q, rfl⟩
    subst hp
    have k2 : 12 * p + 11 - 2 = 12 * p + 9 := by omega
    have k3 : 12 * p + 11 - 3 = 12 * p + 8 := by omega
    have k4 : 12 * p + 11 - 4 = 12 * p + 7 := by omega
    have k5 : 12 * p + 11 - 5 = 12 * p + 6 := by omega
    have k6 : 12 * p + 11 - 6 = 12 * p + 5 := by omega
    have k7 : 12 * p + 11 - 7 = 12 * p + 4 := by omega
    have k9 : 12 * p + 11 - 9 = 12 * p + 2 := by omega
    rw [k2, k3, k4, k5, k6, k7, k9]
    obtain ⟨u0_0, u0_1, u0_2, u0_3, u0_4, u0_5, u0_6, u0_7, u0_8, u0_9, u0_10, u0_11⟩ := a_cf p
    push_cast at u0_11 u0_9 u0_8 u0_7 u0_6 u0_5 u0_4 u0_2
    linarith [u0_11, u0_9, u0_8, u0_7, u0_6, u0_5, u0_4, u0_2]

end OMA.TRI

open PowerSeries OMA.S_oeis_a325690 OMA.TRI in
theorem OMA.solution : type_of% @OMA.S_oeis_a325690.main := by
  refine ⟨rec_all, ?_⟩
  have hP : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) : ℤ⟦X⟧) = 1 + C (-1 : ℤ) * X ^ 2 + C (-1 : ℤ) * X ^ 3 + C (-1 : ℤ) * X ^ 4 + C 1 * X ^ 5 + C 1 * X ^ 6 + C 1 * X ^ 7 + C (-1 : ℤ) * X ^ 9 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hN : (X ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4) : ℤ⟦X⟧) = C 1 * X ^ 3 + C 1 * X ^ 5 + C 1 * X ^ 6 + C 1 * X ^ 7 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hP, hN]
  have key : ∀ (c : ℤ) (j n : ℕ),
      coeff n (mk (fun n => (a n : ℤ)) * (C c * X ^ j)) = c * (if j ≤ n then ((a (n - j) : ℕ) : ℤ) else 0) := by
    intro c j n
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  have key2 : ∀ (c : ℤ) (j n : ℕ), coeff n (C c * X ^ j : ℤ⟦X⟧) = c * (if n = j then 1 else 0) := by
    intro c j n
    rw [coeff_C_mul, coeff_X_pow]
  ext n
  simp only [mul_add, map_add, mul_one, coeff_mk, key, key2]
  by_cases hn : 9 < n
  · rw [if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 7 by omega)]
    have hr := rec_all n (by omega)
    linarith [hr]
  · have hn' : n ≤ 9 := by omega
    have v0 : ((a 0 : ℕ) : ℤ) = 0 := by decide
    have v1 : ((a 1 : ℕ) : ℤ) = 0 := by decide
    have v2 : ((a 2 : ℕ) : ℤ) = 0 := by decide
    have v3 : ((a 3 : ℕ) : ℤ) = 1 := by decide
    have v4 : ((a 4 : ℕ) : ℤ) = 0 := by decide
    have v5 : ((a 5 : ℕ) : ℤ) = 2 := by decide
    have v6 : ((a 6 : ℕ) : ℤ) = 2 := by decide
    have v7 : ((a 7 : ℕ) : ℤ) = 4 := by decide
    have v8 : ((a 8 : ℕ) : ℤ) = 3 := by decide
    have v9 : ((a 9 : ℕ) : ℤ) = 7 := by decide
    interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]

-- submitted: re-ran the checker on 2026-11-29 (same proof, comment only)
