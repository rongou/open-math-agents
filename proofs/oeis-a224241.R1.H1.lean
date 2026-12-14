import OMAReductions.R_oeis_a224241_R1
import Mathlib

/-! Proof of step H1 of the reduction oeis-a224241.R1: classification of the k for which both
k^2 xor (k+1)^2 and k^2 xor (k+2)^2 are squares modulo every power of two (2-adic squares). -/

namespace A224241H1

/-- Splitting a xor at a power of two with a common low part. -/
theorem xor_split (s A B r : ℕ) (hr : r < 2 ^ s) :
    (2 ^ s * A + r) ^^^ (2 ^ s * B + r) = 2 ^ s * (A ^^^ B) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add A hr, Nat.testBit_two_pow_mul_add B hr]
  have h0 : (2 ^ s * (A ^^^ B)) = 2 ^ s * (A ^^^ B) + 0 := by simp
  rw [h0, Nat.testBit_two_pow_mul_add (A ^^^ B) (by positivity)]
  split_ifs
  · simp
  · rw [Nat.testBit_xor]

/-- Odd squares are one modulo eight. -/
theorem odd_sq_mod8 (a : ℕ) (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have h : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : a % 8 % 2 = 1 := by omega
  rw [Nat.pow_mod]
  generalize a % 8 = r at h h2
  interval_cases r <;> simp_all

/-- Necessity: an odd part of a square modulo `2^(s+3)` is one modulo eight. -/
theorem necessity : ∀ s w a : ℕ, w % 2 = 1 → 2 ^ s * w ≡ a ^ 2 [MOD 2 ^ (s + 3)] → w % 8 = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro w a hw h
    match s, ih, h with
    | 0, _, h =>
      simp only [pow_zero, one_mul, zero_add] at h
      have h' : w % 8 = a ^ 2 % 8 := h
      have ha : a % 2 = 1 := by
        rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
        · subst hb
          have e : (b + b) ^ 2 = 2 * (2 * b ^ 2) := by ring
          rw [e] at h'
          omega
        · omega
      rw [h', odd_sq_mod8 a ha]
    | 1, _, h =>
      exfalso
      have h8 : 2 ^ 1 * w ≡ a ^ 2 [MOD 8] := Nat.ModEq.of_dvd (by norm_num) h
      have h' : 2 * w % 8 = a ^ 2 % 8 := h8
      have hr : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod] at h'
      generalize a % 8 = r at hr h'
      interval_cases r <;> omega
    | s + 2, ih, h =>
      have h4 : 2 ^ (s + 2) * w ≡ a ^ 2 [MOD 4] :=
        Nat.ModEq.of_dvd (by rw [show (4:ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) h
      have hz : 2 ^ (s + 2) * w % 4 = 0 := by
        rw [pow_add]; simp [Nat.mul_mod, Nat.mul_assoc]
      have ha : a % 2 = 0 := by
        have h' : 2 ^ (s + 2) * w % 4 = a ^ 2 % 4 := h4
        rw [hz] at h'
        have hr : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
        rw [Nat.pow_mod] at h'
        have : a % 2 = a % 4 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
        generalize a % 4 = r at hr h' this
        interval_cases r <;> omega
      obtain ⟨b, rfl⟩ : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
      have h' : 4 * (2 ^ s * w) ≡ 4 * b ^ 2 [MOD 4 * 2 ^ (s + 3)] := by
        have e1 : 2 ^ (s + 2) * w = 4 * (2 ^ s * w) := by ring
        have e2 : (2 * b) ^ 2 = 4 * b ^ 2 := by ring
        have e3 : 2 ^ (s + 2 + 3) = 4 * 2 ^ (s + 3) := by ring
        rw [e1, e2, e3] at h
        exact h
      exact ih s (by omega) w b hw (Nat.ModEq.mul_left_cancel' (by norm_num) h')

/-- Hensel lifting for squares modulo powers of two. -/
theorem hensel (w : ℕ) (hw : w % 8 = 1) :
    ∀ m : ℕ, ∃ a : ℕ, a % 2 = 1 ∧ ((2 : ℤ) ^ (m + 3) ∣ (a : ℤ) ^ 2 - w) := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, rfl, ?_⟩
    have : (w : ℤ) % 8 = 1 := by exact_mod_cast hw
    simp only [zero_add]
    norm_num
    omega
  | succ m ih =>
    obtain ⟨a, ha, t, ht⟩ := ih
    rcases Int.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨a, ha, u, by rw [ht, hu]; ring⟩
    · obtain ⟨v, hv⟩ : ∃ v, a = 2 * v + 1 := ⟨a / 2, by omega⟩
      refine ⟨a + 2 ^ (m + 2), ?_, u + v + 1 + 2 ^ m, ?_⟩
      · rw [Nat.add_mod, ha]
        have : 2 ^ (m + 2) % 2 = 0 := by
          rw [pow_succ]; simp
        omega
      · have e : ((a + 2 ^ (m + 2) : ℕ) : ℤ) ^ 2 - w
            = ((a : ℤ) ^ 2 - w) + 2 * a * 2 ^ (m + 2) + (2 : ℤ) ^ (2 * m + 4) := by
          push_cast; ring
        rw [e, ht, hu, hv]
        push_cast
        ring

/-- Sufficiency: if the odd part is one mod eight, `4^q * w` is a square modulo every power of two. -/
theorem sufficiency (w : ℕ) (hw : w % 8 = 1) (q : ℕ) :
    ∀ n : ℕ, ∃ a : ℕ, 4 ^ q * w ≡ a ^ 2 [MOD 2 ^ n] := by
  intro n
  obtain ⟨a, -, h⟩ := hensel w hw n
  refine ⟨2 ^ q * a, ?_⟩
  have h1 : w ≡ a ^ 2 [MOD 2 ^ (n + 3)] := by
    rw [Nat.modEq_iff_dvd]; push_cast; exact h
  have h2 : 4 ^ q * w ≡ 4 ^ q * a ^ 2 [MOD 4 ^ q * 2 ^ (n + 3)] := Nat.ModEq.mul_left' _ h1
  have h3 : 4 ^ q * a ^ 2 = (2 ^ q * a) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm q 2, pow_mul]; norm_num
  rw [h3] at h2
  exact Nat.ModEq.of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _) h2


/-- Being a square modulo every power of two. -/
def Sq2 (x : ℕ) : Prop := ∀ n : ℕ, ∃ a : ℕ, x ≡ a ^ 2 [MOD 2 ^ n]

theorem not_sq2 (s w : ℕ) (hw : w % 2 = 1) (h8 : w % 8 ≠ 1) : ¬ Sq2 (2 ^ s * w) := by
  intro h
  obtain ⟨a, ha⟩ := h (s + 3)
  exact h8 (necessity s w a hw ha)

theorem sq2_of (q w : ℕ) (hw : w % 8 = 1) : Sq2 (4 ^ q * w) := sufficiency w hw q

/-- The first xor is odd, and it is one modulo eight exactly when `k % 4` is `0` or `3`. -/
theorem first_iff (k : ℕ) : Sq2 (k ^ 2 ^^^ (k + 1) ^ 2) ↔ (k % 4 = 0 ∨ k % 4 = 3) := by
  have hm : (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ 3 = (k % 8) ^ 2 % 8 ^^^ (k % 8 + 1) ^ 2 % 8 := by
    rw [Nat.xor_mod_two_pow]
    norm_num [Nat.pow_mod, Nat.add_mod]
  have key : ∀ r < 8, ((r ^ 2 % 8 ^^^ (r + 1) ^ 2 % 8) % 2 = 1) ∧
      ((r ^ 2 % 8 ^^^ (r + 1) ^ 2 % 8) = 1 ↔ (r % 4 = 0 ∨ r % 4 = 3)) := by decide
  obtain ⟨k1, k2⟩ := key (k % 8) (Nat.mod_lt _ (by norm_num))
  set X := k ^ 2 ^^^ (k + 1) ^ 2
  have hX2 : X % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd X (by norm_num : 2 ∣ 2 ^ 3), hm]; exact k1
  have hmod4 : k % 8 % 4 = k % 4 := Nat.mod_mod_of_dvd k (by norm_num)
  rw [hmod4] at k2
  have hX8 : X % 8 = 1 ↔ (k % 4 = 0 ∨ k % 4 = 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, hm]; exact k2
  constructor
  · intro h
    by_contra hc
    have := not_sq2 0 X hX2 (fun h' => hc (hX8.mp h'))
    simp only [pow_zero, one_mul] at this
    exact this h
  · intro h
    have := sq2_of 0 X (hX8.mpr h)
    simpa using this


/-- Reading off squareness from the residue modulo `2^(s+3)`. -/
theorem sq2_iff_residue (s Y : ℕ) (hs : Even s) (h0 : Y % 2 ^ s = 0)
    (h1 : (Y % (2 ^ s * 8)) / 2 ^ s % 2 = 1) :
    Sq2 Y ↔ (Y % (2 ^ s * 8)) / 2 ^ s = 1 := by
  have hY : Y = 2 ^ s * (Y / 2 ^ s) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
  have hw : (Y % (2 ^ s * 8)) / 2 ^ s = Y / 2 ^ s % 8 := Nat.mod_mul_right_div_self Y _ _
  rw [hw] at h1 ⊢
  have hw2 : Y / 2 ^ s % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]; exact h1
  constructor
  · intro h
    by_contra hc
    exact not_sq2 s (Y / 2 ^ s) hw2 hc (hY ▸ h)
  · intro h
    obtain ⟨q, rfl⟩ := hs
    have e : 2 ^ (q + q) = 4 ^ q := by rw [← two_mul, pow_mul]; norm_num
    have h2 := sq2_of q (Y / 2 ^ (q + q)) h
    rw [← e, ← hY] at h2
    exact h2

theorem second_even (k : ℕ) (hk : k % 4 = 0) :
    Sq2 (k ^ 2 ^^^ (k + 2) ^ 2) ↔ k % 8 = 0 := by
  have hm : (k ^ 2 ^^^ (k + 2) ^ 2) % 2 ^ 5 = (k % 32) ^ 2 % 32 ^^^ (k % 32 + 2) ^ 2 % 32 := by
    rw [Nat.xor_mod_two_pow]
    norm_num [Nat.pow_mod, Nat.add_mod]
  have key : ∀ r < 32, r % 4 = 0 → ((r ^ 2 % 32 ^^^ (r + 2) ^ 2 % 32) % 4 = 0) ∧
      ((r ^ 2 % 32 ^^^ (r + 2) ^ 2 % 32) / 4 % 2 = 1) ∧
      ((r ^ 2 % 32 ^^^ (r + 2) ^ 2 % 32) / 4 = 1 ↔ r % 8 = 0) := by decide
  obtain ⟨k0, k1, k2⟩ := key (k % 32) (Nat.mod_lt _ (by norm_num))
    (by rw [Nat.mod_mod_of_dvd k (by norm_num : 4 ∣ 32)]; exact hk)
  rw [Nat.mod_mod_of_dvd k (by norm_num : 8 ∣ 32)] at k2
  set Y := k ^ 2 ^^^ (k + 2) ^ 2
  have e : (2 : ℕ) ^ 2 * 8 = 2 ^ 5 := by norm_num
  have h0 : Y % 2 ^ 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd Y (by norm_num : 2 ^ 2 ∣ 2 ^ 5), hm]; exact k0
  rw [sq2_iff_residue 2 Y (by decide) h0 (by rw [e, hm]; exact k1), e, hm]
  exact k2

theorem second_three (k : ℕ) (hk : k % 8 = 3) :
    Sq2 (k ^ 2 ^^^ (k + 2) ^ 2) ↔ (k % 32 = 3 ∨ k % 32 = 27) := by
  have hm : (k ^ 2 ^^^ (k + 2) ^ 2) % 2 ^ 7 =
      (k % 128) ^ 2 % 128 ^^^ (k % 128 + 2) ^ 2 % 128 := by
    rw [Nat.xor_mod_two_pow]
    norm_num [Nat.pow_mod, Nat.add_mod]
  have key : ∀ r < 128, r % 8 = 3 → ((r ^ 2 % 128 ^^^ (r + 2) ^ 2 % 128) % 16 = 0) ∧
      ((r ^ 2 % 128 ^^^ (r + 2) ^ 2 % 128) / 16 % 2 = 1) ∧
      ((r ^ 2 % 128 ^^^ (r + 2) ^ 2 % 128) / 16 = 1 ↔ (r % 32 = 3 ∨ r % 32 = 27)) := by
    decide +kernel
  obtain ⟨k0, k1, k2⟩ := key (k % 128) (Nat.mod_lt _ (by norm_num))
    (by rw [Nat.mod_mod_of_dvd k (by norm_num : 8 ∣ 128)]; exact hk)
  rw [Nat.mod_mod_of_dvd k (by norm_num : 32 ∣ 128)] at k2
  set Y := k ^ 2 ^^^ (k + 2) ^ 2
  have e : (2 : ℕ) ^ 4 * 8 = 2 ^ 7 := by norm_num
  have h0 : Y % 2 ^ 4 = 0 := by
    rw [← Nat.mod_mod_of_dvd Y (by norm_num : 2 ^ 4 ∣ 2 ^ 7), hm]; exact k0
  rw [sq2_iff_residue 4 Y (by decide) h0 (by rw [e, hm]; exact k1), e, hm]
  exact k2


/-- For `k ≡ 7 (mod 8)` the second xor is never a square modulo all powers of two. -/
theorem second_seven (k : ℕ) (hk : k % 8 = 7) : ¬ Sq2 (k ^ 2 ^^^ (k + 2) ^ 2) := by
  obtain ⟨s, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (show k + 1 ≠ 0 by omega)
  obtain ⟨c, rfl⟩ := hm
  have hs : 3 ≤ s := by
    by_contra hs
    interval_cases s <;> omega
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 3 := ⟨s - 3, by omega⟩
  set Q := 2 ^ d with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hk1 : k + 1 = 8 * Q * (2 * c + 1) := by rw [hkm, pow_add]; ring
  have hbig : c + 1 ≤ 2 * Q * (2 * c + 1) ^ 2 := by
    have : (2 * c + 1) ≤ (2 * c + 1) ^ 2 := by nlinarith
    nlinarith
  set A := 2 * Q * (2 * c + 1) ^ 2 - (c + 1) with hAdef
  have hA : A + c + 1 = 2 * Q * (2 * c + 1) ^ 2 := by omega
  have e1 : k ^ 2 = 2 ^ (d + 5) * A + (16 * Q + 1) := by
    have h32 : (2 : ℕ) ^ (d + 5) = 32 * Q := by rw [hQ, pow_add]; ring
    rw [h32]
    have z1 : (k : ℤ) + 1 = 8 * Q * (2 * c + 1) := by exact_mod_cast hk1
    have z2 : (A : ℤ) + c + 1 = 2 * Q * (2 * c + 1) ^ 2 := by exact_mod_cast hA
    have : (k : ℤ) ^ 2 = 32 * Q * A + (16 * Q + 1) := by
      linear_combination ((k : ℤ) + 1 + 8 * Q * (2 * c + 1) - 2) * z1 - 32 * (Q : ℤ) * z2
    exact_mod_cast this
  have e2 : (k + 2) ^ 2 = 2 ^ (d + 5) * (A + (2 * c + 1)) + (16 * Q + 1) := by
    have h32 : (2 : ℕ) ^ (d + 5) = 32 * Q := by rw [hQ, pow_add]; ring
    have : (k + 2) ^ 2 = k ^ 2 + 4 * (k + 1) := by ring
    rw [this, e1, hk1, h32]
    ring
  have hr : 16 * Q + 1 < 2 ^ (d + 5) := by
    have h32 : (2 : ℕ) ^ (d + 5) = 32 * Q := by rw [hQ, pow_add]; ring
    omega
  rw [e1, e2, xor_split (d + 5) A (A + (2 * c + 1)) (16 * Q + 1) hr]
  -- the odd part `A ^^^ (A + m)` is not one modulo eight
  have hx8 : (A ^^^ (A + (2 * c + 1))) % 2 ^ 3 = A % 8 ^^^ (A % 8 + (2 * c + 1) % 8) % 8 := by
    rw [Nat.xor_mod_two_pow]
    norm_num [Nat.add_mod]
  have key1 : ∀ α < 8, ∀ u < 8, u % 2 = 0 ∨ (α ^^^ (α + u) % 8) % 2 = 1 := by decide
  have key2 : ∀ α < 8, ∀ u < 8, u % 2 = 0 ∨ (α ^^^ (α + u) % 8) ≠ 1 ∨
      (u = 1 ∧ α % 2 = 0) ∨ (u = 7 ∧ α % 2 = 1) := by decide
  have hu2 : (2 * c + 1) % 8 % 2 = 1 := by omega
  have k1 : (A % 8 ^^^ (A % 8 + (2 * c + 1) % 8) % 8) % 2 = 1 := by
    rcases key1 (A % 8) (Nat.mod_lt _ (by norm_num)) ((2 * c + 1) % 8)
      (Nat.mod_lt _ (by norm_num)) with h | h
    · omega
    · exact h
  have k2 : (A % 8 ^^^ (A % 8 + (2 * c + 1) % 8) % 8) = 1 →
      ((2 * c + 1) % 8 = 1 ∧ A % 8 % 2 = 0) ∨ ((2 * c + 1) % 8 = 7 ∧ A % 8 % 2 = 1) := by
    intro h
    rcases key2 (A % 8) (Nat.mod_lt _ (by norm_num)) ((2 * c + 1) % 8)
      (Nat.mod_lt _ (by norm_num)) with h' | h' | h'
    · omega
    · exact absurd h h'
    · exact h'
  apply not_sq2 (d + 5)
  · rw [← Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2 ^ 3), hx8]; exact k1
  · rw [show (8 : ℕ) = 2 ^ 3 by norm_num, hx8]
    intro h
    have hA' : A + c + 1 = 2 * (Q * (2 * c + 1) ^ 2) := by rw [hA]; ring
    have hpar : A % 2 = (c + 1) % 2 := by omega
    rcases k2 h with ⟨hu, ha⟩ | ⟨hu, ha⟩ <;> omega

/-- Assembly of the cases. -/
theorem classification (k : ℕ) :
    (∀ n : ℕ, ∃ a b : ℕ, (k ^ 2 ^^^ (k + 1) ^ 2) ≡ a ^ 2 [MOD 2 ^ n] ∧
      (k ^ 2 ^^^ (k + 2) ^ 2) ≡ b ^ 2 [MOD 2 ^ n]) ↔
    (k % 8 = 0 ∨ k % 32 = 3 ∨ k % 32 = 27) := by
  have split : (∀ n : ℕ, ∃ a b : ℕ, (k ^ 2 ^^^ (k + 1) ^ 2) ≡ a ^ 2 [MOD 2 ^ n] ∧
      (k ^ 2 ^^^ (k + 2) ^ 2) ≡ b ^ 2 [MOD 2 ^ n]) ↔
      Sq2 (k ^ 2 ^^^ (k + 1) ^ 2) ∧ Sq2 (k ^ 2 ^^^ (k + 2) ^ 2) := by
    constructor
    · intro h
      exact ⟨fun n => by obtain ⟨a, b, ha, -⟩ := h n; exact ⟨a, ha⟩,
        fun n => by obtain ⟨a, b, -, hb⟩ := h n; exact ⟨b, hb⟩⟩
    · rintro ⟨h1, h2⟩ n
      obtain ⟨a, ha⟩ := h1 n
      obtain ⟨b, hb⟩ := h2 n
      exact ⟨a, b, ha, hb⟩
  rw [split, first_iff]
  have hcases : k % 4 = 0 ∨ k % 8 = 3 ∨ k % 8 = 7 ∨ k % 4 = 1 ∨ k % 4 = 2 := by omega
  rcases hcases with h | h | h | h | h
  · rw [second_even k h]
    omega
  · rw [second_three k h]
    omega
  · constructor
    · rintro ⟨-, h2⟩
      exact absurd h2 (second_seven k h)
    · intro h'
      omega
  · constructor
    · rintro ⟨h1, -⟩
      omega
    · intro h'
      omega
  · constructor
    · rintro ⟨h1, -⟩
      omega
    · intro h'
      omega

end A224241H1

theorem OMA.solution : OMA.R_oeis_a224241_R1.H1 := by
  unfold OMA.R_oeis_a224241_R1.H1
  intro k
  exact A224241H1.classification k
