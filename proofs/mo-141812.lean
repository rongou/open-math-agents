import OMAStatements.S_mo_141812
import Mathlib

open Nat in
lemma P4_inv (k : ℕ) :
    (fib (2 * k + 1) : ℤ) ^ 2 + (fib (2 * k + 3)) ^ 2 + 1
      = 3 * fib (2 * k + 1) * fib (2 * k + 3) := by
  induction k with
  | zero => norm_num [fib_add_two]
  | succ k ih =>
    have hC : fib (2 * k + 3) = fib (2 * k + 1) + fib (2 * k + 2) := fib_add_two
    have hD : fib (2 * k + 4) = fib (2 * k + 2) + fib (2 * k + 3) := fib_add_two
    have hE : fib (2 * k + 5) = fib (2 * k + 3) + fib (2 * k + 4) := fib_add_two
    have h1 : (fib (2 * (k + 1) + 3) : ℤ) = 3 * fib (2 * k + 3) - fib (2 * k + 1) := by
      rw [show 2 * (k + 1) + 3 = 2 * k + 5 by ring, hE, hD, hC]
      push_cast
      ring
    have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    rw [h2, h1]
    linear_combination ih

lemma P4_prime_mem {s p q i j : ℕ} (hs : s.Prime) (hp : p.Prime) (hq : q.Prime)
    (h : s ∣ p ^ i * q ^ j) : s = p ∨ s = q := by
  rcases (Nat.Prime.dvd_mul hs).1 h with h | h
  · left; exact (Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h)
  · right; exact (Nat.prime_dvd_prime_iff_eq hs hq).1 (hs.dvd_of_dvd_pow h)

lemma P4_prime_mem3 {s p q r : ℕ} (hs : s.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : s ∣ p * q * r) : s = p ∨ s = q ∨ s = r := by
  rcases (Nat.Prime.dvd_mul hs).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hs).1 h with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hs hp).1 h
    · right; left; exact (Nat.prime_dvd_prime_iff_eq hs hq).1 h
  · right; right; exact (Nat.prime_dvd_prime_iff_eq hs hr).1 h

open Nat in
lemma P4_good (j : ℕ) :
    OMA.S_mo_141812.GoodType (fib (2 * (15 * j + 7) + 1)) (fib (2 * (15 * j + 7) + 3)) := by
  set a := fib (2 * (15 * j + 7) + 1) with ha
  set b := fib (2 * (15 * j + 7) + 3) with hb
  have hinv : 1 + a ^ 2 + b ^ 2 = 3 * a * b := by
    have := P4_inv (15 * j + 7)
    rw [← ha, ← hb] at this
    have : ((1 + a ^ 2 + b ^ 2 : ℕ) : ℤ) = ((3 * a * b : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have h610 : 610 ∣ a := by
    have : fib 15 ∣ a := fib_dvd _ _ ⟨2 * j + 1, by ring⟩
    simpa [show fib 15 = 610 by decide] using this
  have hab : a < b := by
    rw [ha, hb, show 2 * (15 * j + 7) + 3 = (2 * (15 * j + 7) + 1) + 2 by ring, fib_add_two]
    have : 0 < fib (2 * (15 * j + 7) + 1 + 1) := fib_pos.2 (by omega)
    omega
  have ha3 : 3 ≤ a := by
    have := Nat.le_of_dvd (fib_pos.2 (by omega)) h610
    omega
  have hn : ∀ s, s ∣ 610 * 3 → s ∣ 1 + a ^ 2 + b ^ 2 := by
    intro s hs
    rw [hinv]
    exact hs.trans (by obtain ⟨c, hc⟩ := h610; exact ⟨c * b, by rw [hc]; ring⟩)
  have h2 := hn 2 (by norm_num)
  have h3 := hn 3 (by norm_num)
  have h5 := hn 5 (by norm_num)
  have h61 := hn 61 (by norm_num)
  refine ⟨ha3, hab, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.dvd_one.1
    have h1 : Nat.gcd a b ∣ 1 + a ^ 2 + b ^ 2 := by
      rw [hinv]; exact (Nat.gcd_dvd_left a b).trans ⟨3 * b, by ring⟩
    have h2' : Nat.gcd a b ∣ a ^ 2 + b ^ 2 :=
      Nat.dvd_add (Dvd.dvd.pow (Nat.gcd_dvd_left a b) two_ne_zero)
        (Dvd.dvd.pow (Nat.gcd_dvd_right a b) two_ne_zero)
    have h3' : Nat.gcd a b ∣ a ^ 2 + b ^ 2 + 1 := by
      rwa [show a ^ 2 + b ^ 2 + 1 = 1 + a ^ 2 + b ^ 2 by ring]
    exact (Nat.dvd_add_right h2').1 h3'
  · rw [hinv]; exact ⟨3 * b, by ring⟩
  · rw [hinv]; exact ⟨3 * a, by ring⟩
  · rintro ⟨p, q, i, j, hp, hq, he⟩
    rw [he] at h2 h3 h5
    have := P4_prime_mem (by norm_num) hp hq h2
    have := P4_prime_mem (by norm_num) hp hq h3
    have := P4_prime_mem (by norm_num) hp hq h5
    omega
  · rintro ⟨p, q, r, hp, hq, hr, he⟩
    rw [he] at h2 h3 h5 h61
    have := P4_prime_mem3 (by norm_num) hp hq hr h2
    have := P4_prime_mem3 (by norm_num) hp hq hr h3
    have := P4_prime_mem3 (by norm_num) hp hq hr h5
    have := P4_prime_mem3 (by norm_num) hp hq hr h61
    omega

theorem OMA.solution : type_of% @OMA.S_mo_141812.main := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ => (Nat.fib (2 * (15 * j + 7) + 1), Nat.fib (2 * (15 * j + 7) + 3)))
  · intro j₁ j₂ h
    have h1 : Nat.fib ((2 * (15 * j₁ + 6) + 1) + 2) = Nat.fib ((2 * (15 * j₂ + 6) + 1) + 2) := by
      have := congrArg Prod.fst h
      simpa [show ∀ j, 2 * (15 * j + 7) + 1 = (2 * (15 * j + 6) + 1) + 2 from fun j => by ring]
        using this
    have := Nat.fib_add_two_strictMono.injective h1
    omega
  · intro j
    exact P4_good j
