import OMAReductions.R_oeis_a262922_R3
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3`

A further reduction of the step `oeis-a262922.R3.H1` (odd eventual period `T`).
It incorporates a new theorem about the `T = 1` all-true atom word:

**Under `A n = (gcd (a n) (n+2) ≠ 1) ∨ (a (n+2) ≤ a (n+1))` eventually true,
not every even step can add** (`AllTrue.not_all_even_add`).

Proof sketch. If every even step `2k` adds, then the following odd step must
divide and the word is the strictly alternating `A D A D …`. For odd `R` this
already fails after two steps by parity: an adding even step makes the value
there odd, the value after the next addition is even, and the next even step
(add) would need `gcd = 1` with an even modulus.  For even `R` the addition at
an even index leaves an even value, the next even value is `b (k+1) = (b k +
2k+2+R) / g k` with `g k = gcd (b k+R-1, 2k+3) ≥ 3`, hence `b k ≤ k + C`;
choosing an even index with `2k+3` a large prime makes `g k = 1`, contradiction.

This file files that theorem together with:

* `H1`: `T = 1`, all-true, **every** even step divides (the remaining
  "all-even-division" regime);
* `H2`: `T = 1`, all-true, some even step adds and some even step divides (the
  mixed regime; the second assumption is discharged in `main` by the theorem
  above);
* `H3`: odd `T >= 3`, `T`-periodic, with at least one addition somewhere.

`no_all_div` (no tail where every step divides) is proved as well and is used
in `main` to add the "at least one addition" assumption to `H3`.  The `T = 1`
all-false case is settled by `AllAdd.no_all_add`.
-/

namespace OMA.R_oeis_a262922_R3_H1_R3

open OMA.S_oeis_a262922

namespace AllAdd

/-- Value formula in the all-addition regime. -/
theorem value_formula {R u N : ℕ}
    (h : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1) :
    ∀ k : ℕ, 2 * (sequence R u (N + k) : ℤ) =
      2 * (sequence R u N : ℤ) + (k : ℤ) * (2 * (N : ℤ) + k + 3 + 2 * (R : ℤ)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : sequence R u (N + k + 1) =
        sequence R u (N + k) + (N + k + 2) + R := by
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u (N + k), if_pos (h (N + k) (by omega))]
    rw [show N + (k + 1) = N + k + 1 by omega, hstep]
    push_cast
    linarith

/-- The key identity: the doubled value is `D` plus a multiple of the modulus. -/
theorem key_identity {R u N k : ℕ}
    (h : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1) :
    2 * (sequence R u (N + k) : ℤ) =
      (2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ))) +
        ((N : ℤ) + k + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ) + k) := by
  rw [value_formula h k]
  ring

/-- If an odd prime divides `D`, an all-addition regime is impossible. -/
theorem no_all_add_of_odd_prime {R u N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1)
    (hD : (p : ℤ) ∣ 2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ))) :
    False := by
  have hp1 : 1 ≤ p := hp.one_le
  set k : ℕ := (N + 2) * (p - 1) with hkdef
  have hkmod : ((N : ℤ) + (k : ℤ) + 2) = ((N : ℤ) + 2) * (p : ℤ) := by
    have hkz : (k : ℤ) = ((N : ℤ) + 2) * ((p : ℤ) - 1) := by
      rw [hkdef, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hp1]
      norm_num
    rw [hkz]
    ring
  have hdiv : (p : ℤ) ∣ ((N : ℤ) + k + 2) := by
    rw [hkmod]; exact dvd_mul_left _ _
  have h2a : (p : ℤ) ∣ 2 * (sequence R u (N + k) : ℤ) := by
    rw [key_identity (k := k) h]
    exact dvd_add hD (dvd_mul_of_dvd_left hdiv _)
  have hpn : p ∣ 2 * sequence R u (N + k) := by
    have := h2a
    exact_mod_cast this
  have hp2' : ¬ p ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    exact hp2 (le_antisymm this hp.two_le)
  have hpa : p ∣ sequence R u (N + k) := by
    rcases hp.dvd_mul.mp hpn with h' | h'
    · exact absurd h' hp2'
    · exact h'
  have hpm : p ∣ N + k + 2 := by
    have : (p : ℤ) ∣ ((N + k + 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]; exact hdiv
    exact_mod_cast this
  have hg : p ∣ (sequence R u (N + k)).gcd (N + k + 2) := Nat.dvd_gcd hpa hpm
  have hpos : 0 < (sequence R u (N + k)).gcd (N + k + 2) :=
    Nat.gcd_pos_of_pos_right _ (by omega)
  have hle := Nat.le_of_dvd hpos hg
  have hone := h (N + k) (by omega)
  have hp2le : 2 ≤ p := hp.two_le
  omega

/-- In the all-addition branch `D` has no odd prime divisor. -/
theorem all_add_D_no_odd_prime {R u N : ℕ}
    (h : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1) :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ ((p : ℤ) ∣ 2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ))) := by
  intro p hp hp2 hD
  exact no_all_add_of_odd_prime hp hp2 h hD

/-- A natural number with no odd prime divisor is a power of two. -/
theorem eq_two_pow_of_no_odd_prime {m : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ m) : ∃ j : ℕ, m = 2 ^ j := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · exact absurd (Nat.dvd_zero 3) (h 3 (by norm_num) (by norm_num))
    · by_cases h2 : 2 ∣ m
      · obtain ⟨m', rfl⟩ := h2
        have hm' : m' < 2 * m' := by
          rcases Nat.eq_zero_or_pos m' with h0 | h0
          · subst h0; simp at hm
          · omega
        obtain ⟨j, hj⟩ := ih m' hm' (fun p hp hp2 hpm => h p hp hp2 (Dvd.dvd.mul_left hpm 2))
        exact ⟨j + 1, by rw [hj]; ring⟩
      · by_cases hm1 : m = 1
        · exact ⟨0, by simp [hm1]⟩
        · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
          have hp2 : p ≠ 2 := by
            intro he
            subst he
            exact h2 hpm
          exact absurd hpm (h p hp hp2)

/-- In the all-addition branch `D` has no odd prime divisor. -/
theorem all_add_D_even {R u N : ℕ} :
    2 ∣ 2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ)) := by
  have h1 : ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ)) =
      ((N : ℤ) + 2) * ((N : ℤ) + 1) + ((N : ℤ) + 2) * (2 * (R : ℤ)) := by ring
  rw [h1]
  have h2 : (2 : ℤ) ∣ ((N : ℤ) + 2) * ((N : ℤ) + 1) := by
    rcases Int.even_or_odd N with he | ho
    · obtain ⟨t, ht⟩ := he
      exact ⟨(t + 1) * (2 * t + 1), by rw [ht]; ring⟩
    · obtain ⟨t, ht⟩ := ho
      exact ⟨(2 * t + 3) * (t + 1), by rw [ht]; ring⟩
  exact dvd_sub (dvd_mul_right 2 _) (dvd_add h2 ⟨((N : ℤ) + 2) * (R : ℤ), by ring⟩)

/-- **The degenerate condition**: in the all-addition branch, `D = ± 2^j`. -/
theorem all_add_D_is_pow_two {R u N : ℕ}
    (h : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1) :
    ∃ j : ℕ,
      (2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ)) = 2 ^ j) ∨
      (2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ)) = -(2 ^ j)) := by
  set D : ℤ := 2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ)) with hD
  have hnodvd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ D.natAbs := by
    intro p hp hp2 hpd
    have hdvd : (p : ℤ) ∣ D := by
      have h1 : (p : ℤ) ∣ (D.natAbs : ℤ) := by exact_mod_cast hpd
      exact Int.dvd_natAbs.mp h1
    exact all_add_D_no_odd_prime h p hp hp2 hdvd
  obtain ⟨j, hj⟩ := eq_two_pow_of_no_odd_prime hnodvd
  rcases Int.natAbs_eq D with he | he
  · exact ⟨j, Or.inl (by rw [he, hj]; push_cast; ring)⟩
  · exact ⟨j, Or.inr (by rw [he, hj]; push_cast; ring)⟩

/-! ### Parity: the modulus classes `0` and `2` mod `4` -/

private theorem exists_k_mod_four_zero (N : ℕ) : ∃ k, k < 4 ∧ (N + k + 2) % 4 = 0 := by
  have hN : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : N % 4
  · exact ⟨2, by norm_num, by omega⟩
  · exact ⟨1, by norm_num, by omega⟩
  · exact ⟨0, by norm_num, by omega⟩
  · exact ⟨3, by norm_num, by omega⟩

private theorem exists_k_mod_four_two (N : ℕ) : ∃ k, k < 4 ∧ (N + k + 2) % 4 = 2 := by
  have hN : N % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : N % 4
  · exact ⟨0, by norm_num, by omega⟩
  · exact ⟨3, by norm_num, by omega⟩
  · exact ⟨2, by norm_num, by omega⟩
  · exact ⟨1, by norm_num, by omega⟩

private theorem even_pos_one {a m R u : ℕ} (hm : m = 4 * u + 2)
    (h : 2 * (a : ℤ) = 2 + (m : ℤ) * ((m : ℤ) - 1 + 2 * R)) : 2 ∣ a := by
  subst hm
  have hcast : 2 * (a : ℤ) = 2 + ((4 * u + 2 : ℕ) : ℤ) * (((4 * u + 2 : ℕ) : ℤ) - 1 + 2 * R) := h
  push_cast at hcast
  have hz : (a : ℤ) = (2 * (u : ℤ) * ((2 * u + R : ℕ) : ℤ) + (u : ℤ) + ((2 * u + R : ℕ) : ℤ) + 1) +
      (2 * (u : ℤ) * ((2 * u + R : ℕ) : ℤ) + (u : ℤ) + ((2 * u + R : ℕ) : ℤ) + 1) := by
    push_cast
    nlinarith
  exact even_iff_two_dvd.mp ((Int.even_coe_nat a).mp ⟨_, hz⟩)

private theorem even_pos_ge_two {a m R s j : ℕ} (hj : 2 ≤ j) (hm : m = 4 * s)
    (h : 2 * (a : ℤ) = 2 ^ j + (m : ℤ) * ((m : ℤ) - 1 + 2 * R)) : 2 ∣ a := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  subst hm
  rw [pow_add] at h
  norm_num at h
  have hz : (a : ℤ) = ((2 : ℤ) ^ j' + (s : ℤ) * (4 * (s : ℤ) - 1 + 2 * R)) +
      ((2 : ℤ) ^ j' + (s : ℤ) * (4 * (s : ℤ) - 1 + 2 * R)) := by
    nlinarith
  exact even_iff_two_dvd.mp ((Int.even_coe_nat a).mp ⟨_, hz⟩)

private theorem even_neg_one {a m R u : ℕ} (hm : m = 4 * u + 2)
    (h : 2 * (a : ℤ) = (m : ℤ) * ((m : ℤ) - 1 + 2 * R) - 2) : 2 ∣ a := by
  subst hm
  have hcast : 2 * (a : ℤ) = ((4 * u + 2 : ℕ) : ℤ) * (((4 * u + 2 : ℕ) : ℤ) - 1 + 2 * R) - 2 := h
  push_cast at hcast
  have hz : (a : ℤ) = (2 * (u : ℤ) * ((2 * u + R : ℕ) : ℤ) + (u : ℤ) + ((2 * u + R : ℕ) : ℤ)) +
      (2 * (u : ℤ) * ((2 * u + R : ℕ) : ℤ) + (u : ℤ) + ((2 * u + R : ℕ) : ℤ)) := by
    push_cast
    nlinarith
  exact even_iff_two_dvd.mp ((Int.even_coe_nat a).mp ⟨_, hz⟩)

private theorem even_neg_ge_two {a m R s j : ℕ} (hj : 2 ≤ j) (hm : m = 4 * s)
    (h : 2 * (a : ℤ) = (m : ℤ) * ((m : ℤ) - 1 + 2 * R) - 2 ^ j) : 2 ∣ a := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  subst hm
  rw [pow_add] at h
  norm_num at h
  have hz : (a : ℤ) = ((s : ℤ) * (4 * (s : ℤ) - 1 + 2 * R) - (2 : ℤ) ^ j') +
      ((s : ℤ) * (4 * (s : ℤ) - 1 + 2 * R) - (2 : ℤ) ^ j') := by
    nlinarith
  exact even_iff_two_dvd.mp ((Int.even_coe_nat a).mp ⟨_, hz⟩)

/-- **No sequence with `R >= 4` adds forever**: if every step from `N` on is an
addition, `gcd (a n) (n+2) = 1`, then we reach a contradiction. -/
theorem no_all_add {R u N : ℕ}
    (h : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1) : False := by
  have hDeven : (2 : ℤ) ∣ 2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ)) :=
    all_add_D_even
  have hkey (k : ℕ) : 2 * (sequence R u (N + k) : ℤ) =
      (2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ))) +
        ((N : ℤ) + k + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ) + k) :=
    key_identity (k := k) h
  obtain ⟨j, hj | hj⟩ := all_add_D_is_pow_two (R := R) (u := u) (N := N) h
  · -- D = 2^j
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · exfalso
        subst h0
        rw [hj] at hDeven
        norm_num at hDeven
      · exact hpos
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · -- j = 1: pick n+2 ≡ 2 (mod 4)
      have hj1' : j = 1 := by omega
      obtain ⟨k, -, hkmod⟩ := exists_k_mod_four_two N
      obtain ⟨u', hu'⟩ : ∃ u', N + k + 2 = 4 * u' + 2 := ⟨(N + k + 2) / 4, by omega⟩
      have h2a : 2 * (sequence R u (N + k) : ℤ) =
          2 + ((N + k + 2 : ℕ) : ℤ) * (((N + k + 2 : ℕ) : ℤ) - 1 + 2 * R) := by
        have hD2 : 2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ)) = 2 := by
          rw [hj, hj1']; norm_num
        have hk := hkey k
        rw [hD2] at hk
        rw [hk]
        push_cast
        ring
      have h2dvd : 2 ∣ sequence R u (N + k) := even_pos_one hu' h2a
      have hm2 : 2 ∣ N + k + 2 := ⟨2 * u' + 1, by omega⟩
      have hg := h (N + k) (by omega)
      have hdvd : 2 ∣ (sequence R u (N + k)).gcd (N + k + 2) := Nat.dvd_gcd h2dvd hm2
      have hpos : 0 < (sequence R u (N + k)).gcd (N + k + 2) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have := Nat.le_of_dvd hpos hdvd
      omega
    · -- j >= 2: pick n+2 ≡ 0 (mod 4)
      obtain ⟨k, -, hkmod⟩ := exists_k_mod_four_zero N
      obtain ⟨s', hs'⟩ : ∃ s', N + k + 2 = 4 * s' := ⟨(N + k + 2) / 4, by omega⟩
      have h2a : 2 * (sequence R u (N + k) : ℤ) =
          (2 : ℤ) ^ j + ((N + k + 2 : ℕ) : ℤ) * (((N + k + 2 : ℕ) : ℤ) - 1 + 2 * R) := by
        have hk := hkey k
        rw [hj] at hk
        rw [hk]
        push_cast
        ring
      have h2dvd : 2 ∣ sequence R u (N + k) := even_pos_ge_two hj2 hs' h2a
      have hm2 : 2 ∣ N + k + 2 := ⟨2 * s', by omega⟩
      have hg := h (N + k) (by omega)
      have hdvd : 2 ∣ (sequence R u (N + k)).gcd (N + k + 2) := Nat.dvd_gcd h2dvd hm2
      have hpos : 0 < (sequence R u (N + k)).gcd (N + k + 2) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have := Nat.le_of_dvd hpos hdvd
      omega
  · -- D = -2^j
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · exfalso
        subst h0
        rw [hj] at hDeven
        norm_num at hDeven
      · exact hpos
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · -- j = 1: pick n+2 ≡ 2 (mod 4)
      have hj1' : j = 1 := by omega
      obtain ⟨k, -, hkmod⟩ := exists_k_mod_four_two N
      obtain ⟨u', hu'⟩ : ∃ u', N + k + 2 = 4 * u' + 2 := ⟨(N + k + 2) / 4, by omega⟩
      have h2a : 2 * (sequence R u (N + k) : ℤ) =
          ((N + k + 2 : ℕ) : ℤ) * (((N + k + 2 : ℕ) : ℤ) - 1 + 2 * R) - 2 := by
        have hD2 : 2 * (sequence R u N : ℤ) - ((N : ℤ) + 2) * ((N : ℤ) + 1 + 2 * (R : ℤ)) = -2 := by
          rw [hj, hj1']; norm_num
        have hk := hkey k
        rw [hD2] at hk
        rw [hk]
        push_cast
        ring
      have h2dvd : 2 ∣ sequence R u (N + k) := even_neg_one hu' h2a
      have hm2 : 2 ∣ N + k + 2 := ⟨2 * u' + 1, by omega⟩
      have hg := h (N + k) (by omega)
      have hdvd : 2 ∣ (sequence R u (N + k)).gcd (N + k + 2) := Nat.dvd_gcd h2dvd hm2
      have hpos : 0 < (sequence R u (N + k)).gcd (N + k + 2) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have := Nat.le_of_dvd hpos hdvd
      omega
    · -- j >= 2: pick n+2 ≡ 0 (mod 4)
      obtain ⟨k, -, hkmod⟩ := exists_k_mod_four_zero N
      obtain ⟨s', hs'⟩ : ∃ s', N + k + 2 = 4 * s' := ⟨(N + k + 2) / 4, by omega⟩
      have h2a : 2 * (sequence R u (N + k) : ℤ) =
          ((N + k + 2 : ℕ) : ℤ) * (((N + k + 2 : ℕ) : ℤ) - 1 + 2 * R) - (2 : ℤ) ^ j := by
        have hk := hkey k
        rw [hj] at hk
        rw [hk]
        push_cast
        ring
      have h2dvd : 2 ∣ sequence R u (N + k) := even_neg_ge_two hj2 hs' h2a
      have hm2 : 2 ∣ N + k + 2 := ⟨2 * s', by omega⟩
      have hg := h (N + k) (by omega)
      have hdvd : 2 ∣ (sequence R u (N + k)).gcd (N + k + 2) := Nat.dvd_gcd h2dvd hm2
      have hpos : 0 < (sequence R u (N + k)).gcd (N + k + 2) :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      have := Nat.le_of_dvd hpos hdvd
      omega

end AllAdd

namespace AllTrue

open OMA.S_oeis_a262922

variable {R u : ℕ}

/-- From a positive initial value the sequence is positive. -/
theorem pos (hu : 0 < u) : ∀ n, 0 < sequence R u n := by
  intro n
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u n]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

/-- An addition step. -/
theorem step_add {n : ℕ} (h : (sequence R u n).gcd (n + 2) = 1) :
    sequence R u (n + 1) = sequence R u n + (n + 2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u n, if_pos h]

/-- A division step. -/
theorem step_div {n : ℕ} (h : (sequence R u n).gcd (n + 2) ≠ 1) :
    sequence R u (n + 1) = sequence R u n / (sequence R u n).gcd (n + 2) := by
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u n, if_neg h]

/-- An addition increases the value. -/
theorem add_gt {n : ℕ} (h : (sequence R u n).gcd (n + 2) = 1) :
    sequence R u n < sequence R u (n + 1) := by
  rw [step_add h]; omega

/-- If the next value did not increase, the step was a division. -/
theorem gcd_ne_one_of_le {n : ℕ}
    (h : sequence R u (n + 1) ≤ sequence R u n) :
    (sequence R u n).gcd (n + 2) ≠ 1 := by
  intro hg
  rw [step_add hg] at h
  omega

/-! ## Parity helpers -/

theorem odd_of_gcd_eq_one_of_even {x m : ℕ} (hm : Even m) (hg : x.gcd m = 1) : Odd x := by
  rw [← Nat.not_even_iff_odd]
  intro hx
  have h2x : 2 ∣ x := even_iff_two_dvd.mp hx
  have h2m : 2 ∣ m := even_iff_two_dvd.mp hm
  have h2 : 2 ∣ x.gcd m := Nat.dvd_gcd h2x h2m
  rw [hg] at h2
  omega

theorem odd_of_dvd_odd {g m : ℕ} (hd : g ∣ m) (hm : Odd m) : Odd g := by
  obtain ⟨q, rfl⟩ := hd
  exact (Nat.odd_mul.mp hm).1

theorem odd_div_odd {x g : ℕ} (hx : Odd x) (hd : g ∣ x) (hg : Odd g) : Odd (x / g) := by
  have hxg : x / g * g = x := Nat.div_mul_cancel hd
  have h : Odd (x / g * g) := by rw [hxg]; exact hx
  exact (Nat.odd_mul.mp h).1

theorem even_div_odd {x g : ℕ} (hx : Even x) (hd : g ∣ x) (hg : Odd g) : Even (x / g) := by
  have hxg : x / g * g = x := Nat.div_mul_cancel hd
  have h : Even (x / g * g) := by rw [hxg]; exact hx
  rcases Nat.even_mul.mp h with h' | h'
  · exact h'
  · exact absurd h' (Nat.not_even_iff_odd.mpr hg)

/-! ## No all-division tail -/

/-- There is no tail in which every step divides. -/
theorem no_all_div (hu : 0 < u) {N : ℕ}
    (h : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1) : False := by
  have hdec : ∀ k, sequence R u (N + k) ≤ sequence R u N / 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := step_div (h (N + k) (by omega))
      have hg2 : 2 ≤ (sequence R u (N + k)).gcd (N + k + 2) := by
        have hne : (sequence R u (N + k)).gcd (N + k + 2) ≠ 1 := h (N + k) (by omega)
        have hpos := Nat.gcd_pos_of_pos_right (sequence R u (N + k)) (by omega : 0 < N + k + 2)
        omega
      have hhalf : sequence R u (N + k) / (sequence R u (N + k)).gcd (N + k + 2)
          ≤ sequence R u (N + k) / 2 :=
        Nat.div_le_div_left hg2 (by norm_num)
      calc sequence R u (N + k + 1) = sequence R u (N + k) / _ := hstep
        _ ≤ sequence R u (N + k) / 2 := hhalf
        _ ≤ sequence R u N / 2 ^ k / 2 := Nat.div_le_div_right ih
        _ = sequence R u N / 2 ^ (k + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ]
  have hposk : 0 < sequence R u (N + sequence R u N) := pos hu _
  have hle := hdec (sequence R u N)
  have hlt : sequence R u N < 2 ^ (sequence R u N) := Nat.lt_pow_self (by norm_num : 1 < 2)
  have hzero : sequence R u N / 2 ^ (sequence R u N) = 0 := Nat.div_eq_of_lt hlt
  omega

/-! ## The main sub-case: not all even steps add -/

/-- Under `A` eventually true, not every even step adds. -/
theorem not_all_even_add {R u N : ℕ} (hR : 0 < R)
    (hA : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) :
    ¬ (∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) = 1) := by
  intro hall
  obtain ⟨n0, hn0, hn0e⟩ : ∃ n0, N ≤ n0 ∧ Even n0 := by
    rcases Nat.even_or_odd N with h | h
    · exact ⟨N, le_rfl, h⟩
    · exact ⟨N + 1, by omega, h.add_odd odd_one⟩
  have hn0e2 : Even (n0 + 2) := hn0e.add (by norm_num : Even 2)
  have hn0e4 : Even (n0 + 4) := hn0e.add (by norm_num : Even 4)
  have hn03 : Odd (n0 + 3) := hn0e.add_odd (by norm_num : Odd 3)
  rcases Nat.even_or_odd R with hRe | hRo
  · -- R even: every even step adds; the odd steps divide; a prime modulus kills it
    -- structure at every even index
    have hstruct : ∀ k : ℕ, ∃ g : ℕ, 3 ≤ g ∧
        g = (sequence R u (n0 + 2 * k + 1)).gcd (n0 + 2 * k + 3) ∧
        sequence R u (n0 + 2 * k + 2) =
          (sequence R u (n0 + 2 * k) + (n0 + 2 * k + 2) + R) / g := by
      intro k
      have hE : N ≤ n0 + 2 * k := by omega
      have hEe : Even (n0 + 2 * k) := hn0e.add (even_two_mul k)
      have hEe2 : Even (n0 + 2 * k + 2) := hEe.add (by norm_num : Even 2)
      have hg : (sequence R u (n0 + 2 * k)).gcd (n0 + 2 * k + 2) = 1 := hall _ hE hEe
      have hadd : sequence R u (n0 + 2 * k + 1) =
          sequence R u (n0 + 2 * k) + (n0 + 2 * k + 2) + R := step_add hg
      have hle : sequence R u (n0 + 2 * k + 2) ≤ sequence R u (n0 + 2 * k + 1) :=
        (hA _ hE).resolve_left (fun hne => hne hg)
      have hg' : (sequence R u (n0 + 2 * k + 1)).gcd (n0 + 2 * k + 3) ≠ 1 := by
        intro hc
        rw [step_add hc] at hle
        omega
      have hoddE : Odd (sequence R u (n0 + 2 * k)) :=
        odd_of_gcd_eq_one_of_even (m := n0 + 2 * k + 2) hEe2 hg
      have hodd1 : Odd (sequence R u (n0 + 2 * k + 1)) := by
        rw [hadd]
        exact (hoddE.add_even hEe2).add_even hRe
      have hg3 : 3 ≤ (sequence R u (n0 + 2 * k + 1)).gcd (n0 + 2 * k + 3) := by
        have hoddg : Odd ((sequence R u (n0 + 2 * k + 1)).gcd (n0 + 2 * k + 3)) :=
          odd_of_dvd_odd (Nat.gcd_dvd_left _ _) hodd1
        obtain ⟨t, ht⟩ := hoddg
        omega
      refine ⟨_, hg3, rfl, ?_⟩
      rw [step_div hg', hadd]
    -- the bound
    let C : ℕ := sequence R u n0 + n0 + R + 10
    have hbound : ∀ k, sequence R u (n0 + 2 * k) ≤ k + C := by
      intro k
      induction k with
      | zero =>
        have h0 : sequence R u (n0 + 2 * 0) = sequence R u n0 := by rw [Nat.mul_zero, Nat.add_zero]
        rw [h0]
        simp only [C]
        omega
      | succ k ih =>
        rw [show n0 + 2 * (k + 1) = n0 + 2 * k + 2 by omega]
        obtain ⟨g, hg3, hgeq, hrec⟩ := hstruct k
        have hE : N ≤ n0 + 2 * k := by omega
        have hEe : Even (n0 + 2 * k) := hn0e.add (even_two_mul k)
        have hg : (sequence R u (n0 + 2 * k)).gcd (n0 + 2 * k + 2) = 1 := hall _ hE hEe
        have hadd : sequence R u (n0 + 2 * k + 1) =
            sequence R u (n0 + 2 * k) + (n0 + 2 * k + 2) + R := step_add hg
        have hdvd : g ∣ sequence R u (n0 + 2 * k) + (n0 + 2 * k + 2) + R := by
          rw [← hadd, hgeq]
          exact Nat.gcd_dvd_left _ _
        have hBg : sequence R u (n0 + 2 * k + 2) * g =
            sequence R u (n0 + 2 * k) + (n0 + 2 * k + 2) + R := by
          rw [hrec, Nat.div_mul_cancel hdvd]
        have h1 : sequence R u (n0 + 2 * k + 2) * 3 ≤
            sequence R u (n0 + 2 * k) + (n0 + 2 * k + 2) + R :=
          calc sequence R u (n0 + 2 * k + 2) * 3 ≤ sequence R u (n0 + 2 * k + 2) * g :=
                Nat.mul_le_mul_left _ hg3
            _ = _ := hBg
        have h2 : sequence R u (n0 + 2 * k + 2) ≤
            (sequence R u (n0 + 2 * k) + (n0 + 2 * k + 2) + R) / 3 :=
          (Nat.le_div_iff_mul_le (by norm_num)).mpr h1
        have h3 : (sequence R u (n0 + 2 * k) + (n0 + 2 * k + 2) + R) / 3 ≤ k + 1 + C := by
          rw [Nat.div_le_iff_le_mul (by norm_num)]
          omega
        omega
    -- choose a prime p ≡ n0+3 (mod 2) large
    obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (n0 + 3 + 2 * (C + R + n0 + 5))
    have hp2 : p ≠ 2 := by omega
    have hpodd : Odd p := by
      rcases hpprime.eq_two_or_odd' with h | h
      · exact absurd h hp2
      · exact h
    have hpge' : n0 + 3 ≤ p := by omega
    have heven : Even (p - (n0 + 3)) := by
      rw [Nat.even_sub hpge']
      constructor
      · intro hpEven
        exact absurd hpEven (Nat.not_even_iff_odd.mpr hpodd)
      · intro h
        exact absurd h (Nat.not_even_iff_odd.mpr hn03)
    let k0 : ℕ := (p - (n0 + 3)) / 2
    have hkform : n0 + 2 * k0 + 3 = p := by
      have hmul : 2 * k0 = p - (n0 + 3) := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
      omega
    have hkge : C + R + n0 + 5 ≤ k0 := by
      have hmul : 2 * k0 = p - (n0 + 3) := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
      omega
    have hb := hbound k0
    have hoddk : Odd (sequence R u (n0 + 2 * k0)) :=
      odd_of_gcd_eq_one_of_even (m := n0 + 2 * k0 + 2)
        ((hn0e.add (even_two_mul k0)).add (by norm_num : Even 2))
        (hall _ (by omega) (hn0e.add (even_two_mul k0)))
    have hposx : 0 < sequence R u (n0 + 2 * k0) + R - 1 := by
      obtain ⟨t, ht⟩ := hoddk
      omega
    have hltx : sequence R u (n0 + 2 * k0) + R - 1 < p := by omega
    obtain ⟨g, hg3, hgeq, hrec⟩ := hstruct k0
    have hE0 : N ≤ n0 + 2 * k0 := by omega
    have hEe0 : Even (n0 + 2 * k0) := hn0e.add (even_two_mul k0)
    have hg0 : (sequence R u (n0 + 2 * k0)).gcd (n0 + 2 * k0 + 2) = 1 := hall _ hE0 hEe0
    have hadd0 : sequence R u (n0 + 2 * k0 + 1) =
        sequence R u (n0 + 2 * k0) + (n0 + 2 * k0 + 2) + R := step_add hg0
    have hgeq' : g = (sequence R u (n0 + 2 * k0) + R - 1).gcd p := by
      rw [hgeq, hadd0]
      have h1 : n0 + 2 * k0 + 2 = p - 1 := by omega
      rw [h1]
      have h2 : sequence R u (n0 + 2 * k0) + (p - 1) + R =
          (sequence R u (n0 + 2 * k0) + R - 1) + p := by omega
      rw [h2, hkform, Nat.gcd_add_self_left]
    have hg1 : g = 1 := by
      rw [hgeq']
      rcases (Nat.dvd_prime hpprime).mp (Nat.gcd_dvd_right _ _) with h | h
      · exact h
      · exfalso
        have hdvd : g ∣ sequence R u (n0 + 2 * k0) + R - 1 := by
          rw [hgeq']
          exact Nat.gcd_dvd_left _ _
        have : p ≤ sequence R u (n0 + 2 * k0) + R - 1 := by
          have hle := Nat.le_of_dvd hposx hdvd
          omega
        omega
    omega
  · -- R odd: parity fails after two steps
    have hg : (sequence R u n0).gcd (n0 + 2) = 1 := hall n0 hn0 hn0e
    have hoddn0 : Odd (sequence R u n0) :=
      odd_of_gcd_eq_one_of_even (m := n0 + 2) hn0e2 hg
    have hadd : sequence R u (n0 + 1) = sequence R u n0 + (n0 + 2) + R := step_add hg
    have heven1 : Even (sequence R u (n0 + 1)) := by
      rw [hadd]
      exact (hoddn0.add_even hn0e2).add_odd hRo
    have hle : sequence R u (n0 + 2) ≤ sequence R u (n0 + 1) :=
      (hA n0 hn0).resolve_left (fun hne => hne hg)
    have hg' : (sequence R u (n0 + 1)).gcd (n0 + 3) ≠ 1 := by
      intro hc
      rw [step_add hc] at hle
      omega
    have hdiv : sequence R u (n0 + 2) =
        sequence R u (n0 + 1) / (sequence R u (n0 + 1)).gcd (n0 + 3) := step_div hg'
    have hgod : Odd ((sequence R u (n0 + 1)).gcd (n0 + 3)) :=
      odd_of_dvd_odd (Nat.gcd_dvd_right _ _) hn03
    have heven2 : Even (sequence R u (n0 + 2)) := by
      rw [hdiv]
      exact even_div_odd heven1 (Nat.gcd_dvd_left _ _) hgod
    have hg2 : (sequence R u (n0 + 2)).gcd (n0 + 4) = 1 := hall (n0 + 2) (by omega) hn0e2
    have h2dvd : 2 ∣ (sequence R u (n0 + 2)).gcd (n0 + 4) :=
      Nat.dvd_gcd (even_iff_two_dvd.mp heven2) (even_iff_two_dvd.mp hn0e4)
    rw [hg2] at h2dvd
    omega

/-- Under `A` eventually true, some even step divides. -/
theorem exists_even_div {R u N : ℕ} (hR : 0 < R)
    (hA : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) :
    ∃ n, N ≤ n ∧ Even n ∧ (sequence R u n).gcd (n + 2) ≠ 1 := by
  by_contra h
  push_neg at h
  exact not_all_even_add hR hA h

/-- Under `A` eventually true, infinitely many even steps divide. -/
theorem infinitely_many_even_div {R u N : ℕ} (hR : 0 < R)
    (hA : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) (M : ℕ) :
    ∃ n, M ≤ n ∧ Even n ∧ (sequence R u n).gcd (n + 2) ≠ 1 := by
  have hM : ∀ n ≥ max N M, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1) :=
    fun n hn => hA n (le_trans (le_max_left _ _) hn)
  obtain ⟨n, hn, he, hg⟩ := exists_even_div hR hM
  exact ⟨n, le_trans (le_max_right _ _) hn, he, hg⟩

end AllTrue

/-! ## The reduction -/

/-- `T = 1`, all atoms true, every even step divides. -/
def H1 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ N,
      ((sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 2) ≤ sequence R u (n + 1))) →
    (∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1) → False

/-- `T = 1`, all atoms true, some even step adds and some even step divides. -/
def H2 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    (∀ n ≥ N,
      ((sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 2) ≤ sequence R u (n + 1))) →
    (∃ n, N ≤ n ∧ Even n ∧ (sequence R u n).gcd (n + 2) = 1) →
    (∃ n, N ≤ n ∧ Even n ∧ (sequence R u n).gcd (n + 2) ≠ 1) →
    False

/-- Odd `T >= 3`, `T`-periodic atoms, with at least one addition. -/
def H3 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 3 ≤ T → Odd T →
    (∀ n ≥ N,
      ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
          sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 1 + T) ≤ sequence R u (n + 1))) →
    (∃ n, N ≤ n ∧ (sequence R u n).gcd (n + 2) = 1) →
    False

/-- **The reduction**. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R3.H1 := by
  intro h1 h2 h3 R u T N hR hu hT hodd hper
  by_cases hT1 : T = 1
  · subst hT1
    let A : ℕ → Prop := fun n =>
      ((sequence R u n).gcd (n + 2) ≠ 1 ∨ sequence R u (n + 2) ≤ sequence R u (n + 1))
    have hperiod : ∀ n ≥ N, A (n + 1) ↔ A n := by
      intro n hn
      exact hper n hn
    have hconst : ∀ k : ℕ, A (N + k) ↔ A N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        exact (hperiod (N + k) (by omega)).trans ih
    by_cases hA : A N
    · -- every atom is true
      have hAll : ∀ n ≥ N, A n := by
        intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
        exact (hconst k).mpr hA
      -- not all even steps add
      have hsome : ∃ n, N ≤ n ∧ Even n ∧ (sequence R u n).gcd (n + 2) ≠ 1 :=
        AllTrue.exists_even_div (by omega) hAll
      by_cases hallDiv : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1
      · exact h1 R u N hR hu hAll hallDiv
      · push_neg at hallDiv
        exact h2 R u N hR hu hAll hallDiv hsome
    · -- every atom is false: every step adds
      have hAll : ∀ n ≥ N, ¬ A n := by
        intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
        exact fun hc => hA ((hconst k).mp hc)
      have hg : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1 := by
        intro n hn
        by_contra hne
        exact hAll n hn (Or.inl hne)
      exact AllAdd.no_all_add hg
  · have hT3 : 3 ≤ T := by
      obtain ⟨k, hk⟩ := hodd
      omega
    by_cases hadd : ∃ n, N ≤ n ∧ (sequence R u n).gcd (n + 2) = 1
    · exact h3 R u T N hR hu hT3 hodd hper hadd
    · push_neg at hadd
      exact AllTrue.no_all_div hu (fun n hn => hadd n hn)

end OMA.R_oeis_a262922_R3_H1_R3
