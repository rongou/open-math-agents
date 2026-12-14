import OMAReductions.R_oeis_a262922_R3
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R2`

A finer reduction of the step `oeis-a262922.R3.H1` (odd eventual period `T`).
It refines the period split of `oeis-a262922.R3.H1.R1`:

* `H1`: `T = 1` with an eventually **true** atom word (no two consecutive
  additions) — the same central leaf as in `R3.H1.R1`;
* `H2`: the small odd period `T = 3`, isolated as its own target;
* `H3`: the remaining odd case `T >= 5`.

The `T = 1` case with an eventually **false** atom word is proved here: it makes
every step an addition, which `AllAdd.no_all_add` refutes (`D = ±2^j`, then the
parity of `a` at `n+2 ≡ 0` or `2 (mod 4)`).  The `T = 1` atom is `D n or D (n+1)`
(`D` = "the step divides"), so an eventually periodic word is constant, and the
two constants are exactly the two cases above.
-/

namespace OMA.R_oeis_a262922_R3_H1_R2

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

open AllAdd

/-! ## The reduction -/

/-- `T = 1` with the atom word eventually constantly **true**. -/
def H1 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    ¬ (∀ n ≥ N,
      ((sequence R u n).gcd (n + 2) ≠ 1 ∨
        sequence R u (n + 2) ≤ sequence R u (n + 1)))

/-- The odd period `T = 3`, isolated. -/
def H2 : Prop :=
  ∀ (R u N : ℕ), 4 ≤ R → 0 < u →
    ¬ (∀ n ≥ N,
      ((sequence R u (n + 3)).gcd (n + 5) ≠ 1 ∨
          sequence R u (n + 7) ≤ sequence R u (n + 4)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 4) ≤ sequence R u (n + 1)))

/-- The remaining odd case `T >= 5`. -/
def H3 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 5 ≤ T → Odd T →
    ¬ (∀ n ≥ N,
      ((sequence R u (n + T)).gcd (n + T + 2) ≠ 1 ∨
          sequence R u (n + T + 1 + T) ≤ sequence R u (n + T + 1)) ↔
        ((sequence R u n).gcd (n + 2) ≠ 1 ∨
          sequence R u (n + 1 + T) ≤ sequence R u (n + 1)))

/-- **The reduction**: split the odd period into `T = 1`, `T = 3` and `T >= 5`,
and settle the `T = 1` all-false case with `no_all_add`. -/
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
    · exact h1 R u N hR hu (fun n hn => by
        obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
        exact (hconst k).mpr hA)
    · have hall : ∀ n ≥ N, (sequence R u n).gcd (n + 2) = 1 := by
        intro n hn
        have hAn : ¬ A n := by
          obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
          exact fun hc => hA ((hconst k).mp hc)
        by_contra hg
        exact hAn (Or.inl hg)
      exact no_all_add hall
  · by_cases hT3 : T = 3
    · subst hT3
      exact h2 R u N hR hu hper
    · have hT5 : 5 ≤ T := by
        obtain ⟨k, hk⟩ := hodd
        omega
      exact h3 R u T N hR hu hT5 hodd hper

end OMA.R_oeis_a262922_R3_H1_R2
