import OMAReductions.R_mo_299705_R1
import Mathlib

/-!
A further covering step for the multiple-of-four case.  Four new residue
classes modulo 272 are eliminated by periodicity modulo 17.  The remaining
core is split by the next binary digit.

The period comes from Fermat: modulo 17, sixteenth powers of a residue are
periodic, and both the bases and exponents of f are linear in the index.
-/
-- Credit: @EN1AK

namespace OMA.R_mo_299705_R1_H1_R1

/-- Remaining indices divisible by eight after the new mod-272 cover. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 0 → ¬ (OMA.S_mo_299705.f m).Prime

/-- Remaining indices four modulo eight after the new mod-272 cover. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → m % 4 = 0 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 96 → m % 272 ≠ 108 → m % 272 ≠ 244 → m % 272 ≠ 252 → m % 8 = 4 → ¬ (OMA.S_mo_299705.f m).Prime

/-- A new cover: 17 divides the value at indices 96 modulo 272. -/
theorem kill_17_96 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 96) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 96)) ^ (2 * (272 * q + 96) + 1) ≡ 5 ^ 1 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 12) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 96) ^ (2 * (272 * q + 96) + 1) ≡ 11 ^ 1 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 12) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 96) + 1) ^ (272 * q + 96) ≡ 6 ^ 0 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 6) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 96) + 1) ^ (2 * (272 * q + 96)) ≡ 6 ^ 0 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 12) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

/-- A new cover: 17 divides the value at indices 108 modulo 272. -/
theorem kill_17_108 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 108) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 108)) ^ (2 * (272 * q + 108) + 1) ≡ 12 ^ 9 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 13) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 108) ^ (2 * (272 * q + 108) + 1) ≡ 6 ^ 9 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 13) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 108) + 1) ^ (272 * q + 108) ≡ 13 ^ 12 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 6) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 108) + 1) ^ (2 * (272 * q + 108)) ≡ 13 ^ 8 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 13) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

/-- A new cover: 17 divides the value at indices 244 modulo 272. -/
theorem kill_17_244 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 244) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 244)) ^ (2 * (272 * q + 244) + 1) ≡ 12 ^ 9 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 30) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 244) ^ (2 * (272 * q + 244) + 1) ≡ 6 ^ 9 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 30) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 244) + 1) ^ (272 * q + 244) ≡ 13 ^ 4 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 15) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 244) + 1) ^ (2 * (272 * q + 244)) ≡ 13 ^ 8 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 30) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

/-- A new cover: 17 divides the value at indices 252 modulo 272. -/
theorem kill_17_252 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 252) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 252)) ^ (2 * (272 * q + 252) + 1) ≡ 11 ^ 9 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 31) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 252) ^ (2 * (272 * q + 252) + 1) ≡ 14 ^ 9 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 31) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 252) + 1) ^ (272 * q + 252) ≡ 12 ^ 12 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 15) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 252) + 1) ^ (2 * (272 * q + 252)) ≡ 12 ^ 8 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 31) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem main : H1 → H2 → OMA.R_mo_299705_R1.H1 := by
  intro h0 h4 m hm hm4 h20 h421 h422 h423 h424 h1101 h1102 h1561 h1562 h1563
  by_cases c1 : m % 272 = 96
  · have hd := kill_17_96 (m / 272)
    rw [show 272 * (m / 272) + 96 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c2 : m % 272 = 108
  · have hd := kill_17_108 (m / 272)
    rw [show 272 * (m / 272) + 108 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c3 : m % 272 = 244
  · have hd := kill_17_244 (m / 272)
    rw [show 272 * (m / 272) + 244 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c4 : m % 272 = 252
  · have hd := kill_17_252 (m / 272)
    rw [show 272 * (m / 272) + 252 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases h8 : m % 8 = 0
  · exact h0 m hm hm4 h20 h421 h422 h423 h424 h1101 h1102 h1561 h1562 h1563 c1 c2 c3 c4 h8
  · exact h4 m hm hm4 h20 h421 h422 h423 h424 h1101 h1102 h1561 h1562 h1563 c1 c2 c3 c4 (by omega)

end OMA.R_mo_299705_R1_H1_R1
