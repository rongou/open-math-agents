import OMAReductions.R_mo_299705_R1
import Mathlib

/-!
A further covering step for the two-modulo-four case.  Six new residue
classes modulo 272 are eliminated by periodicity modulo 17.  The remaining
core is split by the next binary digit.

The period comes from Fermat: modulo 17, sixteenth powers of a residue are
periodic, and both the bases and exponents of f are linear in the index.
-/
-- Credit: @EN1AK

namespace OMA.R_mo_299705_R1_H2_R1

/-- Remaining indices two modulo eight after the new mod-272 cover. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m % 4 = 2 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 10 → m % 272 ≠ 82 → m % 272 ≠ 86 → m % 272 ≠ 146 → m % 272 ≠ 158 → m % 272 ≠ 190 → m % 8 = 2 → ¬ (OMA.S_mo_299705.f m).Prime

/-- Remaining indices six modulo eight after the new mod-272 cover. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → m % 4 = 2 → m % 20 ≠ 8 → m % 42 ≠ 4 → m % 42 ≠ 16 → m % 42 ≠ 22 → m % 42 ≠ 30 → m % 110 ≠ 40 → m % 110 ≠ 64 → m % 156 ≠ 30 → m % 156 ≠ 44 → m % 156 ≠ 108 → m % 272 ≠ 10 → m % 272 ≠ 82 → m % 272 ≠ 86 → m % 272 ≠ 146 → m % 272 ≠ 158 → m % 272 ≠ 190 → m % 8 = 6 → ¬ (OMA.S_mo_299705.f m).Prime

/-- A new cover: 17 divides the value at indices 10 modulo 272. -/
theorem kill_17_10 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 10) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 10)) ^ (2 * (272 * q + 10) + 1) ≡ 3 ^ 5 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 1) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 10) ^ (2 * (272 * q + 10) + 1) ≡ 10 ^ 5 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 1) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 10) + 1) ^ (272 * q + 10) ≡ 4 ^ 10 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 10) + 1) ^ (2 * (272 * q + 10)) ≡ 4 ^ 4 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 1) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

/-- A new cover: 17 divides the value at indices 82 modulo 272. -/
theorem kill_17_82 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 82) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 82)) ^ (2 * (272 * q + 82) + 1) ≡ 11 ^ 5 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 10) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 82) ^ (2 * (272 * q + 82) + 1) ≡ 14 ^ 5 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 10) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 82) + 1) ^ (272 * q + 82) ≡ 12 ^ 2 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 5) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 82) + 1) ^ (2 * (272 * q + 82)) ≡ 12 ^ 4 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 10) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

/-- A new cover: 17 divides the value at indices 86 modulo 272. -/
theorem kill_17_86 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 86) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 86)) ^ (2 * (272 * q + 86) + 1) ≡ 2 ^ 13 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 10) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 86) ^ (2 * (272 * q + 86) + 1) ≡ 1 ^ 13 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 10) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 86) + 1) ^ (272 * q + 86) ≡ 3 ^ 6 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 5) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 86) + 1) ^ (2 * (272 * q + 86)) ≡ 3 ^ 12 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 10) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

/-- A new cover: 17 divides the value at indices 146 modulo 272. -/
theorem kill_17_146 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 146) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 146)) ^ (2 * (272 * q + 146) + 1) ≡ 3 ^ 5 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 18) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 146) ^ (2 * (272 * q + 146) + 1) ≡ 10 ^ 5 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 18) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 146) + 1) ^ (272 * q + 146) ≡ 4 ^ 2 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 9) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 146) + 1) ^ (2 * (272 * q + 146)) ≡ 4 ^ 4 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 18) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

/-- A new cover: 17 divides the value at indices 158 modulo 272. -/
theorem kill_17_158 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 158) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 158)) ^ (2 * (272 * q + 158) + 1) ≡ 10 ^ 13 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 19) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 158) ^ (2 * (272 * q + 158) + 1) ≡ 5 ^ 13 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 19) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 158) + 1) ^ (272 * q + 158) ≡ 11 ^ 14 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 9) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 158) + 1) ^ (2 * (272 * q + 158)) ≡ 11 ^ 12 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 19) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

/-- A new cover: 17 divides the value at indices 190 modulo 272. -/
theorem kill_17_190 (q : ℕ) : 17 ∣ OMA.S_mo_299705.f (272 * q + 190) := by
  unfold OMA.S_mo_299705.f
  have t1 : (2 * (272 * q + 190)) ^ (2 * (272 * q + 190) + 1) ≡ 6 ^ 13 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 23) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t2 : (272 * q + 190) ^ (2 * (272 * q + 190) + 1) ≡ 3 ^ 13 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 23) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t3 : (2 * (272 * q + 190) + 1) ^ (272 * q + 190) ≡ 7 ^ 14 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 17 * q + 11) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  have t4 : (2 * (272 * q + 190) + 1) ^ (2 * (272 * q + 190)) ≡ 7 ^ 12 [MOD 17] := by
    apply OMA.R_mo_299705_R1.key (k := 34 * q + 23) 16
    · unfold Nat.ModEq; omega
    · decide
    · ring
  exact Nat.modEq_zero_iff_dvd.1 (((t1.add (t2.mul t3)).add t4).trans (by decide))

theorem main : H1 → H2 → OMA.R_mo_299705_R1.H2 := by
  intro h2 h6 m hm hm4 h20 h421 h422 h423 h424 h1101 h1102 h1561 h1562 h1563
  by_cases c1 : m % 272 = 10
  · have hd := kill_17_10 (m / 272)
    rw [show 272 * (m / 272) + 10 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c2 : m % 272 = 82
  · have hd := kill_17_82 (m / 272)
    rw [show 272 * (m / 272) + 82 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c3 : m % 272 = 86
  · have hd := kill_17_86 (m / 272)
    rw [show 272 * (m / 272) + 86 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c4 : m % 272 = 146
  · have hd := kill_17_146 (m / 272)
    rw [show 272 * (m / 272) + 146 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c5 : m % 272 = 158
  · have hd := kill_17_158 (m / 272)
    rw [show 272 * (m / 272) + 158 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases c6 : m % 272 = 190
  · have hd := kill_17_190 (m / 272)
    rw [show 272 * (m / 272) + 190 = m by omega] at hd
    exact OMA.R_mo_299705_R1.np (by omega) (by omega) hd
  by_cases h8 : m % 8 = 2
  · exact h2 m hm hm4 h20 h421 h422 h423 h424 h1101 h1102 h1561 h1562 h1563 c1 c2 c3 c4 c5 c6 h8
  · exact h6 m hm hm4 h20 h421 h422 h423 h424 h1101 h1102 h1561 h1562 h1563 c1 c2 c3 c4 c5 c6 (by omega)

end OMA.R_mo_299705_R1_H2_R1
