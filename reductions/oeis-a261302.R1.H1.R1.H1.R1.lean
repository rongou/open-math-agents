import OMAReductions.R_oeis_a261302_R1_H1_R1

-- Source: reductions/oeis-a261302.R1.H1.R1.lean
/-! The least-factor bound is automatic for long or noncoprime countdowns. -/

namespace OMA.R_oeis_a261302_R1_H1_R1_H1_R1

open OMA.S_oeis_a261302 (a)

private theorem jump_coprime {n g y : ℕ} (hg : g ∣ 2 * n + 1) (hy : g ∣ y) :
    Nat.Coprime g (2 * y + (2 * (n + 1) + 1)) := by
  let C := 2 * y + (2 * (n + 1) + 1)
  let d := Nat.gcd g C
  have dg : d ∣ g := Nat.gcd_dvd_left _ _
  have dC : d ∣ C := Nat.gcd_dvd_right _ _
  have before : d ∣ 2 * n + 1 := dg.trans hg
  have twice : d ∣ 2 * y := dvd_mul_of_dvd_right (dg.trans hy) 2
  have after : d ∣ 2 * (n + 1) + 1 := (Nat.dvd_add_right twice).mp dC
  have shape : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
  rw [shape] at after
  have two : d ∣ 2 := (Nat.dvd_add_right before).mp after
  have unit : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left two n)).mp before
  exact Nat.dvd_one.mp unit

/-- A positive short remainder equal to the jump size. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a n →
    let g := Nat.gcd (a n) (2 * n + 1)
    let y := a (n + 1)
    let C := 2 * y + (2 * (n + 1) + 1)
    1 < g → y = g → Nat.Coprime g C → y ^ 2 < C → ¬ C.Prime → C.minFac ≤ y

/-- A short remainder at least twice the jump size and coprime to the new candidate. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < a n →
    let g := Nat.gcd (a n) (2 * n + 1)
    let y := a (n + 1)
    let C := 2 * y + (2 * (n + 1) + 1)
    1 < g → 2 * g ≤ y → g ∣ y → Nat.Coprime y C →
    y ^ 2 < C → ¬ C.Prime → C.minFac ≤ y

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H1_R1.H1 := by
  intro equal higher n hn jump initial positive composite
  rw [← OMA.R_oeis_a261302_R1.candidate_step n hn initial] at composite ⊢
  let g := Nat.gcd (a n) (2 * n + 1)
  let y := a (n + 1)
  let C := 2 * y + (2 * (n + 1) + 1)
  change 1 < g at jump
  change 0 < y at positive
  change ¬ C.Prime at composite
  change C.minFac ≤ y
  have hgy : g ∣ y := by
    change g ∣ a (n + 1)
    rw [OMA.R_oeis_a261302_R1.step n hn initial]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl g)
  by_cases long : C ≤ y ^ 2
  · have square := Nat.minFac_sq_le_self (by dsimp [C]; omega : 0 < C) composite
    by_contra tooBig
    have large := Nat.pow_lt_pow_left (not_le.mp tooBig) (by decide : (2 : ℕ) ≠ 0)
    exact (not_lt_of_ge (square.trans long)) large
  by_cases cop : Nat.Coprime y C
  · by_cases same : y = g
    · exact equal n hn initial jump same
        (jump_coprime (Nat.gcd_dvd_right _ _) hgy) (not_le.mp long) composite
    · obtain ⟨t, ht⟩ := hgy
      have t2 : 2 ≤ t := by
        by_contra low
        rcases (by omega : t = 0 ∨ t = 1) with h0 | h1
        · rw [h0, mul_zero] at ht
          omega
        · rw [h1, mul_one] at ht
          exact same ht
      have double : 2 * g ≤ y := by
        rw [ht, mul_comm 2 g]
        exact Nat.mul_le_mul_left g t2
      exact higher n hn initial jump double ⟨t, ht⟩ cop (not_le.mp long) composite
  · let d := Nat.gcd y C
    change ¬ d = 1 at cop
    have dpos : 0 < d := Nat.gcd_pos_of_pos_left _ positive
    have hd : 2 ≤ d := by omega
    exact (Nat.minFac_le_of_dvd hd (Nat.gcd_dvd_right y C)).trans
      (Nat.gcd_le_left C positive)

end OMA.R_oeis_a261302_R1_H1_R1_H1_R1
