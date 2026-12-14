import OMAReductions.R_mse_1838931_R1_H2_R2

-- Source: reductions/mse-1838931.R1.H2.R2.lean
/-! Replace factorials near the midpoint by products of small odd factors. -/

namespace OMA.R_mse_1838931_R1_H2_R2_H2_R1

open scoped BigOperators

private theorem descent {p : ℕ} (half : ℕ) (twice : (2 : ZMod p) * (half : ZMod p) = -1) :
    ∀ k : ℕ, k ≤ half → (-2 : ZMod p) ^ k * (half.factorial : ZMod p) =
      ((half - k).factorial : ZMod p) *
        ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have step : half - k = half - (k + 1) + 1 := by omega
    have factorization :
        (half - k).factorial = (half - k) * (half - (k + 1)).factorial := by
      calc
        _ = (half - (k + 1) + 1).factorial := congrArg Nat.factorial step
        _ = (half - (k + 1) + 1) * (half - (k + 1)).factorial := Nat.factorial_succ _
        _ = _ := congrArg (fun n => n * (half - (k + 1)).factorial) step.symm
    have factor : (-2 : ZMod p) * ((half - k : ℕ) : ZMod p) = ((2 * k + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : k ≤ half)]
      push_cast
      linear_combination -twice
    have previous := ih (by omega)
    rw [factorization, Nat.cast_mul] at previous
    change (-2 : ZMod p) ^ (k + 1) * (half.factorial : ZMod p) = _
    rw [pow_succ', mul_assoc, previous, Finset.prod_range_succ]
    set f := ((half - (k + 1)).factorial : ZMod p)
    set P := ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p)
    calc
      _ = f * (P * ((-2 : ZMod p) * ((half - k : ℕ) : ZMod p))) := by ring
      _ = _ := by rw [factor]

private theorem bridge {p w k : ℕ} (hp : p.Prime) (mod3 : p % 4 = 3)
    (one : ((((p - 1) / 2).factorial : ℕ) : ZMod p) = 1) (wp : w.Prime)
    (wlt : w < p) (pos : 0 < k) (kb : k + 16 < (p - 1) / 2)
    (certificate :
      let P := ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p)
      (w : ZMod p) * P = (-2 : ZMod p) ^ k ∨
      (w : ZMod p) * (-2 : ZMod p) ^ k =
        (-1 : ZMod p) ^ ((p - 1) / 2 - k + 1) * P) :
    ∃ witness offset : ℕ, witness.Prime ∧ witness < p ∧ 16 < offset ∧ offset < (p - 1) / 2 ∧
      (witness ≡ offset.factorial [MOD p] ∨
        (witness : ZMod p) * offset.factorial = (-1 : ZMod p) ^ (offset + 1)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have form : 2 * ((p - 1) / 2) + 1 = p := by omega
  have vanish : ((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p) = 0 := by
    rw [form, ZMod.natCast_self]
  have twice : (2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p) = -1 := by
    push_cast at vanish
    linear_combination vanish
  let P := ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p)
  let offset := (p - 1) / 2 - k
  let F := (offset.factorial : ZMod p)
  have fact : F * P = (-2 : ZMod p) ^ k := by
    have d := descent ((p - 1) / 2) twice k (by omega)
    rw [one, mul_one] at d
    exact d.symm
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_mul] at twice
    exact neg_ne_zero.mpr one_ne_zero twice.symm
  have PNe : P ≠ 0 := by
    intro h
    rw [h, mul_zero] at fact
    exact pow_ne_zero k (neg_ne_zero.mpr twoNe) fact.symm
  refine ⟨w, offset, wp, wlt, by dsimp [offset]; omega, by dsimp [offset]; omega, ?_⟩
  rcases certificate with direct | reflected
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      (mul_right_cancel₀ PNe (direct.trans fact.symm)))
  · right
    apply mul_right_cancel₀ PNe
    rw [mul_assoc, fact]
    exact reflected

/-- Odd-product certificates for primes congruent to 3 modulo eight. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 256 < p → p % 8 = 3 →
  (∀ index : ℕ, index.Prime → 2 < index → ¬ p ∣ index.factorial + 1) →
  let half := (p - 1) / 2
  ¬ half.Prime → ¬ (p - 2).Prime → (half.factorial : ZMod p) = 1 →
  (¬ ∃ w j : ℕ, w.Prime ∧ w < p ∧ 2 < j ∧ j ≤ 16 ∧
    (w ≡ j.factorial [MOD p] ∨ (w : ZMod p) * j.factorial = (-1 : ZMod p) ^ (j + 1))) →
  ∃ w k : ℕ, w.Prime ∧ w < p ∧ 0 < k ∧ k + 16 < half ∧
    let P := ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p)
    (w : ZMod p) * P = (-2 : ZMod p) ^ k ∨
    (w : ZMod p) * (-2 : ZMod p) ^ k = (-1 : ZMod p) ^ (half - k + 1) * P

/-- Odd-product certificates for primes congruent to 7 modulo eight. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 256 < p → p % 8 = 7 →
  (∀ index : ℕ, index.Prime → 2 < index → ¬ p ∣ index.factorial + 1) →
  let half := (p - 1) / 2
  ¬ half.Prime → ¬ (p - 2).Prime → (half.factorial : ZMod p) = 1 →
  (¬ ∃ w j : ℕ, w.Prime ∧ w < p ∧ 2 < j ∧ j ≤ 16 ∧
    (w ≡ j.factorial [MOD p] ∨ (w : ZMod p) * j.factorial = (-1 : ZMod p) ^ (j + 1))) →
  ∃ w k : ℕ, w.Prime ∧ w < p ∧ 0 < k ∧ k + 16 < half ∧
    let P := ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ZMod p)
    (w : ZMod p) * P = (-2 : ZMod p) ^ k ∨
    (w : ZMod p) * (-2 : ZMod p) ^ k = (-1 : ZMod p) ^ (half - k + 1) * P

theorem main : H1 → H2 → OMA.R_mse_1838931_R1_H2_R2.H2 := by
  intro first second
  simp only [OMA.R_mse_1838931_R1_H2_R2.H2]
  intro p hp large mod3 excludes notHalf notTwin one short
  by_cases h : p % 8 = 3
  · obtain ⟨w, k, wp, wlt, pos, kb, certificate⟩ :=
      first p hp large h excludes notHalf notTwin one short
    exact bridge hp mod3 one wp wlt pos kb certificate
  · have reduced : (p % 8) % 4 = 3 := by
      rw [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8), mod3]
    have bound : p % 8 < 8 := Nat.mod_lt _ (by decide)
    have seven : p % 8 = 7 := by omega
    obtain ⟨w, k, wp, wlt, pos, kb, certificate⟩ :=
      second p hp large seven excludes notHalf notTwin one short
    exact bridge hp mod3 one wp wlt pos kb certificate

end OMA.R_mse_1838931_R1_H2_R2_H2_R1
