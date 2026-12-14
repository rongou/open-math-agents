import OMAReductions.R_oeis_a300666_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring

-- Reduction oeis-a300666.R1.H2.R1 of step oeis-a300666.R1.H2
-- Credit: @Ho2ru

/-!
# Fourth-power descent for the A300666 residual witnesses

Both allowed parameter families scale by a fourth power after multiplying
their two parameters by its fourth root. The sum-of-two-squares condition on
the residual is preserved by the same scaling. Strong induction removes
fourth-power factors until the input is fourth-power-free or reaches the
excluded value three. The latter case reduces to three times an odd prime
fourth power, with an explicit witness for the prime three.
-/

namespace OMA.R_oeis_a300666_R1_H2_R1

private def GoodResidual (r : ℕ) : Prop :=
  ∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)

private def Witness (n : ℕ) : Prop :=
  ∃ r : ℕ, GoodResidual r ∧
    ((∃ a b : ℕ, b ^ 2 ≤ 3 * a ^ 2 ∧
        a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r = n) ∨
     (∃ a b : ℕ, 3 ∣ b ^ 2 + 2 * a ^ 2 ∧
        ((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r = n))

private theorem residual_scale (t : ℕ) {r : ℕ} (hr : GoodResidual r) :
    GoodResidual (r * t ^ 4) := by
  obtain ⟨z, w, hz⟩ := Nat.eq_sq_add_sq_iff.mpr hr
  apply Nat.eq_sq_add_sq_iff.mp
  refine ⟨t ^ 2 * z, t ^ 2 * w, ?_⟩
  rw [hz]
  ring

/-- The two parameter families and the residual condition are stable under fourth-power scaling. -/
private theorem witness_scale {t n : ℕ} (h : Witness n) : Witness (t ^ 4 * n) := by
  obtain ⟨r, hr, h | h⟩ := h
  · obtain ⟨a, b, hab, he⟩ := h
    refine ⟨r * t ^ 4, residual_scale t hr, Or.inl ⟨t * a, t * b, ?_, ?_⟩⟩
    · simpa [mul_pow, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_left (t ^ 2) hab
    · have hsub : 3 * (t * a) ^ 2 - (t * b) ^ 2 = t ^ 2 * (3 * a ^ 2 - b ^ 2) := by
        rw [Nat.mul_sub_left_distrib]
        congr 1 <;> ring
      calc
        _ = t ^ 4 * (a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r) := by
          rw [hsub]
          ring
        _ = t ^ 4 * n := congrArg (t ^ 4 * ·) he
  · obtain ⟨a, b, ⟨m, hm⟩, he⟩ := h
    refine ⟨r * t ^ 4, residual_scale t hr, Or.inr ⟨t * a, t * b, ?_, ?_⟩⟩
    · refine ⟨t ^ 2 * m, ?_⟩
      calc
        (t * b) ^ 2 + 2 * (t * a) ^ 2 = t ^ 2 * (b ^ 2 + 2 * a ^ 2) := by ring
        _ = 3 * (t ^ 2 * m) := by rw [hm]; ring
    · have hdiv : (b ^ 2 + 2 * a ^ 2) / 3 = m := by
        rw [hm, Nat.mul_comm 3 m, Nat.mul_div_cancel _ (by decide)]
      have hdiv' : ((t * b) ^ 2 + 2 * (t * a) ^ 2) / 3 = t ^ 2 * m := by
        have hsum : (t * b) ^ 2 + 2 * (t * a) ^ 2 = t ^ 2 * (b ^ 2 + 2 * a ^ 2) := by ring
        rw [hsum, hm, show t ^ 2 * (3 * m) = (t ^ 2 * m) * 3 by ring,
          Nat.mul_div_cancel _ (by decide)]
      calc
        _ = t ^ 4 * (((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r) := by
          rw [hdiv', hdiv]
          ring
        _ = t ^ 4 * n := congrArg (t ^ 4 * ·) he

/-- The first scaled exception has a residual of fifteen squared plus three squared. -/
private theorem witness_three_pow : Witness (3 * 3 ^ 4) := by
  refine ⟨234, Nat.eq_sq_add_sq_iff.mp ⟨15, 3, by decide⟩, Or.inr ⟨0, 3, ?_, ?_⟩⟩
  · decide
  · decide

/-- Once scaling is known, only fourth-power-free inputs and the exceptional values
three times an odd prime fourth power must be considered. -/
private theorem from_fourth_power_free
    (witness : ℕ → Prop)
    (scale : ∀ {t n : ℕ}, 0 < t → witness n → witness (t ^ 4 * n))
    (free : ∀ n : ℕ, ¬ 16 ∣ n → n ≠ 3 → (¬ ∃ z w : ℕ, n = z ^ 2 + w ^ 2) →
      (∀ t : ℕ, 1 < t → ¬ t ^ 4 ∣ n) → witness n)
    (exceptional : ∀ p : ℕ, p.Prime → 3 ≤ p → witness (3 * p ^ 4)) :
    ∀ n : ℕ, ¬ 16 ∣ n → n ≠ 3 → (¬ ∃ z w : ℕ, n = z ^ 2 + w ^ 2) → witness n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h16 h3 htwo
    by_cases hfree : ∀ t : ℕ, 1 < t → ¬ t ^ 4 ∣ n
    · exact free n h16 h3 htwo hfree
    · push Not at hfree
      obtain ⟨t, ht, q, hn⟩ := hfree
      have hq0 : 0 < q := by
        by_contra! hz
        have : q = 0 := by omega
        simp only [this, mul_zero] at hn
        exact h16 (hn.symm ▸ dvd_zero 16)
      have ht4 : 1 < t ^ 4 := one_lt_pow₀ ht (by decide : 4 ≠ 0)
      have hqn : q < n := by
        rw [hn]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right ht4 hq0
      by_cases hq3 : q = 3
      · subst q
        obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
        have hp3 : 3 ≤ p := by
          have hp2 := hp.two_le
          by_contra! h
          have hEq : p = 2 := by omega
          subst p
          have hpow : 16 ∣ t ^ 4 := by
            change 2 ^ 4 ∣ t ^ 4
            exact pow_dvd_pow_of_dvd hpt 4
          exact h16 (hn.symm ▸ dvd_mul_of_dvd_left hpow 3)
        obtain ⟨u, hu⟩ := hpt
        have hu0 : 0 < u := by
          by_contra! hz
          have : u = 0 := by omega
          simp only [this, mul_zero] at hu
          omega
        have newEq : n = u ^ 4 * (3 * p ^ 4) := by rw [hn, hu]; ring
        exact newEq.symm ▸ scale hu0 (exceptional p hp hp3)
      · have hq16 : ¬ 16 ∣ q := fun hh =>
          h16 (hn.symm ▸ dvd_mul_of_dvd_right hh (t ^ 4))
        have hqtwo : ¬ ∃ z w : ℕ, q = z ^ 2 + w ^ 2 := by
          rintro ⟨z, w, hq⟩
          apply htwo
          refine ⟨t ^ 2 * z, t ^ 2 * w, ?_⟩
          rw [hn, hq]
          ring
        exact hn.symm ▸ scale (by omega : 0 < t) (ih q hqn hq16 hq3 hqtwo)

/-- The original witness problem restricted to fourth-power-free inputs. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n → n ≠ 3 → (¬ ∃ z w : ℕ, n = z ^ 2 + w ^ 2) →
    (∀ t : ℕ, 1 < t → ¬ t ^ 4 ∣ n) →
    ∃ r : ℕ, (∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)) ∧
      ((∃ a b : ℕ, b ^ 2 ≤ 3 * a ^ 2 ∧
          a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r = n) ∨
       (∃ a b : ℕ, 3 ∣ b ^ 2 + 2 * a ^ 2 ∧
          ((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r = n))

/-- The exceptions produced by scaling the excluded input three. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ r : ℕ, (∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)) ∧
      ((∃ a b : ℕ, b ^ 2 ≤ 3 * a ^ 2 ∧
          a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r = 3 * p ^ 4) ∨
       (∃ a b : ℕ, 3 ∣ b ^ 2 + 2 * a ^ 2 ∧
          ((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r = 3 * p ^ 4))

/-- Fourth-power descent preserves the side conditions and leaves only the two stated cases. -/
theorem main : H1 → H2 → OMA.R_oeis_a300666_R1.H2 := by
  intro hfree hexceptional
  apply from_fourth_power_free Witness (fun {_ _} _ h => witness_scale h) hfree
  intro p hp hp3
  by_cases he : p = 3
  · subst p
    exact witness_three_pow
  · have hp4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    exact hexceptional p hp (by omega)

end OMA.R_oeis_a300666_R1_H2_R1
