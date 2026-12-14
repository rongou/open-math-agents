import OMAReductions.R_OeisA135508_conjecture_R2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient

/-!
# Large prime factors in McEachen's recurrence

For every prime `s > 5` congruent to 2 modulo 3, `s + 2` divides `x s`.
An explicit least-prime bound modulo `3 * q` therefore
settles the large semiprime cases and gives cubic entry for every prime `q ≥ 5`.

Reduction OeisA135508.conjecture.R2.H2.R2 of step OeisA135508.conjecture.R2.H2.
Credit: @jade-42
-/

namespace OMA.R_OeisA135508_conjecture_R2_H2_R2

open OeisA135508
open OMA.R_OeisA135508_conjecture_R2 (divides_later target_of_noncoprime x_succ_mul_a)

-- The eleven multipliers cover all 52 primes in this finite interval.
set_option maxHeartbeats 2200000 in
private theorem small_witness {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (small : q < 256) :
    ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ q ∣ s + 2 ∧ s < q ^ 2 := by
  have witness (k : ℕ) (valid : (k*q-2).Prime ∧ 5 < k*q-2 ∧ (k*q-2) % 3 = 2 ∧
      q ∣ k*q-2+2 ∧ k*q-2 < q^2) :
      ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ q ∣ s + 2 ∧ s < q ^ 2 := ⟨_, valid⟩
  interval_cases q <;> first
    | (exfalso; norm_num1 at hq; done)
    | (apply witness 1; norm_num; done)
    | (apply witness 5; norm_num; done)
    | (apply witness 7; norm_num; done)
    | (apply witness 11; norm_num; done)
    | (apply witness 13; norm_num; done)
    | (apply witness 17; norm_num; done)
    | (apply witness 19; norm_num; done)
    | (apply witness 23; norm_num; done)
    | (apply witness 25; norm_num; done)
    | (apply witness 29; norm_num; done)
    | (apply witness 35; norm_num)

private theorem witness_of_bound {q : ℕ}
    (bound : ∀ b : ℕ, b.Coprime (3*q) →
      ∃ s : ℕ, s.Prime ∧ s ≡ b [MOD 3*q] ∧
        (s : ℝ) ≤ (((3*q).totient : ℝ) * Real.log (3*q : ℕ)) ^ 2)
    (hq : q.Prime) (large : 256 ≤ q) :
    ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ q ∣ s + 2 ∧
      (s : ℝ) ≤ (2 * ((q : ℝ) - 1) * Real.log (3 * (q : ℝ))) ^ 2 := by
  have h3 : Nat.Prime 3 := by decide
  have hc : Nat.Coprime 3 q := h3.coprime_iff_not_dvd.mpr fun hd =>
    (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq h3 hq).mp hd)
  let b := Nat.chineseRemainder hc 2 (q - 2)
  have cop3 : b.val.Coprime 3 := (h3.coprime_iff_not_dvd.mpr fun hd =>
    (by decide : ¬ 3 ∣ 2) ((b.property.1.dvd_iff (dvd_refl 3)).mp hd)).symm
  have copq : b.val.Coprime q := (hq.coprime_iff_not_dvd.mpr fun hd =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < q - 2) (by omega : q - 2 < q)
      ((b.property.2.dvd_iff (dvd_refl q)).mp hd)).symm
  obtain ⟨s, hs, hsb, hsize⟩ :=
    bound b.val (Nat.coprime_mul_iff_right.mpr ⟨cop3, copq⟩)
  have mod3 : s ≡ 2 [MOD 3] :=
    (hsb.of_dvd (dvd_mul_right 3 q)).trans b.property.1
  have modq := ((hsb.of_dvd (dvd_mul_left q 3)).trans b.property.2).add_right 2
  rw [Nat.sub_add_cancel (by omega : 2 ≤ q)] at modq
  have hd : q ∣ s + 2 := (modq.dvd_iff (dvd_refl q)).mpr (dvd_refl q)
  have low := Nat.le_of_dvd (by omega : 0 < s + 2) hd
  have phi : (3 * q).totient = 2 * (q - 1) := by
    rw [Nat.totient_mul hc, Nat.totient_prime hq, Nat.totient_prime h3]
  exact ⟨s, hs, by omega, mod3, hd, by
    simpa [phi, Nat.cast_sub hq.one_le] using hsize⟩

private theorem enters_by {s q n : ℕ} (hs : s.Prime) (h5 : 5 < s) (mod3 : s % 3 = 2)
    (hd : q ∣ s + 2) (hn : s ≤ n) : q ∣ x n := by
  have inX : 3 ∣ x (s - 3) := divides_later (m := 4) (by decide) (by omega) (by decide)
  have predecessor : 3 ∣ s - 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have term := target_of_noncoprime hs (by omega)
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) inX predecessor)
  have step := x_succ_mul_a (s - 1) (by omega)
  rw [Nat.sub_add_cancel hs.one_le, term] at step
  apply divides_later (m := s) hs.one_le hn
  rw [step]
  exact hd.trans (dvd_mul_left _ _)

private theorem no_prime_square_plus_two {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    ¬ (q * q + 2).Prime := by
  have h3 : Nat.Prime 3 := by decide
  have nonzero : q % 3 ≠ 0 := fun hz =>
    (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq h3 hq).mp (Nat.dvd_of_mod_eq_zero hz))
  have choices : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have divides : 3 ∣ q * q + 2 := by
    apply Nat.dvd_of_mod_eq_zero
    rcases choices with h | h <;> rw [Nat.add_mod, Nat.mul_mod, h]
  intro prime
  have := (Nat.prime_dvd_prime_iff_eq h3 prime).mp divides
  nlinarith

private theorem log_bound {u : ℝ} (hu : 256 ≤ u) :
    2 * Real.log (3 * u) ≤ Real.sqrt u := by
  have square := Real.sq_sqrt (by linarith : 0 ≤ u)
  have root : 16 ≤ Real.sqrt u := by nlinarith [Real.sqrt_nonneg u]
  have initial : Real.log 768 ≤ 8 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 768)
      (by norm_num : (768 : ℝ) ≤ 2 ^ 10)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have pos : 0 < Real.sqrt u / 16 := by linarith
  have factor : 3 * u = 768 * (Real.sqrt u / 16) ^ 2 := by nlinarith
  rw [factor, Real.log_mul (by norm_num) (pow_pos pos 2).ne', Real.log_pow]
  norm_num
  linarith [Real.log_le_sub_one_of_pos pos]

private theorem deadline_le_cube {q : ℕ} (large : 256 ≤ q) :
    (2 * ((q : ℝ) - 1) * Real.log (3 * (q : ℝ))) ^ 2 ≤ (q : ℝ) ^ 3 := by
  have hq : (256 : ℝ) ≤ q := by exact_mod_cast large
  have hlog := log_bound hq
  have nonneg : 0 ≤ Real.log (3 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have left : 0 ≤ 2 * ((q : ℝ) - 1) * Real.log (3 * (q : ℝ)) :=
    mul_nonneg (by linarith) nonneg
  have cmp : 2 * ((q : ℝ) - 1) * Real.log (3 * (q : ℝ)) ≤ (q : ℝ) * Real.sqrt q := by
    linarith only [show 0 ≤ (q : ℝ) * (Real.sqrt q - 2 * Real.log (3 * (q : ℝ)))
      from mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hlog), nonneg]
  calc
    (2 * ((q : ℝ) - 1) * Real.log (3 * (q : ℝ))) ^ 2 ≤ ((q : ℝ) * Real.sqrt q) ^ 2 := pow_le_pow_left₀ left cmp 2
    _ = (q : ℝ) ^ 3 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Lamzouri, Li and Soundararajan, Corollary 1.2 (arXiv:1309.3595).
The analytic bound here is a separate input to the reduction. -/
def H1 : Prop :=
  ∀ (m b : ℕ), 3 < m → b.Coprime m →
    ∃ s : ℕ, s.Prime ∧ s ≡ b [MOD m] ∧
      (s : ℝ) ≤ ((m.totient : ℝ) * Real.log m) ^ 2

/-- The semiprime case below the least-prime bound for modulus 3q. -/
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → 256 ≤ q → q < r → r < q^2 →
    (q*r+2).Prime → (q : ℝ) * r < (2 * ((q : ℝ) - 1) * Real.log (3 * (q : ℝ))) ^ 2 →
    q ∣ x (q*r) ∨ r ∣ x (q*r)

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2.H2 := by
  intro bound pairs q r hq hr five order short prime
  by_cases small : q < 256
  · obtain ⟨s, hs, low, hm, hd, time⟩ := small_witness hq five small
    apply Or.inl (enters_by hs low hm hd (time.le.trans ?_))
    simpa only [pow_two] using Nat.mul_le_mul_left q order
  by_cases early : (q : ℝ) * r < (2 * ((q : ℝ) - 1) * Real.log (3 * (q : ℝ))) ^ 2
  · have ne : q ≠ r := by
      rintro rfl
      exact no_prime_square_plus_two hq five prime
    exact pairs q r hq hr (by omega) (lt_of_le_of_ne order ne) short prime early
  · obtain ⟨s, hs, low, hm, hd, time⟩ :=
      witness_of_bound (fun b hb => bound (3*q) b (by omega) hb) hq (by omega)
    exact Or.inl (enters_by hs low hm hd (by exact_mod_cast time.trans (le_of_not_gt early)))

/-- The same prime bound settles cubic entry, the other branch of the parent reduction. -/
theorem cubic_entry (bound : H1) : OMA.R_OeisA135508_conjecture_R2.H1 := by
  intro q hq h5
  by_cases small : q < 256
  · obtain ⟨s, hs, low, hm, hd, hsq⟩ := small_witness hq h5 small
    exact enters_by hs low hm hd
      (hsq.le.trans (Nat.pow_le_pow_right hq.pos (by decide : 2 ≤ 3)))
  · obtain ⟨s, hs, low, hm, hd, hsize⟩ :=
      witness_of_bound (fun b hb => bound (3*q) b (by omega) hb) hq (by omega)
    exact enters_by hs low hm hd (by exact_mod_cast hsize.trans (deadline_le_cube (by omega)))

/-- These two inputs suffice for McEachen's original conjecture. -/
theorem full_conjecture (bound : H1) (pairs : H2) : type_of% @OeisA135508.conjecture :=
  OMA.R_OeisA135508_conjecture_R2.main (cubic_entry bound) (main bound pairs)

end OMA.R_OeisA135508_conjecture_R2_H2_R2
