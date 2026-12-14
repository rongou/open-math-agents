import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Odd-length crossing seeds for decimal reverse and add

Every positive orbit crosses each sufficiently large power of ten. At the
first crossing of 10^(2e), the previous term has exactly 2e decimal digits.
Its reversed digit sum cancels modulo 11, so the new term is a multiple
of 11 in the interval from 10^(2e) up to, but excluding, 2*10^(2e).
It suffices to handle those leading-one bands at all sufficiently large e.
-/

-- Credit: @Ho2ru

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R2

open LychrelNumbers Filter

namespace LychrelCrossing

open LychrelNumbers

theorem rev10_pos {n : ℕ} (hn : 0 < n) : 0 < rev10 n := by
  let digits := Nat.digits 10 n
  have hne : digits ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  have hlast : 0 < digits.getLast hne :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hn))
  change 0 < Nat.ofDigits 10 digits.reverse
  rw [← List.dropLast_append_getLast hne, List.reverse_append]
  change 0 < digits.getLast hne + 10 * Nat.ofDigits 10 digits.dropLast.reverse
  exact hlast.trans_le (Nat.le_add_right _ _)

theorem rev10_lt_pow {n d : ℕ} (h : n < 10 ^ d) : rev10 n < 10 ^ d := by
  let digits := Nat.digits 10 n
  have hlength : digits.length ≤ d :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) n).mpr h
  have hbound : rev10 n < 10 ^ digits.reverse.length := by
    change Nat.ofDigits 10 digits.reverse < 10 ^ digits.reverse.length
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro digit hdigit
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hdigit)
  exact hbound.trans_le (by
    rw [List.length_reverse]
    exact pow_le_pow_right' (by decide : 1 ≤ (10 : ℕ)) hlength)

theorem iterate_ge {n : ℕ} (hn : 0 < n) (k : ℕ) : n + k ≤ (lychrelStep^[k]) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpositive : 0 < (lychrelStep^[k]) n := by omega
    have hrev := rev10_pos hpositive
    rw [Function.iterate_succ_apply']
    change n + (k + 1) ≤ (lychrelStep^[k]) n + rev10 ((lychrelStep^[k]) n)
    omega

theorem first_crossing {n B : ℕ} (hn : 0 < n) (hnB : n < B) :
    ∃ k : ℕ, (lychrelStep^[k]) n < B ∧ B ≤ lychrelStep ((lychrelStep^[k]) n) := by
  have hex : ∃ k : ℕ, B ≤ (lychrelStep^[k]) n :=
    ⟨B, (Nat.le_add_left _ _).trans (iterate_ge hn B)⟩
  have hnext := Nat.find_spec hex
  have hnonzero : Nat.find hex ≠ 0 := by
    intro hz
    have hbase : B ≤ n := by simpa [hz] using hnext
    omega
  let k := Nat.find hex - 1
  have hk : k + 1 = Nat.find hex := by dsimp [k]; omega
  have hklt : k < Nat.find hex := by omega
  refine ⟨k, Nat.lt_of_not_ge (Nat.find_min hex hklt), ?_⟩
  rw [← hk, Function.iterate_succ_apply'] at hnext
  exact hnext

end LychrelCrossing

namespace LychrelCrossing

/-- A reverse-and-add step from an even number of decimal digits is divisible by 11. -/
theorem eleven_dvd_step_of_even_digits (n : ℕ) (h : Even (Nat.digits 10 n).length) :
    11 ∣ LychrelNumbers.lychrelStep n := by
  let digits := Nat.digits 10 n
  let signedDigits := digits.map fun d : ℕ => (d : ℤ)
  have hlength : Even signedDigits.length := by simpa [signedDigits, digits] using h
  have hreverse : signedDigits.reverse.alternatingSum = -signedDigits.alternatingSum := by
    have hreversal := signedDigits.alternatingSum_reverse
    rwa [_root_.pow_succ', hlength.neg_one_pow, mul_one, neg_one_zsmul] at hreversal
  have hn : (n : ℤ) ≡ signedDigits.alternatingSum [ZMOD 11] := Nat.modEq_eleven_digits_sum n
  have hrev : (LychrelNumbers.rev10 n : ℤ) ≡ signedDigits.reverse.alternatingSum [ZMOD 11] := by
    have hbase : (10 : ℤ) ≡ -1 [ZMOD 11] := by decide
    have hdigits := Nat.ofDigits_zmodeq' 10 (-1) 11 hbase digits.reverse
    rw [Nat.ofDigits_neg_one, List.map_reverse] at hdigits
    change ((Nat.ofDigits 10 digits.reverse : ℕ) : ℤ) ≡
      signedDigits.reverse.alternatingSum [ZMOD 11]
    rw [Nat.coe_ofDigits]
    exact hdigits
  have hsum := hn.add hrev
  rw [hreverse, add_neg_cancel] at hsum
  apply Int.natCast_dvd_natCast.mp
  apply Int.modEq_zero_iff_dvd.mp
  simpa only [LychrelNumbers.lychrelStep, Nat.cast_add, Nat.cast_ofNat] using hsum

end LychrelCrossing

namespace LychrelCrossing

/-- The first crossing of an even power of ten has leading digit 1 and is
divisible by 11, because the predecessor has an even number of digits. -/
theorem odd_crossing_seed {n e : ℕ} (hn : 0 < n) (hStart : n < 10 ^ (2 * e)) :
    ∃ k : ℕ, 10 ^ (2 * e) ≤ (lychrelStep^[k]) n ∧
      (lychrelStep^[k]) n < 2 * 10 ^ (2 * e) ∧ 11 ∣ (lychrelStep^[k]) n := by
  obtain ⟨k, hBefore, hAfter⟩ := first_crossing hn hStart
  let previous := (lychrelStep^[k]) n
  change previous < 10 ^ (2 * e) at hBefore
  change 10 ^ (2 * e) ≤ lychrelStep previous at hAfter
  have hLengthLe : (Nat.digits 10 previous).length ≤ 2 * e :=
    (Nat.digits_length_le_iff (by decide) previous).mpr hBefore
  have hLength : (Nat.digits 10 previous).length = 2 * e := by
    apply le_antisymm hLengthLe
    by_contra! h
    let d := (Nat.digits 10 previous).length
    have hd : d + 1 ≤ 2 * e := by dsimp [d]; omega
    have hp : previous < 10 ^ d :=
      (Nat.digits_length_le_iff (by decide) previous).mp le_rfl
    have hr : rev10 previous < 10 ^ d := rev10_lt_pow hp
    have hstep : lychrelStep previous < 2 * 10 ^ d := by
      unfold lychrelStep
      omega
    have htwice : 2 * 10 ^ d < 10 ^ (d + 1) := by
      rw [pow_succ, mul_comm 2]
      exact Nat.mul_lt_mul_of_pos_left (by decide : 2 < 10) (by positivity)
    exact (not_lt_of_ge hAfter)
      (hstep.trans (htwice.trans_le (Nat.pow_le_pow_right (by decide) hd)))
  have hEven : Even (Nat.digits 10 previous).length := ⟨e, by rw [hLength, two_mul]⟩
  have hRev : rev10 previous < 10 ^ (2 * e) := rev10_lt_pow hBefore
  have hUpper : lychrelStep previous < 2 * 10 ^ (2 * e) := by
    unfold lychrelStep
    omega
  refine ⟨k + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact ⟨hAfter, hUpper, eleven_dvd_step_of_even_digits previous hEven⟩

end LychrelCrossing

/-- Leading-one crossing seeds divisible by 11 and ending in zero, at sufficiently large odd lengths. -/
def H1 : Prop :=
  ∀ᶠ e : ℕ in atTop, ∀ n : ℕ, 10 ^ (2 * e) ≤ n →
    n < 2 * 10 ^ (2 * e) → 11 ∣ n → 10 ∣ n →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

/-- Leading-one crossing seeds divisible by 11 and with nonzero last digit, at sufficiently large odd lengths. -/
def H2 : Prop :=
  ∀ᶠ e : ℕ in atTop, ∀ n : ℕ, 10 ^ (2 * e) ≤ n →
    n < 2 * 10 ^ (2 * e) → 11 ∣ n → ¬ 10 ∣ n →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1.H2 := by
  intro endingZero endingNonzero n hn _
  unfold H1 at endingZero
  unfold H2 at endingNonzero
  obtain ⟨E₀, hE₀⟩ := eventually_atTop.mp endingZero
  obtain ⟨E₁, hE₁⟩ := eventually_atTop.mp endingNonzero
  let e := max (max E₀ E₁) (n + 1)
  have he₀ : E₀ ≤ e := (le_max_left E₀ E₁).trans (le_max_left _ _)
  have he₁ : E₁ ≤ e := (le_max_right E₀ E₁).trans (le_max_left _ _)
  have hStart : n < 10 ^ (2 * e) := by
    have hne : n < 2 * e := by
      have h := le_max_right (max E₀ E₁) (n + 1)
      dsimp [e]
      omega
    have htwo : 2 * e < 2 ^ (2 * e) := Nat.lt_two_pow_self
    exact hne.trans (htwo.trans_le (Nat.pow_le_pow_left (by decide) _))
  obtain ⟨k, hlo, hhi, h11⟩ := LychrelCrossing.odd_crossing_seed hn hStart
  have hnext : ∃ j : ℕ, IsPalindrome10 (lychrelStep^[j] ((lychrelStep^[k]) n)) := by
    by_cases hz : 10 ∣ (lychrelStep^[k]) n
    · exact hE₀ e he₀ _ hlo hhi h11 hz
    · exact hE₁ e he₁ _ hlo hhi h11 hz
  obtain ⟨j, hj⟩ := hnext
  exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

/-- Both seed conditions also follow from the original target. -/
theorem necessary (h : OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1.H2) : H1 ∧ H2 := by
  have bands : ∀ᶠ e : ℕ in atTop, ∀ n : ℕ, 10 ^ (2 * e) ≤ n →
      ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n) := by
    refine eventually_atTop.mpr ⟨1, ?_⟩
    intro e he n hlo
    have hpow : 10 ^ 2 ≤ 10 ^ (2 * e) := Nat.pow_le_pow_right (by decide) (by omega)
    have hn : 100 ≤ n := hpow.trans hlo
    exact h n (by omega) (by omega)
  exact ⟨bands.mono (fun _ hb n hlo _ _ _ => hb n hlo),
    bands.mono (fun _ hb n hlo _ _ _ => hb n hlo)⟩

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R2
