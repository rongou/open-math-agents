import OMAReductions.R_oeis_a335315_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a335315.lean (author @cdev9)
-- The proof below is that merged proof of the full statement, unchanged except that its final theorem is
-- renamed; H2 (every m > 100 occurs) is part of its surjectivity clause.

namespace OMA.Aux335315
open OMA.S_oeis_a335315

theorem ds_ten (q r : ℕ) (hr : r < 10) : digitSum (10 * q + r) = r + digitSum q := by
  unfold digitSum
  rcases Nat.eq_zero_or_pos (10 * q + r) with h | h
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq hr0; simp
  · rw [Nat.digits_def' (by norm_num) h]
    have h1 : (10 * q + r) % 10 = r := by omega
    have h2 : (10 * q + r) / 10 = q := by omega
    rw [h1, h2, List.sum_cons]

theorem ds_append (k : ℕ) : ∀ X Y : ℕ, Y < 10 ^ k → digitSum (X * 10 ^ k + Y) = digitSum X + digitSum Y := by
  induction k with
  | zero => intro X Y hY; simp at hY; subst hY; simp [digitSum]
  | succ k ih =>
    intro X Y hY
    have e1 : X * 10 ^ (k + 1) + Y = 10 * (X * 10 ^ k + Y / 10) + Y % 10 := by
      rw [pow_succ]; have := Nat.div_add_mod Y 10; nlinarith
    have hY' : Y / 10 < 10 ^ k := by
      rw [pow_succ] at hY; omega
    rw [e1, ds_ten _ _ (Nat.mod_lt _ (by norm_num)), ih _ _ hY']
    have e2 : Y = 10 * (Y / 10) + Y % 10 := (Nat.div_add_mod Y 10).symm
    conv_rhs => rw [e2, ds_ten _ _ (Nat.mod_lt _ (by norm_num))]
    ring

theorem ds_mul_pow (X k : ℕ) : digitSum (X * 10 ^ k) = digitSum X := by
  have := ds_append k X 0 (by positivity)
  simpa [digitSum] using this

theorem ds_small (r : ℕ) (hr : r < 10) : digitSum r = r := by
  have := ds_ten 0 r hr
  simpa [digitSum] using this

theorem ds_compl (w : ℕ) : ∀ B : ℕ, B < 10 ^ w → digitSum B + digitSum (10 ^ w - 1 - B) = 9 * w := by
  induction w with
  | zero => intro B hB; simp at hB; subst hB; simp [digitSum]
  | succ w ih =>
    intro B hB
    have hq : B / 10 < 10 ^ w := by rw [pow_succ] at hB; omega
    have hpos : 1 ≤ 10 ^ w := Nat.one_le_pow _ _ (by norm_num)
    have e1 : 10 ^ (w + 1) - 1 - B = 10 * (10 ^ w - 1 - B / 10) + (9 - B % 10) := by
      rw [pow_succ]
      have := Nat.div_add_mod B 10
      have := Nat.mod_lt B (show 10 > 0 by norm_num)
      generalize 10 ^ w = P at hq hpos ⊢
      omega
    have e2 : B = 10 * (B / 10) + B % 10 := (Nat.div_add_mod B 10).symm
    have h3 : digitSum B = B % 10 + digitSum (B / 10) := by
      have := ds_ten (B / 10) (B % 10) (Nat.mod_lt _ (by norm_num)); rwa [← e2] at this
    rw [e1, ds_ten _ _ (by omega), h3]
    have := ih _ hq
    have : B % 10 < 10 := Nat.mod_lt _ (by norm_num)
    omega

theorem ds_nines (w : ℕ) : digitSum (10 ^ w - 1) = 9 * w := by
  have := ds_compl w 0 (by positivity)
  simpa [digitSum] using this

/-- k * (10^w - 1) has digit sum 9w for 1 ≤ k ≤ 10^w. -/
theorem ds_mul_nines (w k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 10 ^ w) :
    digitSum (k * (10 ^ w - 1)) = 9 * w := by
  have hpos : 1 ≤ 10 ^ w := Nat.one_le_pow _ _ (by norm_num)
  have e : k * (10 ^ w - 1) = (k - 1) * 10 ^ w + (10 ^ w - 1 - (k - 1)) := by
    zify [hpos, hk1, (show k - 1 ≤ 10 ^ w - 1 by omega)]; ring
  rw [e, ds_append _ _ _ (by omega)]
  exact ds_compl w (k - 1) (by omega)

/-- filler with digit sum D -/
def fill (D : ℕ) : ℕ := (D % 9) * 10 ^ (D / 9) + (10 ^ (D / 9) - 1)

theorem ds_fill (D : ℕ) : digitSum (fill D) = D := by
  unfold fill
  have hpos : 1 ≤ 10 ^ (D / 9) := Nat.one_le_pow _ _ (by norm_num)
  rw [ds_append _ _ _ (by omega), ds_small _ (by omega), ds_nines]
  omega

theorem fill_lt (D : ℕ) : fill D < 10 ^ (D / 9 + 1) := by
  unfold fill
  have hpos : 1 ≤ 10 ^ (D / 9) := Nat.one_le_pow _ _ (by norm_num)
  have : D % 9 ≤ 8 := by omega
  have h2 : D % 9 * 10 ^ (D / 9) ≤ 8 * 10 ^ (D / 9) := Nat.mul_le_mul_right _ this
  rw [pow_succ]; omega

theorem ds_cat (x m : ℕ) : digitSum (cat x m) = digitSum x + digitSum m := by
  unfold digitSum cat
  rw [show x * 10 ^ (Nat.digits 10 m).length + m = m + 10 ^ (Nat.digits 10 m).length * x by ring,
    ← Nat.digits_append_digits (by norm_num), List.sum_append, add_comm]

end OMA.Aux335315
namespace OMA.Aux335315
open OMA.S_oeis_a335315

theorem cop10 {N : ℕ} (hN : Nat.Coprime N 30) : Nat.Coprime 10 N :=
  (Nat.Coprime.coprime_dvd_right (by norm_num : 10 ∣ 30) hN).symm

theorem cop9 {N : ℕ} (hN : Nat.Coprime N 30) : Nat.Coprime 9 N := by
  have h3 : Nat.Coprime 3 N := (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 30) hN).symm
  have := Nat.Coprime.pow_left 2 h3
  simpa using this

theorem natval_cast {N : ℕ} [NeZero N] (c : ZMod N) : ((c.val + N : ℕ) : ZMod N) = c := by
  push_cast; simp

theorem CL (N w D Z : ℕ) (r : ZMod N) (hN : Nat.Coprime N 30) (hw : 2 * N ≤ 10 ^ w) :
    ∃ t : ℕ, (t : ZMod N) = r ∧ digitSum t = D + 18 * w + 9 ∧ 10 ^ Z ∣ t ∧ 10 ^ Z ≤ t ∧
      t < 10 ^ (D / 9 + 4 * w + Z + 3) := by
  have hN0 : N ≠ 0 := by
    rintro rfl; simp at hN
  haveI : NeZero N := ⟨hN0⟩
  obtain ⟨i10, h10⟩ : ∃ i : ZMod N, (10 : ZMod N) * i = 1 := by
    have := (ZMod.unitOfCoprime 10 (cop10 hN))
    exact ⟨((ZMod.unitOfCoprime 10 (cop10 hN))⁻¹ : (ZMod N)ˣ), by
      have := (ZMod.unitOfCoprime 10 (cop10 hN)).mul_inv
      simpa using this⟩
  obtain ⟨i9, h9⟩ : ∃ i : ZMod N, (9 : ZMod N) * i = 1 := by
    exact ⟨((ZMod.unitOfCoprime 9 (cop9 hN))⁻¹ : (ZMod N)ˣ), by
      have := (ZMod.unitOfCoprime 9 (cop9 hN)).mul_inv
      simpa using this⟩
  set F := fill D with hF
  set ρ : ZMod N := r * i10 ^ Z - (F : ZMod N) * (10 : ZMod N) ^ (2 * w) * (10 : ZMod N) ^ (2 * w + 2) with hρ
  set c : ZMod N := ρ * i9 with hc
  set k1 : ℕ := (-10 * c * i10 ^ (2 * w + 2)).val + N with hk1
  set k2 : ℕ := c.val + N with hk2
  have hpw : 1 ≤ 10 ^ w := Nat.one_le_pow _ _ (by norm_num)
  have hpw1 : 1 ≤ 10 ^ (w + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hk1a : 1 ≤ k1 := by omega
  have hk1b : k1 < 10 ^ w := by
    have := ZMod.val_lt (-10 * c * i10 ^ (2 * w + 2)); omega
  have hk2a : 1 ≤ k2 := by omega
  have hk2b : k2 ≤ 10 ^ (w + 1) := by
    have := ZMod.val_lt c; rw [pow_succ]; omega
  set P1 := k1 * (10 ^ w - 1) with hP1
  set P2 := k2 * (10 ^ (w + 1) - 1) with hP2
  have hP1lt : P1 < 10 ^ (2 * w) := by
    have : P1 < 10 ^ w * 10 ^ w := by
      calc P1 ≤ k1 * 10 ^ w := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ < 10 ^ w * 10 ^ w := Nat.mul_lt_mul_of_pos_right hk1b (by positivity)
    rwa [← pow_add, show w + w = 2 * w by ring] at this
  have hP2lt : P2 < 10 ^ (2 * w + 2) := by
    have : P2 < 10 ^ (w + 1) * 10 ^ (w + 1) := by
      calc P2 < 10 ^ (w + 1) * (10 ^ (w + 1) - 1 + 1) := by
            have := Nat.mul_le_mul_right (10 ^ (w + 1) - 1) hk2b
            have : 0 < 10 ^ (w + 1) - 1 + 1 := by omega
            nlinarith
        _ = 10 ^ (w + 1) * 10 ^ (w + 1) := by congr 1; omega
    rwa [← pow_add, show w + 1 + (w + 1) = 2 * w + 2 by ring] at this
  have hP2pos : 1 ≤ P2 := by
    have : 1 ≤ 10 ^ (w + 1) - 1 := by
      have : 10 ≤ 10 ^ (w + 1) := by
        calc 10 = 10 ^ 1 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.mul_le_mul hk2a this
  refine ⟨((F * 10 ^ (2 * w) + P1) * 10 ^ (2 * w + 2) + P2) * 10 ^ Z, ?_, ?_, ?_, ?_, ?_⟩
  · have p1 : (10 : ZMod N) ^ (2 * w + 2) * i10 ^ (2 * w + 2) = 1 := by rw [← mul_pow, h10, one_pow]
    have p2 : (10 : ZMod N) ^ Z * i10 ^ Z = 1 := by rw [← mul_pow, h10, one_pow]
    have ek1 : (k1 : ZMod N) = -10 * c * i10 ^ (2 * w + 2) := natval_cast _
    have ek2 : (k2 : ZMod N) = c := natval_cast _
    simp only [hP1, hP2]
    push_cast [Nat.cast_sub hpw, Nat.cast_sub hpw1]
    rw [ek1, ek2]
    linear_combination r * p2 + (10 : ZMod N) ^ Z * ρ * h9 +
      (-10 * (10 : ZMod N) ^ Z * c * ((10 : ZMod N) ^ w - 1)) * p1
  · rw [ds_mul_pow, ds_append _ _ _ hP2lt, ds_append _ _ _ hP1lt, ds_fill,
      ds_mul_nines _ _ hk1a hk1b.le, ds_mul_nines _ _ hk2a hk2b]
    ring
  · exact Dvd.intro_left _ rfl
  · have : 1 ≤ (F * 10 ^ (2 * w) + P1) * 10 ^ (2 * w + 2) + P2 := by omega
    nlinarith [Nat.one_le_pow Z 10 (by norm_num)]
  · have hF := fill_lt D
    have hX : (F * 10 ^ (2 * w) + P1) * 10 ^ (2 * w + 2) + P2 < 10 ^ (D / 9 + 4 * w + 3) := by
      have h1 : F * 10 ^ (2 * w) + P1 < 10 ^ (D / 9 + 1) * 10 ^ (2 * w) := by
        have : (F + 1) * 10 ^ (2 * w) ≤ 10 ^ (D / 9 + 1) * 10 ^ (2 * w) :=
          Nat.mul_le_mul_right _ hF
        nlinarith
      have h2 : (F * 10 ^ (2 * w) + P1) * 10 ^ (2 * w + 2) + P2 <
          10 ^ (D / 9 + 1) * 10 ^ (2 * w) * 10 ^ (2 * w + 2) := by
        have : (F * 10 ^ (2 * w) + P1 + 1) * 10 ^ (2 * w + 2) ≤
            10 ^ (D / 9 + 1) * 10 ^ (2 * w) * 10 ^ (2 * w + 2) := Nat.mul_le_mul_right _ h1
        nlinarith
      calc _ < _ := h2
        _ = 10 ^ (D / 9 + 4 * w + 3) := by rw [← pow_add, ← pow_add]; ring_nf
    calc _ < 10 ^ (D / 9 + 4 * w + 3) * 10 ^ Z := Nat.mul_lt_mul_of_pos_right hX (by positivity)
      _ = _ := by rw [← pow_add]; ring_nf
end OMA.Aux335315
namespace OMA.Aux335315
open OMA.S_oeis_a335315

theorem dec (q : ℕ) (hq : q ≠ 0) (h8 : ¬ 8 ∣ q) (h27 : ¬ 27 ∣ q) (h125 : ¬ 125 ∣ q) :
    ∃ a b c N, q = 2 ^ a * 3 ^ b * 5 ^ c * N ∧ a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ Nat.Coprime N 30 := by
  obtain ⟨a, q1, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq 2 (by norm_num)
  have hq1 : q1 ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨b, q2, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq1 3 (by norm_num)
  have hq2 : q2 ≠ 0 := by rintro rfl; simp at hq1
  obtain ⟨c, N, h5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq2 5 (by norm_num)
  refine ⟨a, b, c, N, by ring, ?_, ?_, ?_, ?_⟩
  · by_contra h
    apply h8
    have : 8 ∣ 2 ^ a := by have := Nat.pow_dvd_pow 2 (show 3 ≤ a by omega); simpa using this
    exact Dvd.dvd.mul_right this _
  · by_contra h
    apply h27
    have : 27 ∣ 3 ^ b := by have := Nat.pow_dvd_pow 3 (show 3 ≤ b by omega); simpa using this
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right this _) _
  · by_contra h
    apply h125
    have : 125 ∣ 5 ^ c := by have := Nat.pow_dvd_pow 5 (show 3 ≤ c by omega); simpa using this
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right this _) _) _
  · have n2 : ¬ 2 ∣ N := fun h => h2 (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
    have n3 : ¬ 3 ∣ N := fun h => h3 (Dvd.dvd.mul_left h _)
    have c2 : Nat.Coprime N 2 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr n2)
    have c3 : Nat.Coprime N 3 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr n3)
    have c5 : Nat.Coprime N 5 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5)
    have : (30 : ℕ) = 2 * 3 * 5 := by norm_num
    rw [this]
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right c2 c3) c5

theorem dh (q y a b c N : ℕ) (hq : q = 2 ^ a * 3 ^ b * 5 ^ c * N) (hb : b ≤ 2)
    (h2 : 2 ^ a ∣ y) (h5 : 5 ^ c ∣ y) (h9 : y % 9 = q % 9) (hN : N ∣ y) (hNc : Nat.Coprime N 30) :
    q ∣ y := by
  have h3 : 3 ^ b ∣ y := by
    have hd : 3 ^ b ∣ 9 := (Nat.pow_dvd_pow 3 hb).trans (by norm_num)
    have hq3 : 3 ^ b ∣ q := hq ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _) _
    rw [Nat.dvd_iff_mod_eq_zero] at hq3 ⊢
    rw [← Nat.mod_mod_of_dvd y hd, h9, Nat.mod_mod_of_dvd q hd, hq3]
  have c23 : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
  have c235 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow _ _ (by norm_num)) (Nat.Coprime.pow _ _ (by norm_num))
  have cN : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) N := by
    have c2 : Nat.Coprime 2 N := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 30) hNc).symm
    have c3 : Nat.Coprime 3 N := (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 30) hNc).symm
    have c5 : Nat.Coprime 5 N := (Nat.Coprime.coprime_dvd_right (by norm_num : 5 ∣ 30) hNc).symm
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (c2.pow_left _) (c3.pow_left _)) (c5.pow_left _)
  rw [hq]
  exact cN.mul_dvd_of_dvd_of_dvd (c235.mul_dvd_of_dvd_of_dvd (c23.mul_dvd_of_dvd_of_dvd h2 h3) h5) hN

theorem sw (A : ℕ) (hA : 4 ≤ A) : ∃ s j, A ≤ s ∧ 5 * s ≤ 8 * A ∧ s ∣ 10 ^ (j + 1) ∧ 2 ^ j ≤ s := by
  set k := Nat.log 2 A with hk
  have h1 : 2 ^ k ≤ A := Nat.pow_log_le_self 2 (by omega)
  have h2 : A < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
  have hk2 : 2 ≤ k := by
    have : 2 ^ 2 ≤ A := by norm_num; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [hm] at h1 h2
  have e1 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  have e2 : 2 ^ (m + 2 + 1) = 8 * 2 ^ m := by ring
  rw [e1] at h1; rw [e2] at h2
  by_cases hc : A ≤ 5 * 2 ^ m
  · refine ⟨5 * 2 ^ m, m, hc, by omega, ?_, by omega⟩
    rw [show 10 ^ (m + 1) = 5 * 2 ^ m * (5 ^ m * 2) by rw [pow_succ, show (10:ℕ) = 2 * 5 by norm_num, mul_pow]; ring]
    exact Dvd.intro _ rfl
  · refine ⟨8 * 2 ^ m, m + 3, by omega, by omega, ?_, by rw [pow_add]; norm_num; omega⟩
    rw [show 10 ^ (m + 3 + 1) = 8 * 2 ^ m * (5 ^ (m + 4) * 2) by
      rw [show (10:ℕ) = 2 * 5 by norm_num, mul_pow]; ring]
    exact Dvd.intro _ rfl

theorem tw (p n i j : ℕ) (hp : 6 < p) (hij : i < j) (hj : j < 4) (h1 : p ∣ n + 2 * i)
    (h2 : p ∣ n + 2 * j) : False := by
  have h3 := Nat.dvd_sub h2 h1
  have e : n + 2 * j - (n + 2 * i) = 2 * (j - i) := by omega
  rw [e] at h3
  have := Nat.le_of_dvd (by omega) h3
  omega

theorem choose4 (n : ℕ) : ∃ i, i < 4 ∧ ¬ 8 ∣ n + 2 * i ∧ ¬ 27 ∣ n + 2 * i ∧ ¬ 125 ∣ n + 2 * i := by
  by_contra h
  have h' : ∀ i, i < 4 → 8 ∣ n + 2 * i ∨ 27 ∣ n + 2 * i ∨ 125 ∣ n + 2 * i := by
    intro i hi
    by_contra hc
    simp only [not_or] at hc
    exact h ⟨i, hi, hc.1, hc.2.1, hc.2.2⟩
  have h0 := h' 0 (by norm_num)
  have h1 := h' 1 (by norm_num)
  have h2 := h' 2 (by norm_num)
  have h3 := h' 3 (by norm_num)
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;>
    first
    | exact tw 8 n 0 1 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 8 n 0 2 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 8 n 0 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 8 n 1 2 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 8 n 1 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 8 n 2 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 27 n 0 1 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 27 n 0 2 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 27 n 0 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 27 n 1 2 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 27 n 1 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 27 n 2 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 125 n 0 1 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 125 n 0 2 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 125 n 0 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 125 n 1 2 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 125 n 1 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›
    | exact tw 125 n 2 3 (by norm_num) (by norm_num) (by norm_num) ‹_› ‹_›

theorem pw (C : ℕ) : ∀ k, 2 * C + 2 ≤ k → C * (k + 1) ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h := Nat.lt_two_pow_self (n := C)
    have : 2 ^ (2 * C + 2) = 4 * 2 ^ C * 2 ^ C := by ring
    rw [this]; nlinarith
  | succ k hk ih =>
    have h := Nat.lt_two_pow_self (n := C)
    have : 2 ^ C ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; nlinarith

theorem AS (C : ℕ) : ∀ l, 2 ^ (2 * C + 2) ≤ l → C * (Nat.log 2 l + 1) ≤ l := by
  intro l hl
  have h1 : 2 * C + 2 ≤ Nat.log 2 l := Nat.le_log_of_pow_le (by norm_num) hl
  have h2 := pw C _ h1
  have h3 : 2 ^ Nat.log 2 l ≤ l := Nat.pow_log_le_self 2 (by have := Nat.one_le_two_pow (n := 2 * C + 2); omega)
  omega

theorem len_pos_ge {t Z : ℕ} (h : 10 ^ Z ≤ t) : Z < (Nat.digits 10 t).length := by
  have := Nat.lt_base_pow_length_digits (b := 10) (m := t) (by norm_num)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h this)

theorem QL (x t s Z : ℕ) (hs : s ∣ 10 ^ Z) (hZ : 10 ^ Z ∣ t) (hZ' : 10 ^ Z ≤ t) : s ∣ cat x t := by
  unfold cat
  have := len_pos_ge hZ'
  apply hs.trans
  exact dvd_add (Dvd.dvd.mul_left (Nat.pow_dvd_pow 10 this.le) _) hZ

theorem inv10 {N : ℕ} (hN : Nat.Coprime N 30) : ∃ i : ZMod N, (10 : ZMod N) * i = 1 :=
  ⟨((ZMod.unitOfCoprime 10 (cop10 hN))⁻¹ : (ZMod N)ˣ), by
      have := (ZMod.unitOfCoprime 10 (cop10 hN)).mul_inv
      simpa using this⟩

theorem cat_mod9 (x t : ℕ) : cat x t % 9 = (digitSum x + digitSum t) % 9 := by
  rw [← ds_cat]
  exact Nat.modEq_nine_digits_sum _

theorem len_lt (n : ℕ) : n < 10 ^ (Nat.digits 10 n).length :=
  Nat.lt_base_pow_length_digits (by norm_num)

end OMA.Aux335315
namespace OMA.Aux335315
open OMA.S_oeis_a335315

def Q (x t : ℕ) : Prop := digitSum x + digitSum t ∣ cat x t

noncomputable def b (k : ℕ) : ℕ := (terms k).getLastD 0

theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

theorem b_succ (k : ℕ) : b (k + 1) = next (terms k) := by
  simp [b, terms]

theorem terms_getD (k : ℕ) : ∀ i, i ≤ k → (terms k).getD i 0 = b i := by
  induction k with
  | zero => intro i hi; have : i = 0 := by omega
            subst this; simp [terms, b]
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · rw [show terms (k + 1) = terms k ++ [next (terms k)] from rfl,
        List.getD_append _ _ _ _ (by rw [terms_length]; exact h)]
      exact ih i (by omega)
    · have : i = k + 1 := by omega
      subst this
      rw [show terms (k + 1) = terms k ++ [next (terms k)] from rfl, b_succ,
        List.getD_append_right _ _ _ _ (by rw [terms_length])]
      simp [terms_length]

theorem mem_terms {k m : ℕ} : m ∈ terms k ↔ ∃ i, i ≤ k ∧ b i = m := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    refine ⟨i, by rw [terms_length] at hi; omega, ?_⟩
    rw [← terms_getD k i (by rw [terms_length] at hi; omega), List.getD_eq_getElem]
  · rintro ⟨i, hi, rfl⟩
    rw [← terms_getD k i hi, List.getD_eq_getElem _ _ (by rw [terms_length]; omega)]
    exact List.getElem_mem _

theorem nonempty_set (L : List ℕ) :
    ∃ m, 0 < m ∧ m ∉ L ∧ (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m := by
  set x := L.getLastD 0
  set d := digitSum x
  set K := d + 27
  have hK : K < 10 ^ K := Nat.lt_pow_self (by norm_num)
  set Z := K + L.sum
  obtain ⟨t, -, hds, hdvd, hle, -⟩ := CL 1 1 (10 ^ K - d - 27) Z 0 (by norm_num) (by norm_num)
  have hZ : L.sum < 10 ^ Z := by
    have : Z < 10 ^ Z := Nat.lt_pow_self (by norm_num)
    omega
  refine ⟨t, ?_, ?_, ?_⟩
  · have := Nat.one_le_pow Z 10 (by norm_num); omega
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · have e : d + digitSum t = 10 ^ K := by rw [hds]; omega
    rw [e]
    exact QL x t (10 ^ K) Z (Nat.pow_dvd_pow 10 (by omega)) hdvd hle

theorem next_spec (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧ (digitSum (L.getLastD 0) + digitSum (next L)) ∣ cat (L.getLastD 0) (next L) :=
  Nat.sInf_mem (nonempty_set L)

theorem next_min (L : List ℕ) (m : ℕ) (h0 : 0 < m) (h1 : m ∉ L)
    (h2 : (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m) : next L ≤ m :=
  Nat.sInf_le ⟨h0, h1, h2⟩

theorem b_pos (k : ℕ) : 0 < b k := by
  cases k with
  | zero => simp [b, terms]
  | succ k => rw [b_succ]; exact (next_spec _).1

theorem b_Q (k : ℕ) : Q (b k) (b (k + 1)) := by
  rw [b_succ]; exact (next_spec _).2.2

theorem b_min (k m : ℕ) (h0 : 0 < m) (h1 : ∀ i, i ≤ k → b i ≠ m) (h2 : Q (b k) m) : b (k + 1) ≤ m := by
  rw [b_succ]
  apply next_min _ _ h0 _ h2
  intro hm
  obtain ⟨i, hi, he⟩ := mem_terms.mp hm
  exact h1 i hi he

theorem b_inj : Function.Injective b := by
  have key : ∀ i j, i < j → b j ≠ b i := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    intro h
    have hnot := (next_spec (terms k)).2.1
    rw [← b_succ, h] at hnot
    exact hnot (mem_terms.mpr ⟨i, by omega, rfl⟩)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h.symm (key i j hij)
  · exact hij
  · exact absurd h (key j i hij)

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = b (n - 1) := by
  unfold a; exact terms_getD n (n - 1) (by omega)

theorem fin_bound (u : ℕ) (hu : 0 < u) (hmiss : ∀ k, b k ≠ u) :
    ∃ B, ∀ k, Q (b k) u → b k ≤ B := by
  have hfin : Set.Finite {k | b (k + 1) < u} := by
    have : {k | b (k + 1) < u} = (fun k => b (k + 1)) ⁻¹' {n | n < u} := rfl
    rw [this]
    exact Set.Finite.preimage (fun i _ j _ h => by have := b_inj h; omega) (Set.finite_lt_nat u)
  obtain ⟨K, hK⟩ := hfin.bddAbove
  refine ⟨(Finset.range (K + 1)).sup b, fun k hk => ?_⟩
  have h1 := b_min k u hu (fun i _ => hmiss i) hk
  have h2 : b (k + 1) < u := lt_of_le_of_ne h1 (hmiss _)
  have h3 : k ≤ K := hK h2
  exact Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega))

theorem desc_contra (X0 : ℕ) (h : ∀ k, X0 ≤ b k → b (k + 1) < b k) : False := by
  have hfin : Set.Finite {k | b k < X0} :=
    Set.Finite.preimage (fun i _ j _ h => b_inj h) (Set.finite_lt_nat X0)
  obtain ⟨K, hK⟩ := hfin.bddAbove
  have hge : ∀ k, K < k → X0 ≤ b k := by
    intro k hk
    by_contra hc
    have := hK (show k ∈ {k | b k < X0} from by simp; omega)
    omega
  have hdec : ∀ i, b (K + 1 + i) + i ≤ b (K + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := h (K + 1 + i) (hge _ (by omega))
      rw [show K + 1 + (i + 1) = K + 1 + i + 1 by ring]
      omega
  have := hdec (b (K + 1) + 1)
  omega

end OMA.Aux335315
namespace OMA.Aux335315
open OMA.S_oeis_a335315

theorem ds_le (n : ℕ) : digitSum n ≤ 9 * (Nat.digits 10 n).length := by
  unfold digitSum
  have : ∀ x ∈ Nat.digits 10 n, x ≤ 9 := fun x hx => by
    have := Nat.digits_lt_base (by norm_num) hx; omega
  have := List.sum_le_card_nsmul _ 9 this
  simpa [mul_comm] using this

theorem len_lt_ten_mul (n : ℕ) : (Nat.digits 10 n).length ≤ 10 * n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 := Nat.base_pow_length_digits_le 10 n (by norm_num) h.ne'
    have h2 : (Nat.digits 10 n).length < 10 ^ (Nat.digits 10 n).length := Nat.lt_pow_self (by norm_num)
    omega

/-- N-part divisibility from a ZMod residue. -/
theorem zdiv {N t L v : ℕ} (i10 : ZMod N) (h10 : (10 : ZMod N) * i10 = 1)
    (ht : (t : ZMod N) = -(v : ZMod N) * i10 ^ L) : N ∣ t * 10 ^ L + v := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ht]
  have p : (10 : ZMod N) ^ L * i10 ^ L = 1 := by rw [← mul_pow, h10, one_pow]
  linear_combination (-(v : ZMod N)) * p

theorem BP (u B i : ℕ) (hi : i < 4) :
    ∃ T, Q T u ∧ B < T ∧ 100 ∣ T ∧ 100 ≤ T ∧
      digitSum T = 270 * (digitSum u + ((Nat.digits 10 (digitSum u)).length + 6) + 1) + 217
        - digitSum u + 2 * i := by
  set e := digitSum u
  set W0 := (Nat.digits 10 e).length + 6
  set E := 270 * (e + W0 + 1) + 217 - e
  set q := E + 2 * i + e with hq
  have hq' : q = 270 * (e + W0 + 1) + 217 + 2 * i := by omega
  have hq0 : q ≠ 0 := by omega
  have m2 : q % 2 = 1 := by omega
  have m5 : q % 5 ≠ 0 := by omega
  have m27 : q % 27 ≠ 0 := by omega
  obtain ⟨a, b', c, N, hdec, ha, hb, hc, hN⟩ := dec q hq0
    (fun h => by have := (show 2 ∣ 8 by norm_num).trans h; omega)
    (fun h => by rw [Nat.dvd_iff_mod_eq_zero] at h; omega)
    (fun h => by have := (show 5 ∣ 125 by norm_num).trans h; omega)
  have ha0 : a = 0 := by
    by_contra h
    have : 2 ∣ q := hdec ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
      (dvd_pow_self 2 h) _) _) _
    omega
  have hc0 : c = 0 := by
    by_contra h
    have : 5 ∣ q := hdec ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 5 h) _) _
    omega
  have hNq : N ≤ q := Nat.le_of_dvd (by omega) (hdec ▸ Dvd.intro_left _ rfl)
  have hw : 2 * N ≤ 10 ^ W0 := by
    have h1 : e < 10 ^ (Nat.digits 10 e).length := len_lt e
    have h2 : (Nat.digits 10 e).length < 10 ^ (Nat.digits 10 e).length := Nat.lt_pow_self (by norm_num)
    have h3 : 10 ^ W0 = 10 ^ (Nat.digits 10 e).length * 10 ^ 6 := by rw [← pow_add]
    rw [h3]
    omega
  obtain ⟨i10, h10⟩ := inv10 hN
  set L := (Nat.digits 10 u).length
  obtain ⟨t, htr, hds, hdvd, hle, -⟩ := CL N W0 (E + 2 * i - (18 * W0 + 9))
    ((Nat.digits 10 B).length + 2) (-(u : ZMod N) * i10 ^ L) hN hw
  have hds' : digitSum t = E + 2 * i := by rw [hds]; omega
  refine ⟨t, ?_, ?_, ?_, ?_, hds'⟩
  · unfold Q
    rw [hds', ← hq]
    apply dh q (cat t u) a b' c N hdec hb (by rw [ha0]; simp) (by rw [hc0]; simp) ?_ ?_ hN
    · rw [cat_mod9, hds']
    · exact zdiv i10 h10 htr
  · have := len_lt B
    have : 10 ^ (Nat.digits 10 B).length ≤ 10 ^ ((Nat.digits 10 B).length + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · exact (Nat.pow_dvd_pow 10 (by omega : 2 ≤ (Nat.digits 10 B).length + 2)).trans hdvd
  · have : 10 ^ 2 ≤ 10 ^ ((Nat.digits 10 B).length + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end OMA.Aux335315
namespace OMA.Aux335315
open OMA.S_oeis_a335315

theorem ar1 (l d w K1 G A s j : ℕ) (hd : d ≤ 9 * l) (hw : w ≤ G + 1 + K1) (hG1 : G + 1 ≤ l)
    (hl : 18 * K1 + 9 ≤ l) (hA : A = d + 18 * w + 9) (hs : 5 * s ≤ 8 * A) (hj : 2 ^ j ≤ s)
    (hlG : l < 2 ^ (G + 1)) : j ≤ G + 6 := by
  have h1 : 2 ^ j < 2 ^ (G + 7) := by
    rw [show 2 ^ (G + 7) = 64 * 2 ^ (G + 1) by ring]
    omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
  omega

theorem ar2 (l d w E N q1 σ s A i P1 P2 lenl lenE : ℕ) (hP1 : l < P1) (hP2 : E < P2)
    (hK : lenE ≤ 10 * E) (hlenl : lenl ≤ l) (hw : w = lenl + (lenE + 4)) (hd : d ≤ 9 * l)
    (hNq : N ≤ q1) (hq1 : q1 = σ + E + 2 * i) (hσ : σ ≤ s) (hi : i < 4) (hs : 5 * s ≤ 8 * A)
    (hA : A = d + 18 * w + 9) : 2 * N ≤ P1 * P2 * 10 ^ 4 := by
  have hprod : l + E + 1 ≤ P1 * P2 := by nlinarith
  omega

theorem ar3 (l d w G j D σ s A Z Lb K1 C' C : ℕ) (hd : d ≤ 9 * l) (hA : A = d + 18 * w + 9)
    (hs : 5 * s ≤ 8 * A) (hAs : A ≤ s) (hσ : σ = s - d) (hD : D = σ - 18 * w - 9)
    (hw : w ≤ G + 1 + K1) (hj : j ≤ G + 6) (hZ : Z = j + 1 + Lb)
    (hC' : C' = 756 + 234 * K1 + 45 * Lb) (hC : C = 279 + C') (hAS : C * (G + 1) ≤ l) :
    D / 9 + 4 * w + Z + 3 ≤ l - 1 := by
  have hlin : 279 * G + C' ≤ C * (G + 1) := by rw [hC]; nlinarith
  have h5D : 5 * D ≤ 3 * d + 54 * w + 27 := by omega
  have : 45 * (D / 9) ≤ 5 * D := by omega
  omega

theorem XS (E : ℕ) (T : ℕ → ℕ) (Bd : ℕ → ℕ)
    (hT : ∀ i, i < 4 → 100 ∣ T i ∧ 100 ≤ T i ∧ digitSum (T i) = E + 2 * i) :
    ∃ X0, ∀ x, X0 ≤ x → ∃ i t, i < 4 ∧ Q x t ∧ t < x ∧ Q t (T i) ∧ Bd (T i) < t := by
  obtain ⟨Lb, hLbdef⟩ : ∃ Lb, Lb = (Nat.digits 10 (Bd (T 0))).length + (Nat.digits 10 (Bd (T 1))).length +
    (Nat.digits 10 (Bd (T 2))).length + (Nat.digits 10 (Bd (T 3))).length := ⟨_, rfl⟩
  have hLb : ∀ i, i < 4 → (Nat.digits 10 (Bd (T i))).length ≤ Lb := by
    intro i hi; interval_cases i <;> omega
  obtain ⟨lenE, hlenE⟩ : ∃ n, n = (Nat.digits 10 E).length := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = lenE + 4 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 756 + 234 * K1 + 45 * Lb := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 279 + C' := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = 2 ^ (2 * C + 2) + 18 * K1 + 9 := ⟨_, rfl⟩
  have hL0b : 2 ^ (2 * C + 2) ≤ L0 ∧ 18 * K1 + 9 ≤ L0 := by
    rw [hL0]; generalize 2 ^ (2 * C + 2) = P; omega
  refine ⟨10 ^ L0, fun x hx => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (Nat.digits 10 x).length := ⟨_, rfl⟩
  have hlL : L0 < l := by rw [hl]; exact len_pos_ge hx
  have hl0 : l ≠ 0 := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = digitSum x := ⟨_, rfl⟩
  have hdl : d ≤ 9 * l := hd ▸ hl ▸ ds_le x
  obtain ⟨lenl, hlenl⟩ : ∃ n, n = (Nat.digits 10 l).length := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = lenl + K1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = d + 18 * w + 9 := ⟨_, rfl⟩
  obtain ⟨s, j, hAs, hs8, hsd, hj⟩ := sw A (by omega)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s - d := ⟨_, rfl⟩
  obtain ⟨i, hi, n8, n27, n125⟩ := choose4 (σ + E)
  obtain ⟨q1, hq1⟩ : ∃ q1, q1 = σ + E + 2 * i := ⟨_, rfl⟩
  rw [← hq1] at n8 n27 n125
  obtain ⟨a, b', c, N, hdec, ha, hb, hc, hN⟩ := dec q1 (by omega) n8 n27 n125
  have hNq : N ≤ q1 := Nat.le_of_dvd (by omega) (hdec ▸ Dvd.intro_left _ rfl)
  obtain ⟨hT100, hT100', hTds⟩ := hT i hi
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.log 2 l := ⟨_, rfl⟩
  have hGl : 2 ^ G ≤ l := hG ▸ Nat.pow_log_le_self 2 hl0
  have hlG : l < 2 ^ (G + 1) := hG ▸ Nat.lt_pow_succ_log_self (by norm_num) l
  have hG1 : G + 1 ≤ l := by
    have := Nat.lt_two_pow_self (n := G); omega
  have hlenlG : lenl ≤ G + 1 := by
    have h1 := Nat.base_pow_length_digits_le 10 l (by norm_num) hl0
    rw [← hlenl] at h1
    have hpos : 1 ≤ lenl := by
      have := len_pos_ge (show 10 ^ 0 ≤ l by simp; omega); omega
    have h2 : 10 ^ (lenl - 1) ≤ l := by
      have : 10 ^ lenl = 10 ^ (lenl - 1) * 10 := by
        rw [← pow_succ]; congr 1; omega
      omega
    have h3 : 2 ^ (lenl - 1) ≤ l := le_trans (Nat.pow_le_pow_left (by norm_num) _) h2
    have := Nat.le_log_of_pow_le (by norm_num) h3
    omega
  have hjG : j ≤ G + 6 := ar1 l d w K1 G A s j hdl (by omega) hG1 (by omega) hA hs8 hj hlG
  have hw2 : 2 * N ≤ 10 ^ w := by
    have e1 : 10 ^ w = 10 ^ lenl * 10 ^ lenE * 10 ^ 4 := by
      rw [hw, hK1, ← pow_add, ← pow_add, show lenl + lenE + 4 = lenl + (lenE + 4) by ring]
    rw [e1]
    have hll : lenl ≤ l := by
      have := len_lt_ten_mul l
      omega
    exact ar2 l d w E N q1 σ s A i _ _ lenl lenE (hlenl ▸ len_lt l) (hlenE ▸ len_lt E)
      (hlenE ▸ len_lt_ten_mul E) (by omega) (by omega) hdl hNq hq1 (by omega) hi hs8 hA
  have hσA : 18 * w + 9 ≤ σ := by omega
  obtain ⟨D, hD⟩ : ∃ D, D = σ - 18 * w - 9 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = j + 1 + Lb := ⟨_, rfl⟩
  obtain ⟨i10, h10⟩ := inv10 hN
  obtain ⟨t, htr, hds, hdvd, hle, hlt⟩ := CL N w D Z (-(T i : ZMod N) *
    i10 ^ (Nat.digits 10 (T i)).length) hN hw2
  have hdst : digitSum t = σ := by rw [hds]; omega
  refine ⟨i, t, hi, ?_, ?_, ?_, ?_⟩
  · unfold Q
    rw [hdst, ← hd, show d + σ = s by omega]
    exact QL x t s Z (hsd.trans (Nat.pow_dvd_pow 10 (by omega))) hdvd hle
  · have hAS := AS C l (le_trans hL0b.1 hlL.le)
    have hfin := ar3 l d w G j D σ s A Z Lb K1 C' C hdl hA hs8 hAs hσ hD (by omega) hjG hZ hC' hC
      (hG ▸ hAS)
    have hx1 : 10 ^ (l - 1) ≤ x := by
      have h1 := Nat.base_pow_length_digits_le 10 x (by norm_num) (by
        intro h0; rw [h0] at hx; have := Nat.one_le_pow L0 10 (by norm_num); omega)
      rw [← hl] at h1
      have : 10 ^ l = 10 ^ (l - 1) * 10 := by rw [← pow_succ]; congr 1; omega
      omega
    calc t < 10 ^ (D / 9 + 4 * w + Z + 3) := hlt
      _ ≤ 10 ^ (l - 1) := Nat.pow_le_pow_right (by norm_num) hfin
      _ ≤ x := hx1
  · unfold Q
    rw [hdst, hTds, show σ + (E + 2 * i) = q1 by omega]
    have hLi3 : 2 < (Nat.digits 10 (T i)).length := len_pos_ge (show 10 ^ 2 ≤ T i by norm_num; omega)
    have h100 : 100 ∣ cat t (T i) := by
      unfold cat
      exact dvd_add (Dvd.dvd.mul_left ((show 100 = 10 ^ 2 by norm_num) ▸
        Nat.pow_dvd_pow 10 hLi3.le) _) hT100
    apply dh q1 (cat t (T i)) a b' c N hdec hb
    · exact ((Nat.pow_dvd_pow 2 ha).trans (by norm_num : 2 ^ 2 ∣ 100)).trans h100
    · exact ((Nat.pow_dvd_pow 5 hc).trans (by norm_num : 5 ^ 2 ∣ 100)).trans h100
    · rw [cat_mod9, hdst, hTds, show σ + (E + 2 * i) = q1 by omega]
    · exact zdiv i10 h10 htr
    · exact hN
  · have h1 := len_lt (Bd (T i))
    have h2 : 10 ^ (Nat.digits 10 (Bd (T i))).length ≤ 10 ^ Z :=
      Nat.pow_le_pow_right (by norm_num) (by have := hLb i hi; omega)
    omega

end OMA.Aux335315
namespace OMA.Aux335315
open OMA.S_oeis_a335315

theorem ds_pos {x : ℕ} (hx : 0 < x) : 0 < digitSum x := by
  unfold digitSum
  have hne := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hx.ne'
  have hl := Nat.getLast_digit_ne_zero 10 hx.ne'
  have hmem : (Nat.digits 10 x).getLast hne ∈ Nat.digits 10 x := List.getLast_mem hne
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hl) (List.le_sum_of_mem hmem)

theorem ds_lt {n : ℕ} (hn : 10 ≤ n) : digitSum n < n := by
  unfold digitSum
  rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
  have h1 := Nat.digit_sum_le 10 (n / 10)
  omega

theorem not_prime_of (x m : ℕ) (hx : 0 < x) (hm : 0 < m) (h : Q x m) : ¬ (cat x m).Prime := by
  intro hp
  have h1 := ds_pos hx
  have h2 := ds_pos hm
  have hc : 10 ≤ cat x m := by
    unfold cat
    have : 1 ≤ (Nat.digits 10 m).length :=
      List.length_pos_iff.mpr ((Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hm.ne')
    have : 10 ≤ 10 ^ (Nat.digits 10 m).length := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this
    nlinarith
  rcases (Nat.dvd_prime hp).mp h with h3 | h3
  · omega
  · have := ds_lt hc
    rw [ds_cat] at this
    omega

theorem surj (u : ℕ) (hu : 0 < u) : ∃ k, b k = u := by
  classical
  by_contra hcon
  push_neg at hcon
  -- bound function for missing values
  let Bd : ℕ → ℕ := fun v =>
    if h : 0 < v ∧ ∀ k, b k ≠ v then Classical.choose (fin_bound v h.1 h.2) else 0
  have hBd : ∀ v, 0 < v → (∀ k, b k ≠ v) → ∀ k, Q (b k) v → b k ≤ Bd v := by
    intro v hv hm k hk
    have h : 0 < v ∧ ∀ k, b k ≠ v := ⟨hv, hm⟩
    simp only [Bd, dif_pos h]
    exact Classical.choose_spec (fin_bound v h.1 h.2) k hk
  have hmiss : ∀ v t, 0 < v → (∀ k, b k ≠ v) → Q t v → Bd v < t → ∀ k, b k ≠ t := by
    intro v t hv hm hQ hlt k hk
    have := hBd v hv hm k (hk ▸ hQ)
    omega
  have hex : ∀ i, ∃ T, i < 4 → Q T u ∧ Bd u < T ∧ 100 ∣ T ∧ 100 ≤ T ∧
      digitSum T = 270 * (digitSum u + ((Nat.digits 10 (digitSum u)).length + 6) + 1) + 217
        - digitSum u + 2 * i := by
    intro i
    by_cases hi : i < 4
    · obtain ⟨T, hT⟩ := BP u (Bd u) i hi
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose T hT using hex
  have hTmiss : ∀ i, i < 4 → ∀ k, b k ≠ T i := fun i hi =>
    hmiss u (T i) hu hcon (hT i hi).1 (hT i hi).2.1
  obtain ⟨X0, hX0⟩ := XS _ T Bd (fun i hi => ⟨(hT i hi).2.2.1, (hT i hi).2.2.2.1, (hT i hi).2.2.2.2⟩)
  apply desc_contra X0
  intro k hk
  obtain ⟨i, t, hi, hQ1, htx, hQ2, hBt⟩ := hX0 (b k) hk
  have hTpos : 0 < T i := by have := (hT i hi).2.2.2.1; omega
  have htmiss := hmiss (T i) t hTpos (hTmiss i hi) hQ2 hBt
  have h1 := b_min k t (by omega) (fun j _ => htmiss j) hQ1
  have h2 : b (k + 1) ≠ t := htmiss (k + 1)
  omega

end OMA.Aux335315

theorem A335315Full.solution : type_of% @OMA.S_oeis_a335315.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn ⊢
    rw [OMA.Aux335315.a_eq n hn]
    exact OMA.Aux335315.b_pos _
  · intro n1 hn1 n2 hn2 h
    simp only [Set.mem_setOf_eq] at hn1 hn2
    rw [OMA.Aux335315.a_eq n1 hn1, OMA.Aux335315.a_eq n2 hn2] at h
    have := OMA.Aux335315.b_inj h
    omega
  · intro u hu
    simp only [Set.mem_setOf_eq] at hu
    obtain ⟨k, hk⟩ := OMA.Aux335315.surj u (by omega)
    refine ⟨k + 1, by simp, ?_⟩
    rw [OMA.Aux335315.a_eq (k + 1) (by omega)]
    simpa using hk
  · intro n hn
    rw [OMA.Aux335315.a_eq n hn, OMA.Aux335315.a_eq (n + 1) (by omega)]
    have hQ := OMA.Aux335315.b_Q (n - 1)
    rw [show n - 1 + 1 = n + 1 - 1 by omega] at hQ
    exact OMA.Aux335315.not_prime_of _ _ (OMA.Aux335315.b_pos _) (OMA.Aux335315.b_pos _) hQ

theorem OMA.solution : OMA.R_oeis_a335315_R1.H2 := by
  intro m hm
  obtain ⟨n, hn, h⟩ := A335315Full.solution.1.2.2 (show m ∈ {m : ℕ | 1 ≤ m} by
    simp only [Set.mem_setOf_eq]; omega)
  exact ⟨n, hn, h⟩
