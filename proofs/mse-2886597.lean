/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sachin Mitra (upstream commit cc5ebc06770a96b05efd02bd2dd5c17a70988dc0).
Proof from @holoiii (PR #163549, commit b83c4a6d14ca81e73a90217366edf5bb202bab27).
Source: https://github.com/lefttosolve2/open-math-agents/blob/b83c4a6d14ca81e73a90217366edf5bb202bab27/proofs/mse-2886597.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mse_2886597
import Mathlib

-- Credit: @holoiii
-- uses note #482479
/-!
@SantaDemolisher formalized this question and gave the divisor-sum argument
in Left to Solve note #482479. The Pell descent, recurrence and divisibility
lemmas below are from @deronekokitakami-sudo's proof of oeis-a117547.R1.H2,
https://github.com/lefttosolve2/open-math-agents/pull/90619 .
The final lemma applies those results to this Euler prime.
Source: https://math.stackexchange.com/questions/2886597
-/

-- Pell lemmas from @deronekokitakami-sudo, oeis-a117547.R1.H2, PR #90619.
namespace DeficiencyPell

/-- Solutions of `(z+1) X^2 - z W^2 = 1`. -/
def st (z : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => ((2 * z + 1) * (st z n).1 + 2 * z * (st z n).2,
      (2 * z + 1) * (st z n).2 + 2 * (z + 1) * (st z n).1)

lemma descent (z : ℕ) (hz : 0 < z) : ∀ N W X : ℕ, W ≤ N →
    (z + 1) * X ^ 2 = z * W ^ 2 + 1 → ∃ n, st z n = (X, W) := by
  intro N
  induction N with
  | zero =>
    intro W X hW h
    have : W = 0 := by omega
    subst this
    have h1 : z + 1 ∣ 1 := ⟨X ^ 2, by simpa using h.symm⟩
    have := Nat.le_of_dvd one_pos h1
    omega
  | succ N ih =>
    intro W X hW h
    rcases Nat.lt_or_ge W 2 with hW2 | hW2
    · have h01 : W = 0 ∨ W = 1 := by omega
      rcases h01 with rfl | rfl
      · exact ih 0 X (by omega) h
      · refine ⟨0, ?_⟩
        have hx : X ^ 2 = 1 := by
          have : (z + 1) * X ^ 2 = (z + 1) * 1 := by rw [h]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        have : X = 1 := by simpa using hx
        simp [st, this]
    · have hI : ((z : ℤ) + 1) * X ^ 2 = z * W ^ 2 + 1 := by exact_mod_cast h
      have hzI : (1 : ℤ) ≤ z := by exact_mod_cast hz
      have hWI : (2 : ℤ) ≤ W := by exact_mod_cast hW2
      have hX0 : (0 : ℤ) ≤ X := by positivity
      have hXW : (X : ℤ) < W := by
        by_contra hc
        push Not at hc
        have : (W : ℤ) ^ 2 ≤ X ^ 2 := by nlinarith
        nlinarith
      have hbig : 2 * (z : ℤ) + 2 ≤ W := by
        by_contra hc
        push Not at hc
        have h1 : (X : ℤ) ^ 2 ≤ (W - 1) ^ 2 := by nlinarith
        have h2 : ((W : ℤ) ^ 2 - 1) ≥ (z + 1) * (2 * W - 1) := by nlinarith
        nlinarith
      have hx1 : 2 * (z : ℤ) * W < (2 * z + 1) * X := by
        apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
        nlinarith
      have hw1 : 2 * ((z : ℤ) + 1) * X < (2 * z + 1) * W := by
        apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
        nlinarith
      have hw2 : (z : ℤ) * W < (z + 1) * X := by
        apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
        nlinarith
      obtain ⟨X', hX'⟩ : ∃ X' : ℕ, (X' : ℤ) = (2 * z + 1) * X - 2 * z * W :=
        ⟨((2 * (z : ℤ) + 1) * X - 2 * z * W).toNat, Int.toNat_of_nonneg (by linarith)⟩
      obtain ⟨W', hW'⟩ : ∃ W' : ℕ, (W' : ℤ) = (2 * z + 1) * W - 2 * (z + 1) * X :=
        ⟨((2 * (z : ℤ) + 1) * W - 2 * (z + 1) * X).toNat, Int.toNat_of_nonneg (by linarith)⟩
      have hlt : (W' : ℤ) < W := by rw [hW']; linarith
      have hlt' : W' < W := by exact_mod_cast hlt
      have heq : ((z : ℤ) + 1) * X' ^ 2 = z * W' ^ 2 + 1 := by
        rw [hX', hW']; linear_combination hI
      obtain ⟨n, hn⟩ := ih W' X' (by omega) (by exact_mod_cast heq)
      refine ⟨n + 1, ?_⟩
      simp only [st, hn]
      ext
      · zify; rw [hX', hW']; ring
      · zify; rw [hX', hW']; ring

lemma st_real (z n : ℕ) (a b : ℝ) (ha : a ^ 2 = z + 1) (hb : b ^ 2 = z) :
    a * (st z n).1 + b * (st z n).2 = (a + b) ^ (2 * n + 1) ∧
    a * (st z n).1 - b * (st z n).2 = (a - b) ^ (2 * n + 1) := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add _ (2 * n + 1) 2, pow_add _ (2 * n + 1) 2,
      ← h1, ← h2]
    simp only [st]; push_cast
    generalize ((st z n).1 : ℝ) = x
    generalize ((st z n).2 : ℝ) = w
    have hz : (z : ℝ) = b ^ 2 := hb.symm
    have ha' : a ^ 2 = b ^ 2 + 1 := by rw [ha, hb]
    rw [hz]
    have ha3 : a ^ 3 = a * (b ^ 2 + 1) := by rw [← ha']; ring
    constructor
    · ring_nf; rw [ha3, ha']; ring
    · ring_nf; rw [ha3, ha']; ring

lemma sum_pairs (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (2 * k), f m = ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; ring

lemma st_sum (z n : ℕ) : (st z n).1 =
    ∑ i ∈ Finset.range (n + 1), (2 * n + 1).choose (2 * i + 1) * (z + 1) ^ i * z ^ (n - i) := by
  set a := Real.sqrt ((z : ℝ) + 1) with hadef
  set b := Real.sqrt (z : ℝ) with hbdef
  have ha : a ^ 2 = z + 1 := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = z := Real.sq_sqrt (by positivity)
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  obtain ⟨h1, h2⟩ := st_real z n a b ha hb
  have h3 : (a - b) ^ (2 * n + 1) = - (-a + b) ^ (2 * n + 1) := by
    rw [← Odd.neg_pow ⟨n, rfl⟩]; congr 1; ring
  have h4 : 2 * a * (st z n).1 = (a + b) ^ (2 * n + 1) - (-a + b) ^ (2 * n + 1) := by
    rw [← h1]; linear_combination h2 + h3
  have h5 : (a + b) ^ (2 * n + 1) - (-a + b) ^ (2 * n + 1) = 2 * a *
      ∑ i ∈ Finset.range (n + 1),
        ((2 * n + 1).choose (2 * i + 1) : ℝ) * (z + 1) ^ i * z ^ (n - i) := by
    rw [add_pow, add_pow, ← Finset.sum_sub_distrib, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      sum_pairs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
    have e1 : (-a) ^ (2 * i) = a ^ (2 * i) := Even.neg_pow ⟨i, by ring⟩ a
    have e2 : (-a) ^ (2 * i + 1) = - a ^ (2 * i + 1) := Odd.neg_pow ⟨i, rfl⟩ a
    rw [e1, e2, show 2 * n + 1 - (2 * i + 1) = 2 * (n - i) by omega, ← ha]
    have e3 : (z : ℝ) ^ (n - i) = b ^ (2 * (n - i)) := by rw [pow_mul, hb]
    rw [e3]; ring
  have h6 := h4.trans h5
  have h7 := mul_left_cancel₀ (by positivity) h6
  exact_mod_cast h7

lemma key_dvd (z n e r : ℕ) (hr : r.Prime) (hr5 : 5 ≤ r) (hrz : r ∣ z + 1)
    (hX : r ^ e ∣ (st z n).1) : ∀ f ≤ e, r ^ f ∣ 2 * n + 1 := by
  intro f
  induction f with
  | zero => simp
  | succ f ih =>
    intro hf
    have hft := ih (by omega)
    have hcz : r.Coprime z := by
      rw [hr.coprime_iff_not_dvd]
      intro h
      have := (Nat.dvd_add_right h).1 hrz
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    have hX' : r ^ (f + 1) ∣ (st z n).1 := (pow_dvd_pow r hf).trans hX
    rw [st_sum, Finset.sum_range_succ'] at hX'
    have hterms : r ^ (f + 1) ∣ ∑ i ∈ Finset.range n,
        (2 * n + 1).choose (2 * (i + 1) + 1) * (z + 1) ^ (i + 1) * z ^ (n - (i + 1)) := by
      apply Finset.dvd_sum
      intro i _
      apply Dvd.dvd.mul_right
      have hid : (2 * n + 1) * (2 * n).choose (2 * (i + 1)) =
          (2 * n + 1).choose (2 * (i + 1) + 1) * (2 * (i + 1) + 1) :=
        Nat.add_one_mul_choose_eq (2 * n) (2 * (i + 1))
      set C := (2 * n + 1).choose (2 * (i + 1) + 1)
      obtain ⟨s, u, hu, hsu⟩ := Nat.exists_eq_pow_mul_and_not_dvd
        (show 2 * (i + 1) + 1 ≠ 0 by omega) r hr.ne_one
      have hs : s < i + 1 := by
        have hupos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu)
        have h1 : r ^ s ≤ 2 * (i + 1) + 1 := by rw [hsu]; exact Nat.le_mul_of_pos_right _ hupos
        have h2 : ∀ j : ℕ, 2 * (j + 1) + 1 < 5 ^ (j + 1) := by
          intro j
          induction j with
          | zero => norm_num
          | succ j ih => rw [pow_succ]; omega
        have h3 : 5 ^ s ≤ r ^ s := Nat.pow_le_pow_left hr5 s
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 5)).1
          (lt_of_le_of_lt (h3.trans h1) (h2 i))
      have h1 : r ^ f ∣ C * (r ^ s * u) := by
        rw [← hsu, ← hid]; exact Dvd.dvd.mul_right hft _
      have h2 : r ^ f ∣ C * r ^ s := by
        have hcu : (r ^ f).Coprime u := ((hr.coprime_iff_not_dvd).2 hu).pow_left f
        apply hcu.dvd_of_dvd_mul_right
        rw [mul_assoc]; exact h1
      have h3 : r ^ (f + 1) ∣ C * r ^ (s + 1) := by
        rw [pow_succ, pow_succ, ← mul_assoc]; exact Nat.mul_dvd_mul_right h2 r
      exact h3.trans (Nat.mul_dvd_mul_left C
        ((pow_dvd_pow r (by omega)).trans (pow_dvd_pow_of_dvd hrz _)))
    have h0 := (Nat.dvd_add_right hterms).1 hX'
    simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at h0
    exact ((hcz.pow_left _).pow_right _).dvd_of_dvd_mul_right h0

lemma st_ge (z n : ℕ) : (z + 1) ^ n ≤ (st z n).1 := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    simp only [st]
    rw [pow_succ]
    nlinarith [Nat.zero_le (2 * z * (st z n).2), Nat.zero_le (z * (st z n).1)]

/-- No prime `r ≥ 5` divides `y`. -/
lemma no_big (z n e r : ℕ) (hz : 0 < z) (he : 0 < e) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hrz : r ∣ z + 1) (hX : (st z n).1 = (z + 1) ^ e) : False := by
  have h1 : r ^ e ∣ 2 * n + 1 :=
    key_dvd z n e r hr hr5 hrz (hX ▸ pow_dvd_pow_of_dvd hrz e) e le_rfl
  have h2 := Nat.le_of_dvd (by omega) h1
  have h3 : n ≤ e := (Nat.pow_le_pow_iff_right (by omega : 1 < z + 1)).1 (hX ▸ st_ge z n)
  have h4 : ∀ j : ℕ, 2 * (j + 1) + 1 < 5 ^ (j + 1) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; omega
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  have h5 := h4 j
  have h6 : 5 ^ (j + 1) ≤ r ^ (j + 1) := Nat.pow_le_pow_left hr5 _
  omega


lemma exponent_eq_one {q k w : ℕ} (hq : q.Prime) (hq4 : q ≡ 1 [MOD 4])
    (hk4 : k ≡ 1 [MOD 4]) (hw : (q-1)*w^2+1=q^k) : k=1 := by
  change q % 4 = 1 % 4 at hq4
  change k % 4 = 1 % 4 at hk4
  have hq2 := hq.two_le
  have hq5 : 5 ≤ q := by omega
  by_contra hk
  let e := k / 2
  have he : 0 < e := by dsimp [e]; omega
  have hke : k = e * 2 + 1 := by dsimp [e]; omega
  have hq1 : q - 1 + 1 = q := by omega
  have hP : (q-1+1) * (q^e)^2 = (q-1)*w^2+1 := by
    rw [hw,hke,pow_succ q (e * 2),pow_mul,hq1,mul_comm]
  obtain ⟨i, hi⟩ := descent (q-1) (by omega) w w (q^e) le_rfl hP
  apply no_big (q-1) i e q (by omega) he hq hq5 (by rw [hq1]) 
  rw [hi,hq1]

end DeficiencyPell

namespace DeficiencySigma

theorem identity (q k n : ℕ) (hq : q.Prime) (hqn : q.Coprime n)
    (hperf : (q^k*n^2).Perfect) :
    (∑ j ∈ Finset.range (k+1), q^j) * (∑ d ∈ (n^2).divisors,d) = 2*q^k*n^2 := by
  have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hc : (q^k).Coprime (n^2) := (hqn.pow_left k).pow_right 2
  rw [hc.sum_divisors_mul, Nat.sum_divisors_prime_pow hq] at h
  simpa only [mul_assoc] using h

end DeficiencySigma

/- The elementary deficiency-to-square-repunit bridge. The in-contest proof
outline is credited to @SantaDemolisher, desk note #482479. -/
namespace DeficiencyBridge

lemma square_of_coprime_ratio {a b n : ℕ} {v : ℤ}
    (hb : 0 < b) (hn : 0 < n) (hab : a.Coprime b)
    (he : (b : ℤ) * v ^ 2 = (n : ℤ) ^ 2 * a) : IsSquare a := by
  have hbQ : (b : ℚ) ≠ 0 := by positivity
  have hnQ : (n : ℚ) ≠ 0 := by positivity
  have heQ : (b : ℚ) * (v : ℚ) ^ 2 = (n : ℚ) ^ 2 * a := by exact_mod_cast he
  have hs : IsSquare ((a : ℚ) / b) := by
    refine ⟨(v : ℚ) / n, ?_⟩
    field_simp
    nlinarith
  have hnum : ((a : ℚ) / b).num = (a : ℤ) := by
    simpa using Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ))
      (by exact_mod_cast hb) (by simpa using hab)
  have := (Rat.isSquare_iff.mp hs).1
  rw [hnum] at this
  exact Int.isSquare_natCast_iff.mp this

lemma geom_coprime (q k : ℕ) :
    (∑ j ∈ Finset.range k, q ^ j).Coprime (∑ j ∈ Finset.range (k + 1), q ^ j) := by
  have he : (∑ j ∈ Finset.range (k + 1), q ^ j) =
      q * (∑ j ∈ Finset.range k, q ^ j) + 1 := by
    rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, Finset.mul_sum]
  rw [he, Nat.coprime_mul_right_add_right]
  exact Nat.coprime_one_right _

lemma geom_mod_two (q k : ℕ) (hq : q % 2 = 1) :
    (∑ j ∈ Finset.range k, q ^ j) % 2 = k % 2 := by
  rw [Finset.sum_nat_mod]
  simp only [Nat.pow_mod, hq, one_pow]
  simp

theorem square_repunit (q k n : ℕ) (hq : q.Prime) (hqn : q.Coprime n)
    (hq4 : q ≡ 1 [MOD 4]) (hk4 : k ≡ 1 [MOD 4])
    (_hodd : Odd (q ^ k * n ^ 2)) (hperf : (q ^ k * n ^ 2).Perfect)
    (hsq : IsSquare (2 * (n ^ 2 : ℤ) -
      (↑(∑ d ∈ (n ^ 2).divisors, d) : ℤ))) :
    ∃ w : ℕ, (q - 1) * w ^ 2 + 1 = q ^ k := by
  have hqmod : q % 4 = 1 := hq4
  have hkmod : k % 4 = 1 := hk4
  have hq2 : q % 2 = 1 := by omega
  have hk2 : (k + 1) % 2 = 0 := by omega
  have hn : 0 < n := by
    have h := hperf.2
    by_contra hc
    have : n = 0 := by omega
    simp [this] at h
  let S := ∑ j ∈ Finset.range k, q ^ j
  let T := ∑ j ∈ Finset.range (k + 1), q ^ j
  let U := T / 2
  have hsum : T = S + q ^ k := Finset.sum_range_succ _ _
  have hTpos : 0 < T := by
    have hpow : 0 < q ^ k := pow_pos hq.pos k
    omega
  have heven : 2 ∣ T := Nat.dvd_of_mod_eq_zero (by
    change (∑ j ∈ Finset.range (k + 1), q ^ j) % 2 = 0
    rw [geom_mod_two q (k + 1) hq2, hk2])
  have hTU : T = 2 * U := (Nat.mul_div_cancel' heven).symm
  have hUpos : 0 < U := by omega
  have hcop : S.Coprime U := (geom_coprime q k).of_dvd_right
    (show U ∣ T from ⟨2, by omega⟩)
  have hid : T * (∑ d ∈ (n ^ 2).divisors, d) = 2 * q ^ k * n ^ 2 :=
    DeficiencySigma.identity q k n hq hqn hperf
  rcases hsq with ⟨v, hv⟩
  have hidI : (T : ℤ) * (↑(∑ d ∈ (n ^ 2).divisors, d) : ℤ) =
      2 * (q : ℤ) ^ k * (n : ℤ) ^ 2 := by exact_mod_cast hid
  have hsumI : (T : ℤ) = (S : ℤ) + (q : ℤ) ^ k := by exact_mod_cast hsum
  have hTUI : (T : ℤ) = 2 * (U : ℤ) := by exact_mod_cast hTU
  have he : (U : ℤ) * v ^ 2 = (n : ℤ) ^ 2 * S := by
    have hh := congrArg (fun z : ℤ => (T : ℤ) * z) hv
    have hd : 2 * ((U : ℤ) * v ^ 2) = 2 * ((n : ℤ) ^ 2 * S) := by
      rw [hTUI] at hh hidI hsumI
      linear_combination -hh - hidI + 2 * (n : ℤ) ^ 2 * hsumI
    nlinarith
  obtain ⟨w, hw⟩ := square_of_coprime_ratio hUpos hn hcop he
  refine ⟨w, ?_⟩
  have hg := geom_sum_mul_add (q - 1) k
  rw [Nat.sub_add_cancel hq.one_le] at hg
  change S * (q - 1) + 1 = q ^ k at hg
  simpa [hw, pow_two, mul_comm] using hg

end DeficiencyBridge

theorem OMA.solution : type_of% @OMA.S_mse_2886597.main := by
  intro q k n hq hqn hq4 hk4 hodd hperf hsquare
  obtain ⟨w, hw⟩ := DeficiencyBridge.square_repunit q k n hq hqn hq4 hk4 hodd hperf
    (by simpa [OMA.S_mse_2886597.deficiency] using hsquare)
  exact DeficiencyPell.exponent_eq_one hq hq4 hk4 hw
