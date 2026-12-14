import OMAReductions.R_oeis_a178790_R1

-- Step oeis-a178790.R1.H1: p^2 divides the sum of the first p Apery numbers for primes p = 5, 7 (mod 8).
-- Credit: @MK-Henry
-- Route: transfer S(p) = sum_(k <= h) C(2k,k)^2 C(p+2k,4k+1) mod p^2 (binomial reflection), termwise
-- C(2k,k)^2 C(p+2k,4k+1) = p U_k mod p^2, Bailey's product formula, truncation at X = 1/2 (4X(1-X) = 1),
-- factorisation mod p by a terminating Euler transformation, and P(1/2) = [x^n](1+x^2)^n / C(2n,n) = 0 for odd n.
-- The reflection and convolution lemmas (a178t_choose_reflect, a178t_choose_square_sum, a178t_convolution,
-- a178t_choose_mul_factorial_prod) are adapted from proofs/oeis-a179536.R1.H1.lean (1-13rm0d), which adapts
-- proofs/OeisA179524.conjecture1.lean (@neutroxium, PR 21112) and @Chihiro-g (PR 28340), Apache-2.0.
-- The lemmas t3nm_*, t3ba_*, t3ch_*, t3es_euler and the template of a178f_factor are copied from our
-- reductions/oeis-a179536.R1.lean (part 3).
section
namespace OMA.A178
open Finset
lemma a178t_p_sq_zero (p : ℕ) : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]
lemma a178t_unit_small {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    IsUnit (n : ZMod (p ^ 2)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hn hnp))
lemma a178t_convolution (m k N : ℕ) :
    ∑ i ∈ range (N + 1), (i + m).choose m * (N - i + k).choose k =
      (N + m + k + 1).choose (m + k + 1) := by
  induction k generalizing N with
  | zero => simpa using Nat.sum_range_add_choose N m
  | succ k ih =>
    induction N with
    | zero => simp [Nat.add_assoc]
    | succ N jh =>
      rw [sum_range_succ]
      have eq (i : ℕ) (hi : i ∈ range (N + 1)) :
          (N + 1 - i + (k + 1)).choose (k + 1) =
            (N - i + (k + 1)).choose (k + 1) + (N + 1 - i + k).choose k := by
        rw [show N + 1 - i + (k + 1) = (N + 1 - i + k) + 1 by omega,
          Nat.choose_succ_succ', add_comm]
        congr 2
        simp only [mem_range] at hi
        omega
      rw [sum_congr rfl (show ∀ i ∈ range (N + 1),
          (i + m).choose m * (N + 1 - i + (k + 1)).choose (k + 1) =
            (i + m).choose m * (N - i + (k + 1)).choose (k + 1) +
            (i + m).choose m * (N + 1 - i + k).choose k from fun i hi => by rw [eq i hi, mul_add])]
      simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, mul_one]
      rw [sum_add_distrib, jh, add_assoc]
      have hh := ih (N + 1)
      rw [sum_range_succ] at hh
      simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, mul_one] at hh
      rw [hh]
      rw [show N + 1 + m + (k + 1) + 1 = (N + m + (k + 1) + 1) + 1 by omega,
        show m + (k + 1) + 1 = (m + k + 1) + 1 by omega, Nat.choose_succ_succ', add_comm]
      congr 1
      · congr 1; omega
lemma a178t_choose_mul_factorial_prod {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) :
    (m.factorial : R) * (n.choose m : R) = ∏ i ∈ range m, ((n : R) - (i : R)) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  exact prod_congr rfl fun i hi => Nat.cast_sub (by have := mem_range.mp hi; omega)
lemma a178t_choose_reflect (p m n : ℕ) (hp : p.Prime) (hm : m < p)
    (hn : n ∈ Ico m p) (he : Even m) :
    (n.choose m : ZMod p) = ((p + m - 1 - n).choose m : ZMod p) := by
  have hn' := mem_Ico.mp hn
  have hunit : IsUnit (m.factorial : ZMod p) := by
    have h := ZMod.coe_mul_inv_eq_one m.factorial (hp.coprime_factorial_of_lt hm).symm
    exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩
  apply hunit.mul_left_cancel
  rw [a178t_choose_mul_factorial_prod hn'.1, a178t_choose_mul_factorial_prod (by omega)]
  rw [← prod_range_reflect (fun i => ((n : ZMod p) - (i : ZMod p))) m]
  have hsign : (∏ i ∈ range m, -((n : ZMod p) - (↑(m - 1 - i) : ZMod p))) =
      ∏ i ∈ range m, ((n : ZMod p) - (↑(m - 1 - i) : ZMod p)) := by
    rw [prod_neg, card_range, he.neg_one_pow, one_mul]
  rw [← hsign]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  push_cast [show i ≤ m - 1 by omega, show 1 ≤ m by omega,
    show n ≤ p + m - 1 by omega, show 1 ≤ p + m by omega]
  rw [ZMod.natCast_self]
  ring
lemma a178t_choose_square_sum (p m : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hm : m < p)
    (he : Even m) :
    (∑ n ∈ range p, (n.choose m : ZMod (p ^ 2)) ^ 2) = ((p + m).choose (2 * m + 1) : ℕ) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ZMod (p ^ 2), ∀ n, b n = (n.choose m : ZMod (p ^ 2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hrr⟩ : ∃ r : ℕ → ℕ, ∀ n, r n = p + m - 1 - n := ⟨_, fun _ => rfl⟩
  have hr : ∀ n ∈ Ico m p, r n ∈ Ico m p := by
    intro n hn; simp only [mem_Ico, hrr] at *; omega
  have hr2 : ∀ n ∈ Ico m p, r (r n) = n := by
    intro n hn; simp only [mem_Ico, hrr] at *; omega
  have hsq (n : ℕ) (hn : n ∈ Ico m p) : (b n - b (r n)) ^ 2 = 0 := by
    have h := a178t_choose_reflect p m n hp hm hn he
    have hdvd : (p : ℤ) ∣ (n.choose m : ℤ) - ((r n).choose m : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [hrr]
      exact sub_eq_zero.mpr h
    obtain ⟨d, hd⟩ := hdvd
    have hx : b n - b (r n) = (p : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) := by
      rw [hb, hb]
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
        congrArg (fun x : ℤ => (x : ZMod (p ^ 2))) hd
    rw [hx, mul_pow, a178t_p_sq_zero, zero_mul]
  have hsum : (∑ n ∈ Ico m p, b (r n) ^ 2) = ∑ n ∈ Ico m p, b n ^ 2 :=
    sum_nbij' r r hr hr hr2 hr2 (fun _ _ => rfl)
  have hbs : (∑ n ∈ range p, b n ^ 2) = ∑ n ∈ Ico m p, b n ^ 2 := by
    symm
    apply sum_subset
    · intro n hn; exact mem_range.mpr (mem_Ico.mp hn).2
    · intro n hn hnm
      have h : n < m := by simpa [mem_Ico, mem_range.mp hn] using hnm
      simp [hb, Nat.choose_eq_zero_of_lt h]
  have hc : (∑ n ∈ Ico m p, b n * b (r n)) = ((p + m).choose (2 * m + 1) : ZMod (p ^ 2)) := by
    rw [sum_Ico_eq_sum_range]
    have hlen : p - m = (p - m - 1) + 1 := by omega
    rw [hlen]
    have eq (i : ℕ) (hi : i ∈ range (p - m - 1 + 1)) : r (m + i) = (p - m - 1) - i + m := by
      simp only [hrr, mem_range] at *; omega
    rw [sum_congr rfl (fun i hi => show b (m + i) * b (r (m + i)) =
      ((m + i).choose m * (p - m - 1 - i + m).choose m : ℕ) by simp [hb, eq i hi]), ← Nat.cast_sum]
    rw [show (∑ x ∈ range (p - m - 1 + 1), (m + x).choose m *
          (p - m - 1 - x + m).choose m) =
          ((p - m - 1) + m + m + 1).choose (m + m + 1) from by
      simpa only [add_comm m] using a178t_convolution m m (p - m - 1)]
    congr 2 <;> omega
  have hlhs : (∑ n ∈ range p, (n.choose m : ZMod (p ^ 2)) ^ 2) = ∑ n ∈ range p, b n ^ 2 := by
    simp only [hb]
  rw [hlhs, hbs, ← hc]
  have ht := sum_congr rfl hsq
  simp only [sum_const_zero] at ht
  have exp (n : ℕ) : (b n - b (r n)) ^ 2 = b n ^ 2 + b (r n) ^ 2 - 2 * (b n * b (r n)) := by ring
  simp_rw [exp, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum, ← two_mul] at ht
  apply (a178t_unit_small hp (by decide : 0 < 2) hp2).mul_left_cancel
  exact_mod_cast sub_eq_zero.mp ht
lemma a178t_choose_collapse (k j : ℕ) :
    k.choose j * (k + j).choose j = (2 * j).choose j * (k + j).choose (2 * j) := by
  rcases le_or_gt j k with hjk | hjk
  · have hx := Nat.choose_mul (n := k + j) (k := 2 * j) (s := j) (by omega)
    rw [show k + j - j = k by omega, show 2 * j - j = j by omega] at hx
    rw [mul_comm ((2 * j).choose j), hx]
    ring
  · rw [Nat.choose_eq_zero_of_lt hjk, Nat.choose_eq_zero_of_lt (by omega : k + j < 2 * j)]
    simp
lemma a178t_apery_eq (p k : ℕ) (hk : k < p) :
    ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 =
      ∑ j ∈ range p, ((2 * j).choose j) ^ 2 * ((k + j).choose (2 * j)) ^ 2 := by
  have h1 : ∀ j, (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 =
      ((2 * j).choose j) ^ 2 * ((k + j).choose (2 * j)) ^ 2 := by
    intro j
    rw [← mul_pow, ← mul_pow, a178t_choose_collapse]
  simp only [h1]
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  have : k < j := by simpa using hj
  simp [Nat.choose_eq_zero_of_lt (by omega : k + j < 2 * j)]
lemma a178t_column (p j : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hj : 2 * j < p) :
    (∑ k ∈ range p, (((k + j).choose (2 * j) : ℕ) : ZMod (p ^ 2)) ^ 2) =
      ((p + 2 * j).choose (4 * j + 1) : ℕ) := by
  have hshift : (∑ k ∈ range p, (((k + j).choose (2 * j) : ℕ) : ZMod (p ^ 2)) ^ 2) =
      ∑ n ∈ range (p + j), ((n.choose (2 * j) : ℕ) : ZMod (p ^ 2)) ^ 2 := by
    have h0 : ∑ n ∈ range j, ((n.choose (2 * j) : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by
      apply sum_eq_zero
      intro n hn
      rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hn; omega)]
      simp
    rw [add_comm p j, sum_range_add, h0, zero_add]
    exact sum_congr rfl fun k _ => by rw [add_comm j k]
  rw [hshift, sum_range_add]
  have htail : ∑ x ∈ range j, (((p + x).choose (2 * j) : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by
    apply sum_eq_zero
    intro x hx
    have hx' := mem_range.mp hx
    obtain ⟨d, hd⟩ : p ∣ (p + x).choose (2 * j) :=
      hp.dvd_choose (by omega) (by omega) (by omega)
    rw [hd, Nat.cast_mul, mul_pow, a178t_p_sq_zero, zero_mul]
  rw [htail, add_zero, a178t_choose_square_sum p (2 * j) hp hp2 hj ⟨j, by ring⟩,
    show 2 * (2 * j) + 1 = 4 * j + 1 by ring]
theorem a178t_transfer_zmod (p h : ℕ) (hp : p.Prime) (hh : p = 2 * h + 1) :
    ((∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ZMod (p ^ 2)) =
      ((∑ k ∈ range (h + 1), ((2 * k).choose k) ^ 2 * (p + 2 * k).choose (4 * k + 1) : ℕ) : ZMod (p ^ 2)) := by
  have hp2 : 2 < p := by
    rcases Nat.lt_or_ge 2 p with h2 | h2
    · exact h2
    · exfalso; have := hp.two_le; omega
  rw [sum_congr rfl (fun k hk => a178t_apery_eq p k (mem_range.mp hk)), sum_comm]
  push_cast
  rw [← sum_range_add_sum_Ico _ (show h + 1 ≤ p by omega)]
  have hbig : ∑ j ∈ Ico (h + 1) p, ∑ k ∈ range p,
      (((2 * j).choose j : ℕ) : ZMod (p ^ 2)) ^ 2 * (((k + j).choose (2 * j) : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_Ico.mp hj
    obtain ⟨d, hd⟩ : p ∣ (2 * j).choose j := hp.dvd_choose (by omega) (by omega) (by omega)
    apply sum_eq_zero
    intro k _
    rw [hd, Nat.cast_mul, mul_pow, a178t_p_sq_zero, zero_mul, zero_mul]
  rw [hbig, add_zero]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [← mul_sum, a178t_column p j hp hp2 (by omega)]
theorem a178t_transfer_int (p h : ℕ) (hp : p.Prime) (hh : p = 2 * h + 1) :
    (p : ℤ) ^ 2 ∣ ((∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ℤ) -
      ((∑ k ∈ range (h + 1), ((2 * k).choose k) ^ 2 * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) := by
  have h1 := a178t_transfer_zmod p h hp hh
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ℤ) -
      ((∑ k ∈ range (h + 1), ((2 * k).choose k) ^ 2 * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ)) (p ^ 2)).mp
  push_cast at h2
  exact_mod_cast h2 (by rw [sub_eq_zero]; exact_mod_cast h1)
lemma a178t_reflect_sum (p h : ℕ) (hh : p = 2 * h + 1) :
    ∑ k ∈ range (h + 1), ((2 * k).choose k) ^ 2 * (p + 2 * k).choose (4 * k + 1) =
      ∑ j ∈ range (h + 1), ((2 * (h - j)).choose (h - j)) ^ 2 * (p + 2 * (h - j)).choose (2 * j) := by
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show h + 1 - 1 - j = h - j by omega]
  congr 1
  rw [← Nat.choose_symm (by omega : 4 * (h - j) + 1 ≤ p + 2 * (h - j))]
  congr 1
  omega
theorem a178t_transfer_atCoeff_int (p h : ℕ) (hp : p.Prime) (hh : p = 2 * h + 1) :
    (p : ℤ) ^ 2 ∣ ((∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ℤ) -
      ((∑ j ∈ range (h + 1), ((2 * (h - j)).choose (h - j)) ^ 2 * (p + 2 * (h - j)).choose (2 * j) : ℕ) : ℤ) := by
  rw [← a178t_reflect_sum p h hh]
  exact a178t_transfer_int p h hp hh
theorem a178t_transfer_atCoeff_zmod (p h : ℕ) (hp : p.Prime) (hh : p = 2 * h + 1) :
    (∑ k ∈ range p, ((∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ZMod (p ^ 2))) =
      ∑ j ∈ range (h + 1), (((2 * (h - j)).choose (h - j) : ZMod (p ^ 2))) ^ 2 *
        (((p + 2 * (h - j)).choose (2 * j) : ℕ) : ZMod (p ^ 2)) := by
  have h1 := a178t_transfer_zmod p h hp hh
  rw [a178t_reflect_sum p h hh] at h1
  push_cast at h1 ⊢
  exact h1
end OMA.A178
end
section
namespace OMA.A178
open Finset
lemma t3nm_q (p : ℕ) [Fact p.Prime] :
    0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 ∧ (p : ℝ)⁻¹ * p = 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  exact ⟨inv_pos.mpr hp0, inv_lt_one_of_one_lt₀ hp, inv_mul_cancel₀ hp0.ne'⟩
lemma t3nm_unitN (p : ℕ) [Fact p.Prime] (n c : ℕ) (h1 : c * p < n) (h2 : n < c * p + p) :
    ‖(n : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
  rintro ⟨k, rfl⟩
  have h3 : c < k := Nat.lt_of_mul_lt_mul_right (a := p) (by rw [mul_comm k p]; exact h1)
  have h4 : k < c + 1 :=
    Nat.lt_of_mul_lt_mul_right (a := p) (by rw [add_mul, one_mul, mul_comm k p]; exact h2)
  omega
lemma t3nm_n3p (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) : ‖((3 * p : ℕ) : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [Nat.cast_mul, norm_mul, Padic.norm_p, t3nm_unitN p 3 0 (by omega) (by omega), one_mul]
lemma t3nm_zdvd (p : ℕ) [Fact p.Prime] (z : ℤ) (n : ℕ) (h : (p : ℤ) ^ n ∣ z) :
    ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
  have h1 := (Padic.norm_int_le_pow_iff_dvd z n).mpr h
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at h1
lemma t3nm_divq (p : ℕ) [Fact p.Prime] {x y B : ℝ} (h : x * (p : ℝ)⁻¹ = y)
    (hy : y ≤ B * (p : ℝ)⁻¹) : x ≤ B := by
  obtain ⟨hq0, -, -⟩ := t3nm_q p
  exact le_of_mul_le_mul_right (by rw [h]; exact hy) hq0
lemma t3nm_Ubd (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) =
      U j * (2 * (2 * j + 1) ^ 3)) :
    (∀ j, 2 * j < m → ‖U j‖ ≤ 1) ∧ (∀ j, j ≤ m → ‖U j‖ ≤ p) ∧
    (∀ j, m < j → j < p → ‖U j‖ ≤ (if 4 * j + 3 ≤ 3 * p then (p : ℝ)⁻¹ ^ 2 else (p : ℝ)⁻¹)) := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  have hU' : ∀ j : ℕ, U (j + 1) * (((j + 1 : ℕ) : ℚ_[p]) * ((4 * j + 3 : ℕ) : ℚ_[p]) *
      ((4 * j + 5 : ℕ) : ℚ_[p])) = U j * (((2 : ℕ) : ℚ_[p]) * ((2 * j + 1 : ℕ) : ℚ_[p]) ^ 3) := by
    intro j
    push_cast
    linear_combination hU j
  have hn : ∀ j : ℕ, ‖U (j + 1)‖ * (‖((j + 1 : ℕ) : ℚ_[p])‖ * ‖((4 * j + 3 : ℕ) : ℚ_[p])‖ *
      ‖((4 * j + 5 : ℕ) : ℚ_[p])‖) = ‖U j‖ * (‖((2 : ℕ) : ℚ_[p])‖ * ‖((2 * j + 1 : ℕ) : ℚ_[p])‖ ^ 3) := by
    intro j
    have h := congrArg norm (hU' j)
    simp only [norm_mul, norm_pow] at h
    exact h
  have h2 : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := t3nm_unitN p 2 0 (by omega) (by omega)
  have U1 : ∀ j, 2 * j < m → ‖U j‖ ≤ 1 := by
    intro j
    induction j with
    | zero => intro _; simp [hU0]
    | succ j ih =>
      intro hj
      have h := hn j
      rw [t3nm_unitN p (j + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * j + 3) 0 (by omega) (by omega),
        t3nm_unitN p (4 * j + 5) 0 (by omega) (by omega), h2,
        t3nm_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [h]
      exact ih (by omega)
  have U2 : ∀ j, j ≤ m → ‖U j‖ ≤ p := by
    intro j
    induction j with
    | zero => intro _; rw [hU0, norm_one]; exact_mod_cast (Fact.out : p.Prime).one_lt.le
    | succ j ih =>
      intro hj
      by_cases hA : 2 * (j + 1) < m
      · exact le_trans (U1 _ hA) (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h := hn j
      by_cases hB : 2 * j < m
      · have hy := U1 j hB
        rw [t3nm_unitN p (j + 1) 0 (by omega) (by omega), h2,
          t3nm_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
        rcases (show m = 2 * j + 1 ∨ m = 2 * j + 2 by omega) with hmj | hmj
        · rw [show 4 * j + 3 = p by omega, Padic.norm_p,
            t3nm_unitN p (4 * j + 5) 1 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          apply t3nm_divq p h
          rw [mul_comm, hqp]; exact hy
        · rw [show 4 * j + 5 = p by omega, Padic.norm_p,
            t3nm_unitN p (4 * j + 3) 0 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          apply t3nm_divq p h
          rw [mul_comm, hqp]; exact hy
      · rw [t3nm_unitN p (j + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * j + 3) 1 (by omega) (by omega),
          t3nm_unitN p (4 * j + 5) 1 (by omega) (by omega), h2,
          t3nm_unitN p (2 * j + 1) 0 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h]
        exact ih (by omega)
  refine ⟨U1, U2, ?_⟩
  have U3 : ∀ d, m + 1 + d < p →
      ‖U (m + 1 + d)‖ ≤ (if 4 * (m + 1 + d) + 3 ≤ 3 * p then (p : ℝ)⁻¹ ^ 2 else (p : ℝ)⁻¹) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := hn m
      rw [t3nm_unitN p (m + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * m + 3) 2 (by omega) (by omega),
        t3nm_unitN p (4 * m + 5) 2 (by omega) (by omega), h2, show 2 * m + 1 = p by omega,
        Padic.norm_p] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [show m + 1 + 0 = m + 1 by omega, h, if_pos (show 4 * (m + 1) + 3 ≤ 3 * p by omega)]
      calc ‖U m‖ * (p : ℝ)⁻¹ ^ 3 ≤ p * (p : ℝ)⁻¹ ^ 3 := by
            gcongr
            exact U2 m le_rfl
        _ = (p : ℝ)⁻¹ ^ 2 := by
            rw [show (p : ℝ) * (p : ℝ)⁻¹ ^ 3 = ((p : ℝ)⁻¹ * p) * (p : ℝ)⁻¹ ^ 2 by ring, hqp, one_mul]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h := hn (m + 1 + d)
      rw [show m + 1 + (d + 1) = m + 1 + d + 1 by omega] at hd ⊢
      generalize hj : m + 1 + d = j at h ih' hd ⊢
      rw [t3nm_unitN p (j + 1) 0 (by omega) (by omega), h2,
        t3nm_unitN p (2 * j + 1) 1 (by omega) (by omega)] at h
      by_cases hA : 4 * (j + 1) + 3 ≤ 3 * p
      · rw [if_pos (show 4 * j + 3 ≤ 3 * p by omega)] at ih'
        rw [t3nm_unitN p (4 * j + 3) 2 (by omega) (by omega),
          t3nm_unitN p (4 * j + 5) 2 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h, if_pos hA]
        exact ih'
      · rw [if_neg hA]
        by_cases hB : 4 * j + 3 ≤ 3 * p
        · rw [if_pos hB] at ih'
          rcases (show 4 * j + 3 = 3 * p ∨ 4 * j + 5 = 3 * p by omega) with hC | hC
          · rw [hC, t3nm_n3p p hp7, t3nm_unitN p (4 * j + 5) 3 (by omega) (by omega)] at h
            simp only [one_mul, mul_one, one_pow] at h
            apply t3nm_divq p h
            rw [← pow_two]; exact ih'
          · rw [hC, t3nm_n3p p hp7, t3nm_unitN p (4 * j + 3) 2 (by omega) (by omega)] at h
            simp only [one_mul, mul_one, one_pow] at h
            apply t3nm_divq p h
            rw [← pow_two]; exact ih'
        · rw [if_neg hB] at ih'
          rw [t3nm_unitN p (4 * j + 3) 3 (by omega) (by omega),
            t3nm_unitN p (4 * j + 5) 3 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          rw [h]
          exact ih'
  intro j hj1 hj2
  have := U3 (j - (m + 1)) (by omega)
  rwa [show m + 1 + (j - (m + 1)) = j by omega] at this
theorem t3nm_U (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3)) :
    (∀ j, m < j → j < p → ‖(p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹ ^ 2) ∧ (∀ j, 2 * j < m → ‖(p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹) := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  obtain ⟨U1, -, U3⟩ := t3nm_Ubd p hp7 m hm U hU0 hU
  constructor
  · intro j hj1 hj2
    have h := U3 j hj1 hj2
    have h' : ‖U j‖ ≤ (p : ℝ)⁻¹ := by
      split_ifs at h with hc
      · exact le_trans h (by rw [pow_two]; exact mul_le_of_le_one_left hq0.le hq1.le)
      · exact h
    rw [norm_mul, Padic.norm_p, pow_two]
    exact mul_le_mul_of_nonneg_left h' hq0.le
  · intro j hj
    rw [norm_mul, Padic.norm_p]
    calc (p : ℝ)⁻¹ * ‖U j‖ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (U1 j hj) hq0.le
      _ = (p : ℝ)⁻¹ := mul_one _
theorem t3nm_F (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (c i0 : ℕ) (hc : c = 3 ∨ c = 5)
    (hi0 : p = 4 * i0 + c) (P : ℕ → ℚ_[p]) (h0 : P 0 = 1)
    (hP : ∀ k : ℕ, P (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (c : ℚ_[p]))) = P k * (2 * k + 1) ^ 2) :
    (∀ k ≤ i0, ‖(p : ℚ_[p]) * P k‖ ≤ (p : ℝ)⁻¹) ∧
    (∀ k, i0 < k → k ≤ m → ‖(p : ℚ_[p]) * P k‖ = 1) ∧
    (∀ k, m < k → k < p → ‖(p : ℚ_[p]) * P k‖ ≤ (p : ℝ)⁻¹ ^ 2) := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  have hP' : ∀ k : ℕ, P (k + 1) * (((k + 1 : ℕ) : ℚ_[p]) * ((4 * k + c : ℕ) : ℚ_[p])) =
      P k * ((2 * k + 1 : ℕ) : ℚ_[p]) ^ 2 := by
    intro k
    push_cast
    linear_combination hP k
  have hn : ∀ k : ℕ, ‖P (k + 1)‖ * (‖((k + 1 : ℕ) : ℚ_[p])‖ * ‖((4 * k + c : ℕ) : ℚ_[p])‖) =
      ‖P k‖ * ‖((2 * k + 1 : ℕ) : ℚ_[p])‖ ^ 2 := by
    intro k
    have h := congrArg norm (hP' k)
    simp only [norm_mul, norm_pow] at h
    exact h
  have F1 : ∀ k ≤ i0, ‖P k‖ = 1 := by
    intro k
    induction k with
    | zero => intro _; rw [h0, norm_one]
    | succ k ih =>
      intro hk
      have h := hn k
      rw [t3nm_unitN p (k + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * k + c) 0 (by omega) (by omega),
        t3nm_unitN p (2 * k + 1) 0 (by omega) (by omega), ih (by omega)] at h
      simpa using h
  have hi0m : i0 < m := by omega
  have F2 : ∀ d, i0 + 1 + d ≤ m → ‖P (i0 + 1 + d)‖ = p := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := hn i0
      rw [t3nm_unitN p (i0 + 1) 0 (by omega) (by omega), show 4 * i0 + c = p by omega, Padic.norm_p,
        t3nm_unitN p (2 * i0 + 1) 0 (by omega) (by omega), F1 i0 le_rfl] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [show i0 + 1 + 0 = i0 + 1 by omega]
      calc ‖P (i0 + 1)‖ = ‖P (i0 + 1)‖ * ((p : ℝ)⁻¹ * p) := by rw [hqp, mul_one]
        _ = (‖P (i0 + 1)‖ * (p : ℝ)⁻¹) * p := by ring
        _ = p := by rw [h, one_mul]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h := hn (i0 + 1 + d)
      rw [show i0 + 1 + (d + 1) = i0 + 1 + d + 1 by omega] at hd ⊢
      generalize hk : i0 + 1 + d = k at h ih' hd ⊢
      rw [t3nm_unitN p (k + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * k + c) 1 (by omega) (by omega),
        t3nm_unitN p (2 * k + 1) 0 (by omega) (by omega), ih'] at h
      simpa using h
  have F2' : ∀ k, i0 < k → k ≤ m → ‖P k‖ = p := by
    intro k hk1 hk2
    have := F2 (k - (i0 + 1)) (by omega)
    rwa [show i0 + 1 + (k - (i0 + 1)) = k by omega] at this
  have F3 : ∀ d, m + 1 + d < p → ‖P (m + 1 + d)‖ ≤ (p : ℝ)⁻¹ := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := hn m
      rw [t3nm_unitN p (m + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * m + c) 2 (by omega) (by omega),
        show 2 * m + 1 = p by omega, Padic.norm_p, F2' m hi0m le_rfl] at h
      simp only [one_mul, mul_one, one_pow] at h
      rw [show m + 1 + 0 = m + 1 by omega, h]
      exact le_of_eq (by
        rw [show (p : ℝ) * (p : ℝ)⁻¹ ^ 2 = ((p : ℝ)⁻¹ * p) * (p : ℝ)⁻¹ by ring, hqp, one_mul])
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h := hn (m + 1 + d)
      rw [show m + 1 + (d + 1) = m + 1 + d + 1 by omega] at hd ⊢
      generalize hk : m + 1 + d = k at h ih' hd ⊢
      rw [t3nm_unitN p (k + 1) 0 (by omega) (by omega),
        t3nm_unitN p (2 * k + 1) 1 (by omega) (by omega)] at h
      rcases lt_or_gt_of_ne (show 4 * k + c ≠ 3 * p by omega) with h3 | h3
      · rw [t3nm_unitN p (4 * k + c) 2 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h]; exact ih'
      · rw [t3nm_unitN p (4 * k + c) 3 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h]; exact ih'
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [norm_mul, Padic.norm_p, F1 k hk, mul_one]
  · intro k hk1 hk2
    rw [norm_mul, Padic.norm_p, F2' k hk1 hk2, hqp]
  · intro k hk1 hk2
    have := F3 (k - (m + 1)) (by omega)
    rw [show m + 1 + (k - (m + 1)) = k by omega] at this
    rw [norm_mul, Padic.norm_p, pow_two]
    exact mul_le_mul_of_nonneg_left this hq0.le
theorem t3nm_I (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (c i0 : ℕ) (hc : c = 3 ∨ c = 5)
    (hi0 : 3 * p = 4 * i0 + c) (P : ℕ → ℚ_[p]) (h0 : P 0 = 1)
    (hP : ∀ k : ℕ, P (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (c : ℚ_[p]))) = P k * (2 * k + 1) ^ 2) :
    (∀ l ≤ m, ‖P l‖ ≤ 1) ∧ (∀ l, m < l → l < p → ‖P l‖ ≤ (p : ℝ)⁻¹) ∧
    (∀ l, m < l → l ≤ i0 → ‖P l‖ ≤ (p : ℝ)⁻¹ ^ 2) := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  have hP' : ∀ k : ℕ, P (k + 1) * (((k + 1 : ℕ) : ℚ_[p]) * ((4 * k + c : ℕ) : ℚ_[p])) =
      P k * ((2 * k + 1 : ℕ) : ℚ_[p]) ^ 2 := by
    intro k
    push_cast
    linear_combination hP k
  have hn : ∀ k : ℕ, ‖P (k + 1)‖ * (‖((k + 1 : ℕ) : ℚ_[p])‖ * ‖((4 * k + c : ℕ) : ℚ_[p])‖) =
      ‖P k‖ * ‖((2 * k + 1 : ℕ) : ℚ_[p])‖ ^ 2 := by
    intro k
    have h := congrArg norm (hP' k)
    simp only [norm_mul, norm_pow] at h
    exact h
  have hodd : ∀ k : ℕ, ‖((2 * k + 1 : ℕ) : ℚ_[p])‖ ^ 2 ≤ 1 := by
    intro k
    have h1 : ‖((2 * k + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by
      have := Padic.norm_int_le_one (p := p) ((2 * k + 1 : ℕ) : ℤ)
      rwa [Int.cast_natCast] at this
    exact pow_le_one₀ (norm_nonneg _) h1
  have I1 : ∀ l ≤ m, ‖P l‖ ≤ 1 := by
    intro l
    induction l with
    | zero => intro _; simp [h0]
    | succ l ih =>
      intro hl
      have h := hn l
      rw [t3nm_unitN p (l + 1) 0 (by omega) (by omega)] at h
      rcases lt_or_gt_of_ne (show 4 * l + c ≠ p by omega) with h3 | h3
      · rw [t3nm_unitN p (4 * l + c) 0 (by omega) (by omega)] at h
        simp only [one_mul, mul_one] at h
        rw [h]
        exact mul_le_one₀ (ih (by omega)) (by positivity) (hodd l)
      · rw [t3nm_unitN p (4 * l + c) 1 (by omega) (by omega)] at h
        simp only [one_mul, mul_one] at h
        rw [h]
        exact mul_le_one₀ (ih (by omega)) (by positivity) (hodd l)
  have I2 : ∀ d, m + 1 + d < p →
      ‖P (m + 1 + d)‖ ≤ (if m + 1 + d ≤ i0 then (p : ℝ)⁻¹ ^ 2 else (p : ℝ)⁻¹) := by
    intro d
    induction d with
    | zero =>
      intro _
      have h := hn m
      rw [t3nm_unitN p (m + 1) 0 (by omega) (by omega), t3nm_unitN p (4 * m + c) 2 (by omega) (by omega),
        show 2 * m + 1 = p by omega, Padic.norm_p] at h
      simp only [one_mul, mul_one] at h
      rw [show m + 1 + 0 = m + 1 by omega, h]
      have h4 : ‖P m‖ * (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ ^ 2 :=
        mul_le_of_le_one_left (by positivity) (I1 m le_rfl)
      split_ifs
      · exact h4
      · exact le_trans h4 (by rw [pow_two]; exact mul_le_of_le_one_left hq0.le hq1.le)
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have h := hn (m + 1 + d)
      rw [show m + 1 + (d + 1) = m + 1 + d + 1 by omega] at hd ⊢
      generalize hk : m + 1 + d = k at h ih' hd ⊢
      rw [t3nm_unitN p (k + 1) 0 (by omega) (by omega),
        t3nm_unitN p (2 * k + 1) 1 (by omega) (by omega)] at h
      by_cases hA : k + 1 ≤ i0
      · rw [if_pos (show k ≤ i0 by omega)] at ih'
        rw [t3nm_unitN p (4 * k + c) 2 (by omega) (by omega)] at h
        simp only [one_mul, mul_one, one_pow] at h
        rw [h, if_pos hA]; exact ih'
      · rw [if_neg hA]
        by_cases hB : k = i0
        · rw [if_pos (show k ≤ i0 by omega)] at ih'
          rw [show 4 * k + c = 3 * p by omega, t3nm_n3p p hp7] at h
          simp only [one_mul, mul_one, one_pow] at h
          apply t3nm_divq p h
          rw [← pow_two]; exact ih'
        · rw [if_neg (show ¬ k ≤ i0 by omega)] at ih'
          rw [t3nm_unitN p (4 * k + c) 3 (by omega) (by omega)] at h
          simp only [one_mul, mul_one, one_pow] at h
          rw [h]; exact ih'
  refine ⟨I1, ?_, ?_⟩
  · intro l hl1 hl2
    have h := I2 (l - (m + 1)) (by omega)
    rw [show m + 1 + (l - (m + 1)) = l by omega] at h
    split_ifs at h with hc
    · exact le_trans h (by rw [pow_two]; exact mul_le_of_le_one_left hq0.le hq1.le)
    · exact h
  · intro l hl1 hl2
    have h := I2 (l - (m + 1)) (by omega)
    rw [show m + 1 + (l - (m + 1)) = l by omega, if_pos hl2] at h
    exact h
lemma t3nm_FI (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : p = 2 * m + 1) (i0 i1 : ℕ)
    (hsum : i0 + i1 + 1 = 2 * m) (X Y : ℕ → ℚ_[p])
    (hF1 : ∀ k ≤ i0, ‖(p : ℚ_[p]) * X k‖ ≤ (p : ℝ)⁻¹)
    (hF2 : ∀ k, i0 < k → k ≤ m → ‖(p : ℚ_[p]) * X k‖ = 1)
    (hF3 : ∀ k, m < k → k < p → ‖(p : ℚ_[p]) * X k‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hI1 : ∀ l ≤ m, ‖Y l‖ ≤ 1) (hI2 : ∀ l, m < l → l < p → ‖Y l‖ ≤ (p : ℝ)⁻¹)
    (hI3 : ∀ l, m < l → l ≤ i1 → ‖Y l‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ∀ k l : ℕ, k + l ≤ 2 * m → (m < k ∨ m < l) → ‖(p : ℚ_[p]) * X k * Y l‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  intro k l hkl hor
  rw [norm_mul]
  rcases hor with hk | hl
  · calc ‖(p : ℚ_[p]) * X k‖ * ‖Y l‖ ≤ (p : ℝ)⁻¹ ^ 2 * 1 :=
          mul_le_mul (hF3 k hk (by omega)) (hI1 l (by omega)) (norm_nonneg _) (by positivity)
      _ = (p : ℝ)⁻¹ ^ 2 := mul_one _
  · by_cases hk : k ≤ i0
    · calc ‖(p : ℚ_[p]) * X k‖ * ‖Y l‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
            mul_le_mul (hF1 k hk) (hI2 l hl (by omega)) (norm_nonneg _) hq0.le
        _ = (p : ℝ)⁻¹ ^ 2 := (pow_two _).symm
    · rw [hF2 k (by omega) (by omega), one_mul]
      exact hI3 l hl (by omega)
theorem t3nm_AB (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (A B : ℕ → ℚ_[p])
    (hA0 : A 0 = 1) (hA : ∀ k : ℕ, A (k + 1) * (((k : ℚ_[p]) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2)
    (hB0 : B 0 = 1) (hB : ∀ k : ℕ, B (k + 1) * (((k : ℚ_[p]) + 1) * (4 * k + 3)) = B k * (2 * k + 1) ^ 2) :
    ∀ k l : ℕ, k + l ≤ 2 * m → (m < k ∨ m < l) → ‖(p : ℚ_[p]) * A k * B l‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hA' : ∀ k : ℕ, A (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + ((5 : ℕ) : ℚ_[p]))) =
      A k * (2 * k + 1) ^ 2 := by
    intro k
    push_cast
    linear_combination hA k
  have hB' : ∀ k : ℕ, B (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + ((3 : ℕ) : ℚ_[p]))) =
      B k * (2 * k + 1) ^ 2 := by
    intro k
    push_cast
    linear_combination hB k
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain ⟨F1, F2, F3⟩ := t3nm_F p hp7 m hm 5 (t - 1) (Or.inr rfl) (by omega) A hA0 hA'
    obtain ⟨I1, I2, I3⟩ := t3nm_I p hp7 m hm 3 (3 * t) (Or.inl rfl) (by omega) B hB0 hB'
    exact t3nm_FI p m hm (t - 1) (3 * t) (by omega) A B F1 F2 F3 I1 I2 I3
  · obtain ⟨F1, F2, F3⟩ := t3nm_F p hp7 m hm 3 t (Or.inl rfl) (by omega) B hB0 hB'
    obtain ⟨I1, I2, I3⟩ := t3nm_I p hp7 m hm 5 (3 * t + 1) (Or.inr rfl) (by omega) A hA0 hA'
    intro k l hkl hor
    have := t3nm_FI p m hm t (3 * t + 1) (by omega) B A F1 F2 F3 I1 I2 I3 l k (by omega) hor.symm
    rwa [mul_assoc, mul_comm (B l), ← mul_assoc] at this
end OMA.A178
end
section
namespace OMA.A178
open Finset
lemma a178h_prod (R : Type*) [CommRing R] (x : R) (t : ℕ) :
    ∏ i ∈ range (2 * t + 1), (x + (t : R) - (i : R)) =
      x * ∏ s ∈ range t, (x ^ 2 - ((s : R) + 1) ^ 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e1 := Finset.prod_range_succ (fun i : ℕ => x + ((t + 1 : ℕ) : R) - (i : R)) (2 * t + 1 + 1)
    have e2 := Finset.prod_range_succ' (fun i : ℕ => x + ((t + 1 : ℕ) : R) - (i : R)) (2 * t + 1)
    have e3 := Finset.prod_range_succ (fun s : ℕ => x ^ 2 - ((s : R) + 1) ^ 2) t
    have hsh : ∏ i ∈ range (2 * t + 1), (x + ((t + 1 : ℕ) : R) - ((i + 1 : ℕ) : R)) =
        ∏ i ∈ range (2 * t + 1), (x + (t : R) - (i : R)) :=
      prod_congr rfl (fun i _ => by push_cast; ring)
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, e1, e2, hsh, ih, e3]
    push_cast
    ring
lemma a178h_cube (p k : ℕ) (hp : p.Prime) (hk : 2 * k < p) :
    (p : ℤ) ^ 3 ∣ (((4 * k + 1) * (4 * k).choose (2 * k) * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) - p := by
  have hfac : ((2 * k).factorial : ℤ) ^ 2 * (((4 * k + 1) * (4 * k).choose (2 * k) : ℕ) : ℤ) =
      ((4 * k + 1).factorial : ℤ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 4 * k by omega)
    rw [show 4 * k - 2 * k = 2 * k by omega] at h1
    rw [Nat.factorial_succ]
    rw [← h1]
    push_cast
    ring
  have hdesc : ((4 * k + 1).factorial : ℤ) * (((p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) =
      ∏ i ∈ range (4 * k + 1), (((p + 2 * k : ℕ) : ℤ) - (i : ℤ)) :=
    a178t_choose_mul_factorial_prod (R := ℤ) (by omega)
  have hprod := a178h_prod ℤ (p : ℤ) (2 * k)
  rw [show 2 * (2 * k) + 1 = 4 * k + 1 by ring] at hprod
  have hcast : ∏ i ∈ range (4 * k + 1), (((p + 2 * k : ℕ) : ℤ) - (i : ℤ)) =
      ∏ i ∈ range (4 * k + 1), ((p : ℤ) + ((2 * k : ℕ) : ℤ) - (i : ℤ)) := by
    apply prod_congr rfl; intro i _; push_cast; ring
  have hmod : (p : ℤ) ^ 2 ∣ ∏ t ∈ range (2 * k), ((p : ℤ) ^ 2 - ((t : ℤ) + 1) ^ 2) -
      ((2 * k).factorial : ℤ) ^ 2 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (∏ t ∈ range (2 * k), ((p : ℤ) ^ 2 - ((t : ℤ) + 1) ^ 2) - ((2 * k).factorial : ℤ) ^ 2) (p ^ 2)).mp
    push_cast at h
    apply h
    have h0 : ((p : ZMod (p ^ 2))) ^ 2 = 0 := a178t_p_sq_zero p
    have hf := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (Finset.prod_range_add_one_eq_factorial (2 * k))
    push_cast at hf
    simp only [h0, zero_sub]
    rw [prod_neg, card_range, (even_two_mul k).neg_one_pow, one_mul, prod_pow, hf, sub_self]
  obtain ⟨Y, hY⟩ := hmod
  have hkey : ((2 * k).factorial : ℤ) ^ 2 *
      ((((4 * k + 1) * (4 * k).choose (2 * k) * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) - p) =
      (p : ℤ) ^ 3 * Y := by
    have e1 : ((2 * k).factorial : ℤ) ^ 2 *
        (((4 * k + 1) * (4 * k).choose (2 * k) * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) =
        (p : ℤ) * ∏ t ∈ range (2 * k), ((p : ℤ) ^ 2 - ((t : ℤ) + 1) ^ 2) := by
      rw [← hprod, ← hcast, ← hdesc, ← hfac]
      push_cast
      ring
    rw [mul_sub, e1]
    linear_combination (p : ℤ) * hY
  have hcop : IsCoprime ((p : ℤ) ^ 3) (((2 * k).factorial : ℤ) ^ 2) := by
    have h := (hp.coprime_factorial_of_lt (show 2 * k < p from hk))
    have h' : Nat.Coprime (p ^ 3) ((2 * k).factorial ^ 2) := Nat.Coprime.pow 3 2 h
    have := Nat.isCoprime_iff_coprime.mpr h'
    push_cast at this
    exact this
  exact hcop.dvd_of_dvd_mul_left ⟨Y, hkey⟩
lemma a178h_UD (p : ℕ) [Fact p.Prime] (U : ℕ → ℚ_[p]) (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (j : ℕ) : U j * (((2 * (2 * j) + 1) * Nat.centralBinom (2 * j) : ℕ) : ℚ_[p]) =
      ((Nat.centralBinom j : ℕ) : ℚ_[p]) ^ 2 := by
  induction j with
  | zero => simp [hU0]
  | succ j ih =>
    have hc1 : ((j : ℚ_[p]) + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) =
        2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p]) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have e1 : (2 * (j : ℚ_[p]) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) =
        2 * (2 * (2 * (j : ℚ_[p])) + 1) * (Nat.centralBinom (2 * j) : ℚ_[p]) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (2 * j)
    have e2 : (2 * ((j : ℚ_[p]) + 1)) * (Nat.centralBinom (2 * (j + 1)) : ℚ_[p]) =
        2 * (2 * (2 * (j : ℚ_[p]) + 1) + 1) * (Nat.centralBinom (2 * j + 1) : ℚ_[p]) := by
      have := Nat.succ_mul_centralBinom_succ (2 * j + 1)
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at this
      exact_mod_cast this
    push_cast at ih ⊢
    have hK : ((j : ℚ_[p]) + 1) ^ 2 * (2 * j + 1) * (4 * j + 3) * (4 * j + 5) ≠ 0 := by
      have h : ((((j + 1) ^ 2 * (2 * j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ)) : ℚ_[p]) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by positivity)
      push_cast at h
      exact h
    refine mul_right_cancel₀ hK ?_
    have hd1 : ((j : ℚ_[p]) + 1) * (2 * j + 1) * ((2 * (2 * ((j : ℚ_[p]) + 1)) + 1) *
        (Nat.centralBinom (2 * (j + 1)) : ℚ_[p])) =
        2 * (4 * j + 3) * (4 * j + 5) * ((2 * (2 * (j : ℚ_[p])) + 1) *
        (Nat.centralBinom (2 * j) : ℚ_[p])) := by
      linear_combination ((2 * (j : ℚ_[p]) + 1) * (4 * j + 5) / 2) * e2 +
        ((4 * (j : ℚ_[p]) + 5) * (4 * j + 3)) * e1
    linear_combination ((j : ℚ_[p]) + 1) * (2 * j + 1) * ((2 * (2 * ((j : ℚ_[p]) + 1)) + 1) *
        (Nat.centralBinom (2 * (j + 1)) : ℚ_[p])) * hU j +
      U j * 2 * (2 * (j : ℚ_[p]) + 1) ^ 3 * hd1 +
      4 * (2 * (j : ℚ_[p]) + 1) ^ 3 * (4 * j + 3) * (4 * j + 5) * ih -
      (2 * (j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5) *
        (((j : ℚ_[p]) + 1) * (Nat.centralBinom (j + 1) : ℚ_[p]) +
          2 * (2 * j + 1) * (Nat.centralBinom j : ℚ_[p])) * hc1
theorem a178h_step1 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) (hm : p = 2 * m + 1) (U : ℕ → ℚ_[p])
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3)) :
    ‖(((∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ℤ) : ℚ_[p]) -
      ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨hq0, hq1, hqp⟩ := t3nm_q p
  obtain ⟨-, U2, -⟩ := t3nm_Ubd p hp7 m hm U hU0 hU
  have hT := a178t_transfer_int p m hpp hm
  have hC : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ 2 := by positivity
  have hsplit : (((∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ℤ) : ℚ_[p]) -
      ∑ j ∈ range (m + 1), (p : ℚ_[p]) * U j =
      ((((∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ℤ) -
        ((∑ k ∈ range (m + 1), ((2 * k).choose k) ^ 2 * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) : ℤ) : ℚ_[p]) +
      ∑ k ∈ range (m + 1), U k *
        (((((4 * k + 1) * (4 * k).choose (2 * k) * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) - p : ℤ) : ℚ_[p]) := by
    have hterm : ∀ k, U k *
        (((((4 * k + 1) * (4 * k).choose (2 * k) * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) - p : ℤ) : ℚ_[p]) =
        (((2 * k).choose k : ℕ) : ℚ_[p]) ^ 2 * (((p + 2 * k).choose (4 * k + 1) : ℕ) : ℚ_[p]) - (p : ℚ_[p]) * U k := by
      intro k
      have hD := a178h_UD p U hU0 hU k
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
        show 2 * (2 * k) = 4 * k by ring] at hD
      push_cast at hD ⊢
      linear_combination (((p + 2 * k).choose (4 * k + 1) : ℕ) : ℚ_[p]) * hD
    rw [sum_congr rfl (fun k _ => hterm k), sum_sub_distrib]
    push_cast
    ring
  rw [hsplit]
  refine le_trans (Padic.nonarchimedean _ _) (max_le (t3nm_zdvd p _ 2 hT) ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [norm_mul]
  calc ‖U k‖ * ‖(((((4 * k + 1) * (4 * k).choose (2 * k) * (p + 2 * k).choose (4 * k + 1) : ℕ) : ℤ) - p : ℤ) :
        ℚ_[p])‖ ≤ p * (p : ℝ)⁻¹ ^ 3 := by
        gcongr
        · exact U2 k (by omega)
        · exact t3nm_zdvd p _ 3 (a178h_cube p k hpp (by omega))
    _ = (p : ℝ)⁻¹ ^ 2 := by
        rw [show (p : ℝ) * (p : ℝ)⁻¹ ^ 3 = ((p : ℝ)⁻¹ * p) * (p : ℝ)⁻¹ ^ 2 by ring, hqp, one_mul]
end OMA.A178
end
section
namespace OMA.A178
open Finset
lemma t3ba_choose_succ {K : Type*} [Field K] (j i : ℕ) :
    ((j.choose (i + 1) : ℕ) : K) * ((i : K) + 1) = ((j.choose i : ℕ) : K) * ((j : K) - i) := by
  rcases le_or_gt i j with h | h
  · have h2 : ((j.choose (i + 1) * (i + 1) : ℕ) : K) = ((j.choose i * (j - i) : ℕ) : K) := by
      rw [Nat.choose_succ_right_eq]
    push_cast [Nat.cast_sub h] at h2
    exact h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp
lemma t3ba_prod_step {K : Type*} [Field K] (A B C : ℕ → K)
    (hA : ∀ k : ℕ, A (k + 1) * (((k : K) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2)
    (hC1 : ∀ l : ℕ, C l * (2 * (l : K) + 1) ^ 2 = B (l + 1))
    (hC2 : ∀ l : ℕ, C l * (((l : K) + 1) * (4 * l + 3)) = B l)
    (G : ℕ → ℕ → K)
    (hG : ∀ m k, G m k = A k * C (m + 1 - k) * (-(k : K) * (4 * (k : K) + 1)
      * (4 * (k : K) ^ 2 + 4 * (k : K) * (m : K) + 4 * (k : K) - 8 * (m : K) ^ 2 - 24 * (m : K) - 17)))
    (n k : ℕ) (hk : k ≤ n) :
    16 * ((n : K) + 1) ^ 3 * (A k * B (n - k))
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * (A k * B (n + 1 - k))
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * (A k * B (n + 1 + 1 - k))
      = G n (k + 1) - G n k := by
  obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
  rw [hG, hG]
  have e0 : k + t - k = t := by omega
  have e1 : k + t + 1 - k = t + 1 := by omega
  have e2 : k + t + 1 + 1 - k = t + 1 + 1 := by omega
  have e3 : k + t + 1 - (k + 1) = t := by omega
  simp only [e0, e1, e2, e3]
  have h1 := hA k
  have h2 := hC2 t
  have h3 := hC1 t
  have h4 := hC1 (t + 1)
  have h5 := hC2 (t + 1)
  push_cast at h4 h5 ⊢
  have hCC : C (t + 1) * (((t : K) + 1 + 1) * (4 * ((t : K) + 1) + 3)) = C t * (2 * (t : K) + 1) ^ 2 := by
    linear_combination h5 - h3
  linear_combination (-16*A k*((k:K) + (t:K) + 1)^3) * h2 + (8*A k*(2*(k:K) + 2*(t:K) + 3)*(2*(k:K)^2 + 4*(k:K)*(t:K) + 6*(k:K) + 2*(t:K)^2 + 6*(t:K) + 5)) * h3 + (-A k*((k:K) + (t:K) + 2)*(4*(k:K) + 4*(t:K) + 7)*(4*(k:K) + 4*(t:K) + 9)) * h4 + (-C t*(12*(k:K)*(t:K) + 8*(k:K) + 8*(t:K)^2 + 20*(t:K) + 9)) * h1 + (A k*(16*(k:K)^3 + 48*(k:K)^2*(t:K) + 68*(k:K)^2 + 48*(k:K)*(t:K)^2 + 156*(k:K)*(t:K) + 124*(k:K) + 16*(t:K)^3 + 84*(t:K)^2 + 144*(t:K) + 81)) * hCC
lemma t3ba_u_step {K : Type*} [Field K] [CharZero K] (U : ℕ → K)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : K) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (F : ℕ → ℕ → K) (hF : ∀ m j, F m j = U j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j))
    (H : ℕ → ℕ → K) (hH : ∀ m j, H m j = U j * 4 ^ j * ((j.choose (m + 2 - j) : ℕ) : K)
      * (-1) ^ (m + j) * (-(4 * (j : K) - 1) * (4 * (j : K) + 1) * ((m : K) + 2)))
    (n j : ℕ) (hj : j ≤ n) :
    16 * ((n : K) + 1) ^ 3 * F n j - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * F (n + 1) j
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * F (n + 1 + 1) j = H n (j + 1) - H n j := by
  obtain ⟨i, rfl⟩ : ∃ i, n = j + i := ⟨n - j, by omega⟩
  rw [hF, hF, hF, hH, hH]
  have e0 : j + i - j = i := by omega
  have e1 : j + i + 1 - j = i + 1 := by omega
  have e2 : j + i + 1 + 1 - j = i + 1 + 1 := by omega
  have e3 : j + i + 2 - (j + 1) = i + 1 := by omega
  simp only [e0, e1, e2, e3]
  rw [Nat.choose_succ_succ']
  have s1 : (-1 : K) ^ (j + i + j) = (-1) ^ i := by
    rw [show j + i + j = i + 2 * j by ring, pow_add, pow_mul]; simp
  have s2 : (-1 : K) ^ (j + i + (j + 1)) = -(-1) ^ i := by
    rw [show j + i + (j + 1) = i + 2 * j + 1 by ring, pow_succ, pow_add, pow_mul]; simp
  rw [s1, s2]
  have hy := t3ba_choose_succ (K := K) j i
  have hz := t3ba_choose_succ (K := K) j (i + 1)
  have hU' := hU j
  push_cast at hy hz hU' ⊢
  have hD : ((i : K) + 1) * ((i : K) + 1 + 1) ≠ 0 := by
    have : ((i + 1) * (i + 1 + 1) : ℕ) ≠ 0 := by positivity
    exact_mod_cast this
  apply mul_left_cancel₀ hD
  linear_combination (16*(4:K)^j*(-1:K)^i*U j*((i:K) + 1)*((i:K) + 2)*((i:K) + (j:K) + 2)*((i:K) + 2*(j:K) + 2)) * hz + (4*(4:K)^j*(-1:K)^i*((i:K) + 2)*(4*(i:K)^3*U j + 16*(i:K)^2*(j:K)*U j + 16*(i:K)^2*U j - 16*(i:K)*(j:K)^2*U (j + 1) + 28*(i:K)*(j:K)^2*U j - 32*(i:K)*(j:K)*U (j + 1) + 52*(i:K)*(j:K)*U j - 15*(i:K)*U (j + 1) + 24*(i:K)*U j - 16*(j:K)^3*U (j + 1) + 16*(j:K)^3*U j - 64*(j:K)^2*U (j + 1) + 52*(j:K)^2*U j - 79*(j:K)*U (j + 1) + 48*(j:K)*U j - 30*U (j + 1) + 14*U j)) * hy + (-4*(4:K)^j*(-1:K)^i*((j.choose i : ℕ) : K)*((i:K) + 2)*((i:K) + (j:K) + 2)) * hU'
lemma t3ba_L_rec {K : Type*} [Field K] [CharZero K] (U : ℕ → K)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : K) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (F : ℕ → ℕ → K) (hF : ∀ m j, F m j = U j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j))
    (n : ℕ) :
    16 * ((n : K) + 1) ^ 3 * (∑ j ∈ range (n + 1), F n j)
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * (∑ j ∈ range (n + 1 + 1), F (n + 1) j)
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * (∑ j ∈ range (n + 1 + 1 + 1), F (n + 1 + 1) j)
      = 0 := by
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℕ → K, ∀ m j, H m j = U j * 4 ^ j * ((j.choose (m + 2 - j) : ℕ) : K)
      * (-1) ^ (m + j) * (-(4 * (j : K) - 1) * (4 * (j : K) + 1) * ((m : K) + 2)) :=
    ⟨_, fun _ _ => rfl⟩
  have key : ∑ j ∈ range (n + 1), (16 * ((n : K) + 1) ^ 3 * F n j
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * F (n + 1) j
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * F (n + 1 + 1) j) = H n (n + 1) - H n 0 := by
    rw [← Finset.sum_range_sub (H n)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    exact t3ba_u_step U hU F hF H hH n j (by simp at hj; omega)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at key
  have e1 : ∑ j ∈ range (n + 1 + 1), F (n + 1) j
      = ∑ j ∈ range (n + 1), F (n + 1) j + F (n + 1) (n + 1) := Finset.sum_range_succ _ _
  have e2 : ∑ j ∈ range (n + 1 + 1 + 1), F (n + 1 + 1) j
      = ∑ j ∈ range (n + 1), F (n + 1 + 1) j + F (n + 1 + 1) (n + 1) + F (n + 1 + 1) (n + 1 + 1) := by
    rw [Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ _ (n + 1)]
  have b1 : F (n + 1) (n + 1) = U (n + 1) * 4 ^ (n + 1) := by rw [hF]; simp
  have b2 : F (n + 1 + 1) (n + 1) = -(((n : K) + 1) * (U (n + 1) * 4 ^ (n + 1))) := by
    rw [hF, show n + 1 + 1 - (n + 1) = 1 by omega, Nat.choose_one_right]; push_cast; ring
  have b3 : F (n + 1 + 1) (n + 1 + 1) = U (n + 1 + 1) * 4 ^ (n + 1 + 1) := by rw [hF]; simp
  have h0 : H n 0 = 0 := by rw [hH, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h1 : H n (n + 1) = U (n + 1) * 4 ^ (n + 1) * ((n : K) + 1) * (4 * n + 3) * (4 * n + 5)
      * ((n : K) + 2) := by
    have s : (-1 : K) ^ (n + (n + 1)) = -1 := by
      rw [show n + (n + 1) = 2 * n + 1 by ring, pow_succ, pow_mul]; simp
    rw [hH, show n + 2 - (n + 1) = 1 by omega, Nat.choose_one_right, s]
    push_cast
    ring
  have hU' := hU (n + 1)
  push_cast at hU'
  rw [e1, e2, b1, b2, b3]
  rw [h0, h1] at key
  linear_combination key + 4 ^ (n + 1 + 1) * hU'
lemma t3ba_R_rec {K : Type*} [Field K] [CharZero K] (A B : ℕ → K)
    (hA : ∀ k : ℕ, A (k + 1) * (((k : K) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2)
    (hB : ∀ k : ℕ, B (k + 1) * (((k : K) + 1) * (4 * k + 3)) = B k * (2 * k + 1) ^ 2)
    (P : ℕ → ℕ → K) (hP : ∀ m k, P m k = A k * B (m - k))
    (n : ℕ) :
    16 * ((n : K) + 1) ^ 3 * (∑ k ∈ range (n + 1), P n k)
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * (∑ k ∈ range (n + 1 + 1), P (n + 1) k)
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * (∑ k ∈ range (n + 1 + 1 + 1), P (n + 1 + 1) k)
      = 0 := by
  have hl : ∀ l : ℕ, (2 * (l : K) + 1) ≠ 0 := fun l => by
    exact_mod_cast (show 2 * l + 1 ≠ 0 by omega)
  obtain ⟨C, hC⟩ : ∃ C : ℕ → K, ∀ l, C l = B (l + 1) / (2 * (l : K) + 1) ^ 2 := ⟨_, fun _ => rfl⟩
  have hC1 : ∀ l : ℕ, C l * (2 * (l : K) + 1) ^ 2 = B (l + 1) := fun l => by
    rw [hC]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (hl l))
  have hC2 : ∀ l : ℕ, C l * (((l : K) + 1) * (4 * l + 3)) = B l := fun l => by
    apply mul_right_cancel₀ (pow_ne_zero 2 (hl l))
    linear_combination (((l : K) + 1) * (4 * l + 3)) * hC1 l + hB l
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → K, ∀ m k, G m k = A k * C (m + 1 - k) * (-(k : K) * (4 * (k : K) + 1)
      * (4 * (k : K) ^ 2 + 4 * (k : K) * (m : K) + 4 * (k : K) - 8 * (m : K) ^ 2 - 24 * (m : K) - 17)) :=
    ⟨_, fun _ _ => rfl⟩
  have key : ∑ k ∈ range (n + 1), (16 * ((n : K) + 1) ^ 3 * P n k
      - 8 * (2 * (n : K) + 3) * (2 * (n : K) ^ 2 + 6 * n + 5) * P (n + 1) k
      + ((n : K) + 2) * (4 * n + 7) * (4 * n + 9) * P (n + 1 + 1) k) = G n (n + 1) - G n 0 := by
    rw [← Finset.sum_range_sub (G n)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hP, hP, hP]
    exact t3ba_prod_step A B C hA hC1 hC2 G hG n k (by simp at hk; omega)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at key
  have e1 : ∑ k ∈ range (n + 1 + 1), P (n + 1) k
      = ∑ k ∈ range (n + 1), P (n + 1) k + P (n + 1) (n + 1) := Finset.sum_range_succ _ _
  have e2 : ∑ k ∈ range (n + 1 + 1 + 1), P (n + 1 + 1) k
      = ∑ k ∈ range (n + 1), P (n + 1 + 1) k + P (n + 1 + 1) (n + 1) + P (n + 1 + 1) (n + 1 + 1) := by
    rw [Finset.sum_range_succ _ (n + 1 + 1), Finset.sum_range_succ _ (n + 1)]
  have b1 : P (n + 1) (n + 1) = A (n + 1) * B 0 := by rw [hP]; simp
  have b2 : P (n + 1 + 1) (n + 1) = A (n + 1) * B 1 := by
    rw [hP, show n + 1 + 1 - (n + 1) = 1 by omega]
  have b3 : P (n + 1 + 1) (n + 1 + 1) = A (n + 1 + 1) * B 0 := by rw [hP]; simp
  have h0 : G n 0 = 0 := by rw [hG]; simp
  have h1 : G n (n + 1) = A (n + 1) * C 0 * (((n : K) + 1) * (4 * n + 5) * (8 * n + 9)) := by
    rw [hG, show n + 1 - (n + 1) = 0 by omega]
    push_cast
    ring
  have hC0 : C 0 = B 1 := by
    have h := hC1 0
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one] at h
    linear_combination h
  have hA' := hA (n + 1)
  push_cast at hA'
  have hB1 : B 1 * 3 = B 0 := by
    have h := hB 0
    simp only [Nat.cast_zero, zero_add, mul_zero] at h
    linear_combination h
  rw [e1, e2, b1, b2, b3]
  rw [h0, h1] at key
  linear_combination key + (4 * (n : K) + 7) * B 0 * hA'
    + A (n + 1) * (16 * (n : K) ^ 3 + 68 * (n : K) ^ 2 + 104 * (n : K) + 57) * hB1
    + A (n + 1) * (((n : K) + 1) * (4 * n + 5) * (8 * n + 9)) * hC0
theorem t3ba_bailey {K : Type*} [Field K] [CharZero K] (U A B : ℕ → K)
    (hU0 : U 0 = 1)
    (hU : ∀ j : ℕ, U (j + 1) * (((j : K) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3))
    (hA0 : A 0 = 1) (hA : ∀ k : ℕ, A (k + 1) * (((k : K) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2)
    (hB0 : B 0 = 1) (hB : ∀ k : ℕ, B (k + 1) * (((k : K) + 1) * (4 * k + 3)) = B k * (2 * k + 1) ^ 2)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), U j * 4 ^ j * ((j.choose (n - j) : ℕ) : K) * (-1) ^ (n - j) =
      ∑ k ∈ Finset.range (n + 1), A k * B (n - k) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → K, ∀ m j,
      F m j = U j * 4 ^ j * ((j.choose (m - j) : ℕ) : K) * (-1) ^ (m - j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → K, ∀ m k, P m k = A k * B (m - k) := ⟨_, fun _ _ => rfl⟩
  have hL : ∑ j ∈ Finset.range (n + 1), U j * 4 ^ j * ((j.choose (n - j) : ℕ) : K) * (-1) ^ (n - j)
      = ∑ j ∈ range (n + 1), F n j := by simp only [hF]
  have hR : ∑ k ∈ Finset.range (n + 1), A k * B (n - k) = ∑ k ∈ range (n + 1), P n k := by
    simp only [hP]
  rw [hL, hR]
  have u1 : U 1 = 2 / 15 := by
    have h := hU 0
    simp only [Nat.cast_zero, zero_add, mul_zero, hU0] at h
    linear_combination h / 15
  have a1 : A 1 = 1 / 5 := by
    have h := hA 0
    simp only [Nat.cast_zero, zero_add, mul_zero, hA0] at h
    linear_combination h / 5
  have b1 : B 1 = 1 / 3 := by
    have h := hB 0
    simp only [Nat.cast_zero, zero_add, mul_zero, hB0] at h
    linear_combination h / 3
  have main : ∀ m, (∑ j ∈ range (m + 1), F m j = ∑ k ∈ range (m + 1), P m k) ∧
      (∑ j ∈ range (m + 1 + 1), F (m + 1) j = ∑ k ∈ range (m + 1 + 1), P (m + 1) k) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [hF, hP, hU0, hA0, hB0]
      · simp [Finset.sum_range_succ, hF, hP, hU0, hA0, hB0, u1, a1, b1]
        norm_num
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := t3ba_L_rec U hU F hF m
      have h2 := t3ba_R_rec A B hA hB P hP m
      rw [ih.1, ih.2] at h1
      have ha : ((m : K) + 2) * (4 * m + 7) * (4 * m + 9) ≠ 0 := by
        have : ((m + 2) * (4 * m + 7) * (4 * m + 9) : ℕ) ≠ 0 := by positivity
        exact_mod_cast this
      apply mul_left_cancel₀ ha
      linear_combination h1 - h2
  exact (main n).1
end OMA.A178
end
section
namespace OMA.A178
open Finset
open Polynomial
lemma t3ch_coeff_one_sub_X_pow {R : Type*} [CommRing R] (j i : ℕ) :
    (((1 : R[X]) - X) ^ j).coeff i = (-1) ^ i * (j.choose i : R) := by
  have h1 : (1 : R[X]) - X = C (-1) * (X + C (-1)) := by
    simp only [map_neg, map_one]; ring
  rw [h1, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_gt i j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add]
    have hd : ((-1 : R) ^ d) * ((-1) ^ d) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((-1 : R) ^ i * ((i + d).choose i : R)) * hd
  · rw [Nat.choose_eq_zero_of_lt h]; simp
lemma t3ch_coeffQ {R : Type*} [CommRing R] (j n : ℕ) :
    (((X : R[X]) * (1 - X)) ^ j).coeff n =
      if j ≤ n then (-1) ^ (n - j) * (j.choose (n - j) : R) else 0 := by
  rw [mul_pow, coeff_X_pow_mul', t3ch_coeff_one_sub_X_pow]
lemma t3ch_coeff_trunc {R : Type*} [CommRing R] (f : ℕ → R) (m n : ℕ) :
    (∑ k ∈ range (m + 1), monomial k (f k)).coeff n = if n ≤ m then f n else 0 := by
  simp [finsetSum_coeff, coeff_monomial]
lemma t3ch_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h
lemma t3ch_int_term {p : ℕ} [Fact p.Prime] (j n : ℕ) :
    ‖(4 : ℚ_[p]) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p]))‖ ≤ 1 := by
  have h : (4 : ℚ_[p]) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p])) =
      (((4 : ℤ) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℤ)) : ℤ) : ℚ_[p]) := by
    push_cast; ring
  rw [h]
  exact Padic.norm_int_le_one _
lemma t3ch_coeffD (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : p = 2 * m + 1)
    (U A B : ℕ → ℚ_[p])
    (hUbig : ∀ j, m < j → j < p → ‖(p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hAB : ∀ k l : ℕ, k + l ≤ 2 * m → (m < k ∨ m < l) →
      ‖(p : ℚ_[p]) * A k * B l‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hbailey : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1),
      U j * 4 ^ j * ((j.choose (n - j) : ℕ) : ℚ_[p]) * (-1) ^ (n - j) =
      ∑ k ∈ Finset.range (n + 1), A k * B (n - k)) (n : ℕ) :
    ‖((∑ j ∈ range p, C ((p : ℚ_[p]) * U j * 4 ^ j) * ((X : ℚ_[p][X]) * (1 - X)) ^ j) -
      (∑ k ∈ range (m + 1), monomial k ((p : ℚ_[p]) * A k)) *
      (∑ l ∈ range (m + 1), monomial l (B l))).coeff n‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hC : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ 2 := by positivity
  have hA : ∀ k, (∑ k ∈ range (m + 1), monomial k ((p : ℚ_[p]) * A k)).coeff k =
      if k ≤ m then (p : ℚ_[p]) * A k else 0 := fun k => t3ch_coeff_trunc _ m k
  have hB : ∀ l, (∑ l ∈ range (m + 1), monomial l (B l)).coeff l =
      if l ≤ m then B l else 0 := fun l => t3ch_coeff_trunc _ m l
  rw [coeff_sub, coeff_mul]
  simp only [hA, hB]
  simp only [finsetSum_coeff, coeff_C_mul, t3ch_coeffQ]
  rcases lt_or_ge n p with hn | hn
  · have h1 : ∑ j ∈ range p, (p : ℚ_[p]) * U j * 4 ^ j *
        (if j ≤ n then (-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p]) else 0)
        = ∑ x ∈ antidiagonal n, (p : ℚ_[p]) * A x.1 * B x.2 := by
      have hf : (range p).filter (fun j => j ≤ n) = range (n + 1) := by
        ext j; simp only [mem_filter, mem_range]; omega
      simp only [mul_ite, mul_zero]
      rw [← sum_filter, hf, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have h2 := congrArg (fun t => (p : ℚ_[p]) * t) (hbailey n)
      simp only [mul_sum] at h2
      rw [Nat.succ_eq_add_one]
      refine Eq.trans ?_ (h2.trans ?_)
      · refine sum_congr rfl fun j _ => ?_
        ring
      · refine sum_congr rfl fun j _ => ?_
        ring
    rw [h1, ← sum_sub_distrib]
    refine t3ch_sum_le _ _ hC fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : x.1 ≤ m
    · by_cases h2 : x.2 ≤ m
      · simp [h1, h2]
      · simp only [h1, h2, if_true, if_false, mul_zero, sub_zero]
        exact hAB x.1 x.2 (by omega) (by omega)
    · simp only [h1, if_false, zero_mul, sub_zero]
      exact hAB x.1 x.2 (by omega) (by omega)
  · have h0 : ∑ x ∈ antidiagonal n, (if x.1 ≤ m then (p : ℚ_[p]) * A x.1 else 0) *
        (if x.2 ≤ m then B x.2 else 0) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : x.1 ≤ m
      · have h2 : ¬ x.2 ≤ m := by omega
        simp [h2]
      · simp [h1]
    rw [h0, sub_zero]
    refine t3ch_sum_le _ _ hC fun j hj => ?_
    rw [mem_range] at hj
    by_cases hjn : j ≤ n
    · rw [if_pos hjn]
      by_cases hjm : m < j
      · have he : (p : ℚ_[p]) * U j * 4 ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p])) =
            ((p : ℚ_[p]) * U j) * ((4 : ℚ_[p]) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p]))) := by
          ring
        rw [he, norm_mul]
        calc ‖(p : ℚ_[p]) * U j‖ * ‖(4 : ℚ_[p]) ^ j * ((-1) ^ (n - j) * (j.choose (n - j) : ℚ_[p]))‖
            ≤ (p : ℝ)⁻¹ ^ 2 * 1 :=
              mul_le_mul (hUbig j hjm hj) (t3ch_int_term j n) (norm_nonneg _) hC
          _ = (p : ℝ)⁻¹ ^ 2 := mul_one _
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · rw [if_neg hjn]
      simp
end OMA.A178
end
section
namespace OMA.A178
open Finset Polynomial
lemma a178c_half_norm (p : ℕ) [Fact p.Prime] (hp : 2 < p) : ‖(2 : ℚ_[p])⁻¹‖ = 1 := by
  rw [norm_inv]
  have h2 : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rw [show (2 : ℚ_[p]) = ((2 : ℕ) : ℚ_[p]) by norm_num, h2, inv_one]
lemma a178c_eval_le (p : ℕ) [Fact p.Prime] (D : ℚ_[p][X]) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ n, ‖D.coeff n‖ ≤ C) : ‖D.eval x‖ ≤ C := by
  rw [eval_eq_sum_range]
  refine t3ch_sum_le _ _ hC fun n _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖D.coeff n‖ * ‖x‖ ^ n ≤ C * 1 :=
        mul_le_mul (hD n) (pow_le_one₀ (norm_nonneg _) hx) (by positivity) hC
    _ = C := mul_one C
theorem a178c_chain (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : p = 2 * m + 1) (Sq : ℚ_[p])
    (U A B : ℕ → ℚ_[p])
    (hstep1 : ‖Sq - ∑ j ∈ Finset.range (m + 1), (p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hUbig : ∀ j, m < j → j < p → ‖(p : ℚ_[p]) * U j‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hAB : ∀ k l : ℕ, k + l ≤ 2 * m → (m < k ∨ m < l) → ‖(p : ℚ_[p]) * A k * B l‖ ≤ (p : ℝ)⁻¹ ^ 2)
    (hbailey : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), U j * 4 ^ j * ((j.choose (n - j) : ℕ) : ℚ_[p]) * (-1) ^ (n - j) =
      ∑ k ∈ Finset.range (n + 1), A k * B (n - k)) :
    ‖Sq - (∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * A k * (2 : ℚ_[p])⁻¹ ^ k) *
      (∑ l ∈ Finset.range (m + 1), B l * (2 : ℚ_[p])⁻¹ ^ l)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hpp : p.Prime := Fact.out
  have hp2 : 2 < p := by have := hpp.two_le; omega
  have hC : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ 2 := by positivity
  have h2 : (2 : ℚ_[p]) ≠ 0 := by
    intro h
    have := a178c_half_norm p hp2
    rw [h, inv_zero, norm_zero] at this
    exact zero_ne_one this
  set x : ℚ_[p] := (2 : ℚ_[p])⁻¹ with hx
  have hx2 : 2 * x = 1 := by rw [hx]; exact mul_inv_cancel₀ h2
  have hxQ : 4 * (x * (1 - x)) = 1 := by linear_combination (1 - 2 * x) * hx2
  have hevA : eval x (∑ k ∈ range (m + 1), monomial k ((p : ℚ_[p]) * A k)) =
      ∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * A k * x ^ k := by
    rw [eval_finset_sum]
    exact sum_congr rfl fun k _ => by rw [eval_monomial]
  have hevB : eval x (∑ l ∈ range (m + 1), monomial l (B l)) =
      ∑ l ∈ Finset.range (m + 1), B l * x ^ l := by
    rw [eval_finset_sum]
    exact sum_congr rfl fun k _ => by rw [eval_monomial]
  have hevU : eval x (∑ j ∈ range p, C ((p : ℚ_[p]) * U j * 4 ^ j) * ((X : ℚ_[p][X]) * (1 - X)) ^ j) =
      ∑ j ∈ range p, (p : ℚ_[p]) * U j := by
    rw [eval_finset_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    have h4 : (4 : ℚ_[p]) ^ j * (x * (1 - x)) ^ j = 1 := by rw [← mul_pow, hxQ, one_pow]
    linear_combination ((p : ℚ_[p]) * U j) * h4
  have hdecomp : Sq - (∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * A k * x ^ k) *
      (∑ l ∈ Finset.range (m + 1), B l * x ^ l) =
      (Sq - ∑ j ∈ range p, (p : ℚ_[p]) * U j) +
      eval x ((∑ j ∈ range p, C ((p : ℚ_[p]) * U j * 4 ^ j) * ((X : ℚ_[p][X]) * (1 - X)) ^ j) -
        (∑ k ∈ range (m + 1), monomial k ((p : ℚ_[p]) * A k)) *
        (∑ l ∈ range (m + 1), monomial l (B l))) := by
    rw [eval_sub, eval_mul, hevU, hevA, hevB]
    ring
  rw [hdecomp]
  refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
  · rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ p by omega), ← sub_sub, sub_eq_add_neg]
    refine le_trans (Padic.nonarchimedean _ _) (max_le hstep1 ?_)
    rw [norm_neg]
    refine t3ch_sum_le _ _ hC fun j hj => ?_
    rw [mem_Ico] at hj
    exact hUbig j (by omega) hj.2
  · exact a178c_eval_le p _ x (le_of_eq (by rw [hx, a178c_half_norm p hp2])) hC
      (t3ch_coeffD p m hm U A B hUbig hAB hbailey)
end OMA.A178
end
section
namespace OMA.A178
open Finset
open Polynomial in
lemma t3es_coeffM {F : Type*} [Field F] (α γ : F) (y : F[X]) (N : ℕ) :
    (X * (1 - X) * derivative (derivative y) + (-C γ - (1 - 2 * C α) * X) * derivative y -
        C α ^ 2 * y).coeff N =
      ((N : F) + 1) * ((N : F) - γ) * y.coeff (N + 1) - ((N : F) - α) ^ 2 * y.coeff N := by
  have e1 : X * (1 - X) * derivative (derivative y) + (-C γ - (1 - 2 * C α) * X) * derivative y -
        C α ^ 2 * y = X * derivative (derivative y) - X * (X * derivative (derivative y)) -
        C γ * derivative y - C (1 - 2 * α) * (X * derivative y) - C (α ^ 2) * y := by
    simp only [map_sub, map_one, map_mul, map_pow, map_ofNat]
    ring
  rw [e1]
  rcases N with _ | _ | N <;>
    simp only [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
      coeff_derivative] <;>
    push_cast <;> ring
open Polynomial in
lemma t3es_transform {F : Type*} [Field F] (e : ℕ) (α α' γ : F[X])
    (he : (e : F[X]) = 2 * α - γ) (hα' : α' = γ - α) (w : F[X]) :
    (1 - X) ^ 2 * (X * (1 - X) * derivative (derivative ((1 - X) ^ e * w)) +
        (-γ - (1 - 2 * α) * X) * derivative ((1 - X) ^ e * w) - α ^ 2 * ((1 - X) ^ e * w)) =
      (1 - X) ^ (e + 2) * (X * (1 - X) * derivative (derivative w) +
        (-γ - (1 - 2 * α') * X) * derivative w - α' ^ 2 * w) := by
  have hDu : derivative (1 - X : F[X]) = -1 := by simp
  have h1 : (1 - X) * derivative ((1 - X : F[X]) ^ e) = -(e : F[X]) * (1 - X) ^ e := by
    rw [derivative_pow, hDu]
    rcases e with _ | e
    · simp
    · simp only [Nat.add_sub_cancel, map_natCast]
      push_cast
      ring
  have h2 : (1 - X) ^ 2 * derivative (derivative ((1 - X : F[X]) ^ e)) =
      (e : F[X]) * ((e : F[X]) - 1) * (1 - X) ^ e := by
    have h3 := congrArg derivative h1
    rw [derivative_mul, hDu, derivative_mul, derivative_neg, derivative_natCast] at h3
    linear_combination (1 - X) * h3 + (1 - (e : F[X])) * h1
  simp only [derivative_mul, derivative_add]
  subst hα'
  rw [pow_add]
  linear_combination (X * (1 - X) * w) * h2 +
    (2 * X * (1 - X) ^ 2 * derivative w + (-γ - (1 - 2 * α) * X) * (1 - X) * w) * h1 +
    ((1 - X) ^ e * w * (1 - X) * ((e : F[X]) * X + γ * (1 - X)) -
      2 * X * (1 - X) ^ 2 * (1 - X) ^ e * derivative w) * he
open Polynomial in
theorem t3es_euler {F : Type*} [Field F] (n e : ℕ)
    (hF : ∀ i : ℕ, 0 < i → i ≤ 2 * n + e → (i : F) ≠ 0)
    (β π : ℕ → F) (hβ0 : β 0 = 1)
    (hβ : ∀ l : ℕ, β (l + 1) * (((l : F) + 1) * ((l : F) - ((2 * n + e : ℕ) : F))) =
      β l * ((l : F) - ((n + e : ℕ) : F)) ^ 2)
    (hπ0 : π 0 = 1)
    (hπ : ∀ j : ℕ, π (j + 1) * (((j : F) + 1) * ((j : F) - ((2 * n + e : ℕ) : F))) =
      π j * ((j : F) - (n : F)) ^ 2) :
    ∑ l ∈ Finset.range (n + e + 1), Polynomial.C (β l) * Polynomial.X ^ l =
      (1 - Polynomial.X) ^ e * ∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j := by
  have hsumc : ∀ (f : ℕ → F) (M N : ℕ),
      (∑ l ∈ Finset.range M, C (f l) * X ^ l).coeff N = if N < M then f N else 0 := by
    intro f M N
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  generalize hW : (∑ j ∈ Finset.range (n + 1), C (π j) * X ^ j) = W
  have hWc : ∀ N, W.coeff N = if N < n + 1 then π N else 0 := by
    intro N
    rw [← hW, hsumc]
  have hMW : X * (1 - X) * derivative (derivative W) +
      (-C ((2 * n + e : ℕ) : F) - (1 - 2 * C (n : F)) * X) * derivative W -
      C (n : F) ^ 2 * W = 0 := by
    ext N
    rw [t3es_coeffM, coeff_zero, hWc, hWc]
    rcases lt_trichotomy N n with h | h | h
    · rw [if_pos (by omega), if_pos (by omega)]
      linear_combination hπ N
    · subst h
      rw [if_neg (by omega), if_pos (by omega)]
      ring
    · rw [if_neg (by omega), if_neg (by omega)]
      ring
  have hMQ : X * (1 - X) * derivative (derivative ((1 - X) ^ e * W)) +
      (-C ((2 * n + e : ℕ) : F) - (1 - 2 * C ((n + e : ℕ) : F)) * X) *
        derivative ((1 - X) ^ e * W) -
      C ((n + e : ℕ) : F) ^ 2 * ((1 - X) ^ e * W) = 0 := by
    have ht := t3es_transform e (C ((n + e : ℕ) : F)) (C (n : F)) (C ((2 * n + e : ℕ) : F))
      (by rw [← map_natCast C e, show (2 : F[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul,
        ← map_sub]; congr 1; push_cast; ring)
      (by rw [← map_sub]; congr 1; push_cast; ring) W
    rw [hMW, mul_zero] at ht
    have hne : (1 - X : F[X]) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      intro h
      have := congrArg (fun p : F[X] => p.coeff 0) h
      simp at this
    exact (mul_eq_zero.mp ht).resolve_left hne
  have hrec : ∀ N : ℕ, ((N : F) + 1) * ((N : F) - ((2 * n + e : ℕ) : F)) *
      ((1 - X) ^ e * W).coeff (N + 1) =
      ((N : F) - ((n + e : ℕ) : F)) ^ 2 * ((1 - X) ^ e * W).coeff N := by
    intro N
    have h := congrArg (fun p : F[X] => p.coeff N) hMQ
    simp only [t3es_coeffM, coeff_zero] at h
    linear_combination h
  have hQ0 : ((1 - X) ^ e * W).coeff 0 = 1 := by
    rw [mul_coeff_zero, coeff_zero_eq_eval_zero ((1 - X) ^ e), hWc]
    simp [hπ0]
  have hQβ : ∀ N, N ≤ n + e → ((1 - X) ^ e * W).coeff N = β N := by
    intro N
    induction N with
    | zero => intro _; rw [hQ0, hβ0]
    | succ N ih =>
      intro hN
      have h1 := hrec N
      have h2 := hβ N
      rw [ih (by omega)] at h1
      have hN1 : (N : F) + 1 ≠ 0 := by
        have := hF (N + 1) (by omega) (by omega)
        push_cast at this
        exact this
      have hN2 : (N : F) - ((2 * n + e : ℕ) : F) ≠ 0 := by
        have := hF (2 * n + e - N) (by omega) (by omega)
        rw [Nat.cast_sub (by omega)] at this
        intro h
        apply this
        linear_combination -h
      apply mul_left_cancel₀ (mul_ne_zero hN1 hN2)
      linear_combination h1 - h2
  have hdeg : ((1 - X : F[X]) ^ e * W).natDegree ≤ n + e := by
    have h1 : (1 - X : F[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have h2 : W.natDegree ≤ n := by
      rw [← hW]
      apply natDegree_sum_le_of_forall_le
      intro j hj
      rw [Finset.mem_range] at hj
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    calc ((1 - X : F[X]) ^ e * W).natDegree ≤ ((1 - X : F[X]) ^ e).natDegree + W.natDegree :=
          natDegree_mul_le
      _ ≤ e * 1 + n := add_le_add (natDegree_pow_le_of_le e h1) h2
      _ = n + e := by ring
  ext N
  rw [hsumc]
  by_cases hN : N ≤ n + e
  · rw [if_pos (by omega), hQβ N hN]
  · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
end OMA.A178
end
section
namespace OMA.A178
open Finset
theorem a178f_factor (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (n e c : ℕ)
    (hcase : (p = 4 * n + 1 ∧ e = n ∧ c = 5) ∨ (p = 4 * n + 3 ∧ e = n + 1 ∧ c = 3))
    (heuler : ∀ (n e : ℕ), (∀ i : ℕ, 0 < i → i ≤ 2 * n + e → (i : ZMod p) ≠ 0) →
      ∀ (β π : ℕ → ZMod p), β 0 = 1 →
      (∀ l : ℕ, β (l + 1) * (((l : ZMod p) + 1) * ((l : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
        β l * ((l : ZMod p) - ((n + e : ℕ) : ZMod p)) ^ 2) →
      π 0 = 1 →
      (∀ j : ℕ, π (j + 1) * (((j : ZMod p) + 1) * ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
        π j * ((j : ZMod p) - (n : ZMod p)) ^ 2) →
      ∑ l ∈ Finset.range (n + e + 1), Polynomial.C (β l) * Polynomial.X ^ l =
        (1 - Polynomial.X) ^ e * ∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j)
    (a b : ℕ → ZMod p)
    (ha : ∀ k, k < n + e → a (k + 1) * (((k : ZMod p) + 1) * (4 * (k : ZMod p) + (c : ZMod p))) = a k * (2 * k + 1) ^ 2)
    (hz : ∀ k, k < e → a k = 0) (hne : a e ≠ 0)
    (hb0 : b 0 = 1)
    (hb : ∀ l, l < n + e → b (l + 1) * (((l : ZMod p) + 1) * (4 * (l : ZMod p) + ((8 - c : ℕ) : ZMod p))) = b l * (2 * l + 1) ^ 2) :
    ∃ π : ℕ → ZMod p, π 0 = 1 ∧
      (∀ j : ℕ, π (j + 1) * (((j : ZMod p) + 1) * ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
        π j * ((j : ZMod p) - (n : ZMod p)) ^ 2) ∧
      ∑ k ∈ Finset.range (n + e + 1), Polynomial.C (a k) * Polynomial.X ^ k =
        Polynomial.C (a e) * Polynomial.X ^ e *
          ∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j ∧
      ∑ l ∈ Finset.range (n + e + 1), Polynomial.C (b l) * Polynomial.X ^ l = (1 - Polynomial.X) ^ e *
          ∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  obtain ⟨F1, F2, F3, G1, G2, hlt⟩ :
      (∀ j : ℕ, ((e + j : ℕ) : ZMod p) + 1 = (j : ZMod p) - ((2 * n + e : ℕ) : ZMod p)) ∧
      (∀ j : ℕ, 4 * ((e + j : ℕ) : ZMod p) + (c : ZMod p) = 4 * ((j : ZMod p) + 1)) ∧
      (∀ j : ℕ, 2 * ((e + j : ℕ) : ZMod p) + 1 = 2 * ((j : ZMod p) - (n : ZMod p))) ∧
      (∀ l : ℕ, 4 * (l : ZMod p) + ((8 - c : ℕ) : ZMod p) =
        4 * ((l : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) ∧
      (∀ l : ℕ, 2 * (l : ZMod p) + 1 = 2 * ((l : ZMod p) - ((n + e : ℕ) : ZMod p))) ∧
      2 * n + e < p := by
    rcases hcase with ⟨hp, he, hc⟩ | ⟨hp, he, hc⟩
    · subst e c
      have h0 : ((4 * n + 1 : ℕ) : ZMod p) = 0 := by rw [← hp]; exact ZMod.natCast_self p
      push_cast at h0
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun l => ?_, fun l => ?_, by omega⟩
      · push_cast; linear_combination h0
      · push_cast; linear_combination h0
      · push_cast; linear_combination h0
      · rw [show (8 - 5 : ℕ) = 3 from rfl]; push_cast; linear_combination 3 * h0
      · push_cast; linear_combination h0
    · subst e c
      have h0 : ((4 * n + 3 : ℕ) : ZMod p) = 0 := by rw [← hp]; exact ZMod.natCast_self p
      push_cast at h0
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun l => ?_, fun l => ?_, by omega⟩
      · push_cast; linear_combination h0
      · push_cast; linear_combination h0
      · push_cast; linear_combination h0
      · rw [show (8 - 3 : ℕ) = 5 from rfl]; push_cast; linear_combination 3 * h0
      · push_cast; linear_combination h0
  obtain ⟨π, hπ⟩ : ∃ π : ℕ → ZMod p, ∀ j, π j = if j ≤ n then (a e)⁻¹ * a (e + j) else 0 :=
    ⟨fun j => if j ≤ n then (a e)⁻¹ * a (e + j) else 0, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ZMod p, ∀ l, β l = if l ≤ n + e then b l else 0 :=
    ⟨fun l => if l ≤ n + e then b l else 0, fun _ => rfl⟩
  have hπ0 : π 0 = 1 := by
    rw [hπ, if_pos (Nat.zero_le _), add_zero, inv_mul_cancel₀ hne]
  have hβ0 : β 0 = 1 := by rw [hβ, if_pos (Nat.zero_le _), hb0]
  have hπrec : ∀ j : ℕ, π (j + 1) * (((j : ZMod p) + 1) *
      ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) = π j * ((j : ZMod p) - (n : ZMod p)) ^ 2 := by
    intro j
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [hπ, hπ, if_pos (show j + 1 ≤ n by omega), if_pos (show j ≤ n by omega),
        show e + (j + 1) = e + j + 1 by ring]
      have H := ha (e + j) (by omega)
      rw [F1 j, F2 j, F3 j] at H
      apply mul_left_cancel₀ h4
      linear_combination (a e)⁻¹ * H
    · rw [hπ (j + 1), if_neg (show ¬ (j + 1 ≤ n) by omega), zero_mul]
      rcases Nat.eq_or_lt_of_le hj with hj' | hj'
      · rw [← hj', sub_self]; ring
      · rw [hπ j, if_neg (show ¬ (j ≤ n) by omega), zero_mul]
  have hβrec : ∀ l : ℕ, β (l + 1) * (((l : ZMod p) + 1) *
      ((l : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
      β l * ((l : ZMod p) - ((n + e : ℕ) : ZMod p)) ^ 2 := by
    intro l
    rcases Nat.lt_or_ge l (n + e) with hl | hl
    · rw [hβ, hβ, if_pos (show l + 1 ≤ n + e by omega), if_pos (show l ≤ n + e by omega)]
      have H := hb l hl
      rw [G1 l, G2 l] at H
      apply mul_left_cancel₀ h4
      linear_combination H
    · rw [hβ (l + 1), if_neg (show ¬ (l + 1 ≤ n + e) by omega), zero_mul]
      rcases Nat.eq_or_lt_of_le hl with hl' | hl'
      · rw [← hl', sub_self]; ring
      · rw [hβ l, if_neg (show ¬ (l ≤ n + e) by omega), zero_mul]
  have hnz : ∀ i : ℕ, 0 < i → i ≤ 2 * n + e → (i : ZMod p) ≠ 0 := by
    intro i hi0 hi h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
    have := Nat.le_of_dvd hi0 h
    omega
  have HE := heuler n e hnz β π hβ0 hβrec hπ0 hπrec
  refine ⟨π, hπ0, hπrec, ?_, ?_⟩
  · have hz0 : ∑ k ∈ Finset.range e, Polynomial.C (a k) * Polynomial.X ^ k = 0 :=
      Finset.sum_eq_zero (fun k hk => by rw [hz k (Finset.mem_range.mp hk), map_zero, zero_mul])
    rw [show n + e + 1 = e + (n + 1) by ring, Finset.sum_range_add, hz0, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [hπ j, if_pos hjn,
      show Polynomial.C (a (e + j)) = Polynomial.C (a e) * Polynomial.C ((a e)⁻¹ * a (e + j)) by
        rw [← Polynomial.C_mul, mul_inv_cancel_left₀ hne], pow_add]
    ring
  · rw [← HE]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    have hln : l ≤ n + e := by have := Finset.mem_range.mp hl; omega
    rw [hβ l, if_pos hln]
end OMA.A178
end
section
namespace OMA.A178
open Finset Polynomial
lemma a178g_coeff (n : ℕ) :
    (((1 + X ^ 2 : ℤ[X]) ^ n).coeff n) =
      ∑ j ∈ range (n + 1), (-2 : ℤ) ^ j * (n.choose j : ℤ) * ((2 * (n - j)).choose (n - j) : ℤ) := by
  have h : (1 + X ^ 2 : ℤ[X]) = (-2) * X + (1 + X) ^ 2 := by ring
  rw [h, add_pow, finset_sum_coeff]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have e : ((-2 : ℤ[X]) * X) ^ j * ((1 + X) ^ 2) ^ (n - j) * ((n.choose j : ℕ) : ℤ[X]) =
      C ((-2 : ℤ) ^ j * (n.choose j : ℤ)) * (X ^ j * (1 + X) ^ (2 * (n - j))) := by
    rw [← pow_mul]
    simp only [map_mul, map_pow, map_natCast, map_neg, map_ofNat]
    ring
  rw [e, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_one_add_X_pow]
lemma a178g_int (n : ℕ) (hn : Odd n) :
    ∑ j ∈ range (n + 1), (-2 : ℤ) ^ j * (n.choose j : ℤ) * ((2 * (n - j)).choose (n - j) : ℤ) = 0 := by
  rw [← a178g_coeff]
  have h : (1 + X ^ 2 : ℤ[X]) ^ n = expand ℤ 2 ((1 + X) ^ n) := by
    rw [map_pow, map_add, map_one, expand_X]
  rw [h, coeff_expand (by norm_num), if_neg]
  rintro ⟨k, hk⟩
  obtain ⟨t, ht⟩ := hn
  omega
lemma a178g_rec (n j : ℕ) (hj : j < n) :
    (-4 : ℤ) ^ (j + 1) * (n.choose (j + 1) : ℤ) * ((2 * (n - (j + 1))).choose (n - (j + 1)) : ℤ) *
        (((j : ℤ) + 1) * (2 * ((n : ℤ) - j) - 1)) =
      -2 * ((n : ℤ) - j) ^ 2 * ((-4 : ℤ) ^ j * (n.choose j : ℤ) * ((2 * (n - j)).choose (n - j) : ℤ)) := by
  obtain ⟨M, hM⟩ : ∃ M, n = j + 1 + M := ⟨n - (j + 1), by omega⟩
  have e1 : n - (j + 1) = M := by omega
  have e2 : n - j = M + 1 := by omega
  rw [e1, e2, show 2 * (M + 1) = 2 * M + 2 by ring]
  have hnj : (n : ℤ) - j = M + 1 := by rw [hM]; push_cast; ring
  rw [hnj]
  have h1 : (n.choose (j + 1) : ℤ) * ((j : ℤ) + 1) = (n.choose j : ℤ) * ((M : ℤ) + 1) := by
    have := Nat.choose_succ_right_eq n j
    rw [e2] at this
    exact_mod_cast this
  have h2 : ((M : ℤ) + 1) * ((2 * M + 2).choose (M + 1) : ℤ) = 2 * (2 * M + 1) * ((2 * M).choose M : ℤ) := by
    have := Nat.succ_mul_centralBinom_succ M
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
      show 2 * (M + 1) = 2 * M + 2 by ring] at this
    exact_mod_cast this
  linear_combination ((-4 : ℤ) ^ (j + 1) * ((2 * M).choose M : ℤ) * (2 * M + 1)) * h1 +
    (2 * ((M : ℤ) + 1) * (-4 : ℤ) ^ j * (n.choose j : ℤ)) * h2
theorem a178g_gauss (p : ℕ) [Fact p.Prime] (n e : ℕ)
    (hcase : (p = 4 * n + 1 ∧ e = n) ∨ (p = 4 * n + 3 ∧ e = n + 1)) (hodd : Odd n)
    (π : ℕ → ZMod p) (hπ0 : π 0 = 1)
    (hπ : ∀ j : ℕ, π (j + 1) * (((j : ZMod p) + 1) * ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
      π j * ((j : ZMod p) - (n : ZMod p)) ^ 2) :
    ∑ j ∈ range (n + 1), π j * (2 : ZMod p)⁻¹ ^ j = 0 := by
  have hpp : p.Prime := Fact.out
  have hpe : p = 2 * n + 2 * e + 1 := by omega
  have hn1 : 1 ≤ n := by obtain ⟨t, ht⟩ := hodd; omega
  have hlt : 2 * n + e < p := by omega
  have hnz : ∀ i : ℕ, 0 < i → i < p → (i : ZMod p) ≠ 0 := by
    intro i hi0 hi h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
    have := Nat.le_of_dvd hi0 h
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := hnz 2 (by norm_num) (by omega)
    exact_mod_cast this
  have h2inv : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have hp0 : ((2 * n + 2 * e + 1 : ℕ) : ZMod p) = 0 := by rw [← hpe]; exact ZMod.natCast_self p
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ZMod p, ∀ j, c j =
      (-4 : ZMod p) ^ j * (n.choose j : ZMod p) * ((2 * (n - j)).choose (n - j) : ZMod p) :=
    ⟨_, fun _ => rfl⟩
  have hcrec : ∀ j, j < n → c (j + 1) * (((j : ZMod p) + 1) * ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
      c j * ((j : ZMod p) - (n : ZMod p)) ^ 2 := by
    intro j hj
    have H := congrArg (Int.cast : ℤ → ZMod p) (a178g_rec n j hj)
    have H' : c (j + 1) * (((j : ZMod p) + 1) * (2 * ((n : ZMod p) - j) - 1)) =
        -2 * ((n : ZMod p) - j) ^ 2 * c j := by
      rw [hc, hc]
      push_cast at H ⊢
      linear_combination H
    push_cast at hp0 ⊢
    apply mul_left_cancel₀ h2
    linear_combination (-1 : ZMod p) * H' + (-(c (j + 1)) * ((j : ZMod p) + 1)) * hp0
  have hu : ∀ j, j < n → ((j : ZMod p) + 1) * ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p)) ≠ 0 := by
    intro j hj
    apply mul_ne_zero
    · have := hnz (j + 1) (by omega) (by omega)
      exact_mod_cast this
    · have hsplit : ((2 * n + e : ℕ) : ZMod p) = (j : ZMod p) + ((2 * n + e - j : ℕ) : ZMod p) := by
        rw [← Nat.cast_add, show j + (2 * n + e - j) = 2 * n + e by omega]
      rw [hsplit, sub_add_cancel_left, neg_ne_zero]
      exact hnz _ (by omega) (by omega)
  have hind : ∀ j, j ≤ n → π j * c 0 = c j := by
    intro j
    induction j with
    | zero => intro _; rw [hπ0, one_mul]
    | succ j ih =>
      intro hj
      apply mul_right_cancel₀ (hu j (by omega))
      have := ih (by omega)
      linear_combination c 0 * hπ j + ((j : ZMod p) - (n : ZMod p)) ^ 2 * this - hcrec j (by omega)
  have hc0 : c 0 ≠ 0 := by
    rw [hc]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    intro h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
    have hcop := Nat.Prime.coprime_choose_of_lt hpp (show 2 * n < p by omega) (show n ≤ 2 * n by omega)
    have := Nat.Coprime.eq_one_of_dvd hcop h
    exact hpp.one_lt.ne' this
  have hsum : (∑ j ∈ range (n + 1), π j * (2 : ZMod p)⁻¹ ^ j) * c 0 =
      ((∑ j ∈ range (n + 1), (-2 : ℤ) ^ j * (n.choose j : ℤ) * ((2 * (n - j)).choose (n - j) : ℤ) : ℤ) : ZMod p) := by
    rw [sum_mul]
    push_cast
    apply sum_congr rfl
    intro j hj
    have hjn := mem_range.mp hj
    have e1 : π j * (2 : ZMod p)⁻¹ ^ j * c 0 = c j * (2 : ZMod p)⁻¹ ^ j := by
      rw [← hind j (by omega)]; ring
    rw [e1, hc]
    push_cast
    have e4 : (-4 : ZMod p) ^ j = (-2) ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have e5 : ((2 : ZMod p) * 2⁻¹) ^ j = 1 := by rw [h2inv, one_pow]
    rw [e4]
    linear_combination ((-2 : ZMod p) ^ j * (n.choose j : ZMod p) *
      ((2 * (n - j)).choose (n - j) : ZMod p)) * e5
  rw [a178g_int n hodd, Int.cast_zero] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hc0
end OMA.A178
end
section
namespace OMA.A178
open Finset
lemma a178h_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
lemma a178h_norm_le_inv {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp h
  rw [norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
lemma a178h_seq (p : ℕ) [Fact p.Prime] (c : ℕ) (hc : 0 < c) : ∃ P : ℕ → ℚ_[p], P 0 = 1 ∧
    ∀ k : ℕ, P (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (c : ℚ_[p]))) = P k * (2 * k + 1) ^ 2 := by
  refine ⟨fun k => Nat.rec (1 : ℚ_[p])
    (fun k x => x * (2 * k + 1) ^ 2 / (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (c : ℚ_[p])))) k, rfl,
    fun k => ?_⟩
  dsimp only
  rw [div_mul_cancel₀]
  have : (((k + 1) * (4 * k + c) : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  push_cast at this
  exact this
lemma a178h_red_sum {p : ℕ} [Fact p.Prime] (N : ℕ) (az : ℕ → ℤ_[p]) (h : ℤ_[p]) :
    PadicInt.toZMod (∑ k ∈ range N, az k * h ^ k) =
      Polynomial.eval (PadicInt.toZMod h)
        (∑ k ∈ range N, Polynomial.C (PadicInt.toZMod (az k)) * Polynomial.X ^ k) := by
  rw [map_sum, Polynomial.eval_finset_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
theorem a178h_final (p : ℕ) [Fact p.Prime] (m n e cF cI : ℕ)
    (hm : p = 2 * m + 1) (hme : m = n + e)
    (hcase : (p = 4 * n + 1 ∧ e = n) ∨ (p = 4 * n + 3 ∧ e = n + 1)) (hodd : Odd n)
    (Fs Is : ℕ → ℚ_[p])
    (hF : ∀ k : ℕ, Fs (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (cF : ℚ_[p]))) =
      Fs k * (2 * k + 1) ^ 2)
    (hI0 : Is 0 = 1)
    (hI : ∀ k : ℕ, Is (k + 1) * (((k : ℚ_[p]) + 1) * (4 * (k : ℚ_[p]) + (cI : ℚ_[p]))) =
      Is k * (2 * k + 1) ^ 2)
    (nF1 : ∀ k, k < e → ‖(p : ℚ_[p]) * Fs k‖ ≤ (p : ℝ)⁻¹)
    (nF2 : ∀ k, e ≤ k → k ≤ m → ‖(p : ℚ_[p]) * Fs k‖ = 1)
    (nI1 : ∀ l ≤ m, ‖Is l‖ ≤ 1)
    (hfact : ∀ a b : ℕ → ZMod p,
      (∀ k, k < n + e → a (k + 1) * (((k : ZMod p) + 1) * (4 * (k : ZMod p) + (cF : ZMod p))) =
        a k * (2 * k + 1) ^ 2) →
      (∀ k, k < e → a k = 0) → a e ≠ 0 → b 0 = 1 →
      (∀ l, l < n + e → b (l + 1) * (((l : ZMod p) + 1) * (4 * (l : ZMod p) + (cI : ZMod p))) =
        b l * (2 * l + 1) ^ 2) →
      ∃ π : ℕ → ZMod p, π 0 = 1 ∧
        (∀ j : ℕ, π (j + 1) * (((j : ZMod p) + 1) * ((j : ZMod p) - ((2 * n + e : ℕ) : ZMod p))) =
          π j * ((j : ZMod p) - (n : ZMod p)) ^ 2) ∧
        ∑ k ∈ Finset.range (n + e + 1), Polynomial.C (a k) * Polynomial.X ^ k =
          Polynomial.C (a e) * Polynomial.X ^ e *
            ∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j ∧
        ∑ l ∈ Finset.range (n + e + 1), Polynomial.C (b l) * Polynomial.X ^ l = (1 - Polynomial.X) ^ e *
            ∑ j ∈ Finset.range (n + 1), Polynomial.C (π j) * Polynomial.X ^ j)
    (Sq : ℤ)
    (hchain : ‖(Sq : ℚ_[p]) - (∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * Fs k * (2 : ℚ_[p])⁻¹ ^ k) *
      (∑ l ∈ Finset.range (m + 1), Is l * (2 : ℚ_[p])⁻¹ ^ l)‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    (p : ℤ) ^ 2 ∣ Sq := by
  classical
  have hpp : p.Prime := Fact.out
  have hp2 : 2 < p := by
    obtain ⟨t, ht⟩ := hodd
    rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hinvpos : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hem : e ≤ m := by omega
  have hFint : ∀ k ≤ m, ‖(p : ℚ_[p]) * Fs k‖ ≤ 1 := by
    intro k hk
    rcases lt_or_ge k e with h | h
    · exact (nF1 k h).trans hinv1.le
    · exact (nF2 k h hk).le
  have hliftA : ∀ k, ∃ y : ℤ_[p], k ≤ m → (y : ℚ_[p]) = (p : ℚ_[p]) * Fs k := by
    intro k
    by_cases hk : k ≤ m
    · exact ⟨⟨_, hFint k hk⟩, fun _ => rfl⟩
    · exact ⟨0, fun h => absurd h hk⟩
  have hliftB : ∀ k, ∃ y : ℤ_[p], k ≤ m → (y : ℚ_[p]) = Is k := by
    intro k
    by_cases hk : k ≤ m
    · exact ⟨⟨_, nI1 k hk⟩, fun _ => rfl⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose az haz using hliftA
  choose bz hbz using hliftB
  have hc2 : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := map_ofNat (PadicInt.Coe.ringHom (p := p)) 2
  have hc4 : ((4 : ℤ_[p]) : ℚ_[p]) = 4 := map_ofNat (PadicInt.Coe.ringHom (p := p)) 4
  set ρ : ℤ_[p] →+* ZMod p := PadicInt.toZMod with hρ
  have hrecA : ∀ k, k < n + e → az (k + 1) * (((k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + (cF : ℤ_[p]))) =
      az k * (2 * k + 1) ^ 2 := by
    intro k hk
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_one, hc2, hc4]
    rw [haz (k + 1) (by omega), haz k (by omega)]
    linear_combination (p : ℚ_[p]) * hF k
  have hrecB : ∀ k, k < n + e → bz (k + 1) * (((k : ℤ_[p]) + 1) * (4 * (k : ℤ_[p]) + (cI : ℤ_[p]))) =
      bz k * (2 * k + 1) ^ 2 := by
    intro k hk
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_natCast,
      PadicInt.coe_one, hc2, hc4]
    rw [hbz (k + 1) (by omega), hbz k (by omega)]
    exact hI k
  have ha : ∀ k, k < n + e → ρ (az (k + 1)) * (((k : ZMod p) + 1) * (4 * (k : ZMod p) + (cF : ZMod p))) =
      ρ (az k) * (2 * k + 1) ^ 2 := by
    intro k hk
    have := congrArg ρ (hrecA k hk)
    simpa only [map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one] using this
  have hb : ∀ k, k < n + e → ρ (bz (k + 1)) * (((k : ZMod p) + 1) * (4 * (k : ZMod p) + (cI : ZMod p))) =
      ρ (bz k) * (2 * k + 1) ^ 2 := by
    intro k hk
    have := congrArg ρ (hrecB k hk)
    simpa only [map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one] using this
  have hz : ∀ k, k < e → ρ (az k) = 0 := by
    intro k hk
    rw [hρ, a178h_toZMod_eq_zero, PadicInt.norm_def, haz k (by omega)]
    exact (nF1 k hk).trans_lt hinv1
  have hne : ρ (az e) ≠ 0 := by
    rw [hρ, Ne, a178h_toZMod_eq_zero, PadicInt.norm_def, haz e hem, nF2 e le_rfl hem]
    exact lt_irrefl 1
  have hb0 : ρ (bz 0) = 1 := by
    have : bz 0 = 1 := Subtype.ext (by rw [hbz 0 (by omega), hI0]; rfl)
    rw [this, map_one]
  obtain ⟨π, hπ0, hπrec, hPF, hPI⟩ := hfact (fun k => ρ (az k)) (fun k => ρ (bz k)) ha hz hne hb0 hb
  have hG := a178g_gauss p n e hcase hodd π hπ0 hπrec
  have hhalf : ‖(2 : ℚ_[p])⁻¹‖ ≤ 1 := (a178c_half_norm p hp2).le
  set hz2 : ℤ_[p] := ⟨(2 : ℚ_[p])⁻¹, hhalf⟩ with hhz2
  have hz2q : (hz2 : ℚ_[p]) = (2 : ℚ_[p])⁻¹ := rfl
  have h2ne : (2 : ℚ_[p]) ≠ 0 := by
    intro h
    have := a178c_half_norm p hp2
    rw [h, inv_zero, norm_zero] at this
    exact zero_ne_one this
  have h2z : (2 : ℤ_[p]) * hz2 = 1 := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, hc2, hz2q, mul_inv_cancel₀ h2ne, PadicInt.coe_one]
  have hρ2 : ρ hz2 = (2 : ZMod p)⁻¹ := by
    have := congrArg ρ h2z
    rw [map_mul, map_ofNat, map_one] at this
    exact (inv_eq_of_mul_eq_one_right this).symm
  have hm1 : m + 1 = n + e + 1 := by omega
  have hFz : ρ (∑ k ∈ range (m + 1), az k * hz2 ^ k) = 0 := by
    rw [hρ, a178h_red_sum, ← hρ, hρ2, hm1, hPF]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finset_sum]
    rw [hG, mul_zero]
  have hIz : ρ (∑ k ∈ range (m + 1), bz k * hz2 ^ k) = 0 := by
    rw [hρ, a178h_red_sum, ← hρ, hρ2, hm1, hPI]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finset_sum, Polynomial.eval_sub, Polynomial.eval_one]
    rw [hG, mul_zero]
  have hFq : ((∑ k ∈ range (m + 1), az k * hz2 ^ k : ℤ_[p]) : ℚ_[p]) =
      ∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * Fs k * (2 : ℚ_[p])⁻¹ ^ k := by
    rw [show ((∑ k ∈ range (m + 1), az k * hz2 ^ k : ℤ_[p]) : ℚ_[p]) =
      PadicInt.Coe.ringHom (∑ k ∈ range (m + 1), az k * hz2 ^ k) from rfl, map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [map_mul, map_pow]
    change (az k : ℚ_[p]) * (hz2 : ℚ_[p]) ^ k = _
    rw [haz k (by have := mem_range.mp hk; omega), hz2q]
  have hIq : ((∑ k ∈ range (m + 1), bz k * hz2 ^ k : ℤ_[p]) : ℚ_[p]) =
      ∑ l ∈ Finset.range (m + 1), Is l * (2 : ℚ_[p])⁻¹ ^ l := by
    rw [show ((∑ k ∈ range (m + 1), bz k * hz2 ^ k : ℤ_[p]) : ℚ_[p]) =
      PadicInt.Coe.ringHom (∑ k ∈ range (m + 1), bz k * hz2 ^ k) from rfl, map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [map_mul, map_pow]
    change (bz k : ℚ_[p]) * (hz2 : ℚ_[p]) ^ k = _
    rw [hbz k (by have := mem_range.mp hk; omega), hz2q]
  have hFn : ‖∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * Fs k * (2 : ℚ_[p])⁻¹ ^ k‖ ≤ (p : ℝ)⁻¹ := by
    rw [← hFq, ← PadicInt.norm_def]
    apply a178h_norm_le_inv
    rw [← a178h_toZMod_eq_zero]
    exact hFz
  have hIn : ‖∑ l ∈ Finset.range (m + 1), Is l * (2 : ℚ_[p])⁻¹ ^ l‖ ≤ (p : ℝ)⁻¹ := by
    rw [← hIq, ← PadicInt.norm_def]
    apply a178h_norm_le_inv
    rw [← a178h_toZMod_eq_zero]
    exact hIz
  have hS : ‖(Sq : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    have e0 : (Sq : ℚ_[p]) = ((Sq : ℚ_[p]) -
        (∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * Fs k * (2 : ℚ_[p])⁻¹ ^ k) *
        (∑ l ∈ Finset.range (m + 1), Is l * (2 : ℚ_[p])⁻¹ ^ l)) +
        (∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * Fs k * (2 : ℚ_[p])⁻¹ ^ k) *
        (∑ l ∈ Finset.range (m + 1), Is l * (2 : ℚ_[p])⁻¹ ^ l) := by ring
    rw [e0]
    refine (Padic.nonarchimedean _ _).trans (max_le hchain ?_)
    rw [norm_mul, sq]
    exact mul_le_mul hFn hIn (norm_nonneg _) hinvpos
  have h2 : ‖(Sq : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((2 : ℕ) : ℤ)) := by
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  exact_mod_cast (Padic.norm_int_le_pow_iff_dvd Sq 2).mp h2
theorem a178h_big (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (h8 : p % 8 = 5 ∨ p % 8 = 7) :
    p ^ 2 ∣ ∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 := by
  have hpp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hpp.odd_of_ne_two (by omega)
  obtain ⟨U, hU0, hU⟩ : ∃ U : ℕ → ℚ_[p], U 0 = 1 ∧ ∀ j : ℕ,
      U (j + 1) * (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5)) = U j * (2 * (2 * j + 1) ^ 3) := by
    refine ⟨fun j => Nat.rec (1 : ℚ_[p])
      (fun j x => x * (2 * (2 * j + 1) ^ 3) / (((j : ℚ_[p]) + 1) * (4 * j + 3) * (4 * j + 5))) j, rfl,
      fun j => ?_⟩
    dsimp only
    rw [div_mul_cancel₀]
    have : (((j + 1) * (4 * j + 3) * (4 * j + 5) : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    push_cast at this
    exact this
  obtain ⟨A, hA0, hA'⟩ := a178h_seq p 5 (by norm_num)
  obtain ⟨B, hB0, hB'⟩ := a178h_seq p 3 (by norm_num)
  have hA : ∀ k : ℕ, A (k + 1) * (((k : ℚ_[p]) + 1) * (4 * k + 5)) = A k * (2 * k + 1) ^ 2 := by
    intro k; have := hA' k; push_cast at this; exact this
  have hB : ∀ k : ℕ, B (k + 1) * (((k : ℚ_[p]) + 1) * (4 * k + 3)) = B k * (2 * k + 1) ^ 2 := by
    intro k; have := hB' k; push_cast at this; exact this
  have hbailey := t3ba_bailey U A B hU0 hU hA0 hA hB0 hB
  have hstep1 := a178h_step1 p hp7 m hm U hU0 hU
  have hUb := (t3nm_U p hp7 m hm U hU0 hU).1
  have hAB := t3nm_AB p hp7 m hm A B hA0 hA hB0 hB
  have hch := a178c_chain p m hm _ U A B hstep1 hUb hAB hbailey
  suffices hZ : (p : ℤ) ^ 2 ∣
      ((∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 : ℕ) : ℤ) by
    exact_mod_cast hZ
  rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hp : p = 4 * n + 1 := by omega
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have nF := t3nm_F p hp7 m hm 5 (n - 1) (by norm_num) (by omega) A hA0 hA'
    have nI := t3nm_I p hp7 m hm 3 (3 * n) (by norm_num) (by omega) B hB0 hB'
    refine a178h_final p m n n 5 3 hm (by omega) (Or.inl ⟨hp, rfl⟩) hodd A B hA' hB0 hB' ?_ ?_ nI.1 ?_ _ ?_
    · intro k hk; exact nF.1 k (by omega)
    · intro k hk1 hk2; exact nF.2.1 k (by omega) hk2
    · intro a b ha hz hne hb0 hb
      exact a178f_factor p hp7 n n 5 (Or.inl ⟨hp, rfl, rfl⟩) (fun n e => t3es_euler (F := ZMod p) n e)
        a b ha hz hne hb0 hb
    · exact hch
  · have hp : p = 4 * n + 3 := by omega
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have nF := t3nm_F p hp7 m hm 3 n (by norm_num) (by omega) B hB0 hB'
    have nI := t3nm_I p hp7 m hm 5 (3 * n + 1) (by norm_num) (by omega) A hA0 hA'
    have hswap : (∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * B k * (2 : ℚ_[p])⁻¹ ^ k) *
        (∑ l ∈ Finset.range (m + 1), A l * (2 : ℚ_[p])⁻¹ ^ l) =
        (∑ k ∈ Finset.range (m + 1), (p : ℚ_[p]) * A k * (2 : ℚ_[p])⁻¹ ^ k) *
        (∑ l ∈ Finset.range (m + 1), B l * (2 : ℚ_[p])⁻¹ ^ l) := by
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
    refine a178h_final p m n (n + 1) 3 5 hm (by omega) (Or.inr ⟨hp, rfl⟩) hodd B A hB' hA0 hA' ?_ ?_ nI.1 ?_ _ ?_
    · intro k hk; exact nF.1 k (by omega)
    · intro k hk1 hk2; exact nF.2.1 k (by omega) hk2
    · intro a b ha hz hne hb0 hb
      exact a178f_factor p hp7 n (n + 1) 3 (Or.inr ⟨hp, rfl, rfl⟩) (fun n e => t3es_euler (F := ZMod p) n e)
        a b ha hz hne hb0 hb
    · rw [hswap]; exact hch
theorem a178h_five :
    5 ^ 2 ∣ ∑ k ∈ range 5, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
theorem a178h_H1 : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) →
    p ^ 2 ∣ ∑ k ∈ range p, ∑ j ∈ range (k + 1), (k.choose j) ^ 2 * ((k + j).choose j) ^ 2 := by
  intro p hpp h8
  by_cases h5 : p = 5
  · subst h5; exact a178h_five
  have := Fact.mk hpp
  have h7 : 7 ≤ p := by omega
  exact a178h_big p h7 h8
end OMA.A178
end
theorem OMA.solution : OMA.R_oeis_a178790_R1.H1 := by
  intro p hp h8
  exact OMA.A178.a178h_H1 p hp h8
