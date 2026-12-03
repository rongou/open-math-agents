import OMAStatements.S_oeis_a363558
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a363558

open OMA.S_oeis_a363558 PowerSeries

private lemma coeff_pos (c : ℤ) (n N : ℕ) (hn : 1 ≤ n) :
    coeff N (posTerm c n) = if n ∣ N ∧ 1 ≤ N / n ∧ N / n - 1 ≤ 2 * n then
      c ^ (2 * n - (N / n - 1)) * ((2 * n).choose (N / n - 1) : ℤ) else 0 := by
  have hexp : posTerm c n = (X * (X + C c) ^ (2 * n)).expand n (by omega) := by
    simp [posTerm, map_mul, map_pow, map_add, expand_X, add_comm]
  rw [hexp, coeff_expand]
  by_cases hd : n ∣ N
  · rw [if_pos hd]
    rcases hq : N / n with _ | q
    · simp [hd]
    · simp only [hd, show 1 ≤ q + 1 by omega, Nat.add_sub_cancel, true_and, coeff_succ_X_mul, add_pow, map_sum]
      have hterm : ∀ k ∈ Finset.range (2 * n + 1),
          coeff q (X ^ k * C c ^ (2 * n - k) * (((2 * n).choose k : ℕ) : PowerSeries ℤ)) =
          if q = k then c ^ (2 * n - k) * ((2 * n).choose k : ℤ) else 0 := fun k _ => by
        rw [show X ^ k * C c ^ (2 * n - k) * (((2 * n).choose k : ℕ) : PowerSeries ℤ) =
          C (c ^ (2 * n - k) * ((2 * n).choose k : ℤ)) * X ^ k by rw [map_mul, map_pow, map_natCast]; ring,
          coeff_C_mul, coeff_X_pow]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hle : q ≤ 2 * n
      · rw [if_pos hle, Finset.sum_eq_single q]
        · simp
        · intro k _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg hle]; exact Finset.sum_eq_zero fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega)
  · simp [hd]

private lemma coeff_neg (c : ℤ) (j N : ℕ) (hj : 1 ≤ j) :
    coeff N (negTerm c j) = if j ∣ N ∧ 2 * j - 1 ≤ N / j then
      (-c) ^ (N / j - (2 * j - 1)) * ((N / j).choose (2 * j - 1) : ℤ) else 0 := by
  have hbase : ∀ d s : ℕ, coeff s ((mk fun k => (-c) ^ k) ^ (d + 1)) =
      (-c) ^ s * ((s + d).choose s : ℤ) := fun d => by
    induction d with
    | zero => intro s; simp
    | succ d ih =>
      intro s
      have hhs : ∀ r : ℕ, ∑ i ∈ Finset.range (r + 1), (i + d).choose i = (r + d + 1).choose r := fun r => by
        induction r with
        | zero => simp
        | succ r ihr =>
          have h := Nat.choose_succ_succ (r + d + 1) r
          rw [Finset.sum_range_succ, ihr, show r + 1 + d + 1 = r + d + 2 by omega,
            show r + 1 + d = r + d + 1 by omega]; linarith
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i l => coeff i ((mk fun k => (-c) ^ k) ^ (d + 1)) * coeff l (mk fun k => (-c) ^ k))]
      have ht : ∀ i ∈ Finset.range (s + 1), coeff i ((mk fun k => (-c) ^ k) ^ (d + 1)) *
          coeff (s - i) (mk fun k => (-c) ^ k) = (-c) ^ s * ((i + d).choose i : ℤ) := fun i hi => by
        rw [ih i, coeff_mk, show (-c) ^ i * ((i + d).choose i : ℤ) * (-c) ^ (s - i) =
          ((-c) ^ i * (-c) ^ (s - i)) * ((i + d).choose i : ℤ) by ring,
          ← pow_add, show i + (s - i) = s by have := Finset.mem_range.mp hi; omega]
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← Nat.cast_sum, hhs s, show s + d + 1 = s + (d + 1) by omega]
  have hexp : negTerm c j = (X ^ (2 * j - 1) * (mk fun k => (-c) ^ k) ^ (2 * j)).expand j (by omega) := by
    have hi : invGeom c j = (mk fun k => (-c) ^ k).expand j (by omega) := by
      ext k; rw [invGeom, coeff_mk, coeff_expand]; simp
    simp only [negTerm, hi, map_mul, map_pow, expand_X, ← pow_mul]
    rw [show 2 * j ^ 2 - j = j * (2 * j - 1) by rw [show 2 * j ^ 2 = j * (2 * j) by ring, Nat.mul_sub_left_distrib, mul_one]]
  rw [hexp, coeff_expand]
  by_cases hd : j ∣ N
  · rw [if_pos hd, coeff_X_pow_mul']
    by_cases hle : 2 * j - 1 ≤ N / j
    · rw [if_pos hle, if_pos ⟨hd, hle⟩]
      conv_lhs => arg 2; rw [show 2 * j = (2 * j - 1) + 1 by omega]
      rw [hbase, show N / j - (2 * j - 1) + (2 * j - 1) = N / j by omega, Nat.choose_symm hle]
    · simp [hd, hle]
  · simp [hd]

private lemma sum_Icc_pow2 (m : ℕ) (f : ℕ → ℤ) (hf : ∀ n ∈ Finset.Icc 1 (2 ^ m), ¬ n ∣ 2 ^ m → f n = 0) :
    ∑ n ∈ Finset.Icc 1 (2 ^ m), f n = ∑ a ∈ Finset.range (m + 1), f (2 ^ a) := by
  have hsub : ∑ n ∈ Finset.Icc 1 (2 ^ m), f n = ∑ n ∈ (Finset.range (m + 1)).image (2 ^ ·), f n := by
    symm; refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow a 2 (by decide), Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp ha; omega)⟩
    · refine hf n hn fun hdvd => ?_
      obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩)
  rw [hsub, Finset.sum_image fun _ _ _ _ h => Nat.pow_right_injective (by decide : 2 ≤ 2) h]

theorem main_proof : type_of% @OMA.S_oeis_a363558.main := by
  refine ⟨fun m hm => ?_, fun p hp hp3 => ?_⟩
  · have h2m : 0 < 2 ^ m := by positivity
    rw [A, coeff_mk, if_neg (by omega), zero_add, Finset.sum_add_distrib,
      sum_Icc_pow2 m _ (fun n hn hnd => by rw [coeff_pos _ _ _ (Finset.mem_Icc.mp hn).1, if_neg (by tauto)]),
      sum_Icc_pow2 m _ (fun n hn hnd => by rw [coeff_neg _ _ _ (Finset.mem_Icc.mp hn).1, if_neg (by tauto)]),
      Finset.sum_range_succ, Finset.sum_range_succ]
    have htp : coeff (2 ^ m) (posTerm 2 (2 ^ m)) = 4 ^ (2 ^ m) := by
      rw [coeff_pos _ _ _ (by omega), if_pos ⟨dvd_refl _, by simp [Nat.div_self h2m], by simp [Nat.div_self h2m]⟩]
      simp [Nat.div_self h2m, pow_mul]
    have htn : coeff (2 ^ m) (negTerm 2 (2 ^ m)) = 0 := by
      rw [coeff_neg _ _ _ (by omega), if_neg]; rintro ⟨_, hle⟩
      rw [Nat.div_self h2m] at hle
      have : 2 ≤ 2 ^ m := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm); omega
    have hcan : ∑ a ∈ Finset.range m, coeff (2 ^ m) (posTerm 2 (2 ^ a)) +
        ∑ u ∈ Finset.range m, coeff (2 ^ m) (negTerm 2 (2 ^ u)) = 0 := by
      rw [← Finset.sum_range_reflect (fun u => coeff (2 ^ m) (negTerm 2 (2 ^ u))) m, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a ha => ?_
      have ham := Finset.mem_range.mp ha; set u := m - 1 - a
      have hda : 2 ^ a ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      have hdu : 2 ^ u ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      have hqa : 2 ^ m / 2 ^ a = 2 ^ (m - a) := by
        conv_lhs => rw [show m = a + (m - a) by omega, pow_add]
        rw [Nat.mul_div_cancel_left _ (by positivity)]
      have hqu : 2 ^ m / 2 ^ u = 2 ^ (m - u) := by
        conv_lhs => rw [show m = u + (m - u) by omega, pow_add]
        rw [Nat.mul_div_cancel_left _ (by positivity)]
      rw [coeff_pos _ _ _ (Nat.one_le_pow a 2 (by decide)), coeff_neg _ _ _ (Nat.one_le_pow u 2 (by decide)),
        hqa, hqu, show 2 * 2 ^ a = 2 ^ (m - u) by rw [← pow_succ', show a + 1 = m - u by omega],
        show 2 * 2 ^ u = 2 ^ (m - a) by rw [← pow_succ', show u + 1 = m - a by omega]]
      have h1a : 1 ≤ 2 ^ (m - a) := Nat.one_le_pow _ 2 (by decide)
      by_cases hle : 2 ^ (m - a) - 1 ≤ 2 ^ (m - u)
      · rw [if_pos ⟨hda, h1a, hle⟩, if_pos ⟨hdu, hle⟩]
        have hodd : Odd (2 ^ (m - u) - (2 ^ (m - a) - 1)) := by
          obtain ⟨q1, hq1⟩ := dvd_pow_self 2 (show m - u ≠ 0 by omega)
          obtain ⟨q2, hq2⟩ := dvd_pow_self 2 (show m - a ≠ 0 by omega)
          exact ⟨q1 - q2, by omega⟩
        rw [neg_eq_neg_one_mul (2 : ℤ), mul_pow, hodd.neg_one_pow]; ring
      · rw [if_neg (by tauto), if_neg (by tauto), add_zero]
    rw [htp, htn, add_zero]; linarith
  · rw [A, coeff_mk, if_neg (by omega), zero_add, Finset.sum_add_distrib]
    have hpos : ∑ n ∈ Finset.Icc 1 p, coeff p (posTerm 2 n) = 4 ^ p := by
      rw [Finset.sum_eq_single p]
      · rw [coeff_pos _ _ _ (by omega), if_pos ⟨dvd_refl p, by simp [Nat.div_self hp.pos], by simp [Nat.div_self hp.pos]⟩]
        simp [Nat.div_self hp.pos, pow_mul]
      · intro n hn hne; rw [coeff_pos _ _ _ (Finset.mem_Icc.mp hn).1, if_neg]
        rintro ⟨hd, _, hle⟩; rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
        · simp at hle; omega
        · exact hne rfl
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h
    have hneg : ∑ j ∈ Finset.Icc 1 p, coeff p (negTerm 2 j) = p * 2 ^ (p - 1) := by
      rw [Finset.sum_eq_single 1]
      · rw [coeff_neg _ _ _ le_rfl, if_pos ⟨one_dvd p, by simp; omega⟩]
        simp only [Nat.div_one, show 2 * 1 - 1 = 1 by decide, Nat.choose_one_right]
        have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        rw [show (-2 : ℤ) ^ (p - 1) = (2 : ℤ) ^ (p - 1) by
          rw [show p - 1 = 2 * ((p - 1) / 2) by omega, pow_mul, neg_sq, ← pow_mul], mul_comm]
      · intro j hj hne; rw [coeff_neg _ _ _ (Finset.mem_Icc.mp hj).1, if_neg]
        rintro ⟨hd, hle⟩; rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
        · exact hne rfl
        · rw [Nat.div_self hp.pos] at hle; omega
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h
    rw [hpos, hneg, add_comm]

end OMA.P_oeis_a363558

theorem OMA.solution : type_of% @OMA.S_oeis_a363558.main := OMA.P_oeis_a363558.main_proof
