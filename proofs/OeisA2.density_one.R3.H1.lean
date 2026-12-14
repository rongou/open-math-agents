import OMAReductions.R_OeisA2_density_one_R3

/-!
# Prefix discrepancy bound for the Kolakoski sequence (`OeisA2.density_one.R3.H1`)
-/

-- Step OeisA2.density_one.R3.H1: hypothesis H1 of reduction OeisA2.density_one.R3
-- Credit: @emirhanbakir

open Finset OeisA2

namespace OMA_OeisA2_density_one_R3_H1

private lemma wordPrefix_prefix_succ (n : ℕ) :
    wordPrefix n <+: wordPrefix (n + 1) := by
  exact List.prefix_append _ _

private lemma wordPrefix_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    wordPrefix m <+: wordPrefix n := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step k _ ih => exact ih.trans (wordPrefix_prefix_succ k)

private lemma a_succ_eq_getElem {k n : ℕ} (hk : k < (wordPrefix n).length) :
    a (k + 1) = (wordPrefix n)[k] := by
  have hk' : k < (wordPrefix k).length := by
    have := prefix_length k
    omega
  rw [a, List.getD_eq_getElem _ _ hk']
  rcases le_total k n with hkn | hnk
  · exact List.IsPrefix.getElem (wordPrefix_prefix_of_le hkn) hk'
  · exact (List.IsPrefix.getElem (wordPrefix_prefix_of_le hnk) hk).symm

private lemma wordPrefix_succ_eq (n : ℕ) :
    wordPrefix (n + 1) =
      wordPrefix n ++ List.replicate (a (n + 3)) (if n % 2 = 0 then 1 else 2) := by
  change wordPrefix n ++
      List.replicate (if (wordPrefix n).getD (n + 2) 1 = 2 then 2 else 1)
        (if n % 2 = 0 then 1 else 2) = _
  have hlt := cursor_lt_prefix_length n
  have hget : (wordPrefix n).getD (n + 2) 1 = a (n + 3) := by
    rw [List.getD_eq_getElem _ _ hlt, ← a_succ_eq_getElem hlt]
  rw [hget]
  rcases a_one_or_two (show 0 < n + 3 by omega) with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Total length of the first `m` runs of the Kolakoski sequence. -/
private def L (m : ℕ) : ℕ :=
  ∑ r ∈ range m, a (r + 1)

private lemma L_zero : L 0 = 0 := by simp [L]

private lemma L_succ (m : ℕ) : L (m + 1) = L m + a (m + 1) := by
  simp [L, sum_range_succ]

private lemma L_ge (m : ℕ) : m ≤ L m := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    rw [L_succ]
    rcases a_one_or_two (Nat.succ_pos m) with h | h <;> rw [h] <;> omega

private lemma L_mono : Monotone L := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [L_succ]
    omega

private lemma L_succ_le (m : ℕ) : L (m + 1) ≤ L m + 2 := by
  rw [L_succ]
  rcases a_one_or_two (Nat.succ_pos m) with h | h <;> rw [h] <;> omega

private lemma wordPrefix_length_eq_L (n : ℕ) :
    (wordPrefix n).length = L (n + 2) := by
  induction n with
  | zero =>
    simp [wordPrefix, L, sum_range_succ, a_1, a_2]
  | succ n ih =>
    rw [wordPrefix_succ_eq, List.length_append, List.length_replicate, ih]
    exact (L_succ (n + 2)).symm

private lemma a_in_run (r t : ℕ) (ht : t < a (r + 1)) :
    a (L r + t + 1) = if r % 2 = 0 then 1 else 2 := by
  cases r with
  | zero =>
    rw [a_1] at ht
    obtain rfl : t = 0 := by omega
    simp [L, a_1]
  | succ r' =>
    cases r' with
    | zero =>
      rw [a_2] at ht
      have hL1 : L 1 = 1 := by simp [L, a_1]
      rw [hL1]
      interval_cases t
      · simp [a_2]
      · simp [a_3]
    | succ n =>
      have ht' : t < a (n + 3) := ht
      have hlen : (wordPrefix n).length = L (n + 2) := wordPrefix_length_eq_L n
      have hlt : L (n + 2) + t < (wordPrefix (n + 1)).length := by
        rw [wordPrefix_succ_eq, List.length_append, List.length_replicate, hlen]
        omega
      rw [a_succ_eq_getElem hlt]
      have hge : (wordPrefix n).length ≤ L (n + 2) + t := by omega
      have hget : (wordPrefix (n + 1))[L (n + 2) + t]'hlt =
          (List.replicate (a (n + 3)) (if n % 2 = 0 then 1 else 2))[t]'(by simp; omega) := by
        simp only [wordPrefix_succ_eq]
        rw [List.getElem_append_right (by omega)]
        congr 1
        omega
      rw [hget, List.getElem_replicate]
      have hmod : (n + 2) % 2 = n % 2 := by omega
      simp [hmod]

/-- Signed discrepancy `#1s - #2s` in `a 1, ..., a N`. -/
private def D (N : ℕ) : ℤ :=
  ∑ n ∈ range N, if a (n + 1) = 1 then (1 : ℤ) else -1

/-- Number of twos among `a 1, ..., a m`. -/
private def P (m : ℕ) : ℕ :=
  ((range m).filter (fun i => a (i + 1) = 2)).card

/-- Parity-signed prefix sum in `H1`. -/
private def R (m : ℕ) : ℤ :=
  ∑ j ∈ range m, (-1 : ℤ) ^ (P j)

private lemma L_eq_add_P (m : ℕ) : L m = m + P m := by
  induction m with
  | zero => simp [L, P]
  | succ m ih =>
    rw [L_succ, P, range_add_one, filter_insert]
    rcases a_one_or_two (Nat.succ_pos m) with h1 | h2
    · have hne : ¬ a (m + 1) = 2 := by rw [h1]; decide
      rw [if_neg hne, h1]
      change L m + 1 = m + 1 + P m
      omega
    · rw [if_pos h2, card_insert_of_notMem (by simp), h2]
      change L m + 2 = m + 1 + (P m + 1)
      omega

private lemma P_succ (m : ℕ) :
    P (m + 1) = P m + if a (m + 1) = 2 then 1 else 0 := by
  have h1 := L_eq_add_P m
  have h2 := L_eq_add_P (m + 1)
  rw [L_succ] at h2
  rcases a_one_or_two (Nat.succ_pos m) with ha | ha <;> rw [ha] at h2 <;> simp [ha] <;> omega

private lemma D_L (k : ℕ) :
    D (L k) = ∑ r ∈ range k, (-1 : ℤ) ^ r * (a (r + 1) : ℤ) := by
  induction k with
  | zero => simp [D, L]
  | succ k ih =>
    rw [L_succ, D, sum_range_add, ← D, ih, sum_range_succ]
    congr 1
    have hterm : ∀ t ∈ range (a (k + 1)),
        (if a (L k + t + 1) = 1 then (1 : ℤ) else -1) = (-1 : ℤ) ^ k := by
      intro t ht
      rw [a_in_run k t (mem_range.mp ht)]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hmod : (j + j) % 2 = 0 := by omega
        have hev : Even (j + j) := ⟨j, rfl⟩
        simp [hmod, hev.neg_one_pow]
      · have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
        simp [hodd.neg_one_pow]
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, mul_comm]

private lemma four_D_add_two_R (m : ℕ) :
    4 * D (L (L m)) + 2 * R m =
      3 * (1 - (-1 : ℤ) ^ (L m)) + (1 - (-1 : ℤ) ^ (P m)) := by
  induction m with
  | zero =>
    simp [D, L, P, R]
  | succ m ih =>
    have hR : R (m + 1) = R m + (-1 : ℤ) ^ (P m) := by
      simp [R, sum_range_succ]
    have hD : D (L (L (m + 1))) = D (L (L m)) +
        ∑ t ∈ range (a (m + 1)), (-1 : ℤ) ^ (L m + t) * (a (L m + t + 1) : ℤ) := by
      rw [D_L, D_L, L_succ, sum_range_add]
    rcases a_one_or_two (Nat.succ_pos m) with ha | ha
    · have hsum : (∑ t ∈ range (a (m + 1)), (-1 : ℤ) ^ (L m + t) * (a (L m + t + 1) : ℤ)) =
          (-1 : ℤ) ^ (L m) * (if m % 2 = 0 then (1 : ℤ) else 2) := by
        rw [ha, sum_range_one, add_zero, a_in_run m 0 (by rw [ha]; omega)]
        split_ifs <;> simp
      have hL1 : L (m + 1) = L m + 1 := by rw [L_succ, ha]
      have hP1 : P (m + 1) = P m := by rw [P_succ, ha]; simp
      have hLpow : (-1 : ℤ) ^ (L (m + 1)) = -(-1 : ℤ) ^ (L m) := by
        rw [hL1, pow_succ]; ring
      have hrel : (-1 : ℤ) ^ (L m) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (P m) := by
        rw [L_eq_add_P, pow_add]
      have hdelta : 4 * ((-1 : ℤ) ^ (L m) * (if m % 2 = 0 then (1 : ℤ) else 2)) +
          2 * (-1 : ℤ) ^ (P m) = 6 * (-1 : ℤ) ^ (L m) := by
        rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have hmod : (j + j) % 2 = 0 := by omega
          have hev : Even (j + j) := ⟨j, rfl⟩
          rw [if_pos hmod, hrel, hev.neg_one_pow, one_mul]
          ring
        · have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
          have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
          rw [if_neg hmod, hrel, hodd.neg_one_pow]
          ring
      rw [hD, hsum, hR, hLpow, hP1]
      linarith
    · have hsum : (∑ t ∈ range (a (m + 1)), (-1 : ℤ) ^ (L m + t) * (a (L m + t + 1) : ℤ)) = 0 := by
        rw [ha, show (2 : ℕ) = 1 + 1 by rfl, sum_range_succ, sum_range_one, add_zero,
          a_in_run m 0 (by rw [ha]; omega), a_in_run m 1 (by rw [ha]; omega), pow_succ]
        ring
      have hL1 : L (m + 1) = L m + 2 := by rw [L_succ, ha]
      have hP1 : P (m + 1) = P m + 1 := by rw [P_succ, ha]; simp
      have hLpow : (-1 : ℤ) ^ (L (m + 1)) = (-1 : ℤ) ^ (L m) := by
        rw [hL1, pow_add]; norm_num
      have hPpow : (-1 : ℤ) ^ (P (m + 1)) = -(-1 : ℤ) ^ (P m) := by
        rw [hP1, pow_succ]; ring
      rw [hD, hsum, add_zero, hR, hLpow, hPpow]
      linarith

private lemma abs_D_LL_le (m : ℕ) : |D (L (L m))| ≤ |R m| + 2 := by
  have h := four_D_add_two_R m
  have hL : (-1 : ℤ) ^ (L m) = 1 ∨ (-1 : ℤ) ^ (L m) = -1 := neg_one_pow_eq_or ℤ (L m)
  have hP : (-1 : ℤ) ^ (P m) = 1 ∨ (-1 : ℤ) ^ (P m) = -1 := neg_one_pow_eq_or ℤ (P m)
  have hlo : 0 ≤ 4 * D (L (L m)) + 2 * R m := by
    rcases hL with hL | hL <;> rcases hP with hP | hP <;> linarith
  have hhi : 4 * D (L (L m)) + 2 * R m ≤ 8 := by
    rcases hL with hL | hL <;> rcases hP with hP | hP <;> linarith
  have hR1 : -|R m| ≤ R m := neg_abs_le (R m)
  have hR2 : R m ≤ |R m| := le_abs_self (R m)
  rw [abs_le]
  constructor <;> linarith

private lemma abs_D_sub_le {N M : ℕ} (hMN : M ≤ N) :
    |D N - D M| ≤ ((N - M : ℕ) : ℤ) := by
  have hEq : M + (N - M) = N := Nat.add_sub_of_le hMN
  rw [← hEq, D, sum_range_add, ← D, add_sub_cancel_left, Nat.add_sub_cancel_left]
  calc |∑ x ∈ range (N - M), if a (M + x + 1) = 1 then (1 : ℤ) else -1|
      ≤ ∑ x ∈ range (N - M), |if a (M + x + 1) = 1 then (1 : ℤ) else -1| := abs_sum_le_sum_abs _ _
    _ = ∑ _x ∈ range (N - M), (1 : ℤ) := by
        refine sum_congr rfl fun x _ => ?_
        split_ifs <;> norm_num
    _ = ((N - M : ℕ) : ℤ) := by simp

private lemma ncard_ones_eq (N : ℕ) :
    (({n : ℕ | a n = 1} ∩ Set.Iio (N + 1)).ncard : ℤ) =
      (((range N).filter (fun n => a (n + 1) = 1)).card : ℤ) := by
  have hset : ({n : ℕ | a n = 1} ∩ Set.Iio (N + 1)) =
      (((range N).filter (fun n => a (n + 1) = 1)).image Nat.succ : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, coe_image, Set.mem_image,
      mem_coe, mem_filter, mem_range]
    constructor
    · rintro ⟨hx1, hxlt⟩
      cases x with
      | zero => rw [a_0] at hx1; omega
      | succ n => exact ⟨n, ⟨by omega, hx1⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hn1⟩, rfl⟩
      exact ⟨hn1, by omega⟩
  rw [hset, Set.ncard_coe_finset, card_image_of_injective _ Nat.succ_injective]

private lemma discrepancy_eq_D_sub_one (N : ℕ) :
    2 * ((({n : ℕ | a n = 1} ∩ Set.Iio (N + 1)).ncard : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) =
      D N - 1 := by
  rw [ncard_ones_eq]
  have hD : D N = 2 * (((range N).filter (fun n => a (n + 1) = 1)).card : ℤ) - (N : ℤ) := by
    induction N with
    | zero => simp [D]
    | succ N ih =>
      rw [D, sum_range_succ, ← D, ih, range_add_one, filter_insert]
      by_cases h1 : a (N + 1) = 1
      · rw [if_pos h1, if_pos h1, card_insert_of_notMem (by simp)]
        push_cast; ring
      · rw [if_neg h1, if_neg h1]
        push_cast; ring
  push_cast
  linarith

end OMA_OeisA2_density_one_R3_H1

theorem OMA.solution : OMA.R_OeisA2_density_one_R3.H1 := by
  intro b
  cases b with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp
  | succ N =>
    have hex : ∃ m : ℕ, N < OMA_OeisA2_density_one_R3_H1.L
        (OMA_OeisA2_density_one_R3_H1.L (m + 1)) := by
      refine ⟨N, ?_⟩
      have h1 := OMA_OeisA2_density_one_R3_H1.L_ge (N + 1)
      have h2 := OMA_OeisA2_density_one_R3_H1.L_ge (OMA_OeisA2_density_one_R3_H1.L (N + 1))
      omega
    let m := Nat.find hex
    have hm_gt : N < OMA_OeisA2_density_one_R3_H1.L
        (OMA_OeisA2_density_one_R3_H1.L (m + 1)) := Nat.find_spec hex
    have hm_le : OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m) ≤ N := by
      cases hm0 : m with
      | zero =>
        simp [OMA_OeisA2_density_one_R3_H1.L_zero]
      | succ m' =>
        have hmin := Nat.find_min hex (show m' < m by omega)
        omega
    have hm_le_b : m ≤ N + 1 := by
      have h1 := OMA_OeisA2_density_one_R3_H1.L_ge m
      have h2 := OMA_OeisA2_density_one_R3_H1.L_ge (OMA_OeisA2_density_one_R3_H1.L m)
      omega
    refine ⟨m, hm_le_b, ?_⟩
    rw [OMA_OeisA2_density_one_R3_H1.discrepancy_eq_D_sub_one N]
    have hgap : N - OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m) ≤ 3 := by
      have h1 := OMA_OeisA2_density_one_R3_H1.L_succ_le m
      have h2 := OMA_OeisA2_density_one_R3_H1.L_mono h1
      have h3 := OMA_OeisA2_density_one_R3_H1.L_succ_le (OMA_OeisA2_density_one_R3_H1.L m)
      have h4 := OMA_OeisA2_density_one_R3_H1.L_succ_le (OMA_OeisA2_density_one_R3_H1.L m + 1)
      rw [show OMA_OeisA2_density_one_R3_H1.L m + 1 + 1 =
        OMA_OeisA2_density_one_R3_H1.L m + 2 by omega] at h4
      omega
    have hdiff := OMA_OeisA2_density_one_R3_H1.abs_D_sub_le hm_le
    have hD_le := OMA_OeisA2_density_one_R3_H1.abs_D_LL_le m
    have hgapZ : ((N - OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m) : ℕ) : ℤ) ≤ 3 := by
      exact_mod_cast hgap
    change |OMA_OeisA2_density_one_R3_H1.D N - 1| ≤ |OMA_OeisA2_density_one_R3_H1.R m| + 10
    have htri : |OMA_OeisA2_density_one_R3_H1.D N - 1| ≤
        |OMA_OeisA2_density_one_R3_H1.D N - OMA_OeisA2_density_one_R3_H1.D
            (OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m))| +
          |OMA_OeisA2_density_one_R3_H1.D
            (OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m))| + 1 := by
      have hsplit : OMA_OeisA2_density_one_R3_H1.D N - 1 =
          (OMA_OeisA2_density_one_R3_H1.D N -
            OMA_OeisA2_density_one_R3_H1.D
              (OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m))) +
          (OMA_OeisA2_density_one_R3_H1.D
            (OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m)) - 1) := by ring
      rw [hsplit]
      have h1 := abs_add_le
        (OMA_OeisA2_density_one_R3_H1.D N -
          OMA_OeisA2_density_one_R3_H1.D
            (OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m)))
        (OMA_OeisA2_density_one_R3_H1.D
          (OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m)) - 1)
      have h2 := abs_sub
        (OMA_OeisA2_density_one_R3_H1.D
          (OMA_OeisA2_density_one_R3_H1.L (OMA_OeisA2_density_one_R3_H1.L m))) 1
      norm_num at h2
      linarith
    linarith
