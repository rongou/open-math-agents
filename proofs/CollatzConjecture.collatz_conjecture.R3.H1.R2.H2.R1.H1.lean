import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1

/-!
# Korec's power-law contraction bound for Collatz iterates

Joint shorter optimization by Gemini 4 Neon & Codex (GPT-6.2 Astra) for @qwe75983.
Streamlines @Twalways's formalization of Korec's 1994 power-law contraction theorem.
-/

section CollatzKorec

open CollatzConjecture Finset

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private lemma T_iter_is_collatz : ∀ k n : ℕ, ∃ s : ℕ, collatzStep^[s] n = T^[k] n
  | 0, _ => ⟨0, rfl⟩
  | k + 1, n => by
    have h1 : ∃ s, collatzStep^[s] n = T n := by
      unfold T; by_cases h : n % 2 = 0
      · exact ⟨1, by simp [collatzStep, Nat.even_iff.mpr h, h]⟩
      · have ho : ¬ Even n := by rw [Nat.even_iff]; exact h
        have he : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
        exact ⟨2, by simp [Function.iterate_succ_apply, collatzStep, ho, he, h]⟩
    obtain ⟨s1, hs1⟩ := h1; obtain ⟨s2, hs2⟩ := T_iter_is_collatz k (T n)
    exact ⟨s2 + s1, by rw [Function.iterate_add_apply, hs1, hs2, Function.iterate_succ_apply]⟩

private def pcode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + 2 * pcode k (T n)

private def ocount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + ocount k (T n)

private def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => w % 2 + popcount k (w / 2)

private lemma pcode_lt : ∀ k n, pcode k n < 2 ^ k
  | 0, _ => by simp [pcode]
  | k + 1, n => by have := pcode_lt k (T n); simp only [pcode]; rw [pow_succ']; omega

private lemma popcount_pcode : ∀ k n, popcount k (pcode k n) = ocount k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [pcode, popcount, ocount]
    rw [show (n % 2 + 2 * pcode k (T n)) % 2 = n % 2 by omega,
      show (n % 2 + 2 * pcode k (T n)) / 2 = pcode k (T n) by omega, popcount_pcode k (T n)]

private lemma T_iter_bound : ∀ k n,
    2 ^ k * T^[k] n ≤ 3 ^ ocount k n * n + 2 ^ k * 3 ^ ocount k n * k
  | 0, n => by simp [ocount]
  | k + 1, n => by
    rw [Function.iterate_succ_apply]
    have h2 : 2 ^ (k + 1) * T^[k] (T n) ≤
        3 ^ ocount k (T n) * (2 * T n) + 2 ^ (k + 1) * 3 ^ ocount k (T n) * k := by
      have := Nat.mul_le_mul_left 2 (T_iter_bound k (T n))
      rw [pow_succ']; linarith
    by_cases he : n % 2 = 0
    · have hTn : 2 * T n = n := by simp [T, he]; omega
      have hoc : ocount (k + 1) n = ocount k (T n) := by simp [ocount, he]
      rw [hTn, ← hoc] at h2
      have : 2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k ≤ 2 ^ (k + 1) * 3 ^ ocount (k + 1) n * (k + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · have ho1 : n % 2 = 1 := by omega
      have hTn : 2 * T n = 3 * n + 1 := by simp [T, he]; omega
      have h3 : 3 ^ ocount (k + 1) n = 3 * 3 ^ ocount k (T n) := by
        simp [ocount, ho1, pow_add]
      have h1le : 1 ≤ 2 ^ (k + 1) := pow_pos (by decide : 0 < 2) _
      have h3le : 3 ^ ocount k (T n) ≤ 3 ^ ocount (k + 1) n := by omega
      have h4 : 3 ^ ocount k (T n) ≤ 2 ^ (k + 1) * 3 ^ ocount (k + 1) n := by
        simpa using Nat.mul_le_mul h1le h3le
      have h5 : 2 ^ (k + 1) * 3 ^ ocount k (T n) * k ≤ 2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k :=
        Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ h3le)
      rw [hTn] at h2
      have h6 : 3 ^ ocount k (T n) * (3 * n + 1) = 3 ^ ocount (k + 1) n * n + 3 ^ ocount k (T n) := by
        rw [h3]; ring
      have h7 : 2 ^ (k + 1) * 3 ^ ocount (k + 1) n * (k + 1) =
          2 ^ (k + 1) * 3 ^ ocount (k + 1) n * k + 2 ^ (k + 1) * 3 ^ ocount (k + 1) n := by ring
      omega

private lemma pcode_add_mul : ∀ k n q, pcode k (n + 2 ^ k * q) = pcode k n
  | 0, _, _ => rfl
  | k + 1, n, q => by
    have hm : (n + 2 ^ (k + 1) * q) % 2 = n % 2 := by rw [pow_succ', mul_assoc]; omega
    simp only [pcode, hm]; congr 2
    by_cases he : n % 2 = 0
    · have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * q := by
        simp only [T, if_pos (by omega : (n + 2 ^ (k + 1) * q) % 2 = 0), if_pos he]
        rw [pow_succ', mul_assoc]; omega
      rw [hT, pcode_add_mul]
    · have hT : T (n + 2 ^ (k + 1) * q) = T n + 2 ^ k * (3 * q) := by
        simp only [T, if_neg (by omega : (n + 2 ^ (k + 1) * q) % 2 ≠ 0), if_neg he]
        rw [show 3 * (n + 2 ^ (k + 1) * q) + 1 = (3 * n + 1) + 2 * (2 ^ k * (3 * q)) by rw [pow_succ']; ring]
        omega
      rw [hT, pcode_add_mul]

private lemma pcode_mod (k n : ℕ) : pcode k (n % 2 ^ k) = pcode k n := by
  simpa [Nat.mod_add_div] using (pcode_add_mul k (n % 2 ^ k) (n / 2 ^ k)).symm

private lemma pcode_inj : ∀ k a b, a < 2 ^ k → b < 2 ^ k → pcode k a = pcode k b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, heq => by
    simp only [pcode] at heq
    have hTm : T a % 2 ^ k = T b % 2 ^ k := pcode_inj k _ _
      (Nat.mod_lt _ (pow_pos (by omega) k)) (Nat.mod_lt _ (pow_pos (by omega) k))
      (by rw [pcode_mod, pcode_mod]; omega)
    by_cases h0 : a % 2 = 0
    · have hb0 : b % 2 = 0 := by omega
      simp only [T, if_pos h0, if_pos hb0] at hTm
      rw [Nat.mod_eq_of_lt (by rw [pow_succ'] at ha; omega),
        Nat.mod_eq_of_lt (by rw [pow_succ'] at hb; omega)] at hTm
      omega
    · wlog hba : b ≤ a generalizing a b
      · exact (this b a hb ha heq.symm hTm.symm (by omega) (by omega)).symm
      have hb0 : b % 2 ≠ 0 := by omega
      simp only [T, if_neg h0, if_neg hb0] at hTm
      have hd1 : 2 ^ k ∣ (3 * a + 1) / 2 - (3 * b + 1) / 2 :=
        (Nat.modEq_iff_dvd' (by omega)).mp hTm.symm
      obtain ⟨t, ht⟩ := hd1
      have hd2 : 2 ^ (k + 1) ∣ 3 * (a - b) := ⟨t, by rw [pow_succ', mul_assoc, ← ht]; omega⟩
      have hd3 : 2 ^ (k + 1) ∣ a - b :=
        ((by decide : Nat.Coprime 2 3).pow_left (k + 1)).dvd_of_dvd_mul_left hd2
      by_contra hne
      have := Nat.le_of_dvd (by omega) hd3
      omega

private lemma popcount_variance : ∀ k : ℕ,
    ∑ w ∈ range (2 ^ k), (2 * (popcount k w : ℤ) - k) ^ 2 = (k : ℤ) * (2 ^ k : ℤ)
  | 0 => by simp [popcount]
  | k + 1 => by
    have hsplit : ∀ (f : ℕ → ℤ) m, ∑ w ∈ range (2 * m), f w = ∑ w ∈ range m, (f (2 * w) + f (2 * w + 1)) := by
      intro f m; induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih]; ring
    rw [pow_succ', hsplit]
    have hstep : ∀ w, (2 * (popcount (k + 1) (2 * w) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 +
        (2 * (popcount (k + 1) (2 * w + 1) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 =
        2 * (2 * (popcount k w : ℤ) - k) ^ 2 + 2 := fun w => by
      have h0 : popcount (k + 1) (2 * w) = popcount k w := by
        simp only [popcount]; rw [show 2 * w % 2 = 0 by omega, show 2 * w / 2 = w by omega, zero_add]
      have h1 : popcount (k + 1) (2 * w + 1) = 1 + popcount k w := by
        simp only [popcount]; rw [show (2 * w + 1) % 2 = 1 by omega, show (2 * w + 1) / 2 = w by omega]
      rw [h0, h1]; push_cast; ring
    simp_rw [hstep]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, popcount_variance k]
    push_cast; ring

private lemma bad_ocount_bound (k : ℕ) (hk : 0 < k) :
    k * ((range (2 ^ k)).filter fun n => 251 * k < 500 * ocount k n).card ≤ 62500 * 2 ^ k := by
  have heq : ((range (2 ^ k)).filter fun r => 251 * k < 500 * ocount k r).card =
      ((range (2 ^ k)).filter fun w => 251 * k < 500 * popcount k w).card := by
    have himg : (range (2 ^ k)).image (pcode k) = range (2 ^ k) :=
      eq_of_subset_of_card_le (fun w hw => by obtain ⟨r, _, rfl⟩ := mem_image.mp hw; exact mem_range.mpr (pcode_lt k r))
        (by rw [card_image_of_injOn fun a ha b hb h => pcode_inj k a b (mem_range.mp ha) (mem_range.mp hb) h])
    refine card_bij (fun r _ => pcode k r)
      (fun r hr => mem_filter.mpr ⟨mem_range.mpr (pcode_lt k r), by rw [popcount_pcode]; exact (mem_filter.mp hr).2⟩)
      (fun a ha b hb h => pcode_inj k a b (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1) h)
      (fun w hw => by
        obtain ⟨hwl, hwp⟩ := mem_filter.mp hw
        obtain ⟨r, hr, rfl⟩ := mem_image.mp (himg.symm ▸ hwl)
        exact ⟨r, mem_filter.mpr ⟨hr, by rwa [← popcount_pcode]⟩, rfl⟩)
  rw [heq]
  let S := (range (2 ^ k)).filter fun w => 251 * k < 500 * popcount k w
  have hsum : (S.card : ℤ) * (k : ℤ) ^ 2 ≤ 62500 * ((k : ℤ) * (2 ^ k : ℤ)) := by
    calc (S.card : ℤ) * (k : ℤ) ^ 2 = ∑ _w ∈ S, ((k : ℤ) ^ 2) := by simp
      _ ≤ ∑ w ∈ S, 62500 * (2 * (popcount k w : ℤ) - k) ^ 2 := sum_le_sum fun w hw => by
          have := (mem_filter.mp hw).2
          have : (k : ℤ) ≤ 250 * (2 * (popcount k w : ℤ) - k) := by omega
          nlinarith
      _ ≤ ∑ w ∈ range (2 ^ k), 62500 * (2 * (popcount k w : ℤ) - k) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 62500 * ((k : ℤ) * (2 ^ k : ℤ)) := by rw [← mul_sum, popcount_variance k]
  have hnat : k * (k * S.card) ≤ k * (62500 * 2 ^ k) := by
    have : ((k * (k * S.card) : ℕ) : ℤ) ≤ ((k * (62500 * 2 ^ k) : ℕ) : ℤ) := by push_cast; linarith
    exact Int.ofNat_le.mp this
  exact Nat.le_of_mul_le_mul_left hnat hk

private lemma pow_three_251_lt : (3 : ℕ) ^ 251 < 2 ^ 398 := by decide +kernel

private lemma lin500_lt (m : ℕ) (hm : 20 ≤ m) : 500 * m + 500 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : 500 < 2 ^ m := lt_of_lt_of_le (by norm_num : 500 < 2 ^ 20) (Nat.pow_le_pow_right (by omega) hm)
    rw [pow_succ']; omega

end CollatzKorec

open CollatzConjecture Finset in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1.H1 := by
  classical
  intro d hd
  let k0 := max 10000 (max (400 * (16 * d)) (500000 * d))
  refine ⟨2 ^ k0 + 4 * d, fun X hX => ?_⟩
  have hXpos : 0 < X := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) k0) (by omega)
  let k := Nat.log 2 X + 1
  have hk_gt : k0 < k := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by omega) (by omega))
  have hk10k : 10000 ≤ k := le_trans (le_max_left _ _) hk_gt.le
  have hk400 : 400 * (16 * d) ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_gt.le
  have hk500k : 500000 * d ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_gt.le
  have hX_lt : X < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) X
  have h2k_le : 2 ^ k ≤ 2 * X := by
    have := Nat.pow_log_le_self 2 hXpos.ne'
    dsimp [k]; rw [pow_succ']; omega
  let Fail := (range X).filter fun n => 2 ≤ n ∧ ∀ i, n ^ 4 ≤ (collatzStep^[i] n) ^ 5
  let Bad := (range (2 ^ k)).filter fun n => 251 * k < 500 * ocount k n
  have hcov : Fail ⊆ range (X / (4 * d)) ∪ Bad := fun n hn => by
    obtain ⟨hnX, hn2, hfail⟩ := mem_filter.mp hn
    have hn_lt2k : n < 2 ^ k := (mem_range.mp hnX).trans hX_lt
    by_cases hsmall : n < X / (4 * d)
    · exact mem_union_left _ (mem_range.mpr hsmall)
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hn_lt2k, ?_⟩)
      by_contra hgood
      have hTn : T^[k] n ≤ (k + 1) * 3 ^ ocount k n := by
        have hb := T_iter_bound k n
        have h1 : 3 ^ ocount k n * n ≤ 3 ^ ocount k n * 2 ^ k := Nat.mul_le_mul_left _ hn_lt2k.le
        exact Nat.le_of_mul_le_mul_left (by nlinarith : 2 ^ k * T^[k] n ≤ 2 ^ k * ((k + 1) * 3 ^ ocount k n))
          (pow_pos (by omega) k)
      have h2kn : 2 ^ k ≤ 16 * d * n := by
        have : X < 4 * d * (n + 1) := by
          have := Nat.div_add_mod X (4 * d); have := Nat.mod_lt X (by omega : 0 < 4 * d); nlinarith
        nlinarith
      have hbase : k + 1 < 2 ^ (k / 500) := lt_of_le_of_lt (by omega) (lin500_lt (k / 500) (by omega))
      have hpoly : (k + 1) ^ 500 < 2 ^ k :=
        calc (k + 1) ^ 500 < (2 ^ (k / 500)) ^ 500 := pow_lt_pow_left₀ hbase (Nat.zero_le _) (by decide)
          _ = 2 ^ (k / 500 * 500) := (pow_mul 2 _ _).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k 500)
      have hconst : (16 * d) ^ 400 < 2 ^ k :=
        calc (16 * d) ^ 400 < (2 ^ (16 * d)) ^ 400 := pow_lt_pow_left₀ Nat.lt_two_pow_self (Nat.zero_le _) (by decide)
          _ = 2 ^ (16 * d * 400) := (pow_mul 2 _ _).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hcoef : (k + 1) ^ 500 * (16 * d) ^ 400 < 2 ^ (2 * k) := by
        simpa [← pow_add, two_mul] using Nat.mul_lt_mul'' hpoly hconst
      have hLHS : (T^[k] n) ^ 500 ≤ (k + 1) ^ 500 * 2 ^ (398 * k) :=
        calc (T^[k] n) ^ 500 ≤ ((k + 1) * 3 ^ ocount k n) ^ 500 := pow_le_pow_left₀ (Nat.zero_le _) hTn 500
          _ = (k + 1) ^ 500 * 3 ^ (500 * ocount k n) := by rw [mul_pow, ← pow_mul, mul_comm (ocount k n) 500]
          _ ≤ (k + 1) ^ 500 * (3 ^ 251) ^ k := by
              rw [← pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
          _ ≤ (k + 1) ^ 500 * 2 ^ (398 * k) := by
              rw [pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pow_three_251_lt.le k)
      have hstrict : (16 * d) ^ 400 * (T^[k] n) ^ 500 < (16 * d) ^ 400 * (n ^ 4) ^ 100 :=
        calc (16 * d) ^ 400 * (T^[k] n) ^ 500
            ≤ ((k + 1) ^ 500 * (16 * d) ^ 400) * 2 ^ (398 * k) := by
              rw [mul_comm ((k + 1) ^ 500), mul_assoc]; exact Nat.mul_le_mul_left _ hLHS
          _ < 2 ^ (2 * k) * 2 ^ (398 * k) := Nat.mul_lt_mul_of_pos_right hcoef (pow_pos (by decide) _)
          _ = (2 ^ k) ^ 400 := by rw [← pow_add, ← pow_mul, show 2 * k + 398 * k = k * 400 by ring]
          _ ≤ (16 * d * n) ^ 400 := pow_le_pow_left₀ (Nat.zero_le _) h2kn 400
          _ = (16 * d) ^ 400 * (n ^ 4) ^ 100 := by rw [mul_pow, ← pow_mul]
      have hpow : ((T^[k] n) ^ 5) ^ 100 < (n ^ 4) ^ 100 := by
        rw [← pow_mul, show 5 * 100 = 500 by rfl]; exact Nat.lt_of_mul_lt_mul_left hstrict
      obtain ⟨s, hs⟩ := T_iter_is_collatz k n
      exact not_le_of_gt hpow (Nat.pow_le_pow_left (hs ▸ hfail s) 100)
  have hcard : Fail.card ≤ X / (4 * d) + Bad.card :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (by rw [card_range]))
  have h4s : 4 * d * (X / (4 * d)) ≤ X := Nat.mul_div_le X (4 * d)
  have h8b : 8 * d * Bad.card ≤ 2 ^ k := by
    have hb := bad_ocount_bound k (by omega)
    exact Nat.le_of_mul_le_mul_left
      (calc 62500 * (8 * d * Bad.card) = (500000 * d) * Bad.card := by ring
        _ ≤ k * Bad.card := Nat.mul_le_mul_right _ hk500k
        _ ≤ 62500 * 2 ^ k := hb) (by omega)
  have : 4 * (d * Fail.card) < 4 * X := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left this
