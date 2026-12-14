import OMAStatements.S_mo_103885

open scoped BigOperators
open Finset Filter

namespace OMA

lemma mo103885_prime_count (m : ℕ) : ((2*m+1).primesBelow).card ≤ m := by
  calc
    ((2*m+1).primesBelow).card ≤ (range m).card := by
      apply card_le_card_of_injOn (fun p : ℕ => (p-1)/2)
      · intro p hp
        have h := (Nat.mem_primesBelow.mp hp).1
        change (p-1)/2 ∈ range m
        rw [mem_range]
        have h₂ := (Nat.mem_primesBelow.mp hp).2.two_le
        omega
      · intro p hp q hq he
        change (p-1)/2 = (q-1)/2 at he
        have hp' := (Nat.mem_primesBelow.mp hp).2
        have hq' := (Nat.mem_primesBelow.mp hq).2
        have hp2 := hp'.two_le
        have hq2 := hq'.two_le
        rcases hp'.eq_two_or_odd with e | hu <;>
          rcases hq'.eq_two_or_odd with f | hv <;> omega
    _ = m := card_range m

lemma mo103885_growth : ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
    4 * (2 : ℝ)^t * (t : ℝ) < Real.exp (t : ℝ) := by
  let d : ℝ := 1 - Real.log 2
  have hd : 0 < d := by
    have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 2) Real.exp_one_gt_two
    rw [Real.log_exp] at hh
    dsimp [d]
    linarith
  have harg : Tendsto (fun t : ℕ => d * (t : ℝ)) atTop atTop :=
    (tendsto_id.const_mul_atTop hd).comp tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_exp_div_pow_atTop 1).comp harg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop (4 / d))
  refine ⟨max 1 N, fun t htN => ?_⟩
  have htr : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hh := hN t ((le_max_right 1 N).trans htN)
  change 4 / d < Real.exp (d*(t:ℝ)) / (d*(t:ℝ))^1 at hh
  rw [pow_one] at hh
  have hl : 4 * (t:ℝ) < Real.exp (d*(t:ℝ)) := by
    have h := (lt_div_iff₀ (mul_pos hd htr)).mp hh
    rwa [← mul_assoc, div_mul_cancel₀ _ hd.ne'] at h
  have hpow : (2:ℝ)^t = Real.exp (Real.log 2 * (t:ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  calc
    4 * (2:ℝ)^t * (t:ℝ) = (4*(t:ℝ)) * (2:ℝ)^t := by ring
    _ < Real.exp (d*t) * (2:ℝ)^t := mul_lt_mul_of_pos_right hl (by positivity)
    _ = Real.exp (t:ℝ) := by
      rw [hpow, ← Real.exp_add]
      congr 1
      dsimp [d]
      ring

lemma mo103885_sqrt (A m : ℕ) (hm : 0 < m)
    (h : 4 * (2^m)^2 * (2*m) < A) : 2^m * (A*(2*m)).sqrt < A-1 := by
  have hP : 0 < ((2:ℕ)^m)^2 * (2*m) := by positivity
  have hA : 2 ≤ A := by
    rw [mul_assoc] at h
    omega
  by_contra! hbad
  have hmul : A ≤ 2 * (2^m * (A*(2*m)).sqrt) := by omega
  have hh : A^2 < A^2 := calc
    A^2 ≤ (2 * (2^m * (A*(2*m)).sqrt))^2 := Nat.pow_le_pow_left hmul _
    _ = 4*(2^m)^2 * (A*(2*m)).sqrt^2 := by ring
    _ ≤ 4*(2^m)^2 * (A*(2*m)) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = (4*(2^m)^2*(2*m))*A := by ring
    _ < A^2 := by simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right h (by omega : 0 < A)
  exact (lt_irrefl _ hh)

lemma mo103885_count (A m k : ℕ) (hk : 0 < k)
    (hc : 2^m * (A*(2*m)).sqrt < A-1) :
    ∃ y : ℕ, 0 < y ∧ y < A ∧ ¬ ∃ s : ℕ, s < 2*m ∧
      (∏ j ∈ range k, (y + A * s + (j+1))) ∈ Nat.smoothNumbers (2*m+1) := by
  let T := Nat.smoothNumbersUpTo (A*(2*m)) (2*m+1)
  let S := T.image (fun n => (n-1)%A)
  have hS : S.card < A-1 := calc
    S.card ≤ T.card := card_image_le
    _ ≤ 2 ^ ((2*m+1).primesBelow).card * (A*(2*m)).sqrt := Nat.smoothNumbersUpTo_card_le _ _
    _ ≤ 2^m * (A*(2*m)).sqrt := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (mo103885_prime_count m))
    _ < A-1 := hc
  have hex : ∃ y ∈ Ioo 0 A, y ∉ S := by
    by_contra! h
    have hh := card_le_card (s := Ioo 0 A) (t := S) h
    rw [Nat.card_Ioo, Nat.sub_zero] at hh
    omega
  obtain ⟨y, hy, hyS⟩ := hex
  obtain ⟨hy0, hyA⟩ := mem_Ioo.mp hy
  refine ⟨y, hy0, hyA, ?_⟩
  rintro ⟨s, hsm, hs⟩
  apply hyS
  refine mem_image.mpr ⟨y + A*s + 1, Nat.mem_smoothNumbersUpTo.mpr ⟨?_, ?_⟩, ?_⟩
  · calc
      y + A*s + 1 ≤ A*(s+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ A*(2*m) := Nat.mul_le_mul_left A (by omega)
  · apply Nat.mem_smoothNumbers_of_dvd hs
    exact dvd_prod_of_mem (fun j : ℕ => y + A*s + (j+1)) (mem_range.mpr hk)
  · rw [Nat.add_sub_cancel, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero,
      Nat.mod_mod, Nat.mod_eq_of_lt hyA]

lemma mo103885_choose_A (k : ℕ) (hk : 0 < k) : ∃ A : ℕ,
    0 < A ∧ Real.exp ((2 : ℝ)^k) ≤ (A : ℝ) ∧
    (A : ℝ) ≤ 2 * Real.exp ((2 : ℝ)^k) ∧ A ∈ Nat.smoothNumbers (2^k+1) := by
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near
    (Real.one_le_exp_iff.mpr (show 0 ≤ (2 : ℝ)^k by positivity)) (show (1:ℝ) < 2 by norm_num)
  refine ⟨2^(n+1), by positivity, ?_, ?_, ?_⟩
  · push_cast
    exact hn₂.le
  · push_cast
    rw [pow_succ, mul_comm ((2:ℝ)^n) 2]
    exact mul_le_mul_of_nonneg_left hn₁ (by norm_num)
  · apply Nat.mem_smoothNumbers'.mpr
    intro p hp hd
    rw [Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hd]
    have htwo : 2 ≤ (2:ℕ)^k := by
      cases k with
      | zero => omega
      | succ j =>
        rw [pow_succ]
        have : 0 < (2:ℕ)^j := by positivity
        omega
    omega

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_103885.main := by
  intro H
  obtain ⟨K, hK⟩ := H 1 2 (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := OMA.mo103885_growth
  let k := max K (max 1 N)
  have hKk : K ≤ k := le_max_left _ _
  have hk : 0 < k := by dsimp [k]; omega
  have hNk : N ≤ k := by dsimp [k]; omega
  obtain ⟨A, hA, hlow, hhigh, hsmooth⟩ := OMA.mo103885_choose_A k hk
  have hpowK (j : ℕ) : j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^j := by positivity
      omega
  have hh := hN (2^k) (hNk.trans (hpowK k))
  have hh' : 4 * (2 : ℝ)^(2^k : ℕ) * ((2 : ℝ)^k) < (A : ℝ) := by
    push_cast at hh
    exact hh.trans_le hlow
  have hnat : 4 * (2:ℕ)^(2^k) * (2^k) < A := by exact_mod_cast hh'
  let m : ℕ := 2^(k-1)
  have hm : 0 < m := by dsimp [m]; positivity
  have he : (2:ℕ)^k = 2*m := by
    have hkk : k-1+1 = k := by omega
    calc
      2^k = 2^(k-1+1) := by rw [hkk]
      _ = 2*m := by rw [pow_succ, Nat.mul_comm]
  rw [he, Nat.mul_comm 2 m, pow_mul, Nat.mul_comm m 2] at hnat
  obtain ⟨y, hy0, hyA, hy⟩ := OMA.mo103885_count A m k hk (OMA.mo103885_sqrt A m hm hnat)
  apply hy
  rw [← he]
  exact hK k hKk hk A hA (by simpa only [one_mul] using hlow) hhigh hsmooth y hy0 hyA
