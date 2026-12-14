import OMAReductions.R_oeis_a101349_R1
import Mathlib

-- Step oeis-a101349.R1.H1: hypothesis H1 of reduction oeis-a101349.R1
-- Credit: @zhibuzhibu

namespace OMA.A101349FiniteCertificate

open OMA.S_oeis_a101349

/-- Check consecutive odd trial divisors, stopping beyond the square root. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if n < d * d then true
      else if n % d = 0 then false
      else trial n fuel (d + 2)

theorem trial_sound (n fuel d : ℕ) :
    trial n fuel d = true →
      ∀ i : ℕ, i < fuel →
        (d + 2 * i) * (d + 2 * i) ≤ n →
          ¬ (d + 2 * i) ∣ n := by
  induction fuel generalizing d with
  | zero =>
      intro _ i hi
      omega
  | succ fuel ih =>
      intro h i hi hsq hdvd
      by_cases hstop : n < d * d
      · have hdm : d ≤ d + 2 * i := by omega
        have hmul :
            d * d ≤ (d + 2 * i) * (d + 2 * i) :=
          Nat.mul_self_le_mul_self hdm
        omega
      · by_cases hmod : n % d = 0
        · simp [trial, hstop, hmod] at h
        · have htail : trial n fuel (d + 2) = true := by
            simpa only [trial, if_neg hstop, if_neg hmod] using h
          cases i with
          | zero =>
              have hdvd' : d ∣ n := by
                simpa using hdvd
              exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd')
          | succ i =>
              have hi' : i < fuel := by omega
              have hshift :
                  d + 2 * Nat.succ i = (d + 2) + 2 * i := by
                omega
              exact ih (d + 2) htail i hi'
                (by simpa only [hshift] using hsq)
                (by simpa only [hshift] using hdvd)

/-- The odd trial divisors are 3, 5, ..., 165. -/
def fastPrime (n : ℕ) : Bool :=
  if n = 2 then true
  else if n < 2 then false
  else if n % 2 = 0 then false
  else trial n 82 3

theorem fastPrime_sound {n : ℕ}
    (hn : n < 27458) (h : fastPrime n = true) :
    Nat.Prime n := by
  by_cases hn2 : n = 2
  · subst n
    exact Nat.prime_two
  have htwo : 2 ≤ n := by
    by_contra hsmall
    have hlt : n < 2 := by omega
    simp [fastPrime, hn2, hlt] at h
  have hmod : n % 2 ≠ 0 := by
    intro hz
    simp [fastPrime, hn2, not_lt.mpr htwo, hz] at h
  have ht : trial n 82 3 = true := by
    simpa only [fastPrime, if_neg hn2,
      if_neg (not_lt.mpr htwo), if_neg hmod] using h
  refine Nat.prime_def_le_sqrt.mpr ⟨htwo, ?_⟩
  intro m hm2 hmsqrt hdvd
  have hsq : m * m ≤ n := Nat.le_sqrt.mp hmsqrt
  have hmlt : m < 166 := by
    by_contra hlarge
    have hm166 : 166 ≤ m := by omega
    have hbig : 166 * 166 ≤ m * m :=
      Nat.mul_self_le_mul_self hm166
    norm_num at hbig
    omega
  by_cases heven : m % 2 = 0
  · have htwo_dvd : 2 ∣ m :=
      Nat.dvd_iff_mod_eq_zero.mpr heven
    exact hmod
      (Nat.dvd_iff_mod_eq_zero.mp (dvd_trans htwo_dvd hdvd))
  · have hrem : m % 2 = 1 := by
      have hlt : m % 2 < 2 :=
        Nat.mod_lt m (by decide : 0 < 2)
      omega
    have hdecomp : m % 2 + 2 * (m / 2) = m :=
      Nat.mod_add_div m 2
    let i : ℕ := m / 2 - 1
    have hform : m = 3 + 2 * i := by
      dsimp only [i]
      omega
    have hi : i < 82 := by omega
    have hnot : ¬ (3 + 2 * i) ∣ n :=
      trial_sound n 82 3 ht i hi
        (by simpa only [← hform] using hsq)
    exact hnot (by simpa only [← hform] using hdvd)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- Six independent computations, each containing at most 5000 inputs. -/
theorem fastPrime_count :
    Nat.count (fun m => fastPrime m = true) 27458 = 3001 := by
  let P : ℕ → Prop := fun m => fastPrime m = true
  have h5000 : Nat.count P 5000 = 669 := by
    decide +kernel
  have b5000 :
      Nat.count (fun m => P (5000 + m)) 5000 = 560 := by
    decide +kernel
  have b10000 :
      Nat.count (fun m => P (10000 + m)) 5000 = 525 := by
    decide +kernel
  have b15000 :
      Nat.count (fun m => P (15000 + m)) 5000 = 508 := by
    decide +kernel
  have b20000 :
      Nat.count (fun m => P (20000 + m)) 5000 = 500 := by
    decide +kernel
  have b25000 :
      Nat.count (fun m => P (25000 + m)) 2458 = 239 := by
    decide +kernel
  have h10000 : Nat.count P 10000 = 1229 := by
    simpa only [h5000, b5000] using
      (Nat.count_add P 5000 5000)
  have h15000 : Nat.count P 15000 = 1754 := by
    simpa only [h10000, b10000] using
      (Nat.count_add P 10000 5000)
  have h20000 : Nat.count P 20000 = 2262 := by
    simpa only [h15000, b15000] using
      (Nat.count_add P 15000 5000)
  have h25000 : Nat.count P 25000 = 2762 := by
    simpa only [h20000, b20000] using
      (Nat.count_add P 20000 5000)
  simpa only [h25000, b25000] using
    (Nat.count_add P 25000 2458)

theorem prime_count_lower :
    3000 < Nat.count Nat.Prime 27458 := by
  have hle :
      Nat.count (fun m => fastPrime m = true) 27458 ≤
        Nat.count Nat.Prime 27458 := by
    exact Nat.count_mono_left
      (p := fun m => fastPrime m = true)
      (q := Nat.Prime)
      (n := 27458)
      (fun m hm hp => fastPrime_sound hm hp)
  rw [fastPrime_count] at hle
  exact lt_of_lt_of_le (by decide : 3000 < 3001) hle

def cubeWitness : ℕ → ℕ
  | 1 => 2
  | 2 => 11
  | 3 => 29
  | 4 => 67
  | 5 => 127
  | 6 => 223
  | 7 => 347
  | 8 => 521
  | 9 => 733
  | 10 => 1009
  | 11 => 1361
  | 12 => 1733
  | 13 => 2203
  | 14 => 2749
  | 15 => 3389
  | 16 => 4099
  | 17 => 4919
  | 18 => 5839
  | 19 => 6863
  | 20 => 8009
  | 21 => 9277
  | 22 => 10651
  | 23 => 12197
  | 24 => 13829
  | 25 => 15629
  | 26 => 17579
  | 27 => 19687
  | 28 => 21961
  | 29 => 24391
  | 30 => 27011
  | _ => 0

set_option maxHeartbeats 0 in
theorem cubeWitness_spec {k : ℕ}
    (hk1 : 1 ≤ k) (hk30 : k ≤ 30) :
    Nat.Prime (cubeWitness k) ∧
      k ^ 3 < cubeWitness k ∧
      cubeWitness k < (k + 1) ^ 3 := by
  interval_cases k <;> norm_num [cubeWitness]

theorem gap_card_le_one (n : ℕ) (hn : 1 ≤ n)
    (hupper : prime (n + 1) < 27458) :
    a n ≤ 1 := by
  let s : Set ℕ :=
    {k | prime n < k ^ 3 ∧ k ^ 3 < prime (n + 1)}
  have bounds {k : ℕ} (hk : k ∈ s) :
      1 ≤ k ∧ k ≤ 30 := by
    change prime n < k ^ 3 ∧ k ^ 3 < prime (n + 1) at hk
    constructor
    · by_contra h
      have hk0 : k = 0 := by omega
      have hlt := hk.1
      simp [hk0] at hlt
    · by_contra h
      have h31 : 31 ≤ k := by omega
      have hpow : 31 ^ 3 ≤ k ^ 3 :=
        Nat.pow_le_pow_left h31 3
      have hcube : k ^ 3 < 27458 :=
        lt_trans hk.2 hupper
      norm_num at hpow
      omega
  have hgap {k l : ℕ}
      (hk : k ∈ s) (hl : l ∈ s) (hkl : k < l) :
      False := by
    obtain ⟨hk1, hk30⟩ := bounds hk
    obtain ⟨hp, hkp, hpk⟩ := cubeWitness_spec hk1 hk30
    change prime n < k ^ 3 ∧ k ^ 3 < prime (n + 1) at hk
    change prime n < l ^ 3 ∧ l ^ 3 < prime (n + 1) at hl
    have hpow : (k + 1) ^ 3 ≤ l ^ 3 :=
      Nat.pow_le_pow_left (by omega : k + 1 ≤ l) 3
    have hpLower : prime n < cubeWitness k :=
      lt_trans hk.1 hkp
    have hpUpper : cubeWitness k < prime (n + 1) :=
      lt_trans (lt_of_lt_of_le hpk hpow) hl.2
    have hup :
        cubeWitness k < Nat.nth Nat.Prime ((n - 1) + 1) := by
      simpa only [prime, Nat.add_sub_cancel,
        Nat.sub_add_cancel hn] using hpUpper
    have hpLe : cubeWitness k ≤ prime n :=
      Nat.le_nth_of_lt_nth_succ hup hp
    exact (not_lt_of_ge hpLe) hpLower
  have hs : s.Subsingleton := by
    intro k hk l hl
    rcases lt_trichotomy k l with h | h | h
    · exact (hgap hk hl h).elim
    · exact h
    · exact (hgap hl hk h).elim
  change s.ncard ≤ 1
  exact (Set.ncard_le_one hs.finite).2
    (fun k hk l hl => hs hk hl)

end OMA.A101349FiniteCertificate

theorem OMA.solution : OMA.R_oeis_a101349_R1.H1 := by
  intro n hn hmax
  apply OMA.A101349FiniteCertificate.gap_card_le_one n hn
  unfold OMA.S_oeis_a101349.prime
  apply Nat.nth_lt_of_lt_count
  exact lt_of_le_of_lt
    (by omega : n + 1 - 1 ≤ 3000)
    OMA.A101349FiniteCertificate.prime_count_lower
