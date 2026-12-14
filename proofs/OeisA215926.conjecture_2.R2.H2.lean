import OMAReductions.R_OeisA215926_conjecture_2_R2
import Mathlib

-- Step OeisA215926.conjecture_2.R2.H2: hypothesis H2 of reduction OeisA215926.conjecture_2.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OeisA215926


namespace OMA.AuxStep

open Nat OeisA215926

lemma bound {k n d : ℕ} (hn : 0 < n) (hk : k.Deficient)
    (hd : d ∣ k * n) (hp : 0 < d) (hs : 2 * d ≤ ∑ i ∈ d.divisors, i) :
    a n ≤ k := by
  have hkn := Nat.mul_pos hk.pos hn
  have hi : (2 : ℚ) ≤ d.abundancyIndex := by
    rw [abundancyIndex, le_div_iff₀ (by positivity)]
    exact_mod_cast hs
  have hj := hi.trans (abundancyIndex_le_of_dvd hkn.ne' hd)
  apply Nat.sInf_le
  refine ⟨hk, ?_⟩
  rcases hj.eq_or_lt with he | hl
  · left
    rw [perfect_iff_sum_divisors_eq_two_mul hkn]
    rw [abundancyIndex, eq_div_iff (by positivity)] at he
    exact_mod_cast he.symm
  · exact Or.inr (abundant_iff_two_lt_abundancyIndex.mpr hl)

end OMA.AuxStep

open Nat OeisA215926

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R2.H2 := by
  intro m hm n hn ha
  have hn' : 0 < n := by omega
  cases m with
  | zero => omega
  | succ r =>
    by_cases he : 2 ∣ n
    · have h := OMA.AuxStep.bound hn' deficient_three
        (show 6 ∣ 3 * n from Nat.mul_dvd_mul_left 3 he) (by decide) (by decide)
      rw [ha] at h
      cases r with
      | zero =>
        have hne : n ≠ 2 := by
          rintro rfl
          rw [a_2] at ha
          contradiction
        exact le_trans (show nextPrimeTwoPow 1 ≤ 3 from
          Nat.sInf_le ⟨by decide, prime_three⟩) (by omega)
      | succ r =>
        rw [pow_succ, pow_succ] at h
        have : 0 < 2 ^ r := by positivity
        omega
    let p := n.minFac
    have hp : p.Prime := minFac_prime (by omega)
    have hd : p ∣ n := minFac_dvd n
    have hc : Coprime 2 p := prime_two.coprime_iff_not_dvd.mpr
      (fun h => he (dvd_trans h hd))
    by_cases hl : 2 ^ (r + 1) < p
    · exact le_trans (show nextPrimeTwoPow (r + 1) ≤ p from
        Nat.sInf_le ⟨hl, hp⟩) (minFac_le hn')
    have hne : p ≠ 2 ^ (r + 1) := by
      intro h
      apply he
      apply dvd_trans _ hd
      rw [h, pow_succ]
      exact dvd_mul_left _ _
    have hs : 2 * (2 ^ r * p) ≤ ∑ i ∈ (2 ^ r * p).divisors, i := by
      rw [(hc.pow_left r).sum_divisors_mul, sum_divisors_prime_pow prime_two,
        hp.divisors, Finset.sum_pair hp.ne_one.symm]
      have hg : (∑ i ∈ Finset.range (r + 1), 2 ^ i) + 1 = 2 ^ (r + 1) := by
        suffices ∀ j : ℕ, (∑ i ∈ Finset.range j, 2 ^ i) + 1 = 2 ^ j from this _
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have hb : p + 1 ≤ 2 ^ (r + 1) := by omega
      rw [pow_succ] at hb hg
      nlinarith
    have h := OMA.AuxStep.bound hn' (prime_two.deficient_pow (m := r))
      (Nat.mul_dvd_mul_left _ hd) (Nat.mul_pos (by positivity) hp.pos) hs
    rw [ha, pow_succ] at h
    have : 0 < 2 ^ r := by positivity
    omega
