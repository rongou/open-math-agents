import OMAReductions.R_grid_prime_labeling_R1_H1_R1
import Mathlib

-- Step grid-prime-labeling.R1.H1.R1.H1
-- Credit: @YevhenDiachenko0
-- Proof: a finite check. For every n in 1..4096 some t < n has t = 0 or 2t+1 prime, and
-- 2n+2t+1 prime (so its least factor is itself). A Boolean trial-division search, proved sound,
-- is evaluated by decide on 16 blocks of 256 values.

namespace OMA.P_GridPrimeR1H1R1H1

def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 => if p < d * d then true else (p % d != 0) && noDivFrom p (d + 1) fuel

def isPrimeB (p : ℕ) : Bool := 2 ≤ p && noDivFrom p 2 p

def searchT (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | t, fuel + 1 => ((t == 0 || isPrimeB (2 * t + 1)) && isPrimeB (2 * n + 2 * t + 1)) ||
      searchT n (t + 1) fuel

def witnessOK (n : ℕ) : Bool := searchT n 0 n

def rangeOK (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => witnessOK (a + k) && rangeOK a k

lemma noDivFrom_sound (p : ℕ) : ∀ fuel d, noDivFrom p d fuel = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDivFrom] at h
  | succ f ih =>
    intro d h m hdm hmp hmdvd
    unfold noDivFrom at h
    split_ifs at h with hlt
    · have := Nat.mul_le_mul hdm hdm
      omega
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · simp only [bne_iff_ne, ne_eq] at h1
        exact h1 (Nat.mod_eq_zero_of_dvd hmdvd)
      · exact ih (d + 1) h2 m hlt' hmp hmdvd

lemma isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hp
  have hmin := Nat.minFac_sq_le_self (by omega) hp
  have hmp : 2 ≤ p.minFac := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  exact noDivFrom_sound p p 2 hnd p.minFac hmp (by nlinarith [hmin]) (Nat.minFac_dvd p)

lemma searchT_sound (n : ℕ) : ∀ fuel t, searchT n t fuel = true → ∃ t', t ≤ t' ∧ t' < t + fuel ∧
    (t' = 0 ∨ (2*t'+1).Prime) ∧ 2*n-(2*t'+1) < (2*n+(2*t'+1)).minFac := by
  intro fuel
  induction fuel with
  | zero => intro t h; simp [searchT] at h
  | succ f ih =>
    intro t h
    simp only [searchT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · refine ⟨t, le_rfl, by omega, h1.imp_right (isPrimeB_sound _), ?_⟩
      have hp := isPrimeB_sound _ h2
      rw [show 2 * n + (2 * t + 1) = 2 * n + 2 * t + 1 by ring, hp.minFac_eq]
      omega
    · obtain ⟨t', h1, h2, h3⟩ := ih (t + 1) h
      exact ⟨t', by omega, by omega, h3⟩

lemma witness_sound (n : ℕ) (h : witnessOK n = true) : ∃ t < n,
    (t = 0 ∨ (2*t+1).Prime) ∧ 2*n-(2*t+1) < (2*n+(2*t+1)).minFac := by
  obtain ⟨t, _, h2, h3⟩ := searchT_sound n n 0 h
  exact ⟨t, by omega, h3⟩

lemma rangeOK_sound (a : ℕ) : ∀ len, rangeOK a len = true → ∀ i < len, witnessOK (a + i) = true := by
  intro len
  induction len with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro h i hi
    simp only [rangeOK, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact ih h.2 i hi'
    · exact h.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r0 : rangeOK (1 + 256 * 0) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r1 : rangeOK (1 + 256 * 1) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r2 : rangeOK (1 + 256 * 2) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r3 : rangeOK (1 + 256 * 3) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r4 : rangeOK (1 + 256 * 4) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r5 : rangeOK (1 + 256 * 5) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r6 : rangeOK (1 + 256 * 6) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r7 : rangeOK (1 + 256 * 7) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r8 : rangeOK (1 + 256 * 8) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r9 : rangeOK (1 + 256 * 9) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r10 : rangeOK (1 + 256 * 10) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r11 : rangeOK (1 + 256 * 11) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r12 : rangeOK (1 + 256 * 12) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r13 : rangeOK (1 + 256 * 13) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r14 : rangeOK (1 + 256 * 14) 256 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem r15 : rangeOK (1 + 256 * 15) 256 = true := by decide

theorem chunks : ∀ j < 16, rangeOK (1 + 256 * j) 256 = true := by
  intro j hj
  interval_cases j
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]

theorem h1 : OMA.R_grid_prime_labeling_R1_H1_R1.H1 := by
  intro n hn0 hn
  apply witness_sound
  have hj : (n - 1) / 256 < 16 := by omega
  have h := rangeOK_sound _ _ (chunks _ hj) ((n - 1) % 256) (Nat.mod_lt _ (by norm_num))
  have e : 1 + 256 * ((n - 1) / 256) + (n - 1) % 256 = n := by omega
  rwa [e] at h

end OMA.P_GridPrimeR1H1R1H1

theorem OMA.solution : OMA.R_grid_prime_labeling_R1_H1_R1.H1 :=
  OMA.P_GridPrimeR1H1R1H1.h1
