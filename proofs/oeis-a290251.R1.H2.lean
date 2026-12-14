import OMAReductions.R_oeis_a290251_R1
import Mathlib

-- Step oeis-a290251.R1.H2

namespace OMA.A290251H2

open OMA.S_oeis_a290251

theorem key : ∀ N r : ℕ, r < 2 ^ N → (Nat.digits 2 (2 ^ (N+1) + r)).count 0 = (Nat.digits 2 (2 ^ N + r)).count 0 + 1 := by
  intro N
  induction N with
  | zero => intro r hr; interval_cases r; simp
  | succ N ih =>
    intro r hr
    have h1 : 2 ^ (N+1+1) + r = 2 * (2 ^ (N+1) + r / 2) + r % 2 := by
      have := Nat.div_add_mod r 2; rw [pow_succ]; omega
    have h2 : 2 ^ (N+1) + r = 2 * (2 ^ N + r / 2) + r % 2 := by
      have := Nat.div_add_mod r 2; rw [pow_succ]; omega
    have hs : r / 2 < 2 ^ N := by rw [pow_succ] at hr; omega
    rw [h1, h2, Nat.digits_def' (by norm_num) (by positivity),
      Nat.digits_def' (b := 2) (n := 2 * (2 ^ N + r / 2) + r % 2) (by norm_num) (by positivity)]
    have e1 : (2 * (2 ^ (N+1) + r / 2) + r % 2) / 2 = 2 ^ (N+1) + r / 2 := by omega
    have e2 : (2 * (2 ^ N + r / 2) + r % 2) / 2 = 2 ^ N + r / 2 := by omega
    have e3 : (2 * (2 ^ (N+1) + r / 2) + r % 2) % 2 = r % 2 := by omega
    have e4 : (2 * (2 ^ N + r / 2) + r % 2) % 2 = r % 2 := by omega
    rw [e1, e2, e3, e4, List.count_cons, List.count_cons, ih _ hs]
    omega

theorem stepT (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ rowLen n) : T (n+1) k = T n k + 1 := by
  rcases n with _ | N
  · have : k = 1 := by simp [rowLen] at hkn; omega
    subst this
    simp [T, rowStart, a]
  · have hkN : k ≤ 2 ^ N := by simpa [rowLen] using hkn
    have hp : 0 < 2 ^ N := by positivity
    have hr : k - 1 < 2 ^ N := by omega
    have eA : rowStart (N + 1 + 1) + k - 1 = 2 ^ (N+1) + (k - 1) := by
      simp only [rowStart]; simp; omega
    have eB : rowStart (N + 1) + k - 1 = 2 ^ N + (k - 1) := by
      simp only [rowStart]; simp; omega
    unfold T
    rw [eA, eB, a, a, if_neg (by positivity), if_neg (by positivity), key N (k-1) hr]
    omega

theorem rowLen_mono (n : ℕ) : rowLen n ≤ rowLen (n+1) := by
  rcases n with _ | N
  · simp [rowLen]
  · simp only [rowLen]; simp [pow_succ]

end OMA.A290251H2

theorem OMA.solution : OMA.R_oeis_a290251_R1.H2 := by
  unfold OMA.R_oeis_a290251_R1.H2
  intro k hk m
  have hne : ({n : ℕ | k ≤ OMA.S_oeis_a290251.rowLen n} : Set ℕ).Nonempty := by
    refine ⟨k + 1, ?_⟩
    show k ≤ OMA.S_oeis_a290251.rowLen (k+1)
    simp only [OMA.S_oeis_a290251.rowLen]
    simpa using (Nat.lt_two_pow_self (n := k)).le
  have hmem : k ≤ OMA.S_oeis_a290251.rowLen (OMA.S_oeis_a290251.firstRow k) := Nat.sInf_mem hne
  have hle : ∀ m, k ≤ OMA.S_oeis_a290251.rowLen (OMA.S_oeis_a290251.firstRow k + m) := by
    intro m
    induction m with
    | zero => simpa using hmem
    | succ m ih => exact le_trans ih (OMA.A290251H2.rowLen_mono _)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, OMA.A290251H2.stepT _ k hk (hle m), ih]
    ring
