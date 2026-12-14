import OMAStatements.S_oeis_a143902

namespace S02A143902

open OMA.S_oeis_a143902 Finset

def S (k : ℕ) : ℕ := ∑ m ∈ Icc 1 k, R m (k + 1 - m)

theorem step (k : ℕ) : S (k + 2) = S k + ∑ m ∈ Icc 1 k, m + (k + 1) + (k + 2) / 2 := by
  have : ∀ m ∈ Icc 1 k, R m (k + 2 + 1 - m) = R m (k + 1 - m) + m := fun m hm => by
    simp at hm; simp only [R, show k + 2 + 1 - m = k + 1 - m + 2 by omega, mul_add]; omega
  rw [S, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_congr rfl this, sum_add_distrib, S]
  simp [R]
  omega

theorem T (k : ℕ) : 12 * S k + 3 * (k % 2) * (k + 1) = k * (k + 1) * (k + 2) := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih _ =>
    have g : ∀ k, 2 * ∑ m ∈ Icc 1 k, m = k * (k + 1) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [sum_Icc_succ_top (by omega)]; linarith
    have := g k
    have : 2 * ((k + 2) / 2) + k % 2 = k + 2 := by omega
    rw [step, show (k + 2) % 2 = k % 2 by omega]
    nlinarith

end S02A143902

open OMA.S_oeis_a143902 S02A143902 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143902.main := by
  intro k hk
  change S k = _
  have hform (d : ℕ) (hd : d = 1 + 3 * (k % 2)) : (k + 1) * ((k + 1)^2 - d) / 12 = S k := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    have hs : 4 ≤ (k + 1)^2 := by nlinarith
    have hle : d ≤ (k + 1)^2 := by omega
    have he := congrArg ((k + 1) * ·) (Nat.sub_add_cancel hle)
    rw [hd] at he ⊢
    nlinarith [T k]
  symm
  unfold A006584
  split <;> exact hform _ (by omega)
