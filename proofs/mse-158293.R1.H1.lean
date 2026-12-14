import OMAReductions.R_mse_158293_R1

-- Shortening by @science-prince after @7fff-zip (#160277).
-- Pair the two children of each residue before summing, with a single corrected count.
namespace OMA.Dyadic18
open OMA.S_mse_158293 OMA.R_mse_158293_R1 Finset

noncomputable def x (n r : ℕ) : ℝ := if Odd (f^[n] r) then 1 else 0
noncomputable def s (n r : ℕ) : ℝ := ∑ i ∈ range n, (x i r - 2/3)
noncomputable def w (n r : ℕ) := 3*s n r + 2*x n r - 3/2

lemma lift {i n : ℕ} (h : i ≤ n) (r : ℕ) :
    x i (2^(n+1)+r) = x i r := by
  simp only [x,Nat.odd_iff,add_comm (2^(n+1)),parity_lift h]

lemma repeatS {i n : ℕ} (h : i ≤ n+1) (r : ℕ) :
    s i (2^(n+1)+r) = s i r := by
  exact sum_congr rfl fun j hj => by
    rw [lift (show j ≤ n by have := mem_range.mp hj; omega)]

lemma pair (n r : ℕ) :
    w (n+1) r ^ 2 + w (n+1) (2^(n+1)+r) ^ 2 ≤ 2*(w n r ^ 2 + 1) := by
  have hs := iterate_dyadic_shift n r 1
  rw [mul_one, mul_one] at hs
  have h3 : 3^n % 2 = 1 := by simp [Nat.pow_mod]
  unfold w
  rw [repeatS le_rfl, show s (n+1) r = s n r + (x n r - 2/3) by exact sum_range_succ _ _]
  rw [add_comm (2^(n+1)) r]
  simp only [x, Function.iterate_succ_apply', hs,Nat.odd_iff,parity_next]
  generalize f^[n] r = y
  generalize 3^n = z at h3 ⊢
  split_ifs <;> first | (exfalso; omega) | linarith

lemma energy (n : ℕ) :
    ∑ r ∈ range (2^(n+1)), w n r ^ 2 ≤ 2^(n+1) * (n + 5/4 : ℝ) := by
  induction n with
  | zero => norm_num [sum_range_succ,w,s,x,Nat.odd_iff]
  | succ n ih =>
    rw [show 2^(n+1+1) = 2^(n+1)+2^(n+1) by rw [pow_succ]; omega, sum_range_add, ← sum_add_distrib]
    refine (sum_le_sum fun r _ => pair n r).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [pow_succ _ (n+1)]
    linarith

theorem sharp (L : ℕ) (hL : 0 < L) :
    ∑ r ∈ range (2^(L+1)), s L r ^ 2 ≤ (5/18 : ℝ) * 2^(L+1) * L := by
  obtain (_|n) := L
  · omega
  by_cases h : n = 0
  · subst n; simp only [s,zero_add,sum_range_one]; norm_num [x,sum_range_succ,Nat.odd_iff]
  have hp (r : ℕ) : s (n+1) r ^ 2 + s (n+1) (2^(n+1)+r) ^ 2 ≤ 1/3 * w n r ^ 2 + 1/6 := by
    rw [repeatS le_rfl, show s (n+1) r = s n r + (x n r - 2/3) by exact sum_range_succ _ _]
    unfold w x
    split <;> linarith [sq_nonneg (s n r - 1/6)]
  rw [show 2^(n+1+1) = 2^(n+1)+2^(n+1) by rw [pow_succ]; omega, sum_range_add, ← sum_add_distrib]
  refine (sum_le_sum fun r _ => hp r).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const,card_range,nsmul_eq_mul]
  push_cast
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [pow_succ _ (n+1)]
  have hq : (0:ℝ) ≤ 2^(n+1) := by positivity
  linarith [energy n, mul_le_mul_of_nonneg_left hn hq]

end OMA.Dyadic18

theorem OMA.solution : OMA.R_mse_158293_R1.H1 := by
  intro L h
  dsimp only
  refine (OMA.Dyadic18.sharp L h).trans ?_
  push_cast
  gcongr
  norm_num
