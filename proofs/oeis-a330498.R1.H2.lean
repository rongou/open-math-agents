import OMAReductions.R_oeis_a330498_R1
import Mathlib

-- Parent proof proofs/oeis-a330498.lean (merged; PR #122205 by @Air-crypto, see also #77408 by @SudharsanAnimations) reused below (OMA.solution renamed OMA.reusedParent).
section
open Finset Filter Topology

namespace RLC

end RLC
end
section

namespace RLB
open Finset

noncomputable def rho : ℝ := 1 - Real.exp (-1)
noncomputable def LR : PowerSeries ℝ := PowerSeries.mk fun m => if m = 0 then 0 else 1 / (m : ℝ)
noncomputable def P (n N : ℕ) : ℝ := rho ^ n * PowerSeries.coeff n (LR ^ N)

theorem rho_pos : 0 < rho := by
  unfold rho
  have : Real.exp (-1) < 1 := by
    simpa using Real.exp_lt_exp.mpr (show (-1:ℝ) < 0 by norm_num)
  linarith

theorem rho_lt_one : rho < 1 := by
  unfold rho; have := Real.exp_pos (-1); linarith

theorem LR_coeff (m : ℕ) : PowerSeries.coeff m LR = if m = 0 then 0 else 1 / (m : ℝ) := by
  simp [LR]

theorem cf_nonneg (n N : ℕ) : 0 ≤ PowerSeries.coeff n (LR ^ N) := by
  induction N generalizing n with
  | zero => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ N ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply sum_nonneg
    intro p _
    rw [LR_coeff]
    split_ifs
    · simp
    · exact mul_nonneg (ih _) (by positivity)

theorem cf_zero_of_lt (n N : ℕ) (h : n < N) : PowerSeries.coeff n (LR ^ N) = 0 := by
  induction N generalizing n with
  | zero => omega
  | succ N ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [LR_coeff]
    split_ifs with h0
    · simp
    · rw [ih p.1 (by omega)]; simp

theorem B1 (n N : ℕ) : 0 ≤ P n N ∧ (n < N → P n N = 0) := by
  refine ⟨mul_nonneg (pow_nonneg rho_pos.le _) (cf_nonneg n N), fun h => ?_⟩
  unfold P
  rw [cf_zero_of_lt n N h]; simp

theorem cf_pos (n N : ℕ) (h1 : 1 ≤ N) (h2 : N ≤ n) : 0 < PowerSeries.coeff n (LR ^ N) := by
  induction N, h1 using Nat.le_induction generalizing n with
  | base =>
    rw [pow_one, LR_coeff, if_neg (by omega)]; positivity
  | succ N hN ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_pos'
    · intro p _
      rw [LR_coeff]
      split_ifs
      · simp
      · exact mul_nonneg (cf_nonneg _ _) (by positivity)
    · refine ⟨(n - 1, 1), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp; omega
      · simp only
        rw [LR_coeff, if_neg (by omega)]
        exact mul_pos (ih _ (by omega)) (by norm_num)

theorem dLR : (PowerSeries.derivative ℝ) LR = PowerSeries.mk 1 := by
  ext m
  rw [PowerSeries.coeff_derivative, LR_coeff, if_neg (by omega)]
  simp
  field_simp

theorem one_sub_dLR : (1 - PowerSeries.X) * (PowerSeries.derivative ℝ) LR = 1 := by
  rw [dLR, mul_comm]
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℝ

theorem rec_cf (N : ℕ) (hN : 1 ≤ N) (n : ℕ) :
    ((n : ℝ) + 1) * PowerSeries.coeff (n + 1) (LR ^ N) =
      n * PowerSeries.coeff n (LR ^ N) + N * PowerSeries.coeff n (LR ^ (N - 1)) := by
  have h1 : (1 - PowerSeries.X) * (PowerSeries.derivative ℝ) (LR ^ N) = (N : PowerSeries ℝ) * LR ^ (N - 1) := by
    rw [PowerSeries.derivative_pow, ← mul_assoc, mul_comm (1 - PowerSeries.X), mul_assoc,
      mul_assoc, one_sub_dLR]
    simp
  have h2 := congrArg (PowerSeries.coeff n) h1
  rw [sub_mul, one_mul, map_sub] at h2
  have hc : PowerSeries.coeff n ((N : PowerSeries ℝ) * LR ^ (N - 1)) = N * PowerSeries.coeff n (LR ^ (N - 1)) := by
    rw [← map_natCast (PowerSeries.C : ℝ →+* PowerSeries ℝ) N, PowerSeries.coeff_C_mul]
  rw [hc, PowerSeries.coeff_derivative] at h2
  cases n with
  | zero =>
    simp at h2 ⊢
    linarith
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h2
    push_cast at h2 ⊢
    linarith

noncomputable abbrev cf (n N : ℕ) : ℝ := PowerSeries.coeff n (LR ^ N)

theorem two_step (n m : ℕ)
    (h1 : cf n m * cf n (m + 2) ≤ cf n (m + 1) ^ 2)
    (h2 : cf n (m + 1) * cf n (m + 3) ≤ cf n (m + 2) ^ 2) :
    cf n m * cf n (m + 3) ≤ cf n (m + 1) * cf n (m + 2) := by
  have n0 := cf_nonneg n m
  have n1 := cf_nonneg n (m + 1)
  have n2 := cf_nonneg n (m + 2)
  have n3 := cf_nonneg n (m + 3)
  by_cases hz1 : cf n (m + 1) = 0
  · have : n < m + 1 := by
      by_contra h
      have := cf_pos n (m + 1) (by omega) (by omega)
      exact this.ne' hz1
    have z : cf n (m + 3) = 0 := cf_zero_of_lt n (m + 3) (by omega)
    rw [z]; simp [hz1]
  by_cases hz2 : cf n (m + 2) = 0
  · have : n < m + 2 := by
      by_contra h
      have := cf_pos n (m + 2) (by omega) (by omega)
      exact this.ne' hz2
    have z : cf n (m + 3) = 0 := cf_zero_of_lt n (m + 3) (by omega)
    rw [z]; simp [hz2]
  have p1 : 0 < cf n (m + 1) := lt_of_le_of_ne n1 (Ne.symm hz1)
  have p2 : 0 < cf n (m + 2) := lt_of_le_of_ne n2 (Ne.symm hz2)
  have := mul_le_mul h1 h2 (mul_nonneg n1 n3) (sq_nonneg _)
  have h5 : (cf n m * cf n (m + 3)) * (cf n (m + 1) * cf n (m + 2)) ≤
      (cf n (m + 1) * cf n (m + 2)) * (cf n (m + 1) * cf n (m + 2)) := by nlinarith
  exact le_of_mul_le_mul_right h5 (mul_pos p1 p2)

theorem LC (n : ℕ) : ∀ N : ℕ, 1 ≤ N → cf n (N - 1) * cf n (N + 1) ≤ cf n N ^ 2 := by
  induction n with
  | zero =>
    intro N hN
    have z : cf 0 (N + 1) = 0 := cf_zero_of_lt 0 (N + 1) (by omega)
    rw [z]; simpa using sq_nonneg (cf 0 N)
  | succ n ih =>
    intro N hN
    have hnn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rcases Nat.lt_or_ge N 2 with hN2 | hN2
    · obtain rfl : N = 1 := by omega
      have : cf (n + 1) 0 = 0 := by simp [cf, PowerSeries.coeff_one]
      simp [this]
      exact sq_nonneg _
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
      have r1 := rec_cf (m + 1) (by omega) n
      have r2 := rec_cf (m + 2) (by omega) n
      have r3 := rec_cf (m + 3) (by omega) n
      simp only [Nat.add_sub_cancel] at r1 r2 r3
      have i1 : cf n m * cf n (m + 2) ≤ cf n (m + 1) ^ 2 := by
        have := ih (m + 1) (by omega); simpa using this
      have i2 : cf n (m + 1) * cf n (m + 3) ≤ cf n (m + 2) ^ 2 := by
        have := ih (m + 2) (by omega); simpa using this
      have i3 := two_step n m i1 i2
      have n0 := cf_nonneg n m
      have n1 := cf_nonneg n (m + 1)
      have n2 := cf_nonneg n (m + 2)
      have n3 := cf_nonneg n (m + 3)
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have key : (((n:ℝ) + 1) * cf (n + 1) (m + 1)) * (((n:ℝ) + 1) * cf (n + 1) (m + 3)) ≤
          (((n:ℝ) + 1) * cf (n + 1) (m + 2)) ^ 2 := by
        rw [r1, r2, r3]
        push_cast
        have t1 : 0 ≤ (n:ℝ) ^ 2 * (cf n (m + 2) ^ 2 - cf n (m + 1) * cf n (m + 3)) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        have t2 : 0 ≤ (n:ℝ) * ((m:ℝ) + 1) * (cf n (m + 1) * cf n (m + 2) - cf n m * cf n (m + 3)) :=
          mul_nonneg (mul_nonneg hn0 (by positivity)) (by linarith)
        have t3 : 0 ≤ ((m:ℝ) + 2) ^ 2 * (cf n (m + 1) ^ 2 - cf n m * cf n (m + 2)) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        have t4 : 0 ≤ cf n m * cf n (m + 2) := mul_nonneg n0 n2
        nlinarith
      have : cf (n + 1) (m + 1) * cf (n + 1) (m + 3) ≤ cf (n + 1) (m + 2) ^ 2 := by
        have h' : ((n:ℝ) + 1) ^ 2 * (cf (n + 1) (m + 1) * cf (n + 1) (m + 3)) ≤
            ((n:ℝ) + 1) ^ 2 * cf (n + 1) (m + 2) ^ 2 := by nlinarith [key]
        exact le_of_mul_le_mul_left h' (by positivity)
      exact this

theorem B2 (n N : ℕ) (h : 1 ≤ N) : P n (N - 1) * P n (N + 1) ≤ P n N ^ 2 := by
  have := LC n N h
  unfold P
  have h2 : 0 ≤ rho ^ n * rho ^ n := mul_nonneg (pow_nonneg rho_pos.le _) (pow_nonneg rho_pos.le _)
  calc rho ^ n * PowerSeries.coeff n (LR ^ (N - 1)) * (rho ^ n * PowerSeries.coeff n (LR ^ (N + 1)))
      = (rho ^ n * rho ^ n) * (cf n (N - 1) * cf n (N + 1)) := by ring
    _ ≤ (rho ^ n * rho ^ n) * cf n N ^ 2 := mul_le_mul_of_nonneg_left this h2
    _ = _ := by ring

theorem cf_exp (N : ℕ) : ∀ n : ℕ, cf n N * (4 / 5 : ℝ) ^ n ≤ 5 ^ N := by
  induction N with
  | zero =>
    intro n
    simp only [cf, pow_zero, PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ N ih =>
    intro n
    have hx : (0:ℝ) ≤ 4 / 5 := by norm_num
    show PowerSeries.coeff n (LR ^ (N + 1)) * (4 / 5 : ℝ) ^ n ≤ 5 ^ (N + 1)
    rw [pow_succ, PowerSeries.coeff_mul, sum_mul]
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (LR ^ N) * PowerSeries.coeff p.2 LR * (4 / 5 : ℝ) ^ n ≤
          5 ^ N * ((4 / 5 : ℝ) ^ p.2) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have e : (4 / 5 : ℝ) ^ n = (4 / 5) ^ p.1 * (4 / 5) ^ p.2 := by rw [← pow_add, hp]
      rw [e]
      have h1 : cf p.1 N * (4 / 5 : ℝ) ^ p.1 ≤ 5 ^ N := ih p.1
      have h2 : PowerSeries.coeff p.2 LR ≤ 1 := by
        rw [LR_coeff]; split_ifs
        · norm_num
        · rw [div_le_one (by positivity)]
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr ‹_›
      have h3 : 0 ≤ PowerSeries.coeff p.2 LR := by rw [LR_coeff]; split_ifs <;> positivity
      have h4 : 0 ≤ (4 / 5 : ℝ) ^ p.2 := by positivity
      calc PowerSeries.coeff p.1 (LR ^ N) * PowerSeries.coeff p.2 LR * ((4 / 5 : ℝ) ^ p.1 * (4 / 5) ^ p.2)
          = (cf p.1 N * (4 / 5 : ℝ) ^ p.1) * (PowerSeries.coeff p.2 LR * (4 / 5) ^ p.2) := by
            simp only [cf]; ring
        _ ≤ 5 ^ N * (1 * (4 / 5) ^ p.2) := by
            apply mul_le_mul h1 _ (mul_nonneg h3 h4) (by positivity)
            exact mul_le_mul_of_nonneg_right h2 h4
        _ = _ := by ring
    refine (sum_le_sum hterm).trans ?_
    have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (4 / 5 : ℝ) ^ p.2 =
        ∑ j ∈ range (n + 1), (4 / 5 : ℝ) ^ j := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (4 / 5 : ℝ) ^ i) n
    rw [← mul_sum, hs]
    have hg : ∑ j ∈ range (n + 1), (4 / 5 : ℝ) ^ j ≤ 5 := by
      rw [geom_sum_eq (by norm_num)]
      have : (0:ℝ) ≤ (4 / 5) ^ (n + 1) := by positivity
      rw [div_le_iff_of_neg (by norm_num)]
      nlinarith
    calc (5 : ℝ) ^ N * ∑ j ∈ range (n + 1), (4 / 5 : ℝ) ^ j ≤ 5 ^ N * 5 :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring

theorem rho_le : rho ≤ 16 / 25 := by
  unfold rho
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h3 : (9 : ℝ) / 25 ≤ (Real.exp 1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith
  linarith

theorem B4 : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, ∀ n N : ℕ,
    (N : ℝ) ≤ δ * n → P n N ≤ C * r ^ n := by
  obtain ⟨u, hu1, hu⟩ : ∃ u : ℝ, 1 ≤ u ∧ u ^ 10 = 5 :=
    ⟨(5 : ℝ) ^ ((1 : ℝ) / 10), Real.one_le_rpow (by norm_num) (by norm_num), by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  set s : ℝ := (4 / 5) / rho with hs
  have hr0 := rho_pos
  have hs1 : 5 / 4 ≤ s := by
    rw [hs, le_div_iff₀ hr0]
    have := rho_le
    linarith
  have hus : u < s := by
    by_contra h
    push_neg at h
    have : s ^ 10 ≤ u ^ 10 := pow_le_pow_left₀ (by linarith) h 10
    have h5 : ((5 : ℝ) / 4) ^ 10 ≤ s ^ 10 := pow_le_pow_left₀ (by norm_num) hs1 10
    norm_num at h5
    linarith
  refine ⟨1 / 10, by norm_num, by norm_num, u / s, by positivity, ?_, 1, ?_⟩
  · rw [div_lt_one (by linarith)]; exact hus
  · intro n N hN
    have h10 : 10 * N ≤ n := by
      have : (10 : ℝ) * N ≤ n := by linarith
      exact_mod_cast this
    have hc := cf_exp N n
    have hrs : rho * s = 4 / 5 := by rw [hs]; field_simp
    have h5 : (5 : ℝ) ^ N ≤ u ^ n := by
      calc (5 : ℝ) ^ N = (u ^ 10) ^ N := by rw [hu]
        _ = u ^ (10 * N) := by rw [← pow_mul]
        _ ≤ u ^ n := pow_le_pow_right₀ hu1 h10
    have hs0 : 0 < s := by linarith
    have : P n N * s ^ n ≤ u ^ n := by
      calc P n N * s ^ n = cf n N * (rho * s) ^ n := by unfold P; simp only [cf]; rw [mul_pow]; ring
        _ = cf n N * (4 / 5) ^ n := by rw [hrs]
        _ ≤ 5 ^ N := hc
        _ ≤ u ^ n := h5
    rw [one_mul, div_pow, le_div_iff₀ (by positivity)]
    exact this

theorem binom_one (N : ℕ) (t : ℝ) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * t ^ k * (1 - t) ^ (N - k) = 1 := by
  have h := add_pow t (1 - t) N
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans (sum_congr rfl fun k _ => ?_) h.symm
  ring

theorem binom_inv (N : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * t ^ k * (1 - t) ^ (N - k) / ((k : ℝ) + 1) ≤
      1 / (((N : ℝ) + 1) * t) := by
  have h1 : ∀ k ∈ range (N + 1), (N.choose k : ℝ) * t ^ k * (1 - t) ^ (N - k) / ((k : ℝ) + 1) =
      (1 / (((N : ℝ) + 1) * t)) * ((N + 1).choose (k + 1) * t ^ (k + 1) * (1 - t) ^ (N + 1 - (k + 1))) := by
    intro k hk
    have e := Nat.add_one_mul_choose_eq N k
    have e' : ((N : ℝ) + 1) * (N.choose k : ℝ) = ((N + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast e
    have : (N + 1 - (k + 1)) = N - k := by omega
    rw [this]
    field_simp
    rw [pow_succ]
    linear_combination (t ^ k * t * (1 - t) ^ (N - k)) * e'
  rw [sum_congr rfl h1, ← mul_sum]
  apply mul_le_of_le_one_right (by positivity)
  have := binom_one (N + 1) t
  rw [sum_range_succ'] at this
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at this
  have hp : 0 ≤ (1 - t) ^ (N + 1) := pow_nonneg (by linarith) _
  linarith

theorem E_bound (N : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑ k ∈ range (N + 1), (N.choose k : ℝ) * t ^ k * (1 - t) ^ (N - k) / Real.sqrt ((k : ℝ) + 1) ≤
      1 / Real.sqrt (((N : ℝ) + 1) * t) := by
  set w : ℕ → ℝ := fun k => (N.choose k : ℝ) * t ^ k * (1 - t) ^ (N - k) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    have : 0 ≤ 1 - t := by linarith
    positivity
  have cs := sum_mul_sq_le_sq_mul_sq (range (N + 1)) (fun k => Real.sqrt (w k))
    (fun k => Real.sqrt (w k) / Real.sqrt ((k : ℝ) + 1))
  have e1 : ∀ k, Real.sqrt (w k) * (Real.sqrt (w k) / Real.sqrt ((k : ℝ) + 1)) =
      w k / Real.sqrt ((k : ℝ) + 1) := by
    intro k
    rw [← mul_div_assoc, Real.mul_self_sqrt (hw0 k)]
  have e2 : ∀ k, Real.sqrt (w k) ^ 2 = w k := fun k => Real.sq_sqrt (hw0 k)
  have e3 : ∀ k : ℕ, (Real.sqrt (w k) / Real.sqrt ((k : ℝ) + 1)) ^ 2 = w k / ((k : ℝ) + 1) := by
    intro k
    rw [div_pow, e2, Real.sq_sqrt (by positivity)]
  simp only [e1, e2, e3] at cs
  have h1 : ∑ k ∈ range (N + 1), w k = 1 := binom_one N t
  have h2 : ∑ k ∈ range (N + 1), w k / ((k : ℝ) + 1) ≤ 1 / (((N : ℝ) + 1) * t) := binom_inv N t ht0 ht1
  rw [h1, one_mul] at cs
  have hs0 : 0 ≤ ∑ k ∈ range (N + 1), w k / Real.sqrt ((k : ℝ) + 1) :=
    sum_nonneg fun k _ => div_nonneg (hw0 k) (Real.sqrt_nonneg _)
  have hq : 0 < ((N : ℝ) + 1) * t := by positivity
  calc _ ≤ Real.sqrt (1 / (((N : ℝ) + 1) * t)) := by
        apply Real.le_sqrt_of_sq_le
        exact cs.trans h2
    _ = _ := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

theorem cb_sq (m : ℕ) : (Nat.centralBinom m) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    set c := Nat.centralBinom m
    set c' := Nat.centralBinom (m + 1)
    have h2 : ((m + 1) * c') ^ 2 = (2 * (2 * m + 1) * c) ^ 2 := by rw [h]
    have h3 : (m + 1) ^ 2 * (c' ^ 2 * (2 * (m + 1) + 1)) ≤ (m + 1) ^ 2 * (16 * (c ^ 2 * (2 * m + 1))) := by
      have e : (m + 1) ^ 2 * (c' ^ 2 * (2 * (m + 1) + 1)) = ((m + 1) * c') ^ 2 * (2 * m + 3) := by ring
      rw [e, h2]
      have : (2 * m + 1) * (2 * m + 3) ≤ 4 * (m + 1) ^ 2 := by nlinarith
      calc (2 * (2 * m + 1) * c) ^ 2 * (2 * m + 3)
          = 4 * (2 * m + 1) * c ^ 2 * ((2 * m + 1) * (2 * m + 3)) := by ring
        _ ≤ 4 * (2 * m + 1) * c ^ 2 * (4 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ this
        _ = (m + 1) ^ 2 * (16 * (c ^ 2 * (2 * m + 1))) := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    calc c' ^ 2 * (2 * (m + 1) + 1) ≤ 16 * (c ^ 2 * (2 * m + 1)) := h4
      _ ≤ 16 * 16 ^ m := Nat.mul_le_mul_left _ ih
      _ = 16 ^ (m + 1) := by ring

theorem mid_sq (k : ℕ) : (k.choose (k / 2)) ^ 2 * (k + 1) ≤ 4 ^ k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h := cb_sq m
    have e1 : (2 * m).choose (2 * m / 2) = Nat.centralBinom m := by
      rw [Nat.centralBinom_eq_two_mul_choose]; congr 1; omega
    rw [e1]
    have : (4:ℕ) ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
    rw [this]; exact h
  · have h := cb_sq (m + 1)
    have e1 : 2 * (2 * m + 1).choose ((2 * m + 1) / 2) = Nat.centralBinom (m + 1) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have : (2 * m + 1) / 2 = m := by omega
      rw [this, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ,
        Nat.choose_symm_half m]
      ring_nf
    have h5 : (2 * (2 * m + 1).choose ((2 * m + 1) / 2)) ^ 2 * (2 * (m + 1) + 1) ≤ 16 ^ (m + 1) := by
      rw [e1]; exact h
    have h6 : (4 : ℕ) ^ (2 * m + 1) * 4 = 16 ^ (m + 1) := by
      rw [← pow_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
    have : 4 * ((2 * m + 1).choose ((2 * m + 1) / 2) ^ 2 * (2 * m + 1 + 1)) ≤ 4 * 4 ^ (2 * m + 1) := by
      nlinarith
    omega

theorem mid_bound (k : ℕ) : (k.choose (k / 2) : ℝ) ≤ 2 ^ k / Real.sqrt ((k : ℝ) + 1) := by
  have h := mid_sq k
  have h' : ((k.choose (k / 2) : ℝ)) ^ 2 * ((k : ℝ) + 1) ≤ (2 ^ k) ^ 2 := by
    have : ((k.choose (k / 2) : ℕ) ^ 2 * (k + 1) : ℕ) ≤ 4 ^ k := h
    have h2 : (((k.choose (k / 2) : ℕ) ^ 2 * (k + 1) : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    calc _ ≤ (4 : ℝ) ^ k := h2
      _ = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hs : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have : ((k.choose (k / 2) : ℝ) * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ (2 ^ k) ^ 2 := by
    rw [mul_pow, hs]; exact h'
  exact le_of_sq_le_sq this (by positivity) |> fun h => by simpa using abs_le_of_sq_le_sq' this (by positivity) |>.2

noncomputable def Y : PowerSeries ℝ := PowerSeries.X + PowerSeries.X ^ 2

theorem Y_coeff (k i : ℕ) :
    0 ≤ PowerSeries.coeff i (Y ^ k) ∧ PowerSeries.coeff i (Y ^ k) ≤ (k.choose (k / 2) : ℝ) := by
  have h1 : Y ^ k = PowerSeries.X ^ k * (1 + PowerSeries.X) ^ k := by
    unfold Y; rw [← mul_pow]; ring
  have h2 : ((1 + PowerSeries.X : PowerSeries ℝ)) ^ k = ((((1 + Polynomial.X) ^ k : Polynomial ℝ)) : PowerSeries ℝ) := by
    simp
  rw [h1, h2, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    exact ⟨by positivity, by exact_mod_cast Nat.choose_le_middle _ _⟩
  · exact ⟨le_rfl, by positivity⟩

theorem conv_le (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (n : ℕ) :
    ∑ j ∈ range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, u p.1 * v p.2 ≤
      (∑ a ∈ range (n + 1), u a) * ∑ b ∈ range (n + 1), v b := by
  rw [sum_mul_sum, ← Finset.sum_product']
  have : ∑ j ∈ range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, u p.1 * v p.2 =
      ∑ p ∈ (range (n + 1)).biUnion (fun j => Finset.HasAntidiagonal.antidiagonal j), u p.1 * v p.2 := by
    rw [Finset.sum_biUnion]
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    exact hij (hp.symm.trans hq)
  rw [this]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, mem_range] at hp
    obtain ⟨j, hj, hp⟩ := hp
    simp only [Finset.mem_product, mem_range]
    omega
  · intro p _ _; exact mul_nonneg (hu _) (hv _)

noncomputable def sc (n : ℕ) (G : PowerSeries ℝ) : ℝ := ∑ j ∈ range (n + 1), PowerSeries.coeff j G

theorem sc_mul (n : ℕ) (G H : PowerSeries ℝ) (hG : ∀ i, 0 ≤ PowerSeries.coeff i G)
    (hH : ∀ i, 0 ≤ PowerSeries.coeff i H) : sc n (G * H) ≤ sc n G * sc n H := by
  unfold sc
  simp only [PowerSeries.coeff_mul]
  exact conv_le _ _ hG hH n

theorem sc_pow (n : ℕ) (G : PowerSeries ℝ) (hG : ∀ i, 0 ≤ PowerSeries.coeff i G) (M : ℕ) :
    sc n (G ^ M) ≤ sc n G ^ M ∧ ∀ i, 0 ≤ PowerSeries.coeff i (G ^ M) := by
  induction M with
  | zero =>
    refine ⟨?_, fun i => ?_⟩
    · unfold sc; simp only [pow_zero, PowerSeries.coeff_one]
      rw [Finset.sum_ite_eq' ]; simp
    · simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ M ih =>
    have hnn : ∀ i, 0 ≤ PowerSeries.coeff i (G ^ (M + 1)) := by
      intro i
      rw [pow_succ, PowerSeries.coeff_mul]
      exact sum_nonneg fun p _ => mul_nonneg (ih.2 _) (hG _)
    refine ⟨?_, hnn⟩
    rw [pow_succ, pow_succ]
    calc sc n (G ^ M * G) ≤ sc n (G ^ M) * sc n G := sc_mul n _ _ ih.2 hG
      _ ≤ sc n G ^ M * sc n G := by
        apply mul_le_mul_of_nonneg_right ih.1
        exact sum_nonneg fun j _ => hG j

theorem Yk_mul (k n : ℕ) (H : PowerSeries ℝ) (hH : ∀ i, 0 ≤ PowerSeries.coeff i H) :
    PowerSeries.coeff n (Y ^ k * H) ≤ (k.choose (k / 2) : ℝ) * sc n H := by
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 (Y ^ k) * PowerSeries.coeff p.2 H ≤
        (k.choose (k / 2) : ℝ) * PowerSeries.coeff p.2 H := fun p _ =>
    mul_le_mul_of_nonneg_right (Y_coeff k p.1).2 (hH _)
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← mul_sum]
  congr 1
  unfold sc
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => PowerSeries.coeff i H) n

noncomputable def Fs : PowerSeries ℝ := PowerSeries.rescale rho LR

theorem Fs_coeff (m : ℕ) : PowerSeries.coeff m Fs = rho ^ m * (if m = 0 then 0 else 1 / (m : ℝ)) := by
  unfold Fs; rw [PowerSeries.coeff_rescale, LR_coeff]

theorem P_eq (n N : ℕ) : P n N = PowerSeries.coeff n (Fs ^ N) := by
  unfold Fs P
  rw [← map_pow, PowerSeries.coeff_rescale]

theorem Fs_sc (n : ℕ) : sc n Fs ≤ 1 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := rho) (by
    rw [abs_of_pos rho_pos]; exact rho_lt_one)
  have hl : -Real.log (1 - rho) = 1 := by
    have : 1 - rho = Real.exp (-1) := by unfold rho; ring
    rw [this, Real.log_exp]; norm_num
  rw [hl] at h
  have h2 := sum_le_hasSum (range n) (fun i _ => by
    have := rho_pos; positivity) h
  unfold sc
  rw [sum_range_succ']
  have e : ∀ i ∈ range n, PowerSeries.coeff (i + 1) Fs = rho ^ (i + 1) / ((i : ℝ) + 1) := by
    intro i _
    rw [Fs_coeff, if_neg (by omega)]
    push_cast
    ring
  rw [sum_congr rfl e, Fs_coeff]
  simpa using h2

theorem Y_c (m : ℕ) : PowerSeries.coeff m Y = if m = 1 ∨ m = 2 then 1 else 0 := by
  unfold Y
  rw [map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases h1 : m = 1
  · subst h1; simp
  · by_cases h2 : m = 2
    · subst h2; simp
    · simp [h1, h2]

theorem sc_Y (n : ℕ) : sc (n + 2) Y = 2 := by
  unfold sc
  induction n with
  | zero => simp only [sum_range_succ, sum_range_zero, Y_c]; norm_num
  | succ n ih =>
    rw [show n + 1 + 2 + 1 = (n + 2 + 1) + 1 by ring, sum_range_succ, ih, Y_c]
    simp

noncomputable def Rr : PowerSeries ℝ := Fs - PowerSeries.C (rho ^ 2 / 2) * Y

theorem Rr_coeff (m : ℕ) : PowerSeries.coeff m Rr =
    PowerSeries.coeff m Fs - rho ^ 2 / 2 * (if m = 1 ∨ m = 2 then 1 else 0) := by
  unfold Rr; rw [map_sub, PowerSeries.coeff_C_mul, Y_c]

theorem Rr_nonneg (m : ℕ) : 0 ≤ PowerSeries.coeff m Rr := by
  rw [Rr_coeff, Fs_coeff]
  have := rho_pos
  have := rho_lt_one
  by_cases h1 : m = 1
  · subst h1; simp; nlinarith
  · by_cases h2 : m = 2
    · subst h2; simp; exact le_of_eq (by ring)
    · simp [h1, h2]; positivity

theorem Rr_sc (n : ℕ) : sc n Rr ≤ 1 - rho ^ 2 := by
  have hmono : sc n Rr ≤ sc (n + 2) Rr := by
    unfold sc
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_subset_range.mpr; omega
    · intro i _ _; exact Rr_nonneg i
  have h2 : sc (n + 2) Rr = sc (n + 2) Fs - rho ^ 2 / 2 * 2 := by
    have e2 : rho ^ 2 / 2 * 2 = rho ^ 2 / 2 * sc (n + 2) Y := by rw [sc_Y]
    rw [e2]
    unfold sc
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [Rr_coeff, Y_c]
  have := Fs_sc (n + 2)
  linarith

theorem term_bound (n N k : ℕ) :
    PowerSeries.coeff n ((PowerSeries.C (rho ^ 2 / 2) * Y) ^ k * Rr ^ (N - k) * (N.choose k : PowerSeries ℝ)) ≤
      (N.choose k : ℝ) * (rho ^ 2) ^ k * (1 - rho ^ 2) ^ (N - k) / Real.sqrt ((k : ℝ) + 1) := by
  have e : (PowerSeries.C (rho ^ 2 / 2) * Y) ^ k * Rr ^ (N - k) * (N.choose k : PowerSeries ℝ) =
      PowerSeries.C ((N.choose k : ℝ) * (rho ^ 2 / 2) ^ k) * (Y ^ k * Rr ^ (N - k)) := by
    rw [mul_pow, map_mul, map_pow, map_natCast]
    ring
  rw [e, PowerSeries.coeff_C_mul]
  have hq : 0 ≤ (N.choose k : ℝ) * (rho ^ 2 / 2) ^ k := by have := rho_pos; positivity
  have h1 := Yk_mul k n (Rr ^ (N - k)) (sc_pow n Rr Rr_nonneg (N - k)).2
  have h2 := (sc_pow n Rr Rr_nonneg (N - k)).1
  have h3 : sc n (Rr ^ (N - k)) ≤ (1 - rho ^ 2) ^ (N - k) :=
    h2.trans (pow_le_pow_left₀ (sum_nonneg fun j _ => Rr_nonneg j) (Rr_sc n) _)
  have h4 := mid_bound k
  have hsq : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsc : 0 ≤ sc n (Rr ^ (N - k)) := sum_nonneg fun j _ => (sc_pow n Rr Rr_nonneg (N - k)).2 j
  calc (N.choose k : ℝ) * (rho ^ 2 / 2) ^ k * PowerSeries.coeff n (Y ^ k * Rr ^ (N - k))
      ≤ (N.choose k : ℝ) * (rho ^ 2 / 2) ^ k * ((k.choose (k / 2) : ℝ) * sc n (Rr ^ (N - k))) :=
        mul_le_mul_of_nonneg_left h1 hq
    _ ≤ (N.choose k : ℝ) * (rho ^ 2 / 2) ^ k * ((2 ^ k / Real.sqrt ((k : ℝ) + 1)) * (1 - rho ^ 2) ^ (N - k)) := by
        apply mul_le_mul_of_nonneg_left _ hq
        exact mul_le_mul h4 h3 hsc (by positivity)
    _ = _ := by
        rw [div_pow]
        field_simp

theorem B3 : ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 1 ≤ N → P n N ≤ C / Real.sqrt N := by
  have hr0 := rho_pos
  have hr1 := rho_lt_one
  have ht0 : 0 < rho ^ 2 := by positivity
  have ht1 : rho ^ 2 ≤ 1 := by nlinarith
  refine ⟨1 / rho, by positivity, fun n N hN => ?_⟩
  have hFs : Fs = PowerSeries.C (rho ^ 2 / 2) * Y + Rr := by unfold Rr; ring
  have step1 : P n N ≤ ∑ k ∈ range (N + 1), (N.choose k : ℝ) * (rho ^ 2) ^ k * (1 - rho ^ 2) ^ (N - k) /
      Real.sqrt ((k : ℝ) + 1) := by
    rw [P_eq, hFs, add_pow, map_sum]
    exact sum_le_sum fun k _ => term_bound n N k
  have step2 := E_bound N (rho ^ 2) ht0 ht1
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have step3 : 1 / Real.sqrt (((N : ℝ) + 1) * rho ^ 2) ≤ 1 / rho / Real.sqrt N := by
    have h1 : Real.sqrt (((N : ℝ) + 1) * rho ^ 2) = Real.sqrt ((N : ℝ) + 1) * rho := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
    rw [h1, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have := Real.sqrt_le_sqrt (show (N : ℝ) ≤ (N : ℝ) + 1 by linarith)
    nlinarith
  linarith

theorem tele (g : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ N ∈ Finset.Ico a b, (g (N + 1) - g N) = g b - g a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [Finset.sum_Ico_succ_top hb, ih]; ring

theorem prop_dec (n N : ℕ) (hN : 1 ≤ N) (h : P n (N + 1) - P n N ≤ 0) :
    P n (N + 2) - P n (N + 1) ≤ 0 := by
  have b2 := B2 n (N + 1) (by omega)
  simp only [Nat.add_sub_cancel] at b2
  have nn0 := (B1 n N).1
  have nn1 := (B1 n (N + 1)).1
  have nn2 := (B1 n (N + 2)).1
  by_cases h0 : P n N = 0
  · have : n < N := by
      by_contra hc
      have := cf_pos n N hN (by omega)
      have h3 : P n N = rho ^ n * cf n N := rfl
      rw [h3] at h0
      have := mul_pos (pow_pos rho_pos n) this
      linarith
    rw [(B1 n (N + 1)).2 (by omega), (B1 n (N + 2)).2 (by omega)]; simp
  · have p0 : 0 < P n N := lt_of_le_of_ne nn0 (Ne.symm h0)
    by_contra hc
    push_neg at hc
    have h1 : P n (N + 1) ≤ P n N := by linarith
    have h2 : P n (N + 1) < P n (N + 2) := by linarith
    have : P n N * P n (N + 2) ≤ P n (N + 1) * P n N := by nlinarith
    have : P n (N + 2) ≤ P n (N + 1) := by
      by_contra hh; push_neg at hh
      nlinarith
    linarith

theorem B5 : ∃ C : ℝ, 0 < C ∧ ∀ n K : ℕ, 1 ≤ K →
    ∑ N ∈ Finset.Ico K (n + 1), |P n (N + 1) - P n N| ≤ C / Real.sqrt K := by
  obtain ⟨C, hC, hB3⟩ := B3
  refine ⟨2 * C, by positivity, fun n K hK => ?_⟩
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  by_cases hKn : K ≤ n
  · have hex : ∃ T, K ≤ T ∧ P n (T + 1) - P n T ≤ 0 := by
      refine ⟨n, hKn, ?_⟩
      rw [(B1 n (n + 1)).2 (by omega)]
      linarith [(B1 n n).1]
    classical
    let T := Nat.find hex
    have hT : K ≤ T ∧ P n (T + 1) - P n T ≤ 0 := Nat.find_spec hex
    have hTn : T ≤ n := Nat.find_min' hex ⟨hKn, by
      rw [(B1 n (n + 1)).2 (by omega)]; linarith [(B1 n n).1]⟩
    have hmin : ∀ N, K ≤ N → N < T → 0 < P n (N + 1) - P n N := by
      intro N h1 h2
      by_contra hc
      push_neg at hc
      exact Nat.find_min hex h2 ⟨h1, hc⟩
    have hdec : ∀ N, T ≤ N → P n (N + 1) - P n N ≤ 0 := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => exact hT.2
      | succ N hN ih => exact prop_dec n N (by omega) ih
    have hsplit : ∑ N ∈ Finset.Ico K (n + 1), |P n (N + 1) - P n N| =
        ∑ N ∈ Finset.Ico K T, |P n (N + 1) - P n N| +
          ∑ N ∈ Finset.Ico T (n + 1), |P n (N + 1) - P n N| :=
      (Finset.sum_Ico_consecutive _ hT.1 (by omega)).symm
    have s1 : ∑ N ∈ Finset.Ico K T, |P n (N + 1) - P n N| = P n T - P n K := by
      rw [← tele (fun N => P n N) K T hT.1]
      apply Finset.sum_congr rfl
      intro N hN
      rw [Finset.mem_Ico] at hN
      exact abs_of_pos (hmin N hN.1 hN.2)
    have s2 : ∑ N ∈ Finset.Ico T (n + 1), |P n (N + 1) - P n N| = P n T - P n (n + 1) := by
      have := tele (fun N => P n N) T (n + 1) (by omega)
      have e : ∑ N ∈ Finset.Ico T (n + 1), |P n (N + 1) - P n N| =
          -∑ N ∈ Finset.Ico T (n + 1), (P n (N + 1) - P n N) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro N hN
        rw [Finset.mem_Ico] at hN
        exact abs_of_nonpos (hdec N hN.1)
      rw [e, this]; ring
    have hPT : P n T ≤ C / Real.sqrt K := by
      calc P n T ≤ C / Real.sqrt T := hB3 n T (by omega)
        _ ≤ C / Real.sqrt K := by
          apply div_le_div_of_nonneg_left hC.le hsK
          exact Real.sqrt_le_sqrt (by exact_mod_cast hT.1)
    rw [hsplit, s1, s2]
    have := (B1 n K).1
    have := (B1 n (n + 1)).1
    have e2 : 2 * C / Real.sqrt K = C / Real.sqrt K + C / Real.sqrt K := by ring
    rw [e2]; linarith
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity

end RLB
end
section
open Finset Filter Topology PowerSeries

namespace RLO
open RLB

lemma rho_pos : 0 < rho := by
  unfold rho
  have h : Real.exp (-1) < 1 := by have := Real.exp_lt_exp.2 (show (-1:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  linarith
lemma rho_lt : rho < 1 := by unfold rho; have := Real.exp_pos (-1); linarith

noncomputable def p (m : ℕ) : ℝ := if m = 0 then 0 else rho ^ m / m
noncomputable def R (n : ℕ) : ℝ := 1 - ∑ m ∈ range (n + 1), p m

lemma p_nn (m : ℕ) : 0 ≤ p m := by
  unfold p; split_ifs; exact le_rfl; have := rho_pos; positivity
lemma p_sum : HasSum p 1 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := rho) (by rw [abs_of_pos rho_pos]; exact rho_lt)
  have e : -Real.log (1 - rho) = 1 := by unfold rho; rw [sub_sub_cancel, Real.log_exp]; norm_num
  rw [e] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one]
  have : p 0 = 0 := by simp [p]
  rw [this, sub_zero]
  refine h.congr_fun fun n => ?_
  unfold p; rw [if_neg (by omega)]; push_cast; rfl

lemma R_zero : R 0 = 1 := by simp [R, p]
lemma R_succ (n : ℕ) : R (n + 1) = R n - p (n + 1) := by unfold R; rw [sum_range_succ]; ring
lemma R_hs (n : ℕ) : HasSum (fun k => p (k + (n + 1))) (R n) := (hasSum_nat_add_iff' (n + 1)).2 p_sum
lemma R_nn (n : ℕ) : 0 ≤ R n := (R_hs n).nonneg fun _ => p_nn _

noncomputable def t (n : ℕ) : ℝ := if n = 0 then 0 else rho * R (n - 1) - R n
lemma p_le (k : ℕ) : p (k + 1 + 1) ≤ rho * p (k + 1) := by
  unfold p; rw [if_neg (by omega), if_neg (by omega), pow_succ rho (k + 1)]
  have := rho_pos
  have h : rho ^ (k + 1) * rho / ((k + 1 + 1 : ℕ) : ℝ) ≤ rho ^ (k + 1) * rho / ((k + 1 : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity); push_cast; linarith
  calc _ ≤ _ := h
    _ = _ := by ring
lemma t_nn (n : ℕ) : 0 ≤ t n := by
  unfold t; split_ifs with h; exact le_rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, sub_nonneg]
  refine hasSum_le (fun k => ?_) (R_hs (m + 1)) ((R_hs m).mul_left rho)
  exact p_le (k + m)

lemma sumR (N : ℕ) : (1 - rho) * ∑ n ∈ range N, R n = (1 - rho) * (N * R N) + rho - rho ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, R_succ]
    have : ((N + 1 : ℕ) : ℝ) * p (N + 1) = rho ^ (N + 1) := by
      unfold p; rw [if_neg (by omega)]; field_simp
    have h2 : ((N + 1 : ℕ) : ℝ) * (R N - p (N + 1)) = (N : ℝ) * R N + R N - rho ^ (N + 1) := by
      rw [mul_sub, this]; push_cast; ring
    rw [h2]; ring

lemma t_part (N : ℕ) : ∑ n ∈ range (N + 1), t n = 1 - R N - (1 - rho) * ∑ n ∈ range N, R n := by
  induction N with
  | zero => simp [t, R_zero]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun n => R n)]
    unfold t; rw [if_neg (by omega), Nat.add_sub_cancel]; ring

lemma NR (N : ℕ) : (N : ℝ) * R N ≤ rho ^ (N + 1) / (1 - rho) := by
  have hg : HasSum (fun k : ℕ => rho ^ (N + 1) * rho ^ k) (rho ^ (N + 1) * (1 - rho)⁻¹) :=
    (hasSum_geometric_of_lt_one rho_pos.le rho_lt).mul_left _
  rw [div_eq_mul_inv]
  refine hasSum_le (fun k => ?_) ((R_hs N).mul_left (N : ℝ)) hg
  unfold p; rw [if_neg (by omega), ← pow_add, show N + 1 + k = k + (N + 1) by ring]
  have := rho_pos
  have hN : (N:ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ k + (N + 1))
  rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left hN (by positivity)

lemma pow_lim : Tendsto (fun N : ℕ => rho ^ (N + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt).comp (tendsto_add_atTop_nat 1)

lemma t_hs : HasSum t (1 - rho) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg t_nn]
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto R atTop (𝓝 0) := by
    have := (p_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub 1
    rw [sub_self] at this; exact this
  have h2 : Tendsto (fun N : ℕ => (N:ℝ) * R N) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => mul_nonneg (by positivity) (R_nn N)) NR ?_
    have := pow_lim.div_const (1 - rho); rw [zero_div] at this; exact this
  have h3 : Tendsto (fun N : ℕ => 1 - R N - ((1 - rho) * (N * R N) + rho - rho ^ (N + 1))) atTop (𝓝 (1 - 0 - ((1 - rho) * 0 + rho - 0))) :=
    (h1.const_sub 1).sub (((h2.const_mul _).add_const _).sub pow_lim)
  have e : (1:ℝ) - 0 - ((1 - rho) * 0 + rho - 0) = 1 - rho := by ring
  rw [e] at h3
  refine h3.congr fun N => ?_
  rw [t_part, sumR]

/-- renewal sequence -/
noncomputable def T : PowerSeries ℝ := PowerSeries.mk t
noncomputable def u : PowerSeries ℝ := (1 - T)⁻¹
lemma T0 : constantCoeff (1 - T) ≠ 0 := by
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply]; unfold T; rw [coeff_mk]; simp [t]
lemma u_eq : u = 1 + T * u := by
  have h : (1 - T) * u = 1 := PowerSeries.mul_inv_cancel _ T0
  linear_combination h
lemma u_co (n : ℕ) : coeff n u = (if n = 0 then 1 else 0) + ∑ x ∈ antidiagonal n, t x.1 * coeff x.2 u := by
  conv_lhs => rw [u_eq]
  rw [map_add, coeff_one, coeff_mul]
  congr 1
  exact sum_congr rfl fun x _ => by unfold T; rw [coeff_mk]
lemma u_nn (n : ℕ) : 0 ≤ coeff n u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [u_co]
    refine add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun x hx => ?_)
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : x.1 = 0
    · rw [h0]; simp [t]
    · exact mul_nonneg (t_nn _) (ih _ (by omega))

lemma u_part_le (N : ℕ) : ∑ n ∈ range N, coeff n u ≤ 1 / rho := by
  have hr := rho_pos
  have hs0 : 0 ≤ ∑ n ∈ range N, coeff n u := sum_nonneg fun n _ => u_nn n
  have h1 : ∑ n ∈ range N, ∑ x ∈ antidiagonal n, t x.1 * coeff x.2 u ≤ (1 - rho) * ∑ n ∈ range N, coeff n u := by
    have : ∑ n ∈ range N, ∑ x ∈ antidiagonal n, t x.1 * coeff x.2 u ≤ ∑ x ∈ range N ×ˢ range N, t x.1 * coeff x.2 u := by
      rw [sum_sigma']
      have hinj : Set.InjOn (fun y : (_ : ℕ) × (ℕ × ℕ) => y.2) ((range N).sigma fun n => antidiagonal n : Finset _) := by
        rintro ⟨a, x⟩ ha ⟨b, y⟩ hb hxy
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, HasAntidiagonal.mem_antidiagonal] at ha hb
        simp only at hxy
        subst hxy
        obtain rfl : a = b := by rw [← ha.2, ← hb.2]
        rfl
      rw [← sum_image (f := fun x : ℕ × ℕ => t x.1 * coeff x.2 u) hinj]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => mul_nonneg (t_nn _) (u_nn _)
      intro x hx
      rw [mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_range] at hy
      rw [mem_product, mem_range, mem_range]
      omega
    refine this.trans ?_
    rw [sum_product]
    simp only [← mul_sum]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_le_hasSum _ (fun _ _ => t_nn _) t_hs) hs0
  have h2 : ∑ n ∈ range N, coeff n u ≤ 1 + (1 - rho) * ∑ n ∈ range N, coeff n u := by
    conv_lhs => rw [sum_congr rfl fun n _ => u_co n]
    rw [sum_add_distrib]
    refine add_le_add ?_ h1
    rw [sum_ite_eq']; split_ifs <;> norm_num
  rw [le_div_iff₀ hr]; linarith

lemma u_hs : HasSum (fun n => coeff n u) (1 / rho) := by
  have hsu : Summable fun n => coeff n u := summable_of_sum_range_le u_nn u_part_le
  have hst : Summable t := t_hs.summable
  have hm := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := t) (g := fun n => coeff n u) (by simpa [abs_of_nonneg (t_nn _)] using hst.norm) (hsu.norm)
  rw [t_hs.tsum_eq] at hm
  have hsm : Summable fun n => ∑ x ∈ antidiagonal n, t x.1 * coeff x.2 u := (summable_norm_sum_mul_antidiagonal_of_summable_norm (f := t) (g := fun n => coeff n u) hst.norm hsu.norm).of_norm
  have h1 : ∑' n, coeff n u = 1 + ∑' n, ∑ x ∈ antidiagonal n, t x.1 * coeff x.2 u := by
    conv_lhs => rw [tsum_congr u_co]
    rw [Summable.tsum_add (summable_of_ne_finset_zero (s := {0}) (by intro n hn; rw [if_neg (by simpa using hn)])) hsm, tsum_ite_eq]
  rw [← hm] at h1
  have hr := rho_pos
  have : ∑' n, coeff n u = 1 / rho := by rw [eq_div_iff hr.ne']; linarith
  rw [← this]; exact hsu.hasSum

/-! ### connection -/
noncomputable def V : PowerSeries ℝ := ((1 - X) * (1 - LR))⁻¹
lemma V0 : constantCoeff ((1 - X) * (1 - LR) : PowerSeries ℝ) ≠ 0 := by
  rw [map_mul, map_sub, map_sub, map_one, constantCoeff_X, ← coeff_zero_eq_constantCoeff_apply]; unfold LR; rw [coeff_mk]; simp

lemma W_eq : rescale rho ((1 - X) * (1 - LR) : PowerSeries ℝ) = (1 - X) * (1 - T) := by
  have hR : rescale rho (1 - LR) = (1 - X) * PowerSeries.mk R := by
    ext n
    rw [coeff_rescale, sub_mul, one_mul, map_sub, map_sub, coeff_mk, coeff_one]
    unfold LR; rw [coeff_mk]
    cases n with
    | zero => simp [R_zero]
    | succ n => rw [coeff_succ_X_mul, coeff_mk, R_succ, if_neg (by omega), if_neg (by omega)]; unfold p; rw [if_neg (by omega)]; ring
  have hX : rescale rho (1 - X : PowerSeries ℝ) = 1 - C rho * X := by
    ext n; rw [coeff_rescale, map_sub, map_sub, coeff_C_mul, coeff_X, coeff_one]
    by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h0 : n = 0 <;> simp [h0, h1]
  have hT : 1 - T = (1 - C rho * X) * PowerSeries.mk R := by
    ext n
    rw [sub_mul, one_mul, map_sub, map_sub, mul_assoc, coeff_C_mul, coeff_mk, coeff_one]
    unfold T; rw [coeff_mk]
    cases n with
    | zero => simp [R_zero, t]
    | succ n => rw [coeff_succ_X_mul, coeff_mk, if_neg (by omega)]; unfold t; rw [if_neg (by omega), Nat.add_sub_cancel]; ring
  rw [map_mul, hR, hX, hT]; ring

lemma V_co (n : ℕ) : rho ^ n * coeff n V = ∑ k ∈ range (n + 1), coeff k u := by
  have h1 : rescale rho V * ((1 - X) * (1 - T)) = 1 := by
    rw [← W_eq, ← map_mul]; unfold V; rw [PowerSeries.inv_mul_cancel _ V0, map_one]
  have h2 : (1 - T) * u = 1 := PowerSeries.mul_inv_cancel _ T0
  have h3 : rescale rho V * (1 - X) = u := by
    calc rescale rho V * (1 - X) = rescale rho V * (1 - X) * ((1 - T) * u) := by rw [h2, mul_one]
      _ = (rescale rho V * ((1 - X) * (1 - T))) * u := by ring
      _ = u := by rw [h1, one_mul]
  have hc : ∀ m, coeff m u = rho ^ m * coeff m V - (if m = 0 then 0 else rho ^ (m - 1) * coeff (m - 1) V) := by
    intro m
    rw [← h3, mul_sub, mul_one, map_sub, coeff_rescale]
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_mul_X, coeff_rescale, if_neg (by omega), Nat.add_sub_cancel]
  induction n with
  | zero => rw [sum_range_one, hc]; simp
  | succ n ih => rw [sum_range_succ, ← ih, hc, if_neg (by omega), Nat.add_sub_cancel]; ring

lemma V_lim : Tendsto (fun n : ℕ => rho ^ (n + 1) * coeff n V) atTop (𝓝 1) := by
  have h := ((u_hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul rho
  rw [mul_one_div_cancel rho_pos.ne'] at h
  refine h.congr fun n => ?_
  change rho * ∑ k ∈ range (n + 1), coeff k u = _
  rw [← V_co]; ring

lemma LR0 : constantCoeff LR = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; unfold LR; rw [coeff_mk]; simp
lemma LR_small (n N : ℕ) (h : n < N) : coeff n (LR ^ N) = 0 := by
  apply coeff_of_lt_order
  refine lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero N LR0)
lemma LR_d : d⁄dX ℝ LR * (1 - X) = 1 := by
  have h : d⁄dX ℝ LR = PowerSeries.mk fun _ => (1:ℝ) := by
    ext n; rw [coeff_derivative, coeff_mk]; unfold LR; rw [coeff_mk, if_neg (by omega)]; push_cast; field_simp
  rw [h]; exact mk_one_mul_one_sub_eq_one ℝ

lemma fin_id (n : ℕ) : ∑ N ∈ Icc (1:ℕ) (n + 1), ((n + 1 : ℕ) : ℝ) * coeff (n + 1) (LR ^ N) / (N : ℝ) = coeff n V := by
  have h1 : ∀ N ∈ range (n + 1), ((n + 1 : ℕ) : ℝ) * coeff (n + 1) (LR ^ (N + 1)) / ((N + 1 : ℕ) : ℝ) = coeff n (LR ^ N * d⁄dX ℝ LR) := by
    intro N _
    have h := coeff_derivative (LR ^ (N + 1)) n
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel] at h
    rw [smul_eq_mul, nsmul_eq_mul, ← map_natCast (C (R := ℝ)), coeff_C_mul] at h
    rw [div_eq_iff (by positivity)]
    push_cast at h ⊢
    linarith
  have e : ∑ N ∈ Icc (1:ℕ) (n + 1), ((n + 1 : ℕ) : ℝ) * coeff (n + 1) (LR ^ N) / (N : ℝ) = ∑ N ∈ range (n + 1), ((n + 1 : ℕ) : ℝ) * coeff (n + 1) (LR ^ (N + 1)) / ((N + 1 : ℕ) : ℝ) := by
    rw [range_eq_Ico, sum_Ico_add' (fun N : ℕ => ((n + 1 : ℕ) : ℝ) * coeff (n + 1) (LR ^ N) / (N : ℝ)) 0 (n + 1) 1]; rfl
  rw [e, sum_congr rfl h1, ← map_sum, ← sum_mul]
  have hV : V * ((1 - X) * (1 - LR)) = 1 := PowerSeries.inv_mul_cancel _ V0
  have hg : (∑ N ∈ range (n + 1), LR ^ N) * (1 - LR) = 1 - LR ^ (n + 1) := geom_sum_mul_neg LR (n + 1)
  have : (∑ N ∈ range (n + 1), LR ^ N) * d⁄dX ℝ LR = V - LR ^ (n + 1) * V := by
    have hd := LR_d
    calc _ = (∑ N ∈ range (n + 1), LR ^ N) * d⁄dX ℝ LR * (V * ((1 - X) * (1 - LR))) := by rw [hV, mul_one]
      _ = ((∑ N ∈ range (n + 1), LR ^ N) * (1 - LR)) * (d⁄dX ℝ LR * (1 - X)) * V := by ring
      _ = _ := by rw [hg, hd]; ring
  rw [this, map_sub, coeff_mul]
  rw [sum_eq_zero, sub_zero]
  intro x hx
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [LR_small _ _ (by omega), zero_mul]

theorem one : Tendsto (fun n : ℕ => ∑ N ∈ Icc 1 n, (n : ℝ) * P n N / N) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine V_lim.congr fun n => ?_
  rw [← fin_id, mul_sum]
  refine sum_congr rfl fun N _ => ?_
  unfold P; ring

end RLO

end
section
open Finset Filter Topology

namespace RLA

noncomputable def psi (t : ℝ) : ℝ := Int.fract t - 1 / 2

lemma perm_sum (q p : ℕ) (hq : 0 < q) (hcop : Nat.Coprime p q) (n : ℤ) :
    ∑ h ∈ range q, ((n - h * p) % q : ℤ) = ∑ r ∈ range q, (r : ℤ) := by
  set f : ℕ → ℕ := fun h => ((n - h * p) % q).toNat with hf
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hmem : ∀ h, f h ∈ range q := by
    intro h
    rw [mem_range]
    show ((n - h * p) % q).toNat < q
    have h1 := Int.emod_nonneg (n - h * p) hqz.ne'
    have h2 := Int.emod_lt_of_pos (n - h * p) hqz
    omega
  have hcast : ∀ h, ((f h : ℕ) : ℤ) = (n - h * p) % q := by
    intro h
    rw [hf]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
  have hinj : Set.InjOn f (range q) := by
    intro h hh h' hh' he
    simp only [coe_range, Set.mem_Iio] at hh hh'
    have : ((n - h * p) % q : ℤ) = (n - h' * p) % q := by rw [← hcast, ← hcast, he]
    have h3 : (q : ℤ) ∣ ((n - h' * p) - (n - h * p)) := Int.ModEq.dvd (show (n - h * p) ≡ (n - h' * p) [ZMOD q] from this)
    have h4 : (q : ℤ) ∣ ((h : ℤ) - h') * p := by
      have : (n - h' * p) - (n - h * p) = ((h : ℤ) - h') * p := by ring
      rwa [this] at h3
    have hc : IsCoprime (q : ℤ) (p : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]; exact hcop.symm
    have h5 : (q : ℤ) ∣ (h : ℤ) - h' := hc.dvd_of_dvd_mul_right h4
    have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
    omega
  have himg : (range q).image f = range q := by
    apply eq_of_subset_of_card_le
    · intro r hr; obtain ⟨h, _, rfl⟩ := mem_image.mp hr; exact hmem h
    · rw [card_image_of_injOn hinj]
  have : ∑ r ∈ range q, (r : ℤ) = ∑ h ∈ range q, ((f h : ℕ) : ℤ) := by
    conv_lhs => rw [← himg]
    rw [sum_image hinj]
  rw [this]
  exact sum_congr rfl fun h _ => (hcast h).symm

lemma sum_range_real (q : ℕ) : ∑ r ∈ range q, (r : ℝ) = q * (q - 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih]; push_cast; ring

lemma grid (q p : ℕ) (hq : 0 < q) (hcop : Nat.Coprime p q) (β : ℝ) :
    |∑ h ∈ range q, psi (β - h * p / q)| ≤ 1 / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  set n := ⌊(q : ℝ) * β⌋ with hn
  set f := (q : ℝ) * β - n with hf
  have hf0 : 0 ≤ f := by rw [hf]; exact sub_nonneg.mpr (Int.floor_le _)
  have hf1 : f < 1 := by rw [hf]; have := Int.lt_floor_add_one ((q : ℝ) * β); linarith
  have key : ∀ h : ℕ, psi (β - h * p / q) = (((n - h * p) % q : ℤ) + f) / q - 1 / 2 := by
    intro h
    unfold psi
    congr 1
    rw [Int.fract_eq_iff]
    have hr0 : (0 : ℤ) ≤ (n - h * p) % q := Int.emod_nonneg _ hqz.ne'
    have hr1 : (n - h * p) % q < q := Int.emod_lt_of_pos _ hqz
    have hr0' : (0 : ℝ) ≤ (((n - h * p) % q : ℤ) : ℝ) := by exact_mod_cast hr0
    have hr1' : (((n - h * p) % q : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast hr1
    refine ⟨by positivity, ?_, ((n - h * p) / q : ℤ), ?_⟩
    · rw [div_lt_one hqR]; linarith
    · have hdiv := Int.emod_add_mul_ediv (n - h * p) q
      have hdivR : (((n - h * p) % q : ℤ) : ℝ) + q * (((n - h * p) / q : ℤ) : ℝ) = (n : ℝ) - h * p := by
        exact_mod_cast hdiv
      field_simp
      have : (q : ℝ) * β = n + f := by rw [hf]; ring
      nlinarith [this, hdivR]
  rw [sum_congr rfl (fun h _ => key h), sum_sub_distrib, ← sum_div, sum_add_distrib]
  have hperm := perm_sum q p hq hcop n
  have hpermR : ∑ h ∈ range q, (((n - h * p) % q : ℤ) : ℝ) = ∑ r ∈ range q, (r : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hperm
    push_cast at this
    exact this
  rw [hpermR, sum_range_real]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : ((q : ℝ) * ((q : ℝ) - 1) / 2 + q * f) / q - q * (1 / 2) = f - 1 / 2 := by
    field_simp; ring
  rw [this, abs_le]
  constructor <;> linarith

lemma psi_eq_floor (t : ℝ) : psi t = t - ⌊t⌋ - 1 / 2 := by unfold psi; rw [Int.fract]

lemma psi_le_aux (t y δ : ℝ) (h : |t - y| ≤ δ) : psi t ≤ (t - y + δ) + psi (y - δ) := by
  have hl : ⌊y - δ⌋ ≤ ⌊t⌋ := Int.floor_le_floor (by linarith [(abs_le.mp h).1])
  have h1 : (⌊y - δ⌋ : ℝ) ≤ ⌊t⌋ := by exact_mod_cast hl
  rw [psi_eq_floor, psi_eq_floor]; linarith

lemma psi_ge_aux (t y δ : ℝ) (h : |t - y| ≤ δ) : (t - y - δ) + psi (y + δ) ≤ psi t := by
  have hl : ⌊t⌋ ≤ ⌊y + δ⌋ := Int.floor_le_floor (by linarith [(abs_le.mp h).2])
  have h1 : (⌊t⌋ : ℝ) ≤ ⌊y + δ⌋ := by exact_mod_cast hl
  rw [psi_eq_floor, psi_eq_floor]; linarith

lemma block (q p : ℕ) (hq : 0 < q) (hcop : Nat.Coprime p q) (β : ℝ) (t : ℕ → ℝ) (δ : ℝ)
    (hδ : ∀ h < q, |t h - (β - h * p / q)| ≤ δ) :
    |∑ h ∈ range q, psi (t h)| ≤ 1 / 2 + 2 * q * δ := by
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0 hq)
  have g1 := grid q p hq hcop (β - δ)
  have g2 := grid q p hq hcop (β + δ)
  have e1 : ∀ h : ℕ, β - δ - h * p / q = (β - h * p / q) - δ := fun h => by ring
  have e2 : ∀ h : ℕ, β + δ - h * p / q = (β - h * p / q) + δ := fun h => by ring
  simp only [e1] at g1
  simp only [e2] at g2
  rw [abs_le] at g1 g2 ⊢
  have up : ∑ h ∈ range q, psi (t h) ≤ ∑ h ∈ range q, ((t h - (β - h * p / q) + δ) + psi ((β - h * p / q) - δ)) :=
    sum_le_sum fun h hh => psi_le_aux _ _ _ (hδ h (mem_range.mp hh))
  have lo : ∑ h ∈ range q, ((t h - (β - h * p / q) - δ) + psi ((β - h * p / q) + δ)) ≤ ∑ h ∈ range q, psi (t h) :=
    sum_le_sum fun h hh => psi_ge_aux _ _ _ (hδ h (mem_range.mp hh))
  rw [sum_add_distrib] at up lo
  have b1 : ∑ h ∈ range q, (t h - (β - h * p / q) + δ) ≤ ∑ h ∈ range q, 2 * δ :=
    sum_le_sum fun h hh => by have := (abs_le.mp (hδ h (mem_range.mp hh))).2; linarith
  have b2 : ∑ h ∈ range q, (-(2 * δ)) ≤ ∑ h ∈ range q, (t h - (β - h * p / q) - δ) :=
    sum_le_sum fun h hh => by have := (abs_le.mp (hδ h (mem_range.mp hh))).1; linarith
  simp only [sum_const, card_range, nsmul_eq_mul] at b1 b2
  constructor <;> nlinarith

lemma block_x (x : ℝ) (hx : 0 ≤ x) (j q p Q : ℕ) (hj : 0 < j) (hq : 0 < q) (hqQ : q ≤ Q)
    (hcop : Nat.Coprime p q) (A : ℝ) (hA : x / (j : ℝ) ^ 2 ≤ A) (hjbig : A * (Q : ℝ) ^ 3 ≤ j)
    (hap : |x / (j : ℝ) ^ 2 - p / q| ≤ 1 / (q * (Q + 1))) :
    |∑ h ∈ range q, psi (x / (j + h))| ≤ 9 / 2 := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq.trans_le hqQ
  have hQR : (0 : ℝ) < Q := by linarith
  have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hα0 : 0 ≤ x / (j : ℝ) ^ 2 := by positivity
  have hA0 : 0 ≤ A := hα0.trans hA
  have hmain : ∀ h < q, |x / (j + h) - (x / j - h * p / q)| ≤ 2 / Q := by
    intro h hh
    have hhR : (h : ℝ) < q := by exact_mod_cast hh
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hjh : (0 : ℝ) < j + h := by positivity
    have iden : x / (j + h) - (x / j - h * p / q) =
        -(h * (x / (j : ℝ) ^ 2 - p / q)) + x * h ^ 2 / ((j : ℝ) ^ 2 * (j + h)) := by
      field_simp
      ring
    rw [iden]
    have t1 : |h * (x / (j : ℝ) ^ 2 - p / q)| ≤ 1 / Q := by
      rw [abs_mul, abs_of_nonneg hh0]
      calc (h : ℝ) * |x / (j : ℝ) ^ 2 - p / q| ≤ h * (1 / (q * (Q + 1))) :=
            mul_le_mul_of_nonneg_left hap hh0
        _ ≤ q * (1 / (q * (Q + 1))) := mul_le_mul_of_nonneg_right hhR.le (by positivity)
        _ = 1 / (Q + 1) := by field_simp
        _ ≤ 1 / Q := one_div_le_one_div_of_le hQR (by linarith)
    have t2n : 0 ≤ x * h ^ 2 / ((j : ℝ) ^ 2 * (j + h)) := by positivity
    have t2 : x * h ^ 2 / ((j : ℝ) ^ 2 * (j + h)) ≤ 1 / Q := by
      have e : x * h ^ 2 / ((j : ℝ) ^ 2 * (j + h)) = (x / (j : ℝ) ^ 2) * (h ^ 2 / (j + h)) := by
        field_simp
      rw [e]
      have b1 : (h : ℝ) ^ 2 / (j + h) ≤ (Q : ℝ) ^ 2 / j := by
        rw [div_le_div_iff₀ hjh hjR]
        have : (h : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ hh0 (hhR.le.trans hqQR) 2
        nlinarith [mul_nonneg hh0 hjR.le]
      calc (x / (j : ℝ) ^ 2) * (h ^ 2 / (j + h)) ≤ A * ((Q : ℝ) ^ 2 / j) :=
            mul_le_mul hA b1 (by positivity) hA0
        _ ≤ 1 / Q := by
          rw [← mul_div_assoc, div_le_div_iff₀ hjR hQR]
          nlinarith
    have h2Q : 2 / (Q : ℝ) = 1 / Q + 1 / Q := by ring
    have := abs_le.mpr (⟨by rw [h2Q]; linarith [(abs_le.mp t1).2, t2n], by rw [h2Q]; linarith [(abs_le.mp t1).1, t2]⟩ :
      -(2 / (Q : ℝ)) ≤ -(h * (x / (j : ℝ) ^ 2 - p / q)) + x * h ^ 2 / ((j : ℝ) ^ 2 * (j + h)) ∧
      -(h * (x / (j : ℝ) ^ 2 - p / q)) + x * h ^ 2 / ((j : ℝ) ^ 2 * (j + h)) ≤ 2 / (Q : ℝ))
    exact this
  have := block q p hq hcop (x / j) (fun h => x / (j + h)) (2 / Q) hmain
  calc |∑ h ∈ range q, psi (x / (j + h))| ≤ 1 / 2 + 2 * q * (2 / Q) := this
    _ ≤ 1 / 2 + 4 := by
      have : (q : ℝ) * (2 / Q) ≤ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hQR]; nlinarith
      linarith
    _ = 9 / 2 := by norm_num

open Classical in
lemma greedy (g : ℕ → ℝ) (hg : ∀ j, |g j| ≤ 1 / 2) (q : ℕ → ℕ) (hq1 : ∀ j, 1 ≤ q j) (Qm : ℕ)
    (hqm : ∀ j, q j ≤ Qm) (P : ℕ → Prop) (q0 Cb : ℝ) (hCb : 0 ≤ Cb) (hq0 : 0 < q0)
    (hP : ∀ j, ¬ P j → q0 < q j)
    (a0 e0 : ℕ)
    (hblock : ∀ a e, a0 ≤ a → e ≤ e0 → a < e → a + q a ≤ e → |∑ h ∈ range (q a), g (a + h)| ≤ Cb) :
    ∀ n a e, e - a ≤ n → a0 ≤ a → e ≤ e0 →
      |∑ j ∈ Ico a e, g j| ≤ Cb * (((Ico a e).filter P).card + ((e - a : ℕ) : ℝ) / q0) + Qm / 2 := by
  intro n
  induction n with
  | zero =>
    intro a e hae ha0 he0
    have : Ico a e = ∅ := by rw [Ico_eq_empty_iff]; omega
    rw [this]
    simp only [sum_empty, abs_zero, filter_empty, card_empty, Nat.cast_zero, zero_add]
    positivity
  | succ n ih =>
    intro a e hae ha0 he0
    by_cases hlt : a < e
    swap
    · have : Ico a e = ∅ := by rw [Ico_eq_empty_iff]; omega
      rw [this]
      simp only [sum_empty, abs_zero, filter_empty, card_empty, Nat.cast_zero, zero_add]
      positivity
    by_cases hfit : a + q a ≤ e
    · have hsplit : ∑ j ∈ Ico a e, g j = ∑ h ∈ range (q a), g (a + h) + ∑ j ∈ Ico (a + q a) e, g j := by
        rw [← Finset.sum_Ico_consecutive _ (show a ≤ a + q a by omega) hfit]
        congr 1
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [add_tsub_cancel_left]
      have hih := ih (a + q a) e (by have := hq1 a; omega) (by omega) he0
      have hb := hblock a e ha0 he0 hlt hfit
      have hq1' : (1 : ℝ) ≤ q a := by exact_mod_cast hq1 a
      have hcast : ((e - (a + q a) : ℕ) : ℝ) = ((e - a : ℕ) : ℝ) - q a := by
        rw [show e - (a + q a) = (e - a) - q a by omega, Nat.cast_sub (by omega)]
      rw [hcast] at hih
      have hsub : (Ico (a + q a) e).filter P ⊆ (Ico a e).filter P := by
        intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢
        exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩
      have hcardle : (((Ico (a + q a) e).filter P).card : ℝ) ≤ (((Ico a e).filter P).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      calc |∑ j ∈ Ico a e, g j| ≤ |∑ h ∈ range (q a), g (a + h)| + |∑ j ∈ Ico (a + q a) e, g j| := by
            rw [hsplit]; exact abs_add_le _ _
        _ ≤ Cb + (Cb * (((Ico (a + q a) e).filter P).card + (((e - a : ℕ) : ℝ) - q a) / q0) + Qm / 2) := add_le_add hb hih
        _ ≤ _ := by
          by_cases hPa : P a
          · have hmem : a ∈ (Ico a e).filter P := by simp [mem_filter, mem_Ico, hlt, hPa]
            have hnotmem : a ∉ (Ico (a + q a) e).filter P := by
              simp only [mem_filter, mem_Ico]
              rintro ⟨⟨h1, _⟩, _⟩; have := hq1 a; omega
            have hss : insert a ((Ico (a + q a) e).filter P) ⊆ (Ico a e).filter P := by
              intro j hj; rcases mem_insert.mp hj with rfl | hj; exact hmem; exact hsub hj
            have hc : (((Ico (a + q a) e).filter P).card : ℝ) + 1 ≤ (((Ico a e).filter P).card : ℝ) := by
              have := card_le_card hss
              rw [card_insert_of_notMem hnotmem] at this
              exact_mod_cast this
            have : (((e - a : ℕ) : ℝ) - q a) / q0 ≤ ((e - a : ℕ) : ℝ) / q0 := by
              apply div_le_div_of_nonneg_right _ hq0.le; linarith
            nlinarith
          · have hbig := hP a hPa
            have : Cb ≤ Cb * (q a / q0) := by
              have : (1 : ℝ) ≤ q a / q0 := by rw [le_div_iff₀ hq0]; linarith
              nlinarith
            have e1 : Cb * (q a / q0) + Cb * ((((e - a : ℕ) : ℝ) - q a) / q0) = Cb * (((e - a : ℕ) : ℝ) / q0) := by
              field_simp; ring
            nlinarith
    · push Not at hfit
      have hlen : e - a ≤ q a := by omega
      have hq' := hqm a
      have hsumle : |∑ j ∈ Ico a e, g j| ≤ ((e - a : ℕ) : ℝ) * (1 / 2) := by
        calc |∑ j ∈ Ico a e, g j| ≤ ∑ j ∈ Ico a e, |g j| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Ico a e, (1 / 2 : ℝ) := sum_le_sum fun j _ => hg j
          _ = ((e - a : ℕ) : ℝ) * (1 / 2) := by simp
      have hle : ((e - a : ℕ) : ℝ) ≤ Qm := by exact_mod_cast hlen.trans hq'
      have h0 : (0 : ℝ) ≤ Cb * (((Ico a e).filter P).card + ((e - a : ℕ) : ℝ) / q0) := by
        apply mul_nonneg hCb
        exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hq0.le)
      linarith

lemma card_cluster (T : Finset ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ j ∈ T, ∀ j' ∈ T, ((j : ℝ) - j') ≤ D) : (T.card : ℝ) ≤ D + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  · set m := T.min' hne with hm
    have hsub : T ⊆ Icc m (m + ⌊D⌋₊) := by
      intro j hj
      rw [mem_Icc]
      refine ⟨T.min'_le j hj, ?_⟩
      have h1 := h j hj m (T.min'_mem hne)
      have : ((j - m : ℕ) : ℝ) ≤ D := by
        have : m ≤ j := T.min'_le j hj
        rw [Nat.cast_sub this]; exact h1
      have := Nat.le_floor this
      omega
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    have h2 : T.card ≤ ⌊D⌋₊ + 1 := by omega
    have h3 : (T.card : ℝ) ≤ ⌊D⌋₊ + 1 := by exact_mod_cast h2
    have := Nat.floor_le hD
    linarith

lemma card_bad (α : ℕ → ℝ) (lam : ℝ) (hlam : 0 < lam) (a e : ℕ) (F : Finset ℝ) (Q : ℝ) (hQ : 0 < Q)
    (hmono : ∀ j ∈ Ico a e, ∀ j' ∈ Ico a e, lam * |(j : ℝ) - j'| ≤ |α j - α j'|)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j ∈ Ico a e ∧ ∃ f ∈ F, |α j - f| ≤ 1 / Q) :
    (S.card : ℝ) ≤ F.card * (2 / (Q * lam) + 1) := by
  classical
  have hsub : S ⊆ F.biUnion (fun f => S.filter (fun j => |α j - f| ≤ 1 / Q)) := by
    intro j hj
    obtain ⟨_, f, hf, hff⟩ := hS j hj
    exact mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨hj, hff⟩⟩
  have hcl : ∀ f ∈ F, ((S.filter (fun j => |α j - f| ≤ 1 / Q)).card : ℝ) ≤ 2 / (Q * lam) + 1 := by
    intro f _
    apply card_cluster _ _ (by positivity)
    intro j hj j' hj'
    simp only [mem_filter] at hj hj'
    have h1 := hmono j (hS j hj.1).1 j' (hS j' hj'.1).1
    have h2 : |α j - α j'| ≤ 2 / Q := by
      calc |α j - α j'| = |(α j - f) - (α j' - f)| := by ring_nf
        _ ≤ |α j - f| + |α j' - f| := abs_sub _ _
        _ ≤ 1 / Q + 1 / Q := add_le_add hj.2 hj'.2
        _ = 2 / Q := by ring
    have h3 : lam * ((j : ℝ) - j') ≤ 2 / Q := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le) (h1.trans h2)
    rw [show 2 / (Q * lam) = (2 / Q) / lam by field_simp]
    rw [le_div_iff₀ hlam]; linarith
  calc (S.card : ℝ) ≤ ((F.biUnion (fun f => S.filter (fun j => |α j - f| ≤ 1 / Q))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ f ∈ F, ((S.filter (fun j => |α j - f| ≤ 1 / Q)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ f ∈ F, (2 / (Q * lam) + 1) := sum_le_sum hcl
    _ = F.card * (2 / (Q * lam) + 1) := by simp; ring

lemma psi_abs (t : ℝ) : |psi t| ≤ 1 / 2 := by
  unfold psi
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  rw [abs_le]; constructor <;> linarith

lemma tail_main (x η : ℝ) (Q q0 : ℕ) (hx : 1 ≤ x) (hη : 0 < η) (hq0 : 1 ≤ q0) (hq0Q : q0 ≤ Q)
    (hbig : (Q : ℝ) ^ 3 / η ^ 3 ≤ Real.sqrt x) :
    |∑ j ∈ Ico (⌊η * Real.sqrt x⌋₊ + 1) (⌊Real.sqrt x⌋₊ + 1), psi (x / j)| ≤
      9 / 2 * ((q0 * (q0 * (⌈1 / η ^ 2⌉₊ + 1) + 1) : ℕ) * (Real.sqrt x / (η * Q) + 1) +
        Real.sqrt x / q0) + Q / 2 := by
  classical
  set s := Real.sqrt x with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = x := Real.sq_sqrt (by linarith)
  have hQpos : 0 < Q := lt_of_lt_of_le hq0 hq0Q
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hq0R : (0 : ℝ) < q0 := by exact_mod_cast hq0
  set a0 := ⌊η * s⌋₊ + 1 with ha0
  set e0 := ⌊s⌋₊ + 1 with he0
  set A : ℝ := 1 / η ^ 2 with hA
  -- range facts
  have hjlow : ∀ j ∈ Ico a0 e0, η * s < j := by
    intro j hj
    have := (mem_Ico.mp hj).1
    have h2 : (⌊η * s⌋₊ : ℝ) + 1 ≤ j := by exact_mod_cast this
    have := Nat.lt_floor_add_one (η * s)
    linarith
  have hjup : ∀ j ∈ Ico a0 e0, (j : ℝ) ≤ s := by
    intro j hj
    have := (mem_Ico.mp hj).2
    have h2 : j ≤ ⌊s⌋₊ := by omega
    calc (j : ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast h2
      _ ≤ s := Nat.floor_le hs0.le
  have hjpos : ∀ j ∈ Ico a0 e0, (0 : ℝ) < j := fun j hj => lt_of_le_of_lt (by positivity) (hjlow j hj)
  have hj1 : ∀ j ∈ Ico a0 e0, 1 ≤ x / (j : ℝ) ^ 2 := by
    intro j hj
    rw [le_div_iff₀ (by have := hjpos j hj; positivity)]
    have := hjup j hj
    have := hjpos j hj
    nlinarith
  have hjA : ∀ j ∈ Ico a0 e0, x / (j : ℝ) ^ 2 ≤ A := by
    intro j hj
    have h1 := hjlow j hj
    have h2 := hjpos j hj
    rw [hA, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (η * s) ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
    nlinarith
  have hjQ : ∀ j ∈ Ico a0 e0, A * (Q : ℝ) ^ 3 ≤ j := by
    intro j hj
    have h1 := hjlow j hj
    have : A * (Q : ℝ) ^ 3 = η * (Q ^ 3 / η ^ 3) := by rw [hA]; field_simp
    rw [this]
    have : η * ((Q : ℝ) ^ 3 / η ^ 3) ≤ η * s := mul_le_mul_of_nonneg_left hbig hη.le
    linarith

  -- Dirichlet
  have hex : ∀ j : ℕ, ∃ r : ℚ, |x / (j : ℝ) ^ 2 - r| ≤ 1 / (((Q : ℝ) + 1) * r.den) ∧ r.den ≤ Q :=
    fun j => Real.exists_rat_abs_sub_le_and_den_le _ hQpos
  choose r hr1 hr2 using hex
  set q : ℕ → ℕ := fun j => (r j).den with hqdef
  have hq1 : ∀ j, 1 ≤ q j := fun j => (r j).den_pos
  have hqm : ∀ j, q j ≤ Q := hr2
  -- positivity of numerator
  have hnum : ∀ j ∈ Ico a0 e0, 0 < (r j).num := by
    intro j hj
    have h1 := hr1 j
    have h2 := hj1 j hj
    have hd : (0 : ℝ) < (r j).den := by exact_mod_cast (r j).den_pos
    have h3 : 1 / (((Q : ℝ) + 1) * (r j).den) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (r j).den := by exact_mod_cast (r j).den_pos
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
      nlinarith
    have : (0 : ℝ) < (r j : ℝ) := by
      have := (abs_le.mp (h1.trans h3)).2
      linarith
    have h4 : (0 : ℚ) < r j := by exact_mod_cast this
    exact Rat.num_pos.mpr h4

  set p : ℕ → ℕ := fun j => (r j).num.toNat with hpdef
  have hpcast : ∀ j ∈ Ico a0 e0, ((p j : ℕ) : ℝ) = ((r j).num : ℝ) := by
    intro j hj
    have : ((p j : ℕ) : ℤ) = (r j).num := Int.toNat_of_nonneg (hnum j hj).le
    exact_mod_cast this
  have hcop : ∀ j ∈ Ico a0 e0, Nat.Coprime (p j) (q j) := by
    intro j hj
    have h1 := (r j).reduced
    have h2 : (p j) = (r j).num.natAbs := by
      have h3 : (((r j).num.toNat : ℕ) : ℤ) = (r j).num := Int.toNat_of_nonneg (hnum j hj).le
      have h4 : (((r j).num.natAbs : ℕ) : ℤ) = (r j).num := Int.natAbs_of_nonneg (hnum j hj).le
      exact_mod_cast h3.trans h4.symm
    rw [h2]; exact h1
  have hratcast : ∀ j ∈ Ico a0 e0, ((p j : ℕ) : ℝ) / (q j : ℕ) = ((r j : ℚ) : ℝ) := by
    intro j hj
    rw [hpcast j hj, Rat.cast_def]
  have hap : ∀ j ∈ Ico a0 e0, |x / (j : ℝ) ^ 2 - (p j : ℕ) / (q j : ℕ)| ≤ 1 / ((q j : ℕ) * (Q + 1)) := by
    intro j hj
    rw [hratcast j hj]
    have := hr1 j
    rw [mul_comm]
    exact this
  have hx0 : 0 ≤ x := by linarith
  have hblock : ∀ a e, a0 ≤ a → e ≤ e0 → a < e → a + q a ≤ e →
      |∑ h ∈ range (q a), psi (x / (((a + h : ℕ)) : ℝ))| ≤ 9 / 2 := by
    intro a e ha he hae hfit
    have haI : a ∈ Ico a0 e0 := mem_Ico.mpr ⟨ha, by omega⟩
    have hapos : 0 < a := by
      have := (mem_Ico.mp haI).1
      omega
    have := block_x x hx0 a (q a) (p a) Q hapos (hq1 a) (hqm a) (hcop a haI) A (hjA a haI) (hjQ a haI) (hap a haI)
    simpa using this

  -- bad set
  have hA0 : 0 < A := by rw [hA]; positivity
  set N1 := ⌈A⌉₊ + 1 with hN1
  set F : Finset ℝ := ((Icc 1 q0) ×ˢ (range (q0 * N1 + 1))).image (fun z : ℕ × ℕ => (z.2 : ℝ) / z.1) with hF
  have hFcard : F.card ≤ q0 * (q0 * N1 + 1) := by
    calc F.card ≤ ((Icc 1 q0) ×ˢ (range (q0 * N1 + 1))).card := card_image_le
      _ = q0 * (q0 * N1 + 1) := by rw [card_product]; simp
  set S := (Ico a0 e0).filter (fun j => q j ≤ q0) with hSdef
  have hS : ∀ j ∈ S, j ∈ Ico a0 e0 ∧ ∃ f ∈ F, |x / (j : ℝ) ^ 2 - f| ≤ 1 / (Q : ℝ) := by
    intro j hj
    rw [hSdef, mem_filter] at hj
    obtain ⟨hjI, hjq⟩ := hj
    refine ⟨hjI, (p j : ℝ) / (q j : ℕ), ?_, ?_⟩
    · rw [hF, mem_image]
      refine ⟨(q j, p j), ?_, rfl⟩
      rw [mem_product, mem_Icc, mem_range]
      refine ⟨⟨hq1 j, hjq⟩, ?_⟩
      have hqR : (1 : ℝ) ≤ q j := by exact_mod_cast hq1 j
      have hqq : (q j : ℝ) ≤ q0 := by exact_mod_cast hjq
      have hrat := hratcast j hjI
      have h1 := hr1 j
      have h2 := hjA j hjI
      have hd : (0 : ℝ) < (q j : ℕ) := by linarith
      have h3 : 1 / (((Q : ℝ) + 1) * (r j).den) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (r j).den := by exact_mod_cast (r j).den_pos
        have : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
        nlinarith
      have h4 := (abs_le.mp (h1.trans h3)).1
      have hrle : ((r j : ℚ) : ℝ) ≤ A + 1 := by linarith
      have hp1 : (p j : ℝ) ≤ q j * (A + 1) := by
        rw [← hrat] at hrle
        rw [div_le_iff₀ hd] at hrle
        linarith
      have hA1 : A + 1 ≤ N1 := by
        have := Nat.le_ceil A
        rw [hN1]; push_cast; linarith
      have : (p j : ℝ) < q0 * N1 + 1 := by
        have h5 : (q j : ℝ) * (A + 1) ≤ q0 * N1 :=
          mul_le_mul hqq hA1 (by linarith) (by positivity)
        linarith
      exact_mod_cast this
    · rw [hratcast j hjI]
      have := hr1 j
      have h6 : 1 / (((Q : ℝ) + 1) * (r j).den) ≤ 1 / Q := by
        apply one_div_le_one_div_of_le hQR
        have : (1 : ℝ) ≤ (r j).den := by exact_mod_cast (r j).den_pos
        nlinarith
      exact this.trans h6
  -- monotonicity of alpha
  have hmono : ∀ j ∈ Ico a0 e0, ∀ j' ∈ Ico a0 e0,
      (2 * η / s) * |(j : ℝ) - j'| ≤ |x / (j : ℝ) ^ 2 - x / (j' : ℝ) ^ 2| := by
    intro j hj j' hj'
    have h1 := hjlow j hj
    have h1' := hjlow j' hj'
    have h2 := hjup j hj
    have h2' := hjup j' hj'
    have hp := hjpos j hj
    have hp' := hjpos j' hj'
    have hjs : 0 < (η * s) := by positivity
    have e1 : x / (j : ℝ) ^ 2 - x / (j' : ℝ) ^ 2 = x * ((j' - j) * (j + j')) / ((j : ℝ) ^ 2 * (j' : ℝ) ^ 2) := by
      field_simp; ring
    rw [e1, abs_div, abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) ^ 2 * (j' : ℝ) ^ 2),
      abs_of_pos (by linarith : (0 : ℝ) < j + j'), abs_sub_comm (j' : ℝ) (j : ℝ)]
    rw [le_div_iff₀ (by positivity)]
    have hjj : (j : ℝ) ^ 2 * (j' : ℝ) ^ 2 ≤ s ^ 4 := by
      have a1 : (j : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hp.le h2 2
      have a2 : (j' : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hp'.le h2' 2
      calc (j : ℝ) ^ 2 * (j' : ℝ) ^ 2 ≤ s ^ 2 * s ^ 2 := mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = s ^ 4 := by ring
    have hsum : 2 * (η * s) ≤ (j : ℝ) + j' := by linarith
    have habs := abs_nonneg ((j : ℝ) - j')
    rw [← hs2]
    calc 2 * η / s * |(j : ℝ) - j'| * ((j : ℝ) ^ 2 * (j' : ℝ) ^ 2) ≤ 2 * η / s * |(j : ℝ) - j'| * s ^ 4 :=
          mul_le_mul_of_nonneg_left hjj (by positivity)
      _ = s ^ 2 * (|(j : ℝ) - j'| * (2 * (η * s))) := by field_simp
      _ ≤ s ^ 2 * (|(j : ℝ) - j'| * ((j : ℝ) + j')) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum habs
  have hcard := card_bad (fun j => x / (j : ℝ) ^ 2) (2 * η / s) (by positivity) a0 e0 F Q hQR hmono S hS

  have hgreedy := greedy (fun j => psi (x / (j : ℝ))) (fun j => psi_abs _) q hq1 Q hqm
    (fun j => q j ≤ q0) (q0 : ℝ) (9 / 2) (by norm_num) hq0R
    (fun j hj => by
      have : q0 < q j := by omega
      exact_mod_cast this) a0 e0
    (fun a e ha he hae hfit => by simpa using hblock a e ha he hae hfit) (e0 - a0) a0 e0 le_rfl le_rfl le_rfl
  have hSeq : (Ico a0 e0).filter (fun j => q j ≤ q0) = S := by
    ext j; simp [hSdef]
  have hgr2 : |∑ j ∈ Ico a0 e0, psi (x / (j : ℝ))| ≤ 9 / 2 * ((S.card : ℝ) + ((e0 - a0 : ℕ) : ℝ) / q0) + Q / 2 := by
    convert hgreedy using 5
    exact (congrArg Finset.card (by ext j; simp [hSdef])).symm
  have hlam : 2 / ((Q : ℝ) * (2 * η / s)) = s / (η * Q) := by
    field_simp
  rw [hlam] at hcard
  have hFR : (F.card : ℝ) ≤ ((q0 * (q0 * (⌈1 / η ^ 2⌉₊ + 1) + 1) : ℕ) : ℝ) := by exact_mod_cast hFcard
  have hSc : (S.card : ℝ) ≤ ((q0 * (q0 * (⌈1 / η ^ 2⌉₊ + 1) + 1) : ℕ) : ℝ) * (s / (η * Q) + 1) := by
    refine hcard.trans (mul_le_mul_of_nonneg_right hFR (by positivity))
  have hlen : ((e0 - a0 : ℕ) : ℝ) ≤ s := by
    calc ((e0 - a0 : ℕ) : ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast (show e0 - a0 ≤ ⌊s⌋₊ by omega)
      _ ≤ s := Nat.floor_le hs0.le
  have hl2 : ((e0 - a0 : ℕ) : ℝ) / q0 ≤ s / q0 := div_le_div_of_nonneg_right hlen hq0R.le
  calc |∑ j ∈ Ico a0 e0, psi (x / (j : ℝ))| ≤ 9 / 2 * ((S.card : ℝ) + ((e0 - a0 : ℕ) : ℝ) / q0) + Q / 2 := hgr2
    _ ≤ _ := by
      have : (S.card : ℝ) + ((e0 - a0 : ℕ) : ℝ) / q0 ≤ ((q0 * (q0 * (⌈1 / η ^ 2⌉₊ + 1) + 1) : ℕ) : ℝ) * (s / (η * Q) + 1) + s / q0 :=
        add_le_add hSc hl2
      linarith

lemma key_small (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → |∑ j ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / j)| ≤ ε * Real.sqrt x + K := by
  set η : ℝ := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  set q0 : ℕ := ⌈18 / ε⌉₊ + 1 with hq0
  have hq0R : (18 : ℝ) / ε ≤ q0 := by
    rw [hq0]; push_cast; have := Nat.le_ceil (18 / ε); linarith
  set N1 : ℕ := ⌈1 / η ^ 2⌉₊ + 1 with hN1
  set m : ℕ := q0 * (q0 * N1 + 1) with hm
  set Q : ℕ := ⌈18 * m / (η * ε)⌉₊ + q0 + 1 with hQ
  have hQR : 18 * (m : ℝ) / (η * ε) ≤ Q := by
    rw [hQ]; push_cast; have := Nat.le_ceil (18 * (m : ℝ) / (η * ε)); linarith [(Nat.cast_nonneg q0 : (0:ℝ) ≤ q0)]
  have hq0Q : q0 ≤ Q := by rw [hQ]; omega
  have hq01 : 1 ≤ q0 := by rw [hq0]; omega
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℝ, x1 = ((Q : ℝ) ^ 3 / η ^ 3) ^ 2 + 1 := ⟨_, rfl⟩
  refine ⟨9 / 2 * m + Q / 2 + Real.sqrt x1 / 2, fun x hx => ?_⟩
  set s := Real.sqrt x with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = x := Real.sq_sqrt (by linarith)
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hsx1 : (0 : ℝ) ≤ Real.sqrt x1 := Real.sqrt_nonneg _
  by_cases hbig : x1 ≤ x
  · have hbig' : (Q : ℝ) ^ 3 / η ^ 3 ≤ s := by
      rw [hs]
      apply Real.le_sqrt_of_sq_le
      linarith
    have htail := tail_main x η Q q0 hx hη0 hq01 hq0Q hbig'
    set a0 := ⌊η * s⌋₊ + 1 with ha0
    set e0 := ⌊s⌋₊ + 1 with he0
    have hae : a0 ≤ e0 := by
      have : ⌊η * s⌋₊ ≤ ⌊s⌋₊ := Nat.floor_le_floor (by nlinarith [hs0, hη0, show η ≤ 1 by rw [hη]; linarith])
      omega
    have hsplit : ∑ j ∈ Icc 1 ⌊s⌋₊, psi (x / (j : ℝ)) =
        ∑ j ∈ Ico 1 a0, psi (x / (j : ℝ)) + ∑ j ∈ Ico a0 e0, psi (x / (j : ℝ)) := by
      rw [Finset.sum_Ico_consecutive _ (show 1 ≤ a0 by omega) hae]
      congr 1
    have hhead : |∑ j ∈ Ico 1 a0, psi (x / (j : ℝ))| ≤ η * s / 2 := by
      calc |∑ j ∈ Ico 1 a0, psi (x / (j : ℝ))| ≤ ∑ j ∈ Ico 1 a0, |psi (x / (j : ℝ))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Ico 1 a0, (1 / 2 : ℝ) := sum_le_sum fun j _ => psi_abs _
        _ = ((a0 - 1 : ℕ) : ℝ) * (1 / 2) := by simp
        _ ≤ η * s / 2 := by
          have : ((a0 - 1 : ℕ) : ℝ) ≤ η * s := by
            have : a0 - 1 = ⌊η * s⌋₊ := by omega
            rw [this]; exact Nat.floor_le (by positivity)
          linarith
    rw [hsplit]
    refine (abs_add_le _ _).trans ((add_le_add hhead htail).trans ?_)
    have h1 : 9 / 2 * ((m : ℝ) * (s / (η * Q) + 1)) = (9 * m / (2 * η * Q)) * s + 9 / 2 * m := by
      have : (Q : ℝ) ≠ 0 := by
        have : (0 : ℝ) < Q := by exact_mod_cast (lt_of_lt_of_le hq01 hq0Q)
        exact this.ne'
      field_simp
    have h2 : 9 * (m : ℝ) / (2 * η * Q) ≤ ε / 4 := by
      have hQpos : (0 : ℝ) < Q := by exact_mod_cast (lt_of_lt_of_le hq01 hq0Q)
      rw [div_le_iff₀ (by positivity)]
      have := hQR
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    have h3 : 9 / 2 / (q0 : ℝ) ≤ ε / 4 := by
      have hq0pos : (0 : ℝ) < q0 := by exact_mod_cast hq01
      rw [div_le_iff₀ hq0pos]
      have := hq0R
      rw [div_le_iff₀ hε] at this
      nlinarith
    have h4 : (9 : ℝ) / 2 * (s / q0) = (9 / 2 / q0) * s := by ring
    have hmain : η * s / 2 + (9 / 2 * ((m : ℝ) * (s / (η * Q) + 1) + s / q0) + Q / 2) ≤ ε * s + (9 / 2 * m + Q / 2 + Real.sqrt x1 / 2) := by
      have e5 : 9 / 2 * ((m : ℝ) * (s / (η * Q) + 1) + s / q0) = 9 / 2 * ((m : ℝ) * (s / (η * Q) + 1)) + 9 / 2 * (s / q0) := by ring
      rw [e5, h1, h4]
      have hηs : η * s / 2 = ε / 4 * s := by rw [hη]; ring
      rw [hηs]
      nlinarith [mul_le_mul_of_nonneg_right h2 hs0.le, mul_le_mul_of_nonneg_right h3 hs0.le]
    exact hmain
  · push Not at hbig
    have hs1 : s ≤ Real.sqrt x1 := Real.sqrt_le_sqrt hbig.le
    calc |∑ j ∈ Icc 1 ⌊s⌋₊, psi (x / (j : ℝ))| ≤ ∑ j ∈ Icc 1 ⌊s⌋₊, |psi (x / (j : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Icc 1 ⌊s⌋₊, (1 / 2 : ℝ) := sum_le_sum fun j _ => psi_abs _
      _ = (⌊s⌋₊ : ℝ) * (1 / 2) := by simp
      _ ≤ s * (1 / 2) := by have := Nat.floor_le hs0.le; nlinarith
      _ ≤ Real.sqrt x1 / 2 := by rw [mul_one_div]; exact div_le_div_of_nonneg_right hs1 (by norm_num)
      _ ≤ ε * s + (9 / 2 * m + Q / 2 + Real.sqrt x1 / 2) := by
        have : 0 ≤ ε * s := by positivity
        linarith

theorem key (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → |∑ j ∈ Icc 1 ⌊Real.sqrt x⌋₊, psi (x / j)| ≤ ε * Real.sqrt x + K := by
  obtain ⟨K, hK⟩ := key_small (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  refine ⟨K, fun x hx => ?_⟩
  have := hK x hx
  have h2 : min ε 1 * Real.sqrt x ≤ ε * Real.sqrt x :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
  linarith

def c (N : ℕ) : ℤ := ∑ j ∈ N.divisors, (-1) ^ (j + 1)

lemma E_small (s t r : ℝ) (hs2 : 2 ≤ s) (ht0 : 0 ≤ t) (ht1 : t < 1) (hr2R : 2 ≤ r) :
    |2 * t - 2 * t ^ 2 + t ^ 2 / r - 2 * t ^ 3 / (3 * s)| ≤ 2 := by
  have hrpos : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have c1 : 0 ≤ 2 * t - 2 * t ^ 2 := by nlinarith
  have c2 : 2 * t - 2 * t ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have c3 : 0 ≤ t ^ 2 / r := by positivity
  have c4 : t ^ 2 / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hrpos]
    have : t ^ 2 ≤ 1 := by nlinarith
    linarith
  have c5 : 0 ≤ 2 * t ^ 3 / (3 * s) := by positivity
  have c6 : 2 * t ^ 3 / (3 * s) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1.le
    nlinarith
  rw [abs_le]; constructor <;> linarith

lemma E_bound (s : ℝ) (r : ℕ) (hr2 : 2 ≤ r) (hrs : (r : ℝ) ≤ s) (hs : s < r + 1) :
    |2 * s ^ 2 * Real.log r + s ^ 2 / r - r - (r : ℝ) ^ 2 - 2 * s ^ 2 * Real.log s + s ^ 2| ≤ 3 := by
  have hr2R : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hs2 : 2 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  set t := s - r with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t < 1 := by linarith
  set u := t / s with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [hu, div_le_iff₀ hs0]; linarith
  have hlogr : Real.log r = Real.log s + Real.log (1 - u) := by
    rw [← Real.log_mul hs0.ne' (by linarith)]
    congr 1
    rw [hu, ht]; field_simp; ring
  have hser := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg hu0]; linarith) 3
  have esum : ∑ i ∈ range 3, u ^ (i + 1) / ((i : ℝ) + 1) = u + u ^ 2 / 2 + u ^ 3 / 3 := by
    simp only [sum_range_succ, sum_range_zero]; norm_num
  rw [esum, abs_of_nonneg hu0] at hser
  set R := u + u ^ 2 / 2 + u ^ 3 / 3 + Real.log (1 - u) with hR'
  have hRb : |R| ≤ u ^ 4 / (1 - u) := hser
  have hRb2 : |R| ≤ 2 * u ^ 4 := by
    refine hRb.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  have hrt : (r : ℝ) = s - t := by rw [ht]; ring
  have hrpos : (0 : ℝ) < r := by linarith
  have hEq : 2 * s ^ 2 * Real.log r + s ^ 2 / r - r - (r : ℝ) ^ 2 - 2 * s ^ 2 * Real.log s + s ^ 2 =
      2 * s ^ 2 * R + (2 * t - 2 * t ^ 2 + t ^ 2 / r - 2 * t ^ 3 / (3 * s)) := by
    rw [hlogr]
    have hL : Real.log (1 - u) = R - u - u ^ 2 / 2 - u ^ 3 / 3 := by rw [hR']; ring
    rw [hL, hu]
    have : s ^ 2 / r = s + t + t ^ 2 / r := by
      have e : s ^ 2 = r * (s + t) + t ^ 2 := by rw [hrt]; ring
      have hrne : (r : ℝ) ≠ 0 := hrpos.ne'
      calc s ^ 2 / r = (r * (s + t) + t ^ 2) / r := by rw [← e]
        _ = s + t + t ^ 2 / r := by field_simp
    rw [this, hrt]
    field_simp
    ring
  rw [hEq]
  have b1 : |2 * s ^ 2 * R| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)]
    calc 2 * s ^ 2 * |R| ≤ 2 * s ^ 2 * (2 * u ^ 4) := mul_le_mul_of_nonneg_left hRb2 (by positivity)
      _ = 4 * t ^ 4 / s ^ 2 := by rw [hu]; field_simp; ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : t ^ 4 ≤ 1 := pow_le_one₀ ht0 ht1.le
        nlinarith
  have b2 := E_small s t (r : ℝ) hs2 ht0 ht1 hr2R
  calc _ ≤ |2 * s ^ 2 * R| + |2 * t - 2 * t ^ 2 + t ^ 2 / r - 2 * t ^ 3 / (3 * s)| := abs_add_le _ _
    _ ≤ 3 := by linarith

end RLA
end
namespace RLF
open Finset Filter Topology PowerSeries

lemma L_map : (OMA.S_oeis_a330498.L).map (algebraMap ℚ ℝ) = RLB.LR := by
  ext n
  rw [coeff_map]
  unfold OMA.S_oeis_a330498.L RLB.LR
  rw [coeff_mk, coeff_mk]
  split_ifs <;> simp

lemma co_map (n N : ℕ) : ((coeff n (OMA.S_oeis_a330498.L ^ N) : ℚ) : ℝ) = coeff n (RLB.LR ^ N) := by
  rw [← L_map, ← map_pow, coeff_map]; rfl

end RLF

-- Step oeis-a330498.R1.H2 (reduction by @minimumnz). The normalization is RLO.one of the parent proof above;
-- the variation bound splits at floor(delta*n)+1 and reuses RLB.B1/B3/B4/B5 and the summation estimates
-- of RLC.core from the parent.
namespace OMA.A330498H2

open Finset Filter Topology

noncomputable def q (n N : ℕ) : ℝ := (n : ℝ) * RLB.P n N / N

theorem norm_part : Tendsto (fun n : ℕ => ∑ i ∈ range n, q n (i + 1)) atTop (𝓝 1) := by
  refine RLO.one.congr fun n => ?_
  have e : Icc 1 n = Ico 1 (n + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm 1 i]; rfl

theorem reindex (n : ℕ) (hn : 0 < n) :
    |q n (n - 1 + 1)| + ∑ i ∈ range (n - 1), |q n (i + 1 + 1) - q n (i + 1)| =
      ∑ N ∈ Ico 1 (n + 1), |q n N - q n (N + 1)| := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hz : q (m + 1) (m + 1 + 1) = 0 := by
    unfold q; rw [(RLB.B1 _ _).2 (by omega)]; simp
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_succ, add_comm 1 m, hz, sub_zero, add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [abs_sub_comm, add_comm 1 i]

theorem var_part : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ∑ N ∈ Ico 1 (n + 1), |q n N - q n (N + 1)| ≤ C / Real.sqrt n := by
  obtain ⟨C3, hC3, h3⟩ := RLB.B3
  obtain ⟨δ, hδ, hδ1, r, hr, hr1, C4, h4⟩ := RLB.B4
  obtain ⟨C5, hC5, h5⟩ := RLB.B5
  have b1 := fun n N => (RLB.B1 n N).1
  have hC4 : 0 ≤ C4 := by
    have := h4 0 0 (by simp)
    have h := b1 0 0
    simp at this; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n : ℕ, (n : ℝ) ^ 3 * r ^ n ≤ M := by
    have := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 (by rwa [abs_of_pos hr] : |r| < 1)
    obtain ⟨M, hM⟩ := this.bddAbove_range
    exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  refine ⟨2 * C4 * M + C3 / (δ * Real.sqrt δ) + (C5 / (δ * Real.sqrt δ) + C3 / (δ ^ 2 * Real.sqrt δ)),
    fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set K := ⌊δ * n⌋₊ + 1 with hK
  have hKn : K ≤ n + 1 := by
    have : ⌊δ * n⌋₊ ≤ n := by
      apply Nat.floor_le_of_le; nlinarith
    omega
  have hKd : δ * n ≤ K := by
    have := Nat.lt_floor_add_one (δ * n); rw [hK]; push_cast; linarith
  have hKpos : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hKd
  have hsK : Real.sqrt δ * Real.sqrt n ≤ Real.sqrt K := by
    rw [← Real.sqrt_mul hδ.le]; exact Real.sqrt_le_sqrt hKd
  have hsKpos : 0 < Real.sqrt K := Real.sqrt_pos.2 hKpos
  have hq0 : ∀ N, 0 ≤ q n N := fun N => by unfold q; have := b1 n N; positivity
  have hsplit : ∑ N ∈ Ico 1 (n + 1), |q n N - q n (N + 1)| =
      ∑ N ∈ Ico 1 K, |q n N - q n (N + 1)| + ∑ N ∈ Ico K (n + 1), |q n N - q n (N + 1)| :=
    (sum_Ico_consecutive _ (by omega) hKn).symm
  have hlowq : ∀ N ∈ Ico 1 K, q n N ≤ n * C4 * r ^ n := by
    intro N hN
    rw [mem_Ico] at hN
    have hN0 : (1:ℝ) ≤ N := by exact_mod_cast hN.1
    have hNd : (N:ℝ) ≤ δ * n := by
      have : N ≤ ⌊δ * n⌋₊ := by omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
    have hp := h4 n N hNd
    unfold q
    rw [div_le_iff₀ (by linarith)]
    calc (n:ℝ) * RLB.P n N ≤ n * (C4 * r ^ n) := mul_le_mul_of_nonneg_left hp hn0.le
      _ = n * C4 * r ^ n * 1 := by ring
      _ ≤ n * C4 * r ^ n * N := mul_le_mul_of_nonneg_left hN0 (by positivity)
  have hqK : q n K ≤ C3 / (δ * Real.sqrt δ) / Real.sqrt n := by
    have h := h3 n K (by omega)
    calc q n K ≤ (n:ℝ) * (C3 / Real.sqrt K) / K := by
          unfold q; gcongr
      _ ≤ (n:ℝ) * (C3 / (Real.sqrt δ * Real.sqrt n)) / (δ * n) := by gcongr
      _ = _ := by field_simp
  have hlow : ∑ N ∈ Ico 1 K, |q n N - q n (N + 1)| ≤ 2 * ((n:ℝ) ^ 2 * C4 * r ^ n) + q n K := by
    have t1 : ∀ N ∈ Ico 1 K, |q n N - q n (N + 1)| ≤ q n N + q n (N + 1) := by
      intro N _
      rw [abs_le]; constructor <;> linarith [hq0 N, hq0 (N + 1)]
    refine (sum_le_sum t1).trans ?_
    rw [sum_add_distrib]
    have s1 : ∑ N ∈ Ico 1 K, q n N ≤ (n:ℝ) ^ 2 * C4 * r ^ n := by
      refine (sum_le_sum hlowq).trans ?_
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcard : ((K - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : K - 1 ≤ n)
      calc ((K - 1 : ℕ) : ℝ) * (n * C4 * r ^ n) ≤ n * (n * C4 * r ^ n) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring
    have s2 : ∑ N ∈ Ico 1 K, q n (N + 1) ≤ ∑ N ∈ Ico 1 K, q n N + q n K := by
      rw [sum_Ico_add' (fun N => q n N) 1 K 1]
      calc ∑ N ∈ Ico (1 + 1) (K + 1), q n N ≤ ∑ N ∈ Ico 1 (K + 1), q n N :=
            sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (by omega)) (fun N _ _ => hq0 N)
        _ = _ := sum_Ico_succ_top (by omega) _
    linarith
  have hexp : 2 * ((n:ℝ) ^ 2 * C4 * r ^ n) ≤ 2 * C4 * M / Real.sqrt n := by
    rw [le_div_iff₀ hsn]
    have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have h3' : Real.sqrt n ≤ n := by nlinarith
    have h4' : (n:ℝ) ^ 2 * r ^ n * Real.sqrt n ≤ M := by
      calc (n:ℝ) ^ 2 * r ^ n * Real.sqrt n ≤ (n:ℝ) ^ 2 * r ^ n * n :=
            mul_le_mul_of_nonneg_left h3' (by positivity)
        _ = (n:ℝ) ^ 3 * r ^ n := by ring
        _ ≤ M := hM n
    calc 2 * ((n:ℝ) ^ 2 * C4 * r ^ n) * Real.sqrt n = 2 * C4 * ((n:ℝ) ^ 2 * r ^ n * Real.sqrt n) := by ring
      _ ≤ 2 * C4 * M := mul_le_mul_of_nonneg_left h4' (by positivity)
  have hvar : ∑ N ∈ Ico K (n + 1), |q n N - q n (N + 1)| ≤
      (C5 / (δ * Real.sqrt δ) + C3 / (δ ^ 2 * Real.sqrt δ)) / Real.sqrt n := by
    have hterm : ∀ N ∈ Ico K (n + 1), |q n N - q n (N + 1)| ≤
        1 / δ * |RLB.P n (N + 1) - RLB.P n N| + C3 / (δ ^ 2 * Real.sqrt δ) / Real.sqrt n / n := by
      intro N hN
      rw [mem_Ico] at hN
      have hKN : (K:ℝ) ≤ N := by exact_mod_cast hN.1
      have hNp : (0:ℝ) < N := hKpos.trans_le hKN
      have hdN : δ * n ≤ N := hKd.trans hKN
      have hs : Real.sqrt δ * Real.sqrt n ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul hδ.le]; apply Real.sqrt_le_sqrt; push_cast; linarith
      have hPN := h3 n (N + 1) (by omega)
      have hP0 := b1 n (N + 1)
      have ed : q n N - q n (N + 1) = -((n:ℝ) / N * (RLB.P n (N + 1) - RLB.P n N)) +
          (n:ℝ) * RLB.P n (N + 1) / (N * (N + 1)) := by
        unfold q; push_cast; field_simp; ring
      rw [ed]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) / N)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [div_le_div_iff₀ hNp hδ]; linarith
      · rw [abs_of_nonneg (by positivity)]
        calc (n:ℝ) * RLB.P n (N + 1) / (N * (N + 1)) ≤
              (n:ℝ) * (C3 / (Real.sqrt δ * Real.sqrt n)) / ((δ * n) * (δ * n)) := by
              have : RLB.P n (N + 1) ≤ C3 / (Real.sqrt δ * Real.sqrt n) := hPN.trans (by gcongr)
              gcongr
              linarith
          _ = _ := by field_simp
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((n + 1 - K : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n + 1 - K ≤ n)
    calc _ ≤ 1 / δ * (C5 / (Real.sqrt δ * Real.sqrt n)) +
          n * (C3 / (δ ^ 2 * Real.sqrt δ) / Real.sqrt n / n) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ((h5 n K (by omega)).trans ?_) (by positivity))
            (mul_le_mul_of_nonneg_right hcard (by positivity))
          gcongr
      _ = _ := by field_simp
  rw [hsplit]
  calc _ ≤ (2 * ((n:ℝ) ^ 2 * C4 * r ^ n) + q n K) +
        (C5 / (δ * Real.sqrt δ) + C3 / (δ ^ 2 * Real.sqrt δ)) / Real.sqrt n := add_le_add hlow hvar
    _ ≤ 2 * C4 * M / Real.sqrt n + C3 / (δ * Real.sqrt δ) / Real.sqrt n +
        (C5 / (δ * Real.sqrt δ) + C3 / (δ ^ 2 * Real.sqrt δ)) / Real.sqrt n := by linarith
    _ = _ := by ring

end OMA.A330498H2

theorem OMA.solution : OMA.R_oeis_a330498_R1.H2 := by
  unfold OMA.R_oeis_a330498_R1.H2
  intro w
  have hw : ∀ n i, w n i = OMA.A330498H2.q n (i + 1) := by
    intro n i
    simp only [w]
    rw [RLF.co_map]
    unfold OMA.A330498H2.q RLB.P RLB.rho
    ring
  simp only [hw]
  refine ⟨OMA.A330498H2.norm_part, ?_⟩
  obtain ⟨C, hC⟩ := OMA.A330498H2.var_part
  refine ⟨C, fun n hn => ?_⟩
  rw [OMA.A330498H2.reindex n hn]
  refine (hC n hn).trans (le_of_eq ?_)
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
