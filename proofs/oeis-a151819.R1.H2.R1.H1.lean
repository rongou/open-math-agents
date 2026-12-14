import OMAReductions.R_oeis_a151819_R1_H2_R1
import Mathlib

namespace A151819Bertrand

open Real

theorem real_ineq {x : ℝ} (x_large : (512 : ℝ) ≤ x) :
    x * (2 * x) * (2 * x) ^ √(2 * x) * (4 : ℝ) ^ (2 * x / 3) ≤ (4 : ℝ) ^ x := by
  let f : ℝ → ℝ := fun x => Real.log x + Real.log x + Real.log 2 +
    √(2 * x) * Real.log (2 * x) - Real.log 4 / 3 * x
  have hf' : ∀ x : ℝ, 0 < x → 0 < x * (2 * x) * (2 * x) ^ √(2 * x) / (4 : ℝ) ^ (x / 3) :=
    fun x h => div_pos (mul_pos (mul_pos h (mul_pos two_pos h))
      (Real.rpow_pos_of_pos (mul_pos two_pos h) _)) (Real.rpow_pos_of_pos four_pos _)
  have hf : ∀ x : ℝ, 0 < x →
      f x = Real.log (x * (2 * x) * (2 * x) ^ √(2 * x) / (4 : ℝ) ^ (x / 3)) := by
    intro x h5
    have h6 : 0 < 2 * x := mul_pos two_pos h5
    have h7 := Real.rpow_pos_of_pos h6 (√(2 * x))
    have h8 : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul two_ne_zero h5.ne'
    show Real.log x + Real.log x + Real.log 2 + √(2 * x) * Real.log (2 * x)
      - Real.log 4 / 3 * x = _
    rw [Real.log_div (mul_pos (mul_pos h5 h6) h7).ne' (Real.rpow_pos_of_pos four_pos _).ne',
      Real.log_mul (mul_pos h5 h6).ne' h7.ne', Real.log_mul h5.ne' h6.ne', Real.log_rpow h6,
      Real.log_rpow four_pos, h8]
    ring
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    have hlog : ConcaveOn ℝ (Set.Ioi 0.5) Real.log :=
      strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · apply ConcaveOn.add
        · apply ConcaveOn.add
          · exact hlog
          · exact hlog
        · exact concaveOn_const _ (convex_Ioi _)
      convert!
        ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)))
        using 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul]
      rw [← mul_lt_mul_iff_right₀ (two_pos)]
      norm_num1
      rfl
    apply ConvexOn.smul
    · refine div_nonneg (Real.log_nonneg (by norm_num1)) (by norm_num1)
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  have hfx : f x ≤ 0 := by
    suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
      obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
      exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
    refine ⟨18, 512, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
    · have hs : √(2 * 18 : ℝ) = ((6 : ℕ) : ℝ) :=
        (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
      have e1 : (4 : ℝ) ^ ((18 : ℝ) / 3) = (4 : ℝ) ^ (6 : ℕ) := by
        rw [show (18 : ℝ) / 3 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hf 18 (by norm_num1)]
      apply Real.log_nonneg
      rw [hs, Real.rpow_natCast, e1, one_le_div (by positivity)]
      norm_num
    · have hs : √(2 * 512 : ℝ) = ((32 : ℕ) : ℝ) :=
        (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
      rw [hf 512 (by norm_num1)]
      apply Real.log_nonpos (hf' 512 (by norm_num1)).le
      rw [hs, Real.rpow_natCast, div_le_one (Real.rpow_pos_of_pos four_pos _)]
      calc (512 : ℝ) * (2 * 512) * (2 * 512) ^ (32 : ℕ) ≤ (4 : ℝ) ^ (170 : ℕ) := by norm_num
        _ = (4 : ℝ) ^ ((170 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (4 : ℝ) ^ ((512 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [hf x h5] at hfx
  have hle : x * (2 * x) * (2 * x) ^ √(2 * x) / (4 : ℝ) ^ (x / 3) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have := Real.log_pos hc
    linarith
  rw [div_le_one (Real.rpow_pos_of_pos four_pos _)] at hle
  have hsplit : (4 : ℝ) ^ x = (4 : ℝ) ^ (x / 3) * (4 : ℝ) ^ (2 * x / 3) := by
    rw [← Real.rpow_add four_pos]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos four_pos _).le

theorem nat_ineq {n : ℕ} (n_large : 512 ≤ n) :
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (real_ineq (by exact_mod_cast n_large))
  have hn : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n_large
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hs : ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ √(2 * (n : ℝ)) := by
    have := @Real.nat_sqrt_le_real_sqrt (2 * n)
    push_cast at this
    exact this
  have hd : (((2 * n / 3 : ℕ)) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have := (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
    push_cast at this
    exact this
  have hA : (0 : ℝ) ≤ (n : ℝ) * (2 * n) := by positivity
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · refine mul_le_mul_of_nonneg_left ?_ hA
    exact Real.rpow_le_rpow_of_exponent_le h1 hs
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd

theorem cb_le (n : ℕ) (hn : 2 < n)
    (no : ∀ p : ℕ, p.Prime → n < p → p ≤ 2 * n - 2 → False) :
    Nat.centralBinom n ≤ (2 * n) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) := by
  have hT : Nat.centralBinom n = ∏ p ∈ insert (2 * n - 1) (Finset.range (2 * n / 3 + 1)),
      p ^ (Nat.centralBinom n).factorization p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_range] at hx
      rw [Finset.mem_range]
      omega
    · intro x hx hxT
      rw [Finset.mem_range] at hx
      rw [Finset.mem_insert, Finset.mem_range, not_or] at hxT
      obtain ⟨h1, h2⟩ := hxT
      by_cases hp : x.Prime
      · by_cases hxn : x ≤ n
        · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hxn (by omega),
            pow_zero]
        · exfalso
          by_cases hx2 : x ≤ 2 * n - 2
          · exact no x hp (by omega) hx2
          · have hx3 : x = 2 * n := by omega
            subst hx3
            rcases hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 n) with h | h <;> omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
  rw [hT, Finset.prod_insert (by rw [Finset.mem_range]; omega)]
  apply Nat.mul_le_mul
  · have := Nat.pow_factorization_choose_le (p := 2 * n - 1) (n := 2 * n) (k := n) (by omega)
    rwa [Nat.centralBinom_eq_two_mul_choose]
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt hn
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

theorem key (n : ℕ) (h : 512 ≤ n) : ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ 2 * n - 2 := by
  by_contra! hno
  have h1 := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have h2 := cb_le n (by omega) (fun p hp hp1 hp2 => by have := hno p hp hp1; omega)
  have h3 := nat_ineq h
  have h4 : n * Nat.centralBinom n ≤
      n * ((2 * n) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3))) :=
    Nat.mul_le_mul_left _ h2
  have e : n * ((2 * n) * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3))) =
      n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring
  exact absurd h1 (not_lt.mpr ((h4.trans (le_of_eq e)).trans h3))

theorem succ_step {n : ℕ} (q p : ℕ) (hp : p.Prime) (cov : p ≤ 2 * q - 2)
    (H : n < q → ∃ r : ℕ, r.Prime ∧ n < r ∧ r ≤ 2 * n - 2) (hn : n < p) :
    ∃ r : ℕ, r.Prime ∧ n < r ∧ r ≤ 2 * n - 2 := by
  by_cases h : n < q
  · exact H h
  · have hq : q ≤ n := Nat.le_of_not_lt h
    have hle : p ≤ 2 * n - 2 := by clear H hp; omega
    exact ⟨p, hp, hn, hle⟩

theorem all (n : ℕ) (h4 : 4 ≤ n) : ∃ q : ℕ, q.Prime ∧ n < q ∧ q ≤ 2 * n - 2 := by
  rcases lt_or_ge 511 n with h | h
  · exact key n h
  replace h : n < 521 := by omega
  revert h
  refine succ_step 263 521 (by norm_num) (by norm_num) ?_
  refine succ_step 137 263 (by norm_num) (by norm_num) ?_
  refine succ_step 71 137 (by norm_num) (by norm_num) ?_
  refine succ_step 37 71 (by norm_num) (by norm_num) ?_
  refine succ_step 23 37 (by norm_num) (by norm_num) ?_
  refine succ_step 13 23 (by norm_num) (by norm_num) ?_
  refine succ_step 11 13 (by norm_num) (by norm_num) ?_
  refine succ_step 7 11 (by norm_num) (by norm_num) ?_
  refine succ_step 5 7 (by norm_num) (by norm_num) ?_
  intro hn
  exact ⟨5, by norm_num, by omega, by omega⟩

end A151819Bertrand

theorem OMA.solution : OMA.R_oeis_a151819_R1_H2_R1.H1 := by
  intro p hp h5
  exact A151819Bertrand.all p (by omega)
