import OMAStatements.S_mo_423128
import Mathlib

namespace OMA.W255_423128

open Finset

section
variable {E : Type*} [Fintype E] (p : E → ℝ)

noncomputable def wt {n : ℕ} (w : Fin n → E) : ℝ := ∏ i, p (w i)
noncomputable def ell (x : E) : ℝ := -Real.log (p x)
noncomputable def Lw {n : ℕ} (w : Fin n → E) : ℝ := ∑ i, ell p (w i)
noncomputable def Hh : ℝ := ∑ x, Real.negMulLog (p x)
noncomputable def Vv : ℝ := ∑ x, p x * (ell p x - Hh p) ^ 2

lemma gen (n : ℕ) (g : Fin n → E → ℝ) :
    ∑ w : Fin n → E, wt p w * ∏ k, g k (w k) = ∏ k, ∑ x, p x * g k x := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [wt, ← Finset.prod_mul_distrib]

variable {p}

lemma wt_nonneg (hp : ∀ x, 0 ≤ p x) {n : ℕ} (w : Fin n → E) : 0 ≤ wt p w :=
  Finset.prod_nonneg (fun i _ => hp _)

lemma sum_wt (hs : ∑ x, p x = 1) (n : ℕ) : ∑ w : Fin n → E, wt p w = 1 := by
  have := gen p n (fun _ _ => 1)
  simp only [prod_const_one, mul_one] at this
  rw [this, hs, prod_const_one]

lemma sum_p_ell : ∑ x, p x * ell p x = Hh p := by
  unfold Hh ell
  apply Finset.sum_congr rfl
  intro x _
  rw [Real.negMulLog]; ring

lemma sum_centered (hs : ∑ x, p x = 1) : ∑ x, p x * (ell p x - Hh p) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, sum_p_ell, ← Finset.sum_mul, hs, one_mul, sub_self]

lemma second (hs : ∑ x, p x = 1) (n : ℕ) :
    ∑ w : Fin n → E, wt p w * (Lw p w - n * Hh p) ^ 2 = n * Vv p := by
  have hL : ∀ w : Fin n → E, Lw p w - n * Hh p = ∑ i, (ell p (w i) - Hh p) := by
    intro w
    simp [Lw, Finset.sum_sub_distrib]
  have hpair : ∀ i j : Fin n, ∑ w : Fin n → E, wt p w * ((ell p (w i) - Hh p) * (ell p (w j) - Hh p))
      = if i = j then Vv p else 0 := by
    intro i j
    have := gen p n (fun k x => (if k = i then ell p x - Hh p else 1) *
      (if k = j then ell p x - Hh p else 1))
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
    rw [this]
    split_ifs with hij
    · subst hij
      rw [Finset.prod_eq_single i]
      · simp only [if_true]
        unfold Vv
        apply Finset.sum_congr rfl; intro x _; ring
      · intro k _ hk
        simp only [hk, if_false, mul_one, hs]
      · simp
    · rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      simp only [if_true, if_neg hij, mul_one]
      exact sum_centered hs
  calc ∑ w : Fin n → E, wt p w * (Lw p w - n * Hh p) ^ 2
      = ∑ w : Fin n → E, ∑ i, ∑ j, wt p w * ((ell p (w i) - Hh p) * (ell p (w j) - Hh p)) := by
        apply Finset.sum_congr rfl; intro w _
        rw [hL, sq, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ w : Fin n → E, wt p w * ((ell p (w i) - Hh p) * (ell p (w j) - Hh p)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
    _ = n * Vv p := by
        simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma cheb (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    ∑ w : Fin n → E, (if n * δ ≤ |Lw p w - n * Hh p| then wt p w else 0) ≤ Vv p / (n * δ ^ 2) := by
  have hnd : (0 : ℝ) < n * δ := by positivity
  have h1 : ∀ w : Fin n → E, (if n * δ ≤ |Lw p w - n * Hh p| then wt p w else 0) ≤
      wt p w * (Lw p w - n * Hh p) ^ 2 / (n * δ) ^ 2 := by
    intro w
    split_ifs with h
    · rw [le_div_iff₀ (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg hp w)
      rw [← sq_abs (Lw p w - _)]
      exact pow_le_pow_left₀ hnd.le h 2
    · exact div_nonneg (mul_nonneg (wt_nonneg hp w) (sq_nonneg _)) (by positivity)
  calc _ ≤ ∑ w : Fin n → E, wt p w * (Lw p w - n * Hh p) ^ 2 / (n * δ) ^ 2 :=
        Finset.sum_le_sum (fun w _ => h1 w)
    _ = n * Vv p / (n * δ) ^ 2 := by rw [← Finset.sum_div, second hs]
    _ = Vv p / (n * δ ^ 2) := by
        have : (n : ℝ) ≠ 0 := by positivity
        field_simp

lemma wt_eq (hp : ∀ x, 0 ≤ p x) {n : ℕ} (w : Fin n → E) (hw : 0 < wt p w) :
    wt p w = Real.exp (-Lw p w) := by
  have hpos : ∀ i, 0 < p (w i) := by
    intro i
    rcases (hp (w i)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : wt p w = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
      linarith
  rw [← Real.exp_log hw]
  congr 1
  unfold wt Lw ell
  rw [Real.log_prod (fun i _ => (hpos i).ne')]
  simp

end

end OMA.W255_423128

open OMA.W255_423128 in
theorem OMA.solution : type_of% @OMA.S_mo_423128.main := by
  intro E _ p hp hs ε hε0 hε1
  -- bounds for a fixed δ and n
  have upper : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n → Vv p / (n * δ ^ 2) ≤ ε →
      Real.log (OMA.S_mo_423128.coverSize p ε n : ℝ) ≤ n * (Hh p + δ) := by
    intro δ hδ n hn hV
    classical
    set U := Finset.univ.filter (fun w : Fin n → E => 0 < wt p w ∧ Lw p w ≤ n * (Hh p + δ))
    have hcov : 1 - ε ≤ ∑ w ∈ U, ∏ i : Fin n, p (w i) := by
      have hpt : ∀ w : Fin n → E, wt p w ≤ (if w ∈ U then wt p w else 0) +
          (if n * δ ≤ |Lw p w - n * Hh p| then wt p w else 0) := by
        intro w
        by_cases hU : w ∈ U
        · simp only [hU, if_true]; split_ifs <;> linarith [wt_nonneg hp w]
        · simp only [hU, if_false, zero_add]
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt,
            not_le] at hU
          rcases hU with h | h
          · split_ifs <;> linarith [wt_nonneg hp w]
          · rw [if_pos]
            rw [le_abs]; left; linarith
      have := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hpt w)
      rw [Finset.sum_add_distrib, sum_wt hs, ← Finset.sum_filter] at this
      have hc := cheb hp hs n hn δ hδ
      have : 1 ≤ ∑ w ∈ U, wt p w + Vv p / (n * δ ^ 2) := by
        have e : Finset.univ.filter (fun w => w ∈ U) = U := by ext; simp
        rw [e] at this; linarith
      show 1 - ε ≤ ∑ w ∈ U, wt p w
      linarith
    have hle : OMA.S_mo_423128.coverSize p ε n ≤ U.card := Nat.sInf_le ⟨U, rfl, hcov⟩
    have hcard : (U.card : ℝ) * Real.exp (-(n * (Hh p + δ))) ≤ 1 := by
      calc (U.card : ℝ) * Real.exp (-(n * (Hh p + δ))) = ∑ w ∈ U, Real.exp (-(n * (Hh p + δ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ U, wt p w := by
            apply Finset.sum_le_sum
            intro w hw
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rw [wt_eq hp w hw.1]
            exact Real.exp_le_exp.2 (by linarith [hw.2])
        _ ≤ ∑ w : Fin n → E, wt p w :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun w _ _ => wt_nonneg hp w)
        _ = 1 := sum_wt hs n
    have hcard' : (U.card : ℝ) ≤ Real.exp (n * (Hh p + δ)) := by
      have := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (n * (Hh p + δ))).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at this
    rcases Nat.eq_zero_or_pos (OMA.S_mo_423128.coverSize p ε n) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      have hH : 0 ≤ Hh p := by
        unfold Hh
        apply Finset.sum_nonneg
        intro x _
        apply Real.negMulLog_nonneg (hp x)
        rw [← hs]
        exact Finset.single_le_sum (fun y _ => hp y) (Finset.mem_univ x)
      positivity
    · calc Real.log (OMA.S_mo_423128.coverSize p ε n : ℝ) ≤ Real.log (Real.exp (n * (Hh p + δ))) := by
            apply Real.log_le_log (by exact_mod_cast hpos)
            exact le_trans (by exact_mod_cast hle) hcard'
        _ = n * (Hh p + δ) := Real.log_exp _
  have lower : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n → Vv p / (n * δ ^ 2) ≤ (1 - ε) / 2 →
      Real.log ((1 - ε) / 2) + n * (Hh p - δ) ≤
        Real.log (OMA.S_mo_423128.coverSize p ε n : ℝ) := by
    intro δ hδ n hn hV
    classical
    have hne : {k : ℕ | ∃ A : Finset (Fin n → E), A.card = k ∧
        1 - ε ≤ ∑ w ∈ A, ∏ i : Fin n, p (w i)}.Nonempty := by
      refine ⟨_, Finset.univ, rfl, ?_⟩
      have := sum_wt hs n
      unfold wt at this
      rw [this]; linarith
    obtain ⟨A, hA, hmass⟩ := Nat.sInf_mem hne
    have hpt : ∀ w : Fin n → E, wt p w ≤ Real.exp (-(n * (Hh p - δ))) +
        (if n * δ ≤ |Lw p w - n * Hh p| then wt p w else 0) := by
      intro w
      rcases (wt_nonneg hp w).lt_or_eq with hw | hw
      · by_cases hL : n * (Hh p - δ) ≤ Lw p w
        · rw [wt_eq hp w hw]
          have : Real.exp (-Lw p w) ≤ Real.exp (-(n * (Hh p - δ))) :=
            Real.exp_le_exp.2 (by linarith)
          split_ifs <;> linarith [Real.exp_pos (-Lw p w)]
        · rw [if_pos]
          · linarith [Real.exp_pos (-(n * (Hh p - δ)))]
          · rw [le_abs]; right; push Not at hL; linarith
      · rw [← hw]; split_ifs <;> linarith [Real.exp_pos (-(n * (Hh p - δ)))]
    have hsum : 1 - ε ≤ A.card * Real.exp (-(n * (Hh p - δ))) + Vv p / (n * δ ^ 2) := by
      calc 1 - ε ≤ ∑ w ∈ A, wt p w := hmass
        _ ≤ ∑ w ∈ A, (Real.exp (-(n * (Hh p - δ))) +
            (if n * δ ≤ |Lw p w - n * Hh p| then wt p w else 0)) :=
            Finset.sum_le_sum (fun w _ => hpt w)
        _ = A.card * Real.exp (-(n * (Hh p - δ))) +
            ∑ w ∈ A, (if n * δ ≤ |Lw p w - n * Hh p| then wt p w else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ A.card * Real.exp (-(n * (Hh p - δ))) +
            ∑ w : Fin n → E, (if n * δ ≤ |Lw p w - n * Hh p| then wt p w else 0) := by
            apply add_le_add_right
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
              (fun w _ _ => by split_ifs <;> linarith [wt_nonneg hp w])
        _ ≤ _ := by gcongr; exact cheb hp hs n hn δ hδ
    have h2 : (1 - ε) / 2 ≤ A.card * Real.exp (-(n * (Hh p - δ))) := by linarith
    have h3 : (1 - ε) / 2 * Real.exp (n * (Hh p - δ)) ≤ A.card := by
      have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (n * (Hh p - δ))).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    have hpos : 0 < (1 - ε) / 2 * Real.exp (n * (Hh p - δ)) := by
      have : 0 < 1 - ε := by linarith
      positivity
    unfold OMA.S_mo_423128.coverSize
    rw [← hA]
    calc Real.log ((1 - ε) / 2) + n * (Hh p - δ)
        = Real.log ((1 - ε) / 2 * Real.exp (n * (Hh p - δ))) := by
          rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log (A.card : ℝ) := Real.log_le_log hpos h3
  -- eventual bounds
  have ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      Hh p - 2 * δ ≤ Real.log (OMA.S_mo_423128.coverSize p ε n : ℝ) / n ∧
      Real.log (OMA.S_mo_423128.coverSize p ε n : ℝ) / n ≤ Hh p + δ := by
    intro δ hδ
    have t1 := (tendsto_const_div_atTop_nhds_zero_nat (Vv p / δ ^ 2))
    have t2 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log ((1 - ε) / 2)))
    have m := lt_min hε0 (by linarith : (0 : ℝ) < (1 - ε) / 2)
    have e1 := (t1.eventually (gt_mem_nhds m))
    have e2 := (t2.eventually (lt_mem_nhds (neg_lt_zero.2 hδ)))
    filter_upwards [e1, e2, Filter.eventually_gt_atTop 0] with n h1 h2 hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hV : Vv p / (n * δ ^ 2) = Vv p / δ ^ 2 / n := by
      field_simp
    have hV1 : Vv p / (n * δ ^ 2) ≤ ε := by
      rw [hV]; exact le_trans h1.le (min_le_left _ _)
    have hV2 : Vv p / (n * δ ^ 2) ≤ (1 - ε) / 2 := by
      rw [hV]; exact le_trans h1.le (min_le_right _ _)
    have u := upper δ hδ n hn hV1
    have l := lower δ hδ n hn hV2
    constructor
    · rw [le_div_iff₀ hnr]
      have : -δ * n < Real.log ((1 - ε) / 2) := by
        have := (lt_div_iff₀ hnr).1 h2; linarith
      nlinarith
    · rw [div_le_iff₀ hnr]; linarith
  change Filter.Tendsto _ _ (nhds (Hh p))
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [ev ((Hh p - a) / 3) (by linarith)] with n hn
    linarith [hn.1]
  · intro b hb
    filter_upwards [ev ((b - Hh p) / 2) (by linarith)] with n hn
    linarith [hn.2]
