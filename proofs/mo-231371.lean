import OMAStatements.S_mo_231371
import Mathlib

-- Problem: mo-231371
-- Upstream: https://mathoverflow.net/questions/231371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_231371

open Finset
open OMA.S_mo_231371

lemma row_sum (f : ℕ → ℂ) (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (∑ l ∈ Icc 1 n, if d * l ∣ n then f l else 0) =
      if d ∣ n then (∑ l ∈ Icc 1 (n / d), if l ∣ n / d then f l else 0) else 0 := by
  classical
  by_cases h : d ∣ n
  · simp only [if_pos h, ← Nat.dvd_div_iff_mul_dvd h]
    symm
    apply sum_subset
    · intro l hl
      simp only [mem_Icc] at hl ⊢
      exact ⟨hl.1, hl.2.trans (Nat.div_le_self n d)⟩
    · intro l hl hnl
      simp only [mem_Icc, not_and] at hl hnl
      have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn h) hd
      have hnot : ¬ l ∣ n / d := fun hdiv => hnl hl.1 (Nat.le_of_dvd hpos hdiv)
      simp [hnot]
  · rw [if_neg h]
    apply sum_eq_zero
    intro l _
    have hnot : ¬ d * l ∣ n := fun hdiv => h (dvd_trans (dvd_mul_right d l) hdiv)
    simp [hnot]

lemma cutoff_split (f : ℕ → ℂ) (n k : ℕ) (_hf : ∀ i, k < i → i > n → f i = 0)
    (hf' : ∀ i, n < i → f i = 0) :
    (∑ i ∈ Icc 1 k, f i) + (∑ i ∈ Icc (k+1) n, f i) = ∑ i ∈ Icc 1 n, f i := by
  classical
  have h₁ : (Icc 1 n).filter (· ≤ k) = Icc 1 (min n k) := by
    ext i
    simp only [mem_filter, mem_Icc, le_min_iff]
    tauto
  have h₂ : (Icc 1 n).filter (fun i => ¬ i ≤ k) = Icc (k+1) n := by
    ext i
    simp only [mem_filter, mem_Icc, not_le]
    omega
  rw [← h₂, ← sum_filter_add_sum_filter_not (Icc 1 n) (· ≤ k) f, h₁, h₂]
  congr 1
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Icc, le_min_iff] at hi ⊢
    omega
  · intro i hi hni
    simp only [mem_Icc, le_min_iff] at hi hni
    exact hf' i (by omega)

lemma vaughan (Λ μ L : ℕ → ℂ) (U V n : ℕ)
    (hμ : ∀ m, 1 ≤ m → (∑ d ∈ Icc 1 m, if d ∣ m then μ d else 0) =
          if m = 1 then 1 else 0)
    (hΛ : ∀ m, 1 ≤ m → (∑ d ∈ Icc 1 m, if d ∣ m then Λ d else 0) = L m)
    (_hU : 1 ≤ U) (_hV : 1 ≤ V) (hn : V < n) :
    Λ n =
          (∑ d ∈ Icc 1 U, if d ∣ n then μ d * L (n / d) else 0) -
          (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 V,
            if d * l ∣ n then μ d * Λ l else 0) +
          (∑ d ∈ Icc (U + 1) n, ∑ l ∈ Icc (V + 1) n,
            if d * l ∣ n then μ d * Λ l else 0) := by
  classical
  have hnpos : 0 < n := by omega
  let F (d l : ℕ) : ℂ := if d * l ∣ n then μ d * Λ l else 0
  have hrow (d : ℕ) (hd : 0 < d) :
      (∑ l ∈ Icc 1 n, F d l) = if d ∣ n then μ d * L (n / d) else 0 := by
    have h : (∑ l ∈ Icc 1 n, F d l) = μ d * (∑ l ∈ Icc 1 n, if d*l ∣ n then Λ l else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      unfold F
      split <;> simp_all
    rw [h, row_sum Λ n d hnpos hd]
    split
    next hdiv =>
      rw [hΛ _ (Nat.div_pos (Nat.le_of_dvd hnpos hdiv) hd)]
    next => simp
  have hcol (l : ℕ) (hl : 0 < l) :
      (∑ d ∈ Icc 1 n, F d l) = if l = n then Λ n else 0 := by
    have h : (∑ d ∈ Icc 1 n, F d l) = Λ l * (∑ d ∈ Icc 1 n, if l*d ∣ n then μ d else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      unfold F
      rw [mul_comm d l]
      split <;> simp [mul_comm]
    rw [h, row_sum μ n l hnpos hl]
    by_cases hdiv : l ∣ n
    · rw [if_pos hdiv, hμ _ (Nat.div_pos (Nat.le_of_dvd hnpos hdiv) hl)]
      have he : n / l = 1 ↔ l = n := by
        constructor
        · intro he
          have hh := Nat.div_mul_cancel hdiv
          rw [he, one_mul] at hh
          exact hh
        · rintro rfl
          exact Nat.div_self hnpos
      simp only [he]
      split <;> simp_all
    · have hne : l ≠ n := fun he => hdiv (he ▸ dvd_refl n)
      simp [hdiv, hne]
  have hz₁ (d l : ℕ) (h : n < d) : F d l = 0 := by
    have hnd : ¬ d*l ∣ n := fun hh => (not_le_of_gt h) (Nat.le_of_dvd hnpos (dvd_trans (dvd_mul_right d l) hh))
    simp [F, hnd]
  have hz₂ (d l : ℕ) (h : n < l) : F d l = 0 := by
    have hnd : ¬ d*l ∣ n := fun hh => (not_le_of_gt h) (Nat.le_of_dvd hnpos (dvd_trans (dvd_mul_left l d) hh))
    simp [F, hnd]
  have hS : (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 n, F d l) =
      ∑ d ∈ Icc 1 U, if d ∣ n then μ d * L (n/d) else 0 := by
    apply sum_congr rfl
    intro d hd
    exact hrow d (mem_Icc.mp hd).1
  have hsplit₁ : (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 V, F d l) +
      (∑ d ∈ Icc 1 U, ∑ l ∈ Icc (V+1) n, F d l) =
      ∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 n, F d l := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    exact cutoff_split (F d) n V (fun i _ hi => hz₂ d i hi) (hz₂ d)
  have hsplit₂ : (∑ d ∈ Icc 1 U, ∑ l ∈ Icc (V+1) n, F d l) +
      (∑ d ∈ Icc (U+1) n, ∑ l ∈ Icc (V+1) n, F d l) =
      ∑ d ∈ Icc 1 n, ∑ l ∈ Icc (V+1) n, F d l := by
    apply cutoff_split
    · intro d _ hd
      exact sum_eq_zero (fun l _ => hz₁ d l hd)
    · intro d hd
      exact sum_eq_zero (fun l _ => hz₁ d l hd)
  have htotal : (∑ d ∈ Icc 1 n, ∑ l ∈ Icc (V+1) n, F d l) = Λ n := by
    rw [sum_comm]
    have h : (∑ l ∈ Icc (V+1) n, ∑ d ∈ Icc 1 n, F d l) =
        ∑ l ∈ Icc (V+1) n, if l = n then Λ n else 0 := by
      apply sum_congr rfl
      intro l hl
      exact hcol l (by have := (mem_Icc.mp hl).1; omega)
    rw [h, sum_eq_single n]
    · simp
    · intro l _ hl
      simp [hl]
    · intro hh
      exact False.elim (hh (mem_Icc.mpr ⟨by omega, le_rfl⟩))
  change Λ n = _ - (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 V, F d l) +
      (∑ d ∈ Icc (U+1) n, ∑ l ∈ Icc (V+1) n, F d l)
  rw [← hS, ← hsplit₁, add_sub_cancel_left, hsplit₂, htotal]

end OMA.Aux_mo_231371

namespace OMA.Aux_mo_231371

open Finset
open OMA.S_mo_231371

lemma char_add (x y : ℝ) : eChar (x+y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma char_conj (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  unfold eChar
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma char_norm (x : ℝ) : ‖eChar x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma char_zero : eChar 0 = 1 := by simp [eChar]

lemma char_continuous : Continuous eChar := by
  unfold eChar
  fun_prop

lemma char_int_integral (k : ℤ) :
    (∫ t in (0 : ℝ)..1, eChar ((k : ℝ)*t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, char_zero]
  · let c : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      unfold c
      exact mul_ne_zero (by exact_mod_cast hk) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he : ∀ t : ℝ, eChar ((k : ℝ)*t) = Complex.exp (c * t) := by
      intro t
      unfold eChar c
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hc' : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I k
    simp [hc', hk]

lemma orthog_sum (s t : Finset ℕ) (a b : ℕ → ℂ) (w : ℕ) :
    (∫ β in (0 : ℝ)..1, (∑ n ∈ s, a n * eChar ((n : ℝ)*β)) *
      starRingEnd ℂ (∑ m ∈ t, b m * eChar ((m : ℝ)*β)) * eChar ((w : ℝ)*β)) =
      ∑ n ∈ s, ∑ m ∈ t, if n+w = m then a n * starRingEnd ℂ (b m) else 0 := by
  classical
  let K (n m : ℕ) : ℤ := (n : ℤ) - m + w
  let f (n m : ℕ) (β : ℝ) : ℂ := (a n * starRingEnd ℂ (b m)) * eChar ((K n m : ℝ)*β)
  have hf (n m : ℕ) : Continuous (f n m) := by
    unfold f
    exact continuous_const.mul (char_continuous.comp (continuous_const.mul continuous_id))
  calc
    _ = ∫ β in (0 : ℝ)..1, ∑ n ∈ s, ∑ m ∈ t, f n m β := by
      apply intervalIntegral.integral_congr
      intro β _
      simp only [map_sum, map_mul, char_conj, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro m _
      have hchar : eChar ((n : ℝ)*β) * eChar (-((m : ℝ)*β)) * eChar ((w : ℝ)*β) =
          eChar ((K n m : ℝ)*β) := by
        rw [← char_add, ← char_add]
        congr 1
        unfold K
        push_cast
        ring
      unfold f
      rw [← hchar]
      ring
    _ = ∑ n ∈ s, ∫ β in (0 : ℝ)..1, ∑ m ∈ t, f n m β := by
      apply intervalIntegral.integral_finsetSum
      intro n _
      exact (continuous_finsetSum _ fun m _ => hf n m).intervalIntegrable 0 1
    _ = _ := by
      apply sum_congr rfl
      intro n _
      rw [intervalIntegral.integral_finsetSum (fun m _ => (hf n m).intervalIntegrable 0 1)]
      apply sum_congr rfl
      intro m _
      unfold f
      rw [intervalIntegral.integral_const_mul, char_int_integral]
      have hh : K n m = 0 ↔ n+w = m := by
        unfold K
        omega
      simp only [hh]
      split <;> simp

lemma convolution (Λ : ℕ → ℝ) (w X : ℕ) (α : ℝ) :
    expSumT Λ w X α =
      ∫ β in (0 : ℝ)..1,
        expSumS Λ X (α + β) * starRingEnd ℂ (expSumS Λ (X + w) β) *
          eChar ((w : ℝ) * β) := by
  classical
  have hS (β : ℝ) :
      expSumS Λ X (α + β) =
        ∑ n ∈ Icc 1 X, ((Λ n : ℂ) * eChar ((n : ℝ)*α)) * eChar ((n : ℝ)*β) := by
    unfold expSumS
    apply sum_congr rfl
    intro n _
    rw [mul_add, char_add, mul_assoc]
  simp_rw [hS]
  unfold expSumS
  rw [orthog_sum]
  unfold expSumT
  apply sum_congr rfl
  intro n hn
  rw [sum_eq_single (n+w)]
  · simp [mul_assoc, mul_comm, mul_left_comm]
  · intro m _ hm
    exact if_neg (Ne.symm hm)
  · intro h
    exact False.elim (h (mem_Icc.mpr (by have := mem_Icc.mp hn; omega)))

lemma char_pow (n : ℕ) (α : ℝ) : eChar ((n : ℝ)*α) = eChar α ^ n := by
  unfold eChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma geometric (N : ℕ) (α : ℝ) (hα : Real.sin (Real.pi * α) ≠ 0) :
    ‖∑ n ∈ Icc 1 N, eChar ((n : ℝ) * α)‖ ≤
      min (N : ℝ) (1 / |Real.sin (Real.pi * α)|) := by
  apply le_min
  · calc
      _ ≤ ∑ n ∈ Icc 1 N, ‖eChar ((n : ℝ)*α)‖ := norm_sum_le _ _
      _ = N := by simp [char_norm]
  · let z := eChar α
    have hz : ‖z‖ = 1 := char_norm α
    have hzsub : ‖z-1‖ = 2 * |Real.sin (Real.pi * α)| := by
      unfold z eChar
      rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
      rw [show 2 * Real.pi * α / 2 = Real.pi * α by ring]
      simp [Real.norm_eq_abs]
    have hpos : 0 < |Real.sin (Real.pi * α)| := abs_pos.mpr hα
    have hsum : (∑ n ∈ Icc 1 N, eChar ((n : ℝ) * α)) * (z-1) = z * (z^N-1) := by
      simp_rw [char_pow]
      change (∑ n ∈ Icc 1 N, z^n) * (z-1) = _
      have hicc : Icc 1 N = Ico 1 (N+1) := by
        ext i
        simp only [mem_Icc, mem_Ico]
        omega
      rw [hicc, sum_Ico_eq_sum_range]
      rw [show N + 1 - 1 = N by omega]
      simp only [pow_add, pow_one, ← mul_sum, mul_assoc, geom_sum_mul]
    have hbound : ‖z*(z^N-1)‖ ≤ 2 := by
      rw [norm_mul, hz, one_mul]
      calc
        ‖z^N-1‖ ≤ ‖z^N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by norm_num [norm_pow, hz]
    have h := congrArg norm hsum
    rw [norm_mul, hzsub] at h
    apply (le_div_iff₀ hpos).2
    nlinarith

lemma pointwise_bound (Λ : ℕ → ℝ) (w X : ℕ) (α : ℝ) :
    ‖expSumT Λ w X α‖ ^ 2 ≤
      (∑ n ∈ Icc 1 X, Λ n ^ 2) * (∑ n ∈ Icc 1 X, Λ (n + w) ^ 2) := by
  have h : ‖expSumT Λ w X α‖ ≤ ∑ n ∈ Icc 1 X, |Λ n| * |Λ (n+w)| := by
    unfold expSumT
    calc
      _ ≤ ∑ n ∈ Icc 1 X, ‖((Λ n * Λ (n+w) : ℝ) : ℂ) * eChar ((n : ℝ)*α)‖ := norm_sum_le _ _
      _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs, char_norm]
  calc
    _ ≤ (∑ n ∈ Icc 1 X, |Λ n| * |Λ (n+w)|)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ _ := by
      simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq (Icc 1 X) (fun n => |Λ n|) (fun n => |Λ (n+w)|)

lemma parseval (Λ : ℕ → ℝ) (w X : ℕ) :
    (∫ β in (0 : ℝ)..1, ‖expSumT Λ w X β‖ ^ 2) =
      ∑ n ∈ Icc 1 X, (Λ n * Λ (n+w))^2 := by
  classical
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hf (β : ℝ) :
      ((‖expSumT Λ w X β‖ ^ 2 : ℝ) : ℂ) =
        expSumT Λ w X β * starRingEnd ℂ (expSumT Λ w X β) * eChar ((0 : ℕ) * β) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [char_zero]
  simp_rw [hf]
  unfold expSumT
  have hh : (∫ β in (0 : ℝ)..1, (∑ n ∈ Icc 1 X, ((Λ n * Λ (n+w) : ℝ) : ℂ) * eChar ((n : ℝ)*β)) *
        starRingEnd ℂ (∑ m ∈ Icc 1 X, ((Λ m * Λ (m+w) : ℝ) : ℂ) * eChar ((m : ℝ)*β)) *
        eChar (((0 : ℕ) : ℝ)*β)) = _ :=
    orthog_sum (Icc 1 X) (Icc 1 X) (fun n => ((Λ n * Λ (n+w) : ℝ) : ℂ)) (fun n => ((Λ n * Λ (n+w) : ℝ) : ℂ)) 0
  simp only [hh]
  push_cast
  apply sum_congr rfl
  intro n hn
  simp only [add_zero]
  rw [sum_eq_single n]
  · simp [pow_two]
  · intro m _ hm
    exact if_neg (Ne.symm hm)
  · intro h
    exact False.elim (h hn)

end OMA.Aux_mo_231371

theorem OMA.solution : type_of% @OMA.S_mo_231371.main := by
  refine ⟨OMA.Aux_mo_231371.vaughan, OMA.Aux_mo_231371.convolution,
    OMA.Aux_mo_231371.geometric, ?_⟩
  intro Λ w X α
  exact ⟨OMA.Aux_mo_231371.pointwise_bound Λ w X α, OMA.Aux_mo_231371.parseval Λ w X⟩
