import OMAStatements.S_arxiv_2108_13284
import Mathlib

-- Proposition 3.1 of arXiv:2108.13284 and the product bound. A sign vector for n is spread over
-- blocks of four with the pattern (-, +, +, -); each block of the sum for 4n collapses to
-- 4 sin t sin 2t times one term of the sum for n. The product bound follows by induction in
-- steps of two from n = 4 and n = 8.

namespace OMA.Proof_arxiv_2108_13284

open Finset Real OMA.S_arxiv_2108_13284

theorem sum4 (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (4 * m), g i =
      ∑ k ∈ range m, (g (4 * k) + g (4 * k + 1) + g (4 * k + 2) + g (4 * k + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem M_le (n : ℕ) (b : ℕ → ℤˣ) :
    M n ≤ |∑ k ∈ range (n / 4), ((b k : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)| := by
  have h := Finset.inf'_le (s := univ)
    (fun b : Fin (n / 4) → ℤˣ =>
      |∑ k : Fin (n / 4), ((b k : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)|)
    (Finset.mem_univ (fun k : Fin (n / 4) => b k))
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => ((b k : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)) (n / 4)]
  exact h

theorem M_eq (n : ℕ) : ∃ b : ℕ → ℤˣ,
    M n = |∑ k ∈ range (n / 4), ((b k : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)| := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_inf' (s := univ) Finset.univ_nonempty
    (fun b : Fin (n / 4) → ℤˣ =>
      |∑ k : Fin (n / 4), ((b k : ℤ) : ℝ) * sin ((2 * (k : ℝ) + 1) * π / n)|)
  refine ⟨fun k => if h : k < n / 4 then c ⟨k, h⟩ else 1, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => (((if h : k < n / 4 then c ⟨k, h⟩ else 1 : ℤˣ) : ℤ) : ℝ) *
      sin ((2 * (k : ℝ) + 1) * π / n)) (n / 4)]
  simpa [M] using hc

theorem trig (c t : ℝ) :
    -sin (c - 3 * t) + sin (c - t) + sin (c + t) - sin (c + 3 * t) =
      4 * sin t * sin (2 * t) * sin c := by
  have h1 := cos_sub (2 * t) t
  have h3 := cos_add (2 * t) t
  rw [show 2 * t - t = t by ring] at h1
  rw [show 2 * t + t = 3 * t by ring] at h3
  rw [sin_sub, sin_sub, sin_add, sin_add]
  linear_combination 2 * sin c * (h1 - h3)

theorem key (m : ℕ) (hm : 0 < m) :
    M (4 * (4 * m)) ≤
      M (4 * m) * (4 * sin (π / (4 * (4 * (m : ℝ)))) * sin (π / (2 * (4 * (m : ℝ))))) := by
  obtain ⟨b, hb⟩ := M_eq (4 * m)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hf : 0 ≤ 4 * sin (π / (4 * (4 * (m : ℝ)))) * sin (π / (2 * (4 * (m : ℝ)))) := by
    have h1 : 0 ≤ sin (π / (4 * (4 * (m : ℝ)))) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self pi_pos.le (by linarith))
    have h2 : 0 ≤ sin (π / (2 * (4 * (m : ℝ)))) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self pi_pos.le (by linarith))
    positivity
  refine (M_le _ (fun j => b (j / 4) * (if j % 4 = 0 ∨ j % 4 = 3 then -1 else 1))).trans
    (le_of_eq ?_)
  rw [hb, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4),
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 4), sum4]
  rw [← abs_of_nonneg hf, ← abs_mul, sum_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  have e0 : 4 * k / 4 = k := by omega
  have e1 : (4 * k + 1) / 4 = k := by omega
  have e2 : (4 * k + 2) / 4 = k := by omega
  have e3 : (4 * k + 3) / 4 = k := by omega
  have r0 : 4 * k % 4 = 0 := by omega
  have r1 : (4 * k + 1) % 4 = 1 := by omega
  have r2 : (4 * k + 2) % 4 = 2 := by omega
  have r3 : (4 * k + 3) % 4 = 3 := by omega
  simp only [e0, e1, e2, e3, r0, r1, r2, r3]
  have T := trig ((2 * (k : ℝ) + 1) * π / ((4 * m : ℕ) : ℝ)) (π / (4 * (4 * (m : ℝ))))
  have a0 : (2 * ((4 * k : ℕ) : ℝ) + 1) * π / ((4 * (4 * m) : ℕ) : ℝ) =
      (2 * (k : ℝ) + 1) * π / ((4 * m : ℕ) : ℝ) - 3 * (π / (4 * (4 * (m : ℝ)))) := by
    push_cast; field_simp; ring
  have a1 : (2 * ((4 * k + 1 : ℕ) : ℝ) + 1) * π / ((4 * (4 * m) : ℕ) : ℝ) =
      (2 * (k : ℝ) + 1) * π / ((4 * m : ℕ) : ℝ) - π / (4 * (4 * (m : ℝ))) := by
    push_cast; field_simp; ring
  have a2 : (2 * ((4 * k + 2 : ℕ) : ℝ) + 1) * π / ((4 * (4 * m) : ℕ) : ℝ) =
      (2 * (k : ℝ) + 1) * π / ((4 * m : ℕ) : ℝ) + π / (4 * (4 * (m : ℝ))) := by
    push_cast; field_simp; ring
  have a3 : (2 * ((4 * k + 3 : ℕ) : ℝ) + 1) * π / ((4 * (4 * m) : ℕ) : ℝ) =
      (2 * (k : ℝ) + 1) * π / ((4 * m : ℕ) : ℝ) + 3 * (π / (4 * (4 * (m : ℝ)))) := by
    push_cast; field_simp; ring
  have a4 : π / (2 * (4 * (m : ℝ))) = 2 * (π / (4 * (4 * (m : ℝ)))) := by
    field_simp; ring
  rw [a0, a1, a2, a3, a4]
  simp only [true_or, or_true, if_true, show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 3) by decide,
    show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 3) by decide, if_false, mul_one, mul_neg, Units.val_neg,
    Int.cast_neg, neg_mul]
  linear_combination ((b k : ℤ) : ℝ) * T

theorem base4 : M 4 ≤ sin (π / 4) := by
  have h := M_le 4 (fun _ => 1)
  norm_num at h
  rw [sin_pi_div_four]
  rwa [abs_of_nonneg (by positivity)] at h

theorem base8 : M 8 ≤ 2 * sin (π / 4) * sin (π / 8) := by
  have h := M_le 8 (fun k => if k = 0 then -1 else 1)
  norm_num [sum_range_succ] at h
  rw [← sin_pi_div_eight] at h
  have e1 : 3 * π / 8 = π / 4 + π / 8 := by ring
  have e2 : π / 8 = π / 4 - π / 8 := by ring
  have hp : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have : -sin (π / 8) + sin (3 * π / 8) = 2 * sin (π / 4) * sin (π / 8) := by
    rw [e1]; nth_rewrite 1 [e2]
    rw [sin_sub, sin_add, sin_pi_div_four, cos_pi_div_four]; ring
  rw [this, abs_of_nonneg (by rw [sin_pi_div_four]; positivity)] at h
  exact h

theorem prodBound (s : ℕ) :
    M (2 ^ (s + 2)) ≤ 2 ^ s * ∏ k ∈ Icc 1 (s + 2), sin (π / 2 ^ k) := by
  induction s using Nat.twoStepInduction with
  | zero =>
    have := base4
    simpa [prod_Icc_succ_top] using this
  | one =>
    have := base8
    norm_num [prod_Icc_succ_top] at this ⊢
    linarith
  | more s ih _ =>
    have hk := key (2 ^ s) (by positivity)
    have hs1 : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hf : 0 ≤ 4 * sin (π / (4 * (4 * ((2 ^ s : ℕ) : ℝ)))) *
        sin (π / (2 * (4 * ((2 ^ s : ℕ) : ℝ)))) := by
      have h1 : 0 ≤ sin (π / (4 * (4 * ((2 ^ s : ℕ) : ℝ)))) :=
        sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self pi_pos.le (by linarith))
      have h2 : 0 ≤ sin (π / (2 * (4 * ((2 ^ s : ℕ) : ℝ)))) :=
        sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self pi_pos.le (by linarith))
      positivity
    rw [show 2 ^ (s + 2) = 4 * 2 ^ s by ring] at ih
    rw [show 2 ^ (s + 2 + 2) = 4 * (4 * 2 ^ s) by ring]
    refine hk.trans ((mul_le_mul_of_nonneg_right ih hf).trans (le_of_eq ?_))
    rw [prod_Icc_succ_top (b := s + 2 + 1) (by omega), prod_Icc_succ_top (b := s + 2) (by omega)]
    push_cast
    rw [show (2 : ℝ) ^ (s + 2 + 1 + 1) = 4 * (4 * 2 ^ s) by ring,
      show (2 : ℝ) ^ (s + 2 + 1) = 2 * (4 * 2 ^ s) by ring]
    ring

theorem main_proof :
    (∀ s : ℕ, 2 ≤ s →
      M (4 * 2 ^ s) ≤
        M (2 ^ s) * (4 * Real.sin (Real.pi / (4 * 2 ^ s)) * Real.sin (Real.pi / (2 * 2 ^ s)))) ∧
    (∀ s : ℕ, 2 ≤ s →
      M (2 ^ s) ≤ 2 ^ (s - 2) * ∏ k ∈ Finset.Icc 1 s, Real.sin (Real.pi / 2 ^ k)) := by
  constructor
  · intro s hs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    have hk := key (2 ^ t) (by positivity)
    rw [show 2 ^ (2 + t) = 4 * 2 ^ t by ring]
    rw [show (2 : ℝ) ^ (2 + t) = 4 * ((2 ^ t : ℕ) : ℝ) by push_cast; ring]
    exact hk
  · intro s hs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    have := prodBound t
    rw [show 2 + t - 2 = t by omega, show 2 + t = t + 2 by ring]
    exact this

end OMA.Proof_arxiv_2108_13284

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13284.main :=
  OMA.Proof_arxiv_2108_13284.main_proof
