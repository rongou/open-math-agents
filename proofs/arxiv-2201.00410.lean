import OMAStatements.S_arxiv_2201_00410
import Mathlib
open Polynomial Polynomial.Chebyshev
private lemma recU (n : ℤ) : U ℝ (n+2) = 2*X*U ℝ (n+1)-U ℝ n := U_add_two ℝ n
private lemma shift (m : ℤ) (n : ℕ) : U ℝ (m+n) + U ℝ (m-n) = 2*T ℝ n*U ℝ m := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    have h := recU (m-1)
    simp only [sub_add_cancel, show m-1+2=m+1 by ring] at h
    simp [h]
  | more n h0 h1 =>
    push_cast at *
    have hp := recU (m+n)
    have hm := recU (m-n-2)
    have ht := T_add_two ℝ (n:ℤ)
    linear_combination (norm := ring_nf) hp + hm + 2*X*h1 - h0 - 2*U ℝ m*ht

private lemma fac (a k : ℕ) (x : ℝ) :
    (U ℝ ((a:ℤ)*k-1)).eval x = (U ℝ ((a:ℤ)-1)).eval ((T ℝ k).eval x) * (U ℝ ((k:ℤ)-1)).eval x := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    have h := congrArg (Polynomial.eval x) (shift (((n:ℤ)+1)*k-1) k)
    have u := congrArg (Polynomial.eval ((T ℝ k).eval x)) (recU ((n:ℤ)-1))
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_ofNat] at h u
    push_cast at *
    linear_combination (norm := ring_nf) h + 2*(T ℝ k).eval x*h1 - h0 - (U ℝ ((k:ℤ)-1)).eval x*u

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro k hk x y _ _
  constructor
  · intro h
    have e := h 1 2 (by decide) (by decide)
    rw [fac 2 k y, fac 2 k x] at e
    norm_num at e
    by_contra! hn
    obtain ⟨hx,hy,ht⟩ := hn
    apply ht
    apply mul_left_cancel₀ (mul_ne_zero hx hy)
    linear_combination -e/2
  · intro h a b ha hb
    rw [fac a k x, fac b k y, fac a k y, fac b k x]
    rcases h with h|h|h <;> rw [h] <;> ring
