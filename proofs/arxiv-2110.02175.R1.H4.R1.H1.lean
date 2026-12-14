import OMAReductions.R_arxiv_2110_02175_R1_H4_R1
import Mathlib.LinearAlgebra.Lagrange

-- Step arxiv-2110.02175.R1.H4.R1.H1: hypothesis H1 of reduction arxiv-2110.02175.R1.H4.R1
-- Credit: @erubboli

namespace OMA.P_arxiv_2110_02175_R1_H4_R1_H1

open OMA.S_arxiv_2110_02175 OMA.R_arxiv_2110_02175_R1_H4_R1
open Finset Polynomial
open scoped BigOperators Classical

/-! ### Part 1: Algebraic and Partial-Fraction Identities -/

private lemma doubleFactorial_odd_pos (n : ℕ) : (0 : ℝ) < (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  exact_mod_cast Nat.doubleFactorial_pos (2 * n - 1)

private lemma doubleFactorial_odd_ne_zero (n : ℕ) :
    (Nat.doubleFactorial (2 * n - 1) : ℝ) ≠ 0 :=
  (doubleFactorial_odd_pos n).ne'

private lemma doubleFactorial_two_mul_succ (r : ℕ) :
    Nat.doubleFactorial (2 * (r + 1) - 1) = (2 * r + 1) * Nat.doubleFactorial (2 * r - 1) := by
  cases r with
  | zero => decide
  | succ r =>
    have h1 : 2 * (r + 1 + 1) - 1 = (2 * (r + 1) - 1) + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two]
    have h2 : 2 * (r + 1) - 1 + 2 = 2 * (r + 1) + 1 := by omega
    rw [h2]

private lemma choose_two_mul_succ (r : ℕ) :
    (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * (r + 1 : ℝ) =
      2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by
  have hnat : Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) =
      2 * (2 * r + 1) * Nat.choose (2 * r) r := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    have hsub1 : 2 * (r + 1) - (r + 1) = r + 1 := by omega
    have hsub2 : 2 * r - r = r := by omega
    rw [hsub1] at h1
    rw [hsub2] at h2
    have hfac : (2 * (r + 1)).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, mul_assoc]
    have hpos : 0 < r.factorial * r.factorial * (r + 1) := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      Nat.choose (2 * (r + 1)) (r + 1) * (r + 1) * (r.factorial * r.factorial * (r + 1))
          = Nat.choose (2 * (r + 1)) (r + 1) * (r + 1).factorial * (r + 1).factorial := by
            rw [Nat.factorial_succ]; ring
      _ = (2 * (r + 1)).factorial := h1
      _ = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := hfac
      _ = (2 * r + 2) * (2 * r + 1) * (Nat.choose (2 * r) r * r.factorial * r.factorial) := by
            rw [h2]
      _ = 2 * (2 * r + 1) * Nat.choose (2 * r) r * (r.factorial * r.factorial * (r + 1)) := by
            ring
  exact_mod_cast hnat

private lemma doubleFactorial_div_factorial (r : ℕ) :
    (Nat.doubleFactorial (2 * r - 1) : ℝ) / (Nat.factorial r : ℝ) =
      (Nat.choose (2 * r) r : ℝ) / 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [doubleFactorial_two_mul_succ, Nat.factorial_succ]
    push_cast
    have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hch := choose_two_mul_succ r
    rw [div_eq_div_iff (mul_ne_zero hr1 hfac) (by positivity)]
    have hih : (Nat.doubleFactorial (2 * r - 1) : ℝ) * 2 ^ r =
        (Nat.choose (2 * r) r : ℝ) * (r.factorial : ℝ) := by
      rwa [div_eq_div_iff hfac h2] at ih
    calc
      (2 * (r : ℝ) + 1) * (Nat.doubleFactorial (2 * r - 1) : ℝ) * 2 ^ (r + 1)
          = 2 * (2 * (r : ℝ) + 1) * ((Nat.doubleFactorial (2 * r - 1) : ℝ) * 2 ^ r) := by
            rw [pow_succ]; ring
      _ = 2 * (2 * (r : ℝ) + 1) * ((Nat.choose (2 * r) r : ℝ) * (r.factorial : ℝ)) := by
            rw [hih]
      _ = (2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ)) * (r.factorial : ℝ) := by ring
      _ = ((Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * ((r : ℝ) + 1)) * (r.factorial : ℝ) := by
            rw [← hch]
      _ = (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * (((r : ℝ) + 1) * (r.factorial : ℝ)) := by ring

private lemma prod_sub_half_left (r : ℕ) :
    ∏ j ∈ range r, ((r : ℝ) - (j : ℝ) - 1 / 2) =
      (Nat.doubleFactorial (2 * r - 1) : ℝ) / 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hshift : ∏ j ∈ range (r + 1), (((r + 1 : ℕ) : ℝ) - (j : ℝ) - 1 / 2) =
        (((r + 1 : ℕ) : ℝ) - (0 : ℕ) - 1 / 2) *
          ∏ j ∈ range r, ((r : ℝ) - (j : ℝ) - 1 / 2) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    rw [hshift, ih, doubleFactorial_two_mul_succ]
    push_cast
    rw [pow_succ]
    ring

private lemma prod_sub_half_right (r m : ℕ) :
    ∏ j ∈ Ico r (r + m), ((r : ℝ) - (j : ℝ) - 1 / 2) =
      (-1 : ℝ) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Ico r (r + (m + 1)) = insert (r + m) (Ico r (r + m)) := by
      ext j
      simp only [mem_Ico, mem_insert]
      omega
    have hnotmem : r + m ∉ Ico r (r + m) := by simp
    rw [hsplit, Finset.prod_insert hnotmem, ih, doubleFactorial_two_mul_succ]
    push_cast
    rw [pow_succ, pow_succ]
    ring

private lemma prod_sub_int_left (r : ℕ) :
    ∏ j ∈ range r, ((r : ℝ) - (j : ℝ)) = (Nat.factorial r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ']
    have h1 : ∏ x ∈ range r, (((r + 1 : ℕ) : ℝ) - ((x + 1 : ℕ) : ℝ)) =
        ∏ x ∈ range r, ((r : ℝ) - (x : ℝ)) := by
      apply Finset.prod_congr rfl
      intro x _
      push_cast
      ring
    rw [h1, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_sub_int_right (r m : ℕ) :
    ∏ j ∈ Ico (r + 1) (r + 1 + m), ((r : ℝ) - (j : ℝ)) =
      (-1 : ℝ) ^ m * (Nat.factorial m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Ico (r + 1) (r + 1 + (m + 1)) =
        insert (r + 1 + m) (Ico (r + 1) (r + 1 + m)) := by
      ext j
      simp only [mem_Ico, mem_insert]
      omega
    have hnotmem : r + 1 + m ∉ Ico (r + 1) (r + 1 + m) := by simp
    rw [hsplit, Finset.prod_insert hnotmem, ih, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    ring

private lemma lagrange_partial_fraction (s : ℕ) (hs : 1 ≤ s) (x : ℝ)
    (hx : ∀ r < s, x ≠ (r : ℝ)) :
    ∑ r ∈ range s,
        ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r)) *
          ((Nat.choose (2 * r) r : ℝ) / 4 ^ r) / (x - (r : ℝ)) =
      (∏ j ∈ range (s - 1), (x - (j : ℝ) - 1 / 2)) /
        (∏ j ∈ range s, (x - (j : ℝ))) := by
  let P : Polynomial ℝ := ∏ j ∈ range (s - 1), (Polynomial.X - Polynomial.C ((j : ℝ) + 1 / 2))
  let v : ℕ → ℝ := fun i => (i : ℝ)
  have hvs : Set.InjOn v (range s) := fun a _ b _ hab => Nat.cast_injective hab
  have hdeg : P.degree < (range s).card := by
    have hPdeg : P.degree = ↑(s - 1) := by
      dsimp [P]
      rw [Polynomial.degree_prod]
      have h1 : ∀ j ∈ range (s - 1), (Polynomial.X - Polynomial.C ((j : ℝ) + 1 / 2)).degree = 1 :=
        fun j _ => Polynomial.degree_X_sub_C _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range]
      simp
    rw [hPdeg, Finset.card_range]
    exact_mod_cast (show s - 1 < s by omega)
  have hinterp := Lagrange.eq_interpolate (s := range s) (v := v) hvs hdeg
  have heval := congrArg (Polynomial.eval x) hinterp
  have hPx : P.eval x = ∏ j ∈ range (s - 1), (x - (j : ℝ) - 1 / 2) := by
    dsimp [P]
    rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hdenom_ne : (∏ j ∈ range s, (x - (j : ℝ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hx j (Finset.mem_range.mp hj))
  rw [eq_div_iff hdenom_ne, ← hPx, heval]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r < s := Finset.mem_range.mp hr
  have hxr : x - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (hx r hrs)
  have hprod_erase : (x - (r : ℝ)) * ∏ j ∈ (range s).erase r, (x - (j : ℝ)) =
      ∏ j ∈ range s, (x - (j : ℝ)) :=
    Finset.mul_prod_erase (range s) (fun j => x - (j : ℝ)) hr
  have hPr : P.eval (r : ℝ) =
      (-1 : ℝ) ^ (s - 1 - r) *
        ((Nat.doubleFactorial (2 * r - 1) : ℝ) / 2 ^ r) *
        ((Nat.doubleFactorial (2 * (s - 1 - r) - 1) : ℝ) / 2 ^ (s - 1 - r)) := by
    dsimp [P]
    rw [Polynomial.eval_prod]
    have hsplit : range (s - 1) = range r ∪ Ico r (r + (s - 1 - r)) := by
      ext j
      simp only [mem_range, mem_union, mem_Ico]
      omega
    have hdisj : Disjoint (range r) (Ico r (r + (s - 1 - r))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mem_range, mem_Ico] at hj1 hj2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hL : ∏ j ∈ range r, (Polynomial.X - Polynomial.C ((j : ℝ) + 1 / 2)).eval (r : ℝ) =
        ∏ j ∈ range r, ((r : ℝ) - (j : ℝ) - 1 / 2) := by
      apply Finset.prod_congr rfl; intro j _; simp; ring
    have hR : ∏ j ∈ Ico r (r + (s - 1 - r)),
        (Polynomial.X - Polynomial.C ((j : ℝ) + 1 / 2)).eval (r : ℝ) =
        ∏ j ∈ Ico r (r + (s - 1 - r)), ((r : ℝ) - (j : ℝ) - 1 / 2) := by
      apply Finset.prod_congr rfl; intro j _; simp; ring
    rw [hL, hR, prod_sub_half_left, prod_sub_half_right]
    ring
  have hden_r : ∏ j ∈ (range s).erase r, ((r : ℝ) - (j : ℝ)) =
      (-1 : ℝ) ^ (s - 1 - r) * (Nat.factorial r : ℝ) * (Nat.factorial (s - 1 - r) : ℝ) := by
    have hsplit : (range s).erase r = range r ∪ Ico (r + 1) (r + 1 + (s - 1 - r)) := by
      ext j
      simp only [mem_erase, mem_range, mem_union, mem_Ico]
      omega
    have hdisj : Disjoint (range r) (Ico (r + 1) (r + 1 + (s - 1 - r))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mem_range, mem_Ico] at hj1 hj2
      omega
    rw [hsplit, Finset.prod_union hdisj, prod_sub_int_left, prod_sub_int_right]
    ring
  have hden_r_ne : (∏ j ∈ (range s).erase r, ((r : ℝ) - (j : ℝ))) ≠ 0 := by
    rw [hden_r]
    have h1 : (-1 : ℝ) ^ (s - 1 - r) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    have h3 : (Nat.factorial (s - 1 - r) : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hbasis_eval : (Lagrange.basis (range s) v r).eval x =
      (∏ j ∈ (range s).erase r, (x - (j : ℝ))) /
        (∏ j ∈ (range s).erase r, ((r : ℝ) - (j : ℝ))) := by
    rw [Lagrange.basis, Polynomial.eval_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Lagrange.basisDivisor, v, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]
    ring
  have hcoeff : P.eval (r : ℝ) / (∏ j ∈ (range s).erase r, ((r : ℝ) - (j : ℝ))) =
      ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r)) *
        ((Nat.choose (2 * r) r : ℝ) / 4 ^ r) := by
    rw [hPr, hden_r]
    have h1 : (-1 : ℝ) ^ (s - 1 - r) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    have h3 : (Nat.factorial (s - 1 - r) : ℝ) ≠ 0 := by positivity
    have h4 : (2 : ℝ) ^ r ≠ 0 := by positivity
    have h5 : (2 : ℝ) ^ (s - 1 - r) ≠ 0 := by positivity
    have hc1 := doubleFactorial_div_factorial r
    have hc2 := doubleFactorial_div_factorial (s - 1 - r)
    have h4pow : ∀ n : ℕ, (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := fun n => by
      rw [← mul_pow]; norm_num
    rw [h4pow, h4pow]
    calc
      ((-1 : ℝ) ^ (s - 1 - r) * ((Nat.doubleFactorial (2 * r - 1) : ℝ) / 2 ^ r) *
          ((Nat.doubleFactorial (2 * (s - 1 - r) - 1) : ℝ) / 2 ^ (s - 1 - r))) /
        ((-1 : ℝ) ^ (s - 1 - r) * (r.factorial : ℝ) * ((s - 1 - r).factorial : ℝ))
          = ((Nat.doubleFactorial (2 * (s - 1 - r) - 1) : ℝ) / ((s - 1 - r).factorial : ℝ) /
              2 ^ (s - 1 - r)) *
            ((Nat.doubleFactorial (2 * r - 1) : ℝ) / (r.factorial : ℝ) / 2 ^ r) := by
            field_simp
      _ = ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 2 ^ (s - 1 - r) /
              2 ^ (s - 1 - r)) *
            ((Nat.choose (2 * r) r : ℝ) / 2 ^ r / 2 ^ r) := by
            rw [hc1, hc2]
      _ = ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / (2 ^ (s - 1 - r) * 2 ^ (s - 1 - r))) *
            ((Nat.choose (2 * r) r : ℝ) / (2 ^ r * 2 ^ r)) := by
            ring
  rw [Polynomial.eval_mul, Polynomial.eval_C, hbasis_eval, ← hprod_erase, ← hcoeff]
  dsimp [v]
  field_simp

private lemma prod_sub_half_eq_doubleFactorial (k s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ k) :
    ∏ j ∈ range (s - 1), ((k : ℝ) - (j : ℝ) - 1 / 2) =
      (Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * k - 2 * s + 1) : ℝ) * 2 ^ (s - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction m with
  | zero =>
    simp only [add_zero, Nat.sub_self, range_zero, prod_empty, pow_zero, mul_one]
    have h1 : 2 * k - 2 * 1 + 1 = 2 * k - 1 := by omega
    rw [h1, div_self (doubleFactorial_odd_ne_zero k)]
  | succ m ih =>
    have hsk' : 1 + m ≤ k := by omega
    have hih := ih hsk'
    have hsub1 : 1 + (m + 1) - 1 = (1 + m - 1) + 1 := by omega
    rw [hsub1, Finset.prod_range_succ, hih]
    have hstep : Nat.doubleFactorial (2 * k - 2 * (1 + m) + 1) =
        (2 * k - 2 * (1 + m) + 1) * Nat.doubleFactorial (2 * k - 2 * (1 + (m + 1)) + 1) := by
      have heq : 2 * k - 2 * (1 + m) + 1 = (2 * k - 2 * (1 + (m + 1)) + 1) + 2 := by omega
      rw [heq, Nat.doubleFactorial_add_two]
    have hcast : (2 * (k : ℝ) - 2 * ((1 + m : ℕ) : ℝ) + 1) =
        ((2 * k - 2 * (1 + m) + 1 : ℕ) : ℝ) := by
      have hle : 2 * (1 + m) ≤ 2 * k := by omega
      rw [Nat.cast_add (2 * k - 2 * (1 + m)) 1, Nat.cast_sub hle]
      push_cast
      ring
    have hfac : ((k : ℝ) - ((1 + m - 1 : ℕ) : ℝ) - 1 / 2) =
        ((2 * k - 2 * (1 + m) + 1 : ℕ) : ℝ) / 2 := by
      rw [← hcast]
      have : (1 + m - 1 : ℕ) = m := by omega
      rw [this]
      push_cast
      ring
    rw [hfac, hstep]
    push_cast
    have hne1 : (Nat.doubleFactorial (2 * k - 2 * (1 + (m + 1)) + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hne2 : ((2 * k - 2 * (1 + m) + 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < 2 * k - 2 * (1 + m) + 1 := by omega
      exact_mod_cast this.ne'
    have hpow : (2 : ℝ) ^ (1 + m - 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp

private lemma prod_sub_int_eq_factorial (k s : ℕ) (hsk : s ≤ k) :
    ∏ j ∈ range s, ((k : ℝ) - (j : ℝ)) =
      (Nat.factorial k : ℝ) / (Nat.factorial (k - s) : ℝ) := by
  induction s with
  | zero => simp [div_self (show (k.factorial : ℝ) ≠ 0 by positivity)]
  | succ s ih =>
    have hsk' : s ≤ k := by omega
    rw [Finset.prod_range_succ, ih hsk']
    have hfac : (k - s).factorial = (k - s) * (k - (s + 1)).factorial := by
      have : k - s = (k - (s + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hcast : ((k - s : ℕ) : ℝ) = (k : ℝ) - (s : ℝ) := by
      rw [Nat.cast_sub hsk']
    rw [hfac, Nat.cast_mul, hcast]
    have hne1 : ((k : ℝ) - (s : ℝ)) ≠ 0 := by
      have : (s : ℝ) < (k : ℝ) := by exact_mod_cast (show s < k by omega)
      linarith
    have hne2 : ((k - (s + 1)).factorial : ℝ) ≠ 0 := by positivity
    field_simp

private lemma count_formula_rewrite (k r : ℕ) (hrk : r < k) :
    ((Nat.choose k (k - r) * 2 ^ (k - r - 1) * Nat.factorial (k - r - 1) *
        Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) =
      (Nat.factorial k : ℝ) * 2 ^ (k - 1) *
        ((Nat.choose (2 * r) r : ℝ) / 4 ^ r) / ((k : ℝ) - (r : ℝ)) := by
  have h1 : Nat.choose k (k - r) * (k - r).factorial * r.factorial = k.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k - r ≤ k by omega)
    rwa [show k - (k - r) = r by omega] at this
  have h2 : (k - r).factorial = (k - r) * (k - r - 1).factorial := by
    have hkr1 : k - r = (k - r - 1) + 1 := by omega
    conv_lhs => rw [hkr1]
    rw [Nat.factorial_succ, ← hkr1]
  have h3 : ((Nat.choose k (k - r) : ℝ) * (Nat.factorial (k - r - 1) : ℝ)) =
      (Nat.factorial k : ℝ) / (((k : ℝ) - (r : ℝ)) * (Nat.factorial r : ℝ)) := by
    have h1' : (Nat.choose k (k - r) : ℝ) * ((k - r : ℕ) : ℝ) * (Nat.factorial (k - r - 1) : ℝ) *
        (Nat.factorial r : ℝ) = (Nat.factorial k : ℝ) := by
      have h1'' : Nat.choose k (k - r) * (k - r) * (k - r - 1).factorial * r.factorial = k.factorial := by
        calc
          Nat.choose k (k - r) * (k - r) * (k - r - 1).factorial * r.factorial
              = Nat.choose k (k - r) * ((k - r) * (k - r - 1).factorial) * r.factorial := by ring
          _ = Nat.choose k (k - r) * (k - r).factorial * r.factorial := by rw [← h2]
          _ = k.factorial := h1
      exact_mod_cast h1''
    have hkr : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hrk.le
    rw [hkr] at h1'
    have hkr_ne : (k : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hrk
      linarith
    have hrf_ne : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff (mul_ne_zero hkr_ne hrf_ne)]
    linarith
  have h4 := doubleFactorial_div_factorial r
  have hpow : (2 : ℝ) ^ (k - r - 1) * (2 : ℝ) ^ r = (2 : ℝ) ^ (k - 1) := by
    rw [← pow_add, show k - r - 1 + r = k - 1 by omega]
  have h4pow : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
    rw [← mul_pow]; norm_num
  have hrf_ne : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  have h2r_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
  have hkr_ne : (k : ℝ) - (r : ℝ) ≠ 0 := by
    have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hrk
    linarith
  push_cast
  calc
    (Nat.choose k (k - r) : ℝ) * 2 ^ (k - r - 1) * ((k - r - 1).factorial : ℝ) *
        (Nat.doubleFactorial (2 * r - 1) : ℝ)
        = ((Nat.choose k (k - r) : ℝ) * ((k - r - 1).factorial : ℝ)) *
            2 ^ (k - r - 1) * (Nat.doubleFactorial (2 * r - 1) : ℝ) := by ring
    _ = ((Nat.factorial k : ℝ) / (((k : ℝ) - (r : ℝ)) * (Nat.factorial r : ℝ))) *
          2 ^ (k - r - 1) * (Nat.doubleFactorial (2 * r - 1) : ℝ) := by rw [h3]
    _ = (Nat.factorial k : ℝ) * 2 ^ (k - r - 1) *
          ((Nat.doubleFactorial (2 * r - 1) : ℝ) / (Nat.factorial r : ℝ)) /
          ((k : ℝ) - (r : ℝ)) := by field_simp
    _ = (Nat.factorial k : ℝ) * 2 ^ (k - r - 1) *
          ((Nat.choose (2 * r) r : ℝ) / 2 ^ r) / ((k : ℝ) - (r : ℝ)) := by rw [h4]
    _ = (Nat.factorial k : ℝ) * (2 ^ (k - r - 1) * 2 ^ r) *
          ((Nat.choose (2 * r) r : ℝ) / (2 ^ r * 2 ^ r)) / ((k : ℝ) - (r : ℝ)) := by
          field_simp
    _ = (Nat.factorial k : ℝ) * 2 ^ (k - 1) *
          ((Nat.choose (2 * r) r : ℝ) / 4 ^ r) / ((k : ℝ) - (r : ℝ)) := by
          rw [hpow, ← h4pow]

private lemma row_sum_step (k s : ℕ) (hs : 1 ≤ s) (hsk : 2 * s ≤ k) :
    (∑ r ∈ range s,
        ((Nat.choose k (k - r) * 2 ^ (k - r - 1) * Nat.factorial (k - r - 1) *
            Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
        ((2 * ((k : ℝ) - 2 * s + 1) /
          ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) *
            (Nat.factorial (k - s) : ℝ))) *
          ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r)))) =
      (Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ)) -
      (Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) *
          (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ)) := by
  let w : ℝ := 2 * ((k : ℝ) - 2 * s + 1) /
    ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))
  have h1 : ∀ r ∈ range s,
      ((Nat.choose k (k - r) * 2 ^ (k - r - 1) * Nat.factorial (k - r - 1) *
          Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
        (w * ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))) =
      (w * (Nat.factorial k : ℝ) * 2 ^ (k - 1)) *
        (((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r)) *
          ((Nat.choose (2 * r) r : ℝ) / 4 ^ r) / ((k : ℝ) - (r : ℝ))) := by
    intro r hr
    have hrk : r < k := by
      have := Finset.mem_range.mp hr
      omega
    rw [count_formula_rewrite k r hrk]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hxk : ∀ r < s, (k : ℝ) ≠ (r : ℝ) := by
    intro r hr heq
    have : k = r := by exact_mod_cast heq
    omega
  rw [lagrange_partial_fraction s hs (k : ℝ) hxk,
    prod_sub_half_eq_doubleFactorial k s hs (by omega),
    prod_sub_int_eq_factorial k s (by omega)]
  have hpow : (2 : ℝ) ^ (k - s) * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ (k - 1) := by
    rw [← pow_add, show k - s + (s - 1) = k - 1 by omega]
  have hdf_s : Nat.doubleFactorial (2 * s - 1) =
      (2 * s - 1) * Nat.doubleFactorial (2 * (s - 1) - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    have h := doubleFactorial_two_mul_succ m
    have ha : 2 * (1 + m) - 1 = 2 * (m + 1) - 1 := by omega
    have hb : 2 * (1 + m - 1) - 1 = 2 * m - 1 := by omega
    have hc : 2 * (1 + m) - 1 = 2 * m + 1 := by omega
    rw [ha, hb, h, ← hc, ha]
  have hdf_k : Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) =
      (2 * k - 2 * s + 1) * Nat.doubleFactorial (2 * k - 2 * s - 1) := by
    have ha : 2 * k - 2 * (s - 1) - 1 = (2 * k - 2 * s - 1) + 2 := by omega
    rw [ha, Nat.doubleFactorial_add_two]
    have hb : 2 * k - 2 * s - 1 + 2 = 2 * k - 2 * s + 1 := by omega
    rw [hb]
  have hEqIdx : 2 * k - 2 * (s - 1) - 1 = 2 * k - 2 * s + 1 := by omega
  have hne_df1 : (Nat.doubleFactorial (2 * s - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hne_df2 : (Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hne_df3 : (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hne_df4 : (Nat.doubleFactorial (2 * k - 2 * s + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hne_fk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hne_fks : (Nat.factorial (k - s) : ℝ) ≠ 0 := by positivity
  have hne_2ks : (2 : ℝ) ^ (k - s) ≠ 0 := by positivity
  have hne_2s1 : (2 : ℝ) ^ (s - 1) ≠ 0 := by positivity
  have hstep_LHS : w * (Nat.factorial k : ℝ) * 2 ^ (k - 1) *
      ((Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * k - 2 * s + 1) : ℝ) * 2 ^ (s - 1)) /
        ((Nat.factorial k : ℝ) / (Nat.factorial (k - s) : ℝ))) =
      (2 * ((k : ℝ) - 2 * s + 1)) * (Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s + 1) : ℝ)) := by
    dsimp [w]
    rw [← hpow]
    field_simp
  rw [hstep_LHS, ← hEqIdx]
  have hcast1 : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    have : 1 ≤ 2 * s := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hcast2 : ((2 * k - 2 * s + 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 * (s : ℝ) + 1 := by
    have : 2 * s ≤ 2 * k := by omega
    rw [Nat.cast_add, Nat.cast_sub this]; push_cast; ring
  have hne_df4' : (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  rw [div_sub_div _ _ (mul_ne_zero hne_df1 hne_df3) (mul_ne_zero hne_df2 hne_df4')]
  rw [div_eq_div_iff (mul_ne_zero hne_df1 hne_df4')
    (mul_ne_zero (mul_ne_zero hne_df1 hne_df3) (mul_ne_zero hne_df2 hne_df4'))]
  have hdf_s' : (Nat.doubleFactorial (2 * s - 1) : ℝ) =
      (2 * (s : ℝ) - 1) * (Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) := by
    rw [hdf_s, Nat.cast_mul, hcast1]
  have hdf_k' : (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ) =
      (2 * (k : ℝ) - 2 * (s : ℝ) + 1) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ) := by
    rw [hdf_k, Nat.cast_mul, hcast2]
  calc
    2 * ((k : ℝ) - 2 * (s : ℝ) + 1) * (Nat.doubleFactorial (2 * k - 1) : ℝ) *
        ((Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ) *
          ((Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) *
            (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ)))
        = (Nat.doubleFactorial (2 * k - 1) : ℝ) *
            ((2 * (k : ℝ) - 2 * (s : ℝ) + 1) - (2 * (s : ℝ) - 1)) *
            (Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) *
            (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ) *
            ((Nat.doubleFactorial (2 * s - 1) : ℝ) *
              (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ)) := by ring
    _ = ((Nat.doubleFactorial (2 * k - 1) : ℝ) *
            ((Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) *
              (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ)) -
          (Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ) *
            (Nat.doubleFactorial (2 * k - 1) : ℝ)) *
          ((Nat.doubleFactorial (2 * s - 1) : ℝ) *
            (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ)) := by
          rw [hdf_s', hdf_k']
          ring

private lemma row_sum_telescope (k t : ℕ) (ht : 1 ≤ t) :
    (∑ s ∈ Icc 1 t,
      ((Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ)) -
      (Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) *
          (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ)))) =
      (Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * t - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * t - 1) : ℝ)) -
      1 := by
  let T : ℕ → ℝ := fun s =>
    (Nat.doubleFactorial (2 * k - 1) : ℝ) /
      ((Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ))
  have hT0 : T 0 = 1 := by
    dsimp [T]
    simp only [Nat.cast_one, one_mul]
    exact div_self (doubleFactorial_odd_ne_zero k)
  suffices ∀ m : ℕ, 1 ≤ m → ∑ s ∈ Icc 1 m, (T s - T (s - 1)) = T m - T 0 by
    simpa only [T, hT0] using this t ht
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Icc 1 (1 + (d + 1)) = insert (1 + (d + 1)) (Icc 1 (1 + d)) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : 1 + (d + 1) ∉ Icc 1 (1 + d) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
    have hsub : 1 + (d + 1) - 1 = 1 + d := by omega
    rw [hsub]
    ring

/-! ### Part 2: Orbit Structure of Products of Two Fixed-Point-Free Involutions -/

private def IsFPFInv {α : Type*} (σ : Equiv.Perm α) : Prop :=
  σ * σ = 1 ∧ ∀ x, σ x ≠ x

private lemma isFPFInv_iff_isPerfectMatching {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) :
    IsFPFInv σ ↔ IsPerfectMatching σ := Iff.rfl

private lemma fpf_apply_self {α : Type*} {σ : Equiv.Perm α} (hσ : IsFPFInv σ) (x : α) :
    σ (σ x) = x := by
  have h := congrArg (fun p : Equiv.Perm α => p x) hσ.1
  simpa using h

private lemma fpf_inv {α : Type*} {σ : Equiv.Perm α} (hσ : IsFPFInv σ) :
    σ⁻¹ = σ :=
  inv_eq_of_mul_eq_one_right hσ.1

private lemma fpf_conj_mul {α : Type*} {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) :
    σ * (σ * τ) * σ⁻¹ = (σ * τ)⁻¹ := by
  rw [fpf_inv hσ, mul_inv_rev, fpf_inv hσ, fpf_inv hτ, ← mul_assoc, hσ.1, one_mul]

private lemma fpf_apply_zpow {α : Type*} {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) (n : ℤ) (x : α) :
    σ (((σ * τ) ^ n) x) = ((σ * τ) ^ (-n)) (σ x) := by
  have hconj : σ * (σ * τ) ^ n * σ⁻¹ = (σ * τ) ^ (-n) := by
    rw [← conj_zpow, fpf_conj_mul hσ hτ, inv_zpow, zpow_neg]
  have h := congrArg (fun p : Equiv.Perm α => p (σ x)) hconj
  simp only [Equiv.Perm.mul_apply, fpf_inv hσ, fpf_apply_self hσ] at h
  exact h

private lemma not_sameCycle_fpf_apply {α : Type*} {σ τ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (hτ : IsFPFInv τ) (x : α) :
    ¬ (σ * τ).SameCycle x (σ x) := by
  rintro ⟨n, hn⟩
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · let y := ((σ * τ) ^ m) x
    have hy : σ y = y := by
      dsimp [y]
      rw [fpf_apply_zpow hσ hτ m x, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      omega
    exact hσ.2 y hy
  · let y := ((σ * τ) ^ m) x
    have hτy : τ y = y := by
      have h1 : τ y = σ (((σ * τ) ^ (m + 1)) x) := by
        dsimp [y]
        rw [add_comm m 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          fpf_apply_self hσ]
      rw [h1, fpf_apply_zpow hσ hτ (m + 1) x, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add]
      dsimp [y]
      congr 2
      omega
    exact hτ.2 y hτy

private def permOrbit {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) (x : α) :
    Finset α :=
  Finset.univ.filter (fun y => g.SameCycle x y)

private lemma mem_permOrbit {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {x y : α} :
    y ∈ permOrbit g x ↔ g.SameCycle x y := by
  simp [permOrbit]

private lemma permOrbit_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {x y : α} (h : g.SameCycle x y) :
    permOrbit g x = permOrbit g y := by
  ext z
  simp only [mem_permOrbit]
  exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

private lemma card_permOrbit_pos {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (x : α) :
    0 < (permOrbit g x).card :=
  Finset.card_pos.mpr ⟨x, mem_permOrbit.mpr (Equiv.Perm.SameCycle.refl g x)⟩

private lemma card_permOrbit_le_half_of_invariant {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} (hσ : IsFPFInv σ) (hτ : IsFPFInv τ)
    {S : Finset α} (hSσ : ∀ x ∈ S, σ x ∈ S) (hSτ : ∀ x ∈ S, τ x ∈ S)
    {x : α} (hx : x ∈ S) :
    2 * (permOrbit (σ * τ) x).card ≤ S.card := by
  have hg : ∀ z ∈ S, (σ * τ) z ∈ S := fun z hz => hSσ _ (hSτ _ hz)
  have hginv : ∀ z ∈ S, (σ * τ)⁻¹ z ∈ S := by
    intro z hz
    rw [mul_inv_rev, fpf_inv hσ, fpf_inv hτ]
    exact hSτ _ (hSσ _ hz)
  have hzpow : ∀ (n : ℤ) (z : α), z ∈ S → ((σ * τ) ^ n) z ∈ S := by
    intro n
    induction n using Int.induction_on with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact hg _ (ih z hz)
    | pred k ih =>
      intro z hz
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact hginv _ (ih z hz)
  let O := permOrbit (σ * τ) x
  have hOS : O ⊆ S := by
    intro y hy
    obtain ⟨n, rfl⟩ := mem_permOrbit.mp hy
    exact hzpow n x hx
  have hOimS : O.image σ ⊆ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact hSσ z (hOS hz)
  have hdisj : Disjoint O (O.image σ) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy2
    have hxz : (σ * τ).SameCycle x z := mem_permOrbit.mp hz
    have hxsz : (σ * τ).SameCycle x (σ z) := mem_permOrbit.mp hy1
    exact not_sameCycle_fpf_apply hσ hτ z (hxz.symm.trans hxsz)
  have hcard_union : (O ∪ O.image σ).card = 2 * O.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective O σ.injective, two_mul]
  rw [← hcard_union]
  exact Finset.card_le_card (Finset.union_subset hOS hOimS)

private lemma permOrbit_eq_cycle_support {α : Type*} [Fintype α] [DecidableEq α]
    {c u : Equiv.Perm α} (hdisj : Equiv.Perm.Disjoint c u) (hc : c.IsCycle)
    {x : α} (hx : x ∈ c.support) :
    permOrbit (c * u) x = c.support := by
  have hzpow : ∀ n : ℤ, ((c * u) ^ n) x = (c ^ n) x := by
    intro n
    have hcomm : Commute c u := hdisj.commute
    rw [hcomm.mul_zpow, Equiv.Perm.mul_apply]
    have hux : (u ^ n) x = x := by
      have hfix : u x = x := (hdisj x).resolve_left (Equiv.Perm.mem_support.mp hx)
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfix]
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        exact Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm
    rw [hux]
  ext y
  rw [mem_permOrbit]
  constructor
  · rintro ⟨n, rfl⟩
    rw [hzpow n]
    exact Equiv.Perm.mem_support.mpr (by
      intro hfix
      have := Equiv.Perm.mem_support.mp hx
      have h1 : (c ^ n) (c x) = (c ^ n) x := by
        have hcomm : (c ^ n) (c x) = c ((c ^ n) x) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add_one, add_comm, zpow_one_add, Equiv.Perm.mul_apply]
        rw [hcomm, hfix]
      exact this ((c ^ n).injective h1))
  · intro hy
    obtain ⟨n, rfl⟩ := hc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
    exact ⟨n, hzpow n⟩

private lemma exists_permOrbit_of_mem_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {m : ℕ} (hm : m ∈ g.cycleType) :
    ∃ x : α, (permOrbit g x).card = m := by
  obtain ⟨c, u, rfl, hdisj, hc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hm
  obtain ⟨x, hx⟩ := hc.nonempty_support
  refine ⟨x, ?_⟩
  rw [permOrbit_eq_cycle_support hdisj hc hx, hcard]

private lemma mem_cycleType_of_two_le_card_permOrbit {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {x : α} (h2 : 2 ≤ (permOrbit g x).card) :
    (permOrbit g x).card ∈ g.cycleType := by
  have hne : g x ≠ x := by
    intro hfix
    have hzn : ∀ n : ℤ, (g ^ n) x = x := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hfix]
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        exact Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm
    have hsub : permOrbit g x ⊆ {x} := by
      intro y hy
      obtain ⟨n, rfl⟩ := mem_permOrbit.mp hy
      simpa using hzn n
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hc : (g.cycleOf x).IsCycle := g.isCycle_cycleOf hne
  have hsupp : (g.cycleOf x).support = permOrbit g x := by
    ext y
    rw [Equiv.Perm.mem_support_cycleOf_iff, mem_permOrbit]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, Equiv.Perm.mem_support.mpr hne⟩⟩
  have hdisj : Equiv.Perm.Disjoint (g.cycleOf x) ((g.cycleOf x)⁻¹ * g) := by
    intro y
    by_cases hy : g.SameCycle x y
    · right
      simp only [Equiv.Perm.mul_apply]
      rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.cycleOf_apply, if_pos hy]
    · left
      exact Equiv.Perm.cycleOf_apply_of_not_sameCycle hy
  refine Equiv.Perm.mem_cycleType_iff.mpr ⟨g.cycleOf x, (g.cycleOf x)⁻¹ * g, ?_, hdisj, hc, ?_⟩
  · simp
  · rw [hsupp]

private lemma max_cycleType_sup_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {m : ℕ} (hm : 2 ≤ m) :
    max g.cycleType.sup 1 = m ↔
      (∃ x : α, (permOrbit g x).card = m) ∧ (∀ x : α, (permOrbit g x).card ≤ m) := by
  have hsup_eq : max g.cycleType.sup 1 = m ↔ g.cycleType.sup = m := by omega
  rw [hsup_eq]
  constructor
  · intro hsup
    have hmem : m ∈ g.cycleType := by
      have hne : g.cycleType ≠ 0 := by
        intro h0
        rw [h0] at hsup
        simp at hsup
        omega
      obtain ⟨a0, ha0⟩ := Multiset.exists_mem_of_ne_zero hne
      have hfin : g.cycleType.toFinset.Nonempty := ⟨a0, Multiset.mem_toFinset.mpr ha0⟩
      obtain ⟨a, ha, hle⟩ := Finset.exists_max_image g.cycleType.toFinset id hfin
      have ha_mem : a ∈ g.cycleType := Multiset.mem_toFinset.mp ha
      have hmax : g.cycleType.sup ≤ a := by
        rw [Multiset.sup_le]
        intro b hb
        exact hle b (Multiset.mem_toFinset.mpr hb)
      have ha_le : a ≤ m := hsup ▸ Multiset.le_sup ha_mem
      have : a = m := by omega
      rwa [← this]
    refine ⟨exists_permOrbit_of_mem_cycleType hmem, fun x => ?_⟩
    by_cases h2 : 2 ≤ (permOrbit g x).card
    · have hxmem := mem_cycleType_of_two_le_card_permOrbit h2
      exact hsup ▸ Multiset.le_sup hxmem
    · omega
  · rintro ⟨⟨x, hx⟩, hle⟩
    apply le_antisymm
    · rw [Multiset.sup_le]
      intro a ha
      obtain ⟨y, hy⟩ := exists_permOrbit_of_mem_cycleType ha
      exact hy ▸ hle y
    · have hmem : m ∈ g.cycleType := hx ▸ mem_cycleType_of_two_le_card_permOrbit (by omega)
      exact Multiset.le_sup hmem

private lemma support_vanishes (t k : ℕ) (ht : 3 ≤ t) (hkt : 2 * t ≤ k)
    (σ τ : Equiv.Perm (Fin (2 * k))) (hσ : IsPerfectMatching σ) (hτ : IsPerfectMatching τ)
    (hint : SetwiseIntersecting t σ τ) :
    (∑ s ∈ Icc 1 t, ∑ r ∈ range s,
      if k - max ((σ * τ).cycleType.sup) 1 = r then
        (2 * ((k : ℝ) - 2 * s + 1) /
          ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
        ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))
      else 0) = 0 := by
  obtain ⟨S, hScard, hSσ, hSτ⟩ := hint
  have hScσ : ∀ x ∈ Sᶜ, σ x ∈ Sᶜ := by
    intro x hx
    rw [Finset.mem_compl] at hx ⊢
    intro hmem
    exact hx (fpf_apply_self hσ x ▸ hSσ (σ x) hmem)
  have hScτ : ∀ x ∈ Sᶜ, τ x ∈ Sᶜ := by
    intro x hx
    rw [Finset.mem_compl] at hx ⊢
    intro hmem
    exact hx (fpf_apply_self hτ x ▸ hSτ (τ x) hmem)
  have hSccard : Sᶜ.card = 2 * (k - t) := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
    omega
  have hsup : (σ * τ).cycleType.sup ≤ k - t := by
    rw [Multiset.sup_le]
    intro m hm
    obtain ⟨x, hx⟩ := exists_permOrbit_of_mem_cycleType hm
    by_cases hxS : x ∈ S
    · have hle := card_permOrbit_le_half_of_invariant hσ hτ hSσ hSτ hxS
      rw [hx, hScard] at hle
      omega
    · have hxSc : x ∈ Sᶜ := Finset.mem_compl.mpr hxS
      have hle := card_permOrbit_le_half_of_invariant hσ hτ hScσ hScτ hxSc
      rw [hx, hSccard] at hle
      omega
  have hmax : max (σ * τ).cycleType.sup 1 ≤ k - t := by omega
  apply Finset.sum_eq_zero
  intro s hs
  apply Finset.sum_eq_zero
  intro r hr
  have hsle : s ≤ t := (Finset.mem_Icc.mp hs).2
  have hrlt : r < s := Finset.mem_range.mp hr
  have hne : k - max (σ * τ).cycleType.sup 1 ≠ r := by omega
  simp [hne]

/-! ### Part 3: Exact Counting Bijection for Fiber Cardinalities -/

private lemma fin2_add_self (b : Fin 2) : b + b = 0 := by
  fin_cases b <;> decide

private lemma fin2_add_cancel_left (a b : Fin 2) : a + (a + b) = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_add_one_ne (b : Fin 2) : b + 1 ≠ b := by
  fin_cases b <;> decide

private lemma fin2_eq_add_one_of_ne {a b : Fin 2} (h : a ≠ b) : a = b + 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

private def canonFlip (α : Type*) : Equiv.Perm (α × Fin 2) where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 + 1)
  left_inv p := by ext <;> simp [add_assoc, fin2_add_self]
  right_inv p := by ext <;> simp [add_assoc, fin2_add_self]

private lemma isFPFInv_canonFlip (α : Type*) : IsFPFInv (canonFlip α) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, b⟩ <;> simp [canonFlip, add_assoc, fin2_add_self]
  · intro ⟨i, b⟩ h
    exact fin2_add_one_ne b (congrArg Prod.snd h)

private lemma exists_equiv_canonFlip {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) (hσ : IsFPFInv σ) :
    ∃ e : Fin (2 * k) ≃ Fin k × Fin 2, e.permCongr σ = canonFlip (Fin k) := by
  let L : Finset (Fin (2 * k)) := Finset.univ.filter (fun x => x < σ x)
  have hLcomp : L.image σ = Lᶜ := by
    ext y
    simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [fpf_apply_self hσ]
      exact not_lt.mpr hx.le
    · intro hy
      have hlt : σ y < y := lt_of_le_of_ne (not_lt.mp hy) (hσ.2 y)
      exact ⟨σ y, by rwa [fpf_apply_self hσ], fpf_apply_self hσ y⟩
  have hLcard : L.card = k := by
    have h1 : L.card + Lᶜ.card = 2 * k := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have h2 : Lᶜ.card = L.card := by
      rw [← hLcomp, Finset.card_image_of_injective L σ.injective]
    omega
  have heL : Nonempty ({x : Fin (2 * k) // x ∈ L} ≃ Fin k) := by
    apply Fintype.card_eq.mp
    simp [hLcard]
  obtain ⟨eL⟩ := heL
  have hσ_mem : ∀ x, x ∉ L → σ x ∈ L := by
    intro x hx
    have : x ∈ Lᶜ := Finset.mem_compl.mpr hx
    rw [← hLcomp] at this
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp this
    have : σ x = z := by rw [← hzx, fpf_apply_self hσ]
    rwa [this]
  have hσ_not_mem : ∀ x, x ∈ L → σ x ∉ L := by
    intro x hx hmem
    have : σ x ∈ Lᶜ := by rw [← hLcomp]; exact Finset.mem_image_of_mem σ hx
    exact Finset.mem_compl.mp this hmem
  let e : Fin (2 * k) ≃ Fin k × Fin 2 :=
    { toFun := fun x => if hx : x ∈ L then (eL ⟨x, hx⟩, 0) else (eL ⟨σ x, hσ_mem x hx⟩, 1)
      invFun := fun p => if p.2 = 0 then (eL.symm p.1).1 else σ (eL.symm p.1).1
      left_inv := fun x => by
        by_cases hx : x ∈ L
        · simp [hx]
        · simp [hx, fpf_apply_self hσ]
      right_inv := fun ⟨i, b⟩ => by
        fin_cases b
        · simp [(eL.symm i).2]
        · have hnot : σ (eL.symm i).1 ∉ L := hσ_not_mem _ (eL.symm i).2
          simp [hnot, fpf_apply_self hσ] }
  refine ⟨e, Equiv.ext fun ⟨i, b⟩ => ?_⟩
  fin_cases b
  · change e (σ (e.symm (i, 0))) = (i, 0 + 1)
    have h1 : e.symm (i, 0) = (eL.symm i).1 := by simp [e]
    have hnot : σ (eL.symm i).1 ∉ L := hσ_not_mem _ (eL.symm i).2
    rw [h1]
    simp [e, hnot, fpf_apply_self hσ]
  · change e (σ (e.symm (i, 1))) = (i, 1 + 1)
    have h1 : e.symm (i, 1) = σ (eL.symm i).1 := by simp [e]
    rw [h1, fpf_apply_self hσ]
    simp [e, (eL.symm i).2]

private lemma isFPFInv_permCongr {α β : Type*} (e : α ≃ β) (τ : Equiv.Perm α) :
    IsFPFInv (e.permCongr τ) ↔ IsFPFInv τ := by
  constructor
  · rintro ⟨hsq, hfp⟩
    refine ⟨?_, ?_⟩
    · ext x
      have h := congrArg (fun p : Equiv.Perm β => p (e x)) hsq
      simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.one_apply] at h
      exact e.injective h
    · intro x hx
      exact hfp (e x) (by simp [Equiv.permCongr_apply, hx])
  · rintro ⟨hsq, hfp⟩
    refine ⟨?_, ?_⟩
    · ext y
      simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.one_apply]
      have h := congrArg (fun p : Equiv.Perm α => p (e.symm y)) hsq
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h
      rw [h, Equiv.apply_symm_apply]
    · intro y hy
      exact hfp (e.symm y) (e.injective (by simpa [Equiv.permCongr_apply] using hy))

private lemma card_permOrbit_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (g : Equiv.Perm α) (x : α) :
    (permOrbit (e.permCongr g) (e x)).card = (permOrbit g x).card := by
  have hpow : ∀ n : ℤ, ((e.permCongr g) ^ n) (e x) = e ((g ^ n) x) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
        Equiv.permCongr_apply, Equiv.symm_apply_apply,
        zpow_add, zpow_one, Equiv.Perm.mul_apply]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
      have hinv : (e.permCongr g)⁻¹ = e.permCongr g⁻¹ := by
        ext y
        rw [Equiv.Perm.inv_eq_iff_eq]
        simp [Equiv.permCongr_apply]
      rw [hinv, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  have him : permOrbit (e.permCongr g) (e x) = (permOrbit g x).image e := by
    ext y
    simp only [mem_permOrbit, Finset.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(g ^ n) x, ⟨n, rfl⟩, (hpow n).symm⟩
    · rintro ⟨z, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, hpow n⟩
  rw [him, Finset.card_image_of_injective _ e.injective]

private def baseInv (m : ℕ) : Equiv.Perm (Fin m × Fin 2) where
  toFun p := if p.2 = 0 then (finRotate m p.1, 1) else ((finRotate m).symm p.1, 0)
  invFun p := if p.2 = 0 then (finRotate m p.1, 1) else ((finRotate m).symm p.1, 0)
  left_inv p := by
    rcases p with ⟨j, b⟩
    fin_cases b
    · change (if (1 : Fin 2) = 0 then (finRotate m (finRotate m j), 1) else ((finRotate m).symm (finRotate m j), 0)) = (j, 0)
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Equiv.symm_apply_apply]
    · change (if (0 : Fin 2) = 0 then (finRotate m ((finRotate m).symm j), 1) else ((finRotate m).symm ((finRotate m).symm j), 0)) = (j, 1)
      simp only [↓reduceIte, Equiv.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨j, b⟩
    fin_cases b
    · change (if (1 : Fin 2) = 0 then (finRotate m (finRotate m j), 1) else ((finRotate m).symm (finRotate m j), 0)) = (j, 0)
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Equiv.symm_apply_apply]
    · change (if (0 : Fin 2) = 0 then (finRotate m ((finRotate m).symm j), 1) else ((finRotate m).symm ((finRotate m).symm j), 0)) = (j, 1)
      simp only [↓reduceIte, Equiv.apply_symm_apply]

private lemma isFPFInv_baseInv (m : ℕ) : IsFPFInv (baseInv m) := by
  refine ⟨?_, ?_⟩
  · exact Equiv.ext fun p => (baseInv m).left_inv p
  · intro ⟨j, b⟩ h
    fin_cases b <;> simp [baseInv] at h

private lemma canonFlip_mul_baseInv (m : ℕ) (j : Fin m) :
    (canonFlip (Fin m) * baseInv m) (j, 0) = (finRotate m j, 0) ∧
    (canonFlip (Fin m) * baseInv m) (j, 1) = ((finRotate m).symm j, 1) := by
  constructor
  · change canonFlip (Fin m) (baseInv m (j, 0)) = (finRotate m j, 0)
    simp only [baseInv, canonFlip, Equiv.coe_fn_mk, ↓reduceIte, fin2_add_self]
  · change canonFlip (Fin m) (baseInv m (j, 1)) = ((finRotate m).symm j, 1)
    simp only [baseInv, canonFlip, Equiv.coe_fn_mk, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ↓reduceIte, zero_add]

private lemma finRotate_pow_zero {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((finRotate m) ^ n) ⟨0, hm⟩ = ⟨n % m, Nat.mod_lt n hm⟩ := by
  cases m with
  | zero => omega
  | succ m' =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      ext
      simp only [finRotate_apply, Fin.val_add, Fin.val_one']
      exact (Nat.add_mod n 1 (m' + 1)).symm

private lemma zpow_eq_pow_emod {α : Type*} (g : Equiv.Perm α) (x : α) {m : ℕ}
    (hm : 0 < m) (hper : (g ^ m) x = x) (n : ℤ) :
    (g ^ n) x = (g ^ (n % (m : ℤ)).toNat) x := by
  have hmul : ∀ q : ℤ, (g ^ (q * (m : ℤ))) x = x := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hper, ih]
    | pred k ih =>
      rw [sub_mul, one_mul, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, zpow_neg, zpow_natCast]
      have hinv : ((g ^ m)⁻¹) x = x := Equiv.Perm.inv_eq_iff_eq.mpr hper.symm
      rw [hinv, ih]
  have hdiv : n = (n % (m : ℤ)) + (n / (m : ℤ)) * (m : ℤ) := by
    have hdef := Int.emod_def n (m : ℤ)
    linarith
  have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
  have htoNat : ((n % (m : ℤ)).toNat : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hnn
  conv_lhs =>
    rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hmul (n / (m : ℤ)), ← htoNat, zpow_natCast]

private lemma permOrbit_period {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (z : α) :
    (g ^ (permOrbit g z).card) z = z ∧
    Function.Injective (fun j : Fin (permOrbit g z).card => (g ^ j.val) z) ∧
    permOrbit g z = Finset.univ.image (fun j : Fin (permOrbit g z).card => (g ^ j.val) z) := by
  have hex : ∃ d : ℕ, 0 < d ∧ (g ^ d) z = z := by
    have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun r : Fin (Fintype.card α + 1) => (g ^ r.val) z) hlt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · refine ⟨j.val - i.val, by omega, ?_⟩
      apply (g ^ i.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]
      exact heq.symm
    · refine ⟨i.val - j.val, by omega, ?_⟩
      apply (g ^ j.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]
      exact heq
  let d : ℕ := Nat.find hex
  have hd_spec : 0 < d ∧ (g ^ d) z = z := Nat.find_spec hex
  have hd_min : ∀ r : ℕ, r < d → ¬ (0 < r ∧ (g ^ r) z = z) := fun r hr => Nat.find_min hex hr
  have hinj : Function.Injective (fun j : Fin d => (g ^ j.val) z) := by
    intro i j hij
    by_contra hne
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hlt' | hgt'
    · have hper : (g ^ (j.val - i.val)) z = z := by
        apply (g ^ i.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + (j.val - i.val) = j.val by omega]
        exact hij.symm
      exact hd_min (j.val - i.val) (by omega) ⟨by omega, hper⟩
    · have hper : (g ^ (i.val - j.val)) z = z := by
        apply (g ^ j.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j.val + (i.val - j.val) = i.val by omega]
        exact hij
      exact hd_min (i.val - j.val) (by omega) ⟨by omega, hper⟩
  have him : permOrbit g z = Finset.univ.image (fun j : Fin d => (g ^ j.val) z) := by
    ext y
    rw [mem_permOrbit, Finset.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      have hlt : (n % (d : ℤ)).toNat < d := by
        have h1 : n % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos n (by omega)
        have h2 : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n (by omega)
        omega
      refine ⟨⟨(n % (d : ℤ)).toNat, hlt⟩, Finset.mem_univ _, ?_⟩
      exact (zpow_eq_pow_emod g z hd_spec.1 hd_spec.2 n).symm
    · rintro ⟨j, _, rfl⟩
      exact ⟨(j.val : ℤ), by rw [zpow_natCast]⟩
  have hcard : (permOrbit g z).card = d := by
    rw [him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcard]; exact hd_spec.2
  · intro i j hij
    have : (⟨i.val, by omega⟩ : Fin d) = ⟨j.val, by omega⟩ := hinj hij
    exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) this)
  · rw [hcard]
    exact him

private lemma permOrbit_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {x y : α} (hy : y ∈ permOrbit g x) :
    permOrbit g y = permOrbit g x := by
  have hsc : g.SameCycle x y := mem_permOrbit.mp hy
  ext z
  rw [mem_permOrbit, mem_permOrbit]
  exact ⟨fun h => hsc.trans h, fun h => hsc.symm.trans h⟩

private lemma permOrbit_canonFlip_eq_image {k : ℕ} {τ : Equiv.Perm (Fin k × Fin 2)}
    (hτ : IsFPFInv τ) (x : Fin k × Fin 2) :
    permOrbit (canonFlip (Fin k) * τ) (canonFlip (Fin k) x) =
      (permOrbit (canonFlip (Fin k) * τ) x).image (canonFlip (Fin k)) := by
  have hσ := isFPFInv_canonFlip (Fin k)
  ext y
  rw [mem_permOrbit, Finset.mem_image]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨((canonFlip (Fin k) * τ) ^ (-n)) x, mem_permOrbit.mpr ⟨-n, rfl⟩, ?_⟩
    rw [fpf_apply_zpow hσ hτ (-n) x, neg_neg]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := mem_permOrbit.mp hz
    exact ⟨-n, (fpf_apply_zpow hσ hτ n x).symm⟩

private lemma card_permOrbit_canonFlip {k : ℕ} {τ : Equiv.Perm (Fin k × Fin 2)}
    (hτ : IsFPFInv τ) (x : Fin k × Fin 2) :
    (permOrbit (canonFlip (Fin k) * τ) (canonFlip (Fin k) x)).card =
      (permOrbit (canonFlip (Fin k) * τ) x).card := by
  rw [permOrbit_canonFlip_eq_image hτ, Finset.card_image_of_injective _ (canonFlip (Fin k)).injective]

private lemma card_permOrbit_snd_zero {k : ℕ} {τ : Equiv.Perm (Fin k × Fin 2)}
    (hτ : IsFPFInv τ) (p : Fin k × Fin 2) :
    (permOrbit (canonFlip (Fin k) * τ) p).card =
      (permOrbit (canonFlip (Fin k) * τ) (p.1, 0)).card := by
  rcases p with ⟨i, b⟩
  fin_cases b
  · rfl
  · have h1 : (i, (1 : Fin 2)) = canonFlip (Fin k) (i, 0) := by
      simp [canonFlip]
    change (permOrbit (canonFlip (Fin k) * τ) (i, (1 : Fin 2))).card = _
    rw [h1, card_permOrbit_canonFlip hτ]

private lemma fst_injOn_permOrbit {k : ℕ} {τ : Equiv.Perm (Fin k × Fin 2)}
    (hτ : IsFPFInv τ) (x : Fin k × Fin 2) :
    Set.InjOn Prod.fst (permOrbit (canonFlip (Fin k) * τ) x : Set (Fin k × Fin 2)) := by
  intro p hp q hq hfst
  rcases p with ⟨i, b₁⟩
  rcases q with ⟨j, b₂⟩
  dsimp only at hfst
  subst hfst
  by_contra hne
  have hb : b₂ = b₁ + 1 := by
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all
  have hcf : (i, b₂) = canonFlip (Fin k) (i, b₁) := by
    simp [canonFlip, hb]
  have hsc : (canonFlip (Fin k) * τ).SameCycle (i, b₁) (canonFlip (Fin k) (i, b₁)) := by
    rw [← hcf]
    exact (mem_permOrbit.mp hp).symm.trans (mem_permOrbit.mp hq)
  exact not_sameCycle_fpf_apply (isFPFInv_canonFlip (Fin k)) hτ (i, b₁) hsc

private lemma card_image_fst_permOrbit {k : ℕ} {τ : Equiv.Perm (Fin k × Fin 2)}
    (hτ : IsFPFInv τ) (x : Fin k × Fin 2) :
    ((permOrbit (canonFlip (Fin k) * τ) x).image Prod.fst).card =
      (permOrbit (canonFlip (Fin k) * τ) x).card :=
  Finset.card_image_of_injOn (fst_injOn_permOrbit hτ x)

private lemma unique_large_orbit {k m : ℕ} (hkm : k < 2 * m)
    {τ : Equiv.Perm (Fin k × Fin 2)} (hτ : IsFPFInv τ)
    (hex : ∃ x : Fin k × Fin 2, (permOrbit (canonFlip (Fin k) * τ) x).card = m) :
    let g := canonFlip (Fin k) * τ
    let A : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => (permOrbit g (i, 0)).card = m)
    (∀ x : Fin k × Fin 2, (permOrbit g x).card = m → A = (permOrbit g x).image Prod.fst) ∧
    A.card = m ∧
    (∀ y : Fin k × Fin 2, (permOrbit g y).card ≤ m) ∧
    (∀ p : Fin k × Fin 2, p.1 ∈ A ↔ (τ p).1 ∈ A) := by
  intro g A
  have hAeq : ∀ x : Fin k × Fin 2, (permOrbit g x).card = m →
      A = (permOrbit g x).image Prod.fst := by
    intro x hx
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      by_contra hnot
      have hdisj : Disjoint ((permOrbit g (i, 0)).image Prod.fst)
          ((permOrbit g x).image Prod.fst) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        obtain ⟨⟨j1, b1⟩, hp1, rfl⟩ := Finset.mem_image.mp hj1
        obtain ⟨⟨j2, b2⟩, hp2, hjj⟩ := Finset.mem_image.mp hj2
        dsimp only at hjj
        subst hjj
        have hsc1 : g.SameCycle (i, 0) (j2, b1) := mem_permOrbit.mp hp1
        have hsc2 : g.SameCycle x (j2, b2) := mem_permOrbit.mp hp2
        by_cases hb : b1 = b2
        · subst hb
          have : (i, 0) ∈ permOrbit g x := mem_permOrbit.mpr (hsc2.trans hsc1.symm)
          exact hnot ⟨(i, 0), this, rfl⟩
        · have hb' : b1 = b2 + 1 := by fin_cases b1 <;> fin_cases b2 <;> simp_all
          have hcf : (j2, b1) = canonFlip (Fin k) (j2, b2) := by simp [canonFlip, hb']
          have hp2' : (j2, b1) ∈ permOrbit g (canonFlip (Fin k) x) := by
            rw [permOrbit_canonFlip_eq_image hτ, hcf]
            exact Finset.mem_image_of_mem _ hp2
          have hsc2' : g.SameCycle (canonFlip (Fin k) x) (j2, b1) := mem_permOrbit.mp hp2'
          have hi_in : (i, 0) ∈ permOrbit g (canonFlip (Fin k) x) :=
            mem_permOrbit.mpr (hsc2'.trans hsc1.symm)
          rw [permOrbit_canonFlip_eq_image hτ] at hi_in
          obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hi_in
          have hqfst : q.1 = i := by
            have := congrArg Prod.fst hqeq
            simpa [canonFlip] using this
          exact hnot ⟨q, hq, hqfst⟩
      have hcard_le : ((permOrbit g (i, 0)).image Prod.fst ∪
          (permOrbit g x).image Prod.fst).card ≤ k := by
        calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      rw [Finset.card_union_of_disjoint hdisj, card_image_fst_permOrbit hτ,
        card_image_fst_permOrbit hτ, hi, hx] at hcard_le
      omega
    · rintro ⟨⟨j, b⟩, hjb, hj⟩
      dsimp only at hj
      subst hj
      rw [← card_permOrbit_snd_zero hτ (j, b), permOrbit_eq_of_mem hjb, hx]
  obtain ⟨x0, hx0⟩ := hex
  have hAcard : A.card = m := by
    rw [hAeq x0 hx0, card_image_fst_permOrbit hτ, hx0]
  have hle : ∀ y : Fin k × Fin 2, (permOrbit g y).card ≤ m := by
    intro y
    by_cases hy : y.1 ∈ A
    · have h1 := (Finset.mem_filter.mp hy).2
      have h2 := card_permOrbit_snd_zero hτ y
      change (permOrbit g y).card = (permOrbit g (y.1, 0)).card at h2
      omega
    · have hdisj : Disjoint ((permOrbit g y).image Prod.fst) A := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [hAeq x0 hx0] at hj2
        obtain ⟨⟨j1, b1⟩, hp1, rfl⟩ := Finset.mem_image.mp hj1
        obtain ⟨⟨j2, b2⟩, hp2, hjj⟩ := Finset.mem_image.mp hj2
        dsimp only at hjj
        subst hjj
        have hsc1 : g.SameCycle y (j2, b1) := mem_permOrbit.mp hp1
        have hsc2 : g.SameCycle x0 (j2, b2) := mem_permOrbit.mp hp2
        have hcard_y : (permOrbit g y).card = m := by
          rw [← permOrbit_eq_of_mem hp1, card_permOrbit_snd_zero hτ (j2, b1),
            ← card_permOrbit_snd_zero hτ (j2, b2), permOrbit_eq_of_mem hp2, hx0]
        have : y.1 ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← card_permOrbit_snd_zero hτ y, hcard_y]
        exact hy this
      have hcard_le : ((permOrbit g y).image Prod.fst ∪ A).card ≤ k := by
        calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := by simp
      have hfst_card : ((permOrbit g y).image Prod.fst).card = (permOrbit g y).card :=
        card_image_fst_permOrbit hτ y
      rw [Finset.card_union_of_disjoint hdisj, hfst_card, hAcard] at hcard_le
      omega
  have hinv : ∀ p : Fin k × Fin 2, p.1 ∈ A ↔ (τ p).1 ∈ A := by
    intro p
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← card_permOrbit_snd_zero hτ p, ← card_permOrbit_snd_zero hτ (τ p)]
    have hτp : τ p = canonFlip (Fin k) (g p) := by
      simp only [g, Equiv.Perm.mul_apply]
      rw [fpf_apply_self (isFPFInv_canonFlip (Fin k))]
    rw [hτp, card_permOrbit_canonFlip hτ (g p)]
    have hgp : g p ∈ permOrbit g p := mem_permOrbit.mpr ⟨1, by simp⟩
    rw [permOrbit_eq_of_mem hgp]
  exact ⟨hAeq, hAcard, hle, hinv⟩

private abbrev TargetSet (k m : ℕ) :=
  {τ : Equiv.Perm (Fin k × Fin 2) //
    IsFPFInv τ ∧
    (∃ x : Fin k × Fin 2, (permOrbit (canonFlip (Fin k) * τ) x).card = m) ∧
    (∀ x : Fin k × Fin 2, (permOrbit (canonFlip (Fin k) * τ) x).card ≤ m)}

private abbrev SubsetCard (k m : ℕ) := {A : Finset (Fin k) // A.card = m}

private def minElem {k m : ℕ} (hm : 0 < m) (A : SubsetCard k m) : Fin k :=
  A.1.min' (Finset.card_pos.mp (A.2.symm ▸ hm))

private lemma minElem_mem {k m : ℕ} (hm : 0 < m) (A : SubsetCard k m) :
    minElem hm A ∈ A.1 :=
  Finset.min'_mem _ _

private abbrev DataFiber (k m : ℕ) (hm : 0 < m) (A : SubsetCard k m) :=
  (Fin (m - 1) ≃ {i : Fin k // i ∈ A.1.erase (minElem hm A)}) ×
  (Fin (m - 1) → Fin 2) ×
  {ρ : Equiv.Perm ({i : Fin k // i ∉ A.1} × Fin 2) // IsFPFInv ρ}

private abbrev DataSet (k m : ℕ) (hm : 0 < m) := Σ A : SubsetCard k m, DataFiber k m hm A

private lemma dataSet_ext {k m : ℕ} {hm : 0 < m}
    {d₁ d₂ : DataSet k m hm}
    (hA : d₁.1 = d₂.1)
    (hπ : ∀ j : Fin (m - 1), (d₁.2.1 j).1 = (d₂.2.1 j).1)
    (hε : d₁.2.2.1 = d₂.2.2.1)
    (hρ : ∀ (i : Fin k) (hi₁ : i ∉ d₁.1.1) (hi₂ : i ∉ d₂.1.1) (b : Fin 2),
      ((d₁.2.2.2.1 (⟨i, hi₁⟩, b)).1.1, (d₁.2.2.2.1 (⟨i, hi₁⟩, b)).2) =
      ((d₂.2.2.2.1 (⟨i, hi₂⟩, b)).1.1, (d₂.2.2.2.1 (⟨i, hi₂⟩, b)).2)) :
    d₁ = d₂ := by
  rcases d₁ with ⟨A₁, π₁, ε₁, ρ₁⟩
  rcases d₂ with ⟨A₂, π₂, ε₂, ρ₂⟩
  dsimp only at hA hπ hε hρ
  subst hA
  have hπ' : π₁ = π₂ := Equiv.ext fun j => Subtype.ext (hπ j)
  have hρ' : ρ₁ = ρ₂ := Subtype.ext (Equiv.ext fun ⟨⟨i, hi⟩, b⟩ => by
    have h := hρ i hi hi b
    exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Fin k × Fin 2 → Fin k) h))
      (congrArg (Prod.snd : Fin k × Fin 2 → Fin 2) h))
  subst hπ'
  subst hε
  subst hρ'
  rfl

private def idxEquiv {k m : ℕ} (hm : 0 < m) (A : SubsetCard k m)
    (π : Fin (m - 1) ≃ {i : Fin k // i ∈ A.1.erase (minElem hm A)}) :
    Fin m ≃ {i : Fin k // i ∈ A.1} where
  toFun j :=
    if h : j.val = 0 then ⟨minElem hm A, minElem_mem hm A⟩
    else ⟨(π ⟨j.val - 1, by omega⟩).1, Finset.mem_of_mem_erase (π ⟨j.val - 1, by omega⟩).2⟩
  invFun i :=
    if h : i.1 = minElem hm A then ⟨0, hm⟩
    else ⟨(π.symm ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩).val + 1, by omega⟩
  left_inv j := by
    by_cases h : j.val = 0
    · simp only [h, ↓reduceDIte]
      exact Fin.ext h.symm
    · have hne : (π ⟨j.val - 1, by omega⟩).1 ≠ minElem hm A :=
        (Finset.mem_erase.mp (π ⟨j.val - 1, by omega⟩).2).1
      apply Fin.ext
      simp only [h, ↓reduceDIte, hne]
      have hsub : (⟨(π ⟨j.val - 1, by omega⟩).1,
          Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (π ⟨j.val - 1, by omega⟩).2⟩⟩ :
          {i : Fin k // i ∈ A.1.erase (minElem hm A)}) = π ⟨j.val - 1, by omega⟩ :=
        Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
      dsimp
      omega
  right_inv i := by
    by_cases h : i.1 = minElem hm A
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext h.symm
    · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]

private def bitAt {m : ℕ} (ε : Fin (m - 1) → Fin 2) (j : Fin m) : Fin 2 :=
  if h : j.val = 0 then 0 else ε ⟨j.val - 1, by omega⟩

private def coordEquiv {k m : ℕ} (hm : 0 < m) (A : SubsetCard k m)
    (π : Fin (m - 1) ≃ {i : Fin k // i ∈ A.1.erase (minElem hm A)})
    (ε : Fin (m - 1) → Fin 2) :
    Fin m × Fin 2 ≃ {i : Fin k // i ∈ A.1} × Fin 2 where
  toFun p := (idxEquiv hm A π p.1, bitAt ε p.1 + p.2)
  invFun q := ((idxEquiv hm A π).symm q.1, bitAt ε ((idxEquiv hm A π).symm q.1) + q.2)
  left_inv p := by
    rcases p with ⟨j, b⟩
    simp only [Equiv.symm_apply_apply, fin2_add_cancel_left]
  right_inv q := by
    rcases q with ⟨i, b⟩
    simp only [Equiv.apply_symm_apply, fin2_add_cancel_left]

private def splitEquiv {k : ℕ} (A : Finset (Fin k)) :
    ({i : Fin k // i ∈ A} × Fin 2) ⊕ ({i : Fin k // i ∉ A} × Fin 2) ≃ Fin k × Fin 2 where
  toFun s := match s with
    | Sum.inl (i, b) => (i.1, b)
    | Sum.inr (i, b) => (i.1, b)
  invFun p := if h : p.1 ∈ A then Sum.inl (⟨p.1, h⟩, p.2) else Sum.inr (⟨p.1, h⟩, p.2)
  left_inv s := by
    cases s with
    | inl x => rcases x with ⟨⟨i, hi⟩, b⟩; simp [hi]
    | inr x => rcases x with ⟨⟨i, hi⟩, b⟩; simp [hi]
  right_inv p := by
    rcases p with ⟨i, b⟩
    by_cases h : i ∈ A <;> simp [h]

private lemma isFPFInv_sumCongr {α β : Type*} {f : Equiv.Perm α} {g : Equiv.Perm β}
    (hf : IsFPFInv f) (hg : IsFPFInv g) :
    IsFPFInv (Equiv.Perm.sumCongr f g) := by
  refine ⟨?_, ?_⟩
  · ext x
    cases x with
    | inl a =>
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        Equiv.Perm.one_apply, fpf_apply_self hf]
    | inr b =>
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr,
        Equiv.Perm.one_apply, fpf_apply_self hg]
  · intro x hx
    cases x with
    | inl a =>
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hx
      exact hf.2 a hx
    | inr b =>
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hx
      exact hg.2 b hx

private def ofDataFun {k m : ℕ} {hm : 0 < m} (d : DataSet k m hm) : Equiv.Perm (Fin k × Fin 2) :=
  let τA : Equiv.Perm ({i : Fin k // i ∈ d.1.1} × Fin 2) :=
    (coordEquiv hm d.1 d.2.1 d.2.2.1).permCongr (baseInv m)
  (splitEquiv d.1.1).permCongr (Equiv.Perm.sumCongr τA d.2.2.2.1)

private lemma isFPFInv_ofDataFun {k m : ℕ} {hm : 0 < m} (d : DataSet k m hm) :
    IsFPFInv (ofDataFun d) := by
  unfold ofDataFun
  rw [isFPFInv_permCongr]
  refine isFPFInv_sumCongr ?_ d.2.2.2.2
  rw [isFPFInv_permCongr]
  exact isFPFInv_baseInv m

private lemma ofDataFun_apply_inl {k m : ℕ} {hm : 0 < m} (d : DataSet k m hm) (j : Fin m) :
    ofDataFun d ((idxEquiv hm d.1 d.2.1 j).1, bitAt d.2.2.1 j) =
      canonFlip (Fin k) ((idxEquiv hm d.1 d.2.1 (finRotate m j)).1,
        bitAt d.2.2.1 (finRotate m j)) := by
  have hmem : (idxEquiv hm d.1 d.2.1 j).1 ∈ d.1.1 := (idxEquiv hm d.1 d.2.1 j).2
  have hinv_split : (splitEquiv d.1.1).symm ((idxEquiv hm d.1 d.2.1 j).1, bitAt d.2.2.1 j) =
      Sum.inl (idxEquiv hm d.1 d.2.1 j, bitAt d.2.2.1 j) := by
    simp [splitEquiv, hmem]
  have hinv_coord : (coordEquiv hm d.1 d.2.1 d.2.2.1).symm
      (idxEquiv hm d.1 d.2.1 j, bitAt d.2.2.1 j) = (j, 0) := by
    have := (coordEquiv hm d.1 d.2.1 d.2.2.1).symm_apply_apply (j, 0)
    simpa [coordEquiv] using this
  unfold ofDataFun
  rw [Equiv.permCongr_apply, hinv_split, Equiv.Perm.sumCongr_apply, Sum.map_inl,
    Equiv.permCongr_apply, hinv_coord]
  simp only [baseInv, Equiv.coe_fn_mk, ↓reduceIte, coordEquiv, splitEquiv, canonFlip]

private lemma ofDataFun_apply_inr {k m : ℕ} {hm : 0 < m} (d : DataSet k m hm)
    (i : Fin k) (hi : i ∉ d.1.1) (b : Fin 2) :
    ofDataFun d (i, b) = ((d.2.2.2.1 (⟨i, hi⟩, b)).1.1, (d.2.2.2.1 (⟨i, hi⟩, b)).2) := by
  have hinv : (splitEquiv d.1.1).symm (i, b) = Sum.inr (⟨i, hi⟩, b) := by
    simp [splitEquiv, hi]
  unfold ofDataFun
  rw [Equiv.permCongr_apply, hinv, Equiv.Perm.sumCongr_apply, Sum.map_inr]
  rfl

private lemma ofDataFun_g_pow {k m : ℕ} {hm : 0 < m} (d : DataSet k m hm) (n : ℕ) :
    ((canonFlip (Fin k) * ofDataFun d) ^ n) (minElem hm d.1, 0) =
      ((idxEquiv hm d.1 d.2.1 ⟨n % m, Nat.mod_lt n hm⟩).1,
        bitAt d.2.2.1 ⟨n % m, Nat.mod_lt n hm⟩) := by
  have hstep : ∀ j : Fin m,
      (canonFlip (Fin k) * ofDataFun d) ((idxEquiv hm d.1 d.2.1 j).1, bitAt d.2.2.1 j) =
        ((idxEquiv hm d.1 d.2.1 (finRotate m j)).1, bitAt d.2.2.1 (finRotate m j)) := by
    intro j
    rw [Equiv.Perm.mul_apply, ofDataFun_apply_inl, fpf_apply_self (isFPFInv_canonFlip (Fin k))]
  have hgen : ∀ n : ℕ,
      ((canonFlip (Fin k) * ofDataFun d) ^ n) (minElem hm d.1, 0) =
        ((idxEquiv hm d.1 d.2.1 (((finRotate m) ^ n) ⟨0, hm⟩)).1,
          bitAt d.2.2.1 (((finRotate m) ^ n) ⟨0, hm⟩)) := by
    intro n
    induction n with
    | zero =>
      simp [idxEquiv, bitAt]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep, ← Equiv.Perm.mul_apply, ← pow_succ']
  rw [hgen n, finRotate_pow_zero hm n]

private lemma ofDataFun_orbit_card {k m : ℕ} {hm : 0 < m} (d : DataSet k m hm) :
    (permOrbit (canonFlip (Fin k) * ofDataFun d) (minElem hm d.1, 0)).card = m := by
  let g := canonFlip (Fin k) * ofDataFun d
  have hper : (g ^ m) (minElem hm d.1, 0) = (minElem hm d.1, 0) := by
    have := ofDataFun_g_pow d m
    simpa [Nat.mod_self, idxEquiv, bitAt] using this
  have him : permOrbit g (minElem hm d.1, 0) =
      Finset.univ.image (fun j : Fin m => ((idxEquiv hm d.1 d.2.1 j).1, bitAt d.2.2.1 j)) := by
    ext p
    rw [mem_permOrbit, Finset.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      rw [zpow_eq_pow_emod g _ hm hper n, ofDataFun_g_pow d]
      exact ⟨⟨(n % (m : ℤ)).toNat % m, Nat.mod_lt _ hm⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨j, _, rfl⟩
      refine ⟨(j.val : ℤ), ?_⟩
      rw [zpow_natCast, ofDataFun_g_pow d]
      have hmod : (⟨j.val % m, Nat.mod_lt j.val hm⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [hmod]
  have hinj : Function.Injective (fun j : Fin m => ((idxEquiv hm d.1 d.2.1 j).1, bitAt d.2.2.1 j)) := by
    intro j₁ j₂ h
    have h1 : idxEquiv hm d.1 d.2.1 j₁ = idxEquiv hm d.1 d.2.1 j₂ :=
      Subtype.ext (congrArg Prod.fst h)
    exact (idxEquiv hm d.1 d.2.1).injective h1
  rw [him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def ofData {k m : ℕ} (hm : 0 < m) (hkm : k < 2 * m) (d : DataSet k m hm) :
    TargetSet k m := by
  refine ⟨ofDataFun d, isFPFInv_ofDataFun d, ⟨(minElem hm d.1, 0), ofDataFun_orbit_card d⟩, ?_⟩
  exact (unique_large_orbit hkm (isFPFInv_ofDataFun d)
    ⟨(minElem hm d.1, 0), ofDataFun_orbit_card d⟩).2.2.1

private noncomputable def toData {k m : ℕ} (hm : 0 < m) (hkm : k < 2 * m) (t : TargetSet k m) :
    DataSet k m hm := by
  let g := canonFlip (Fin k) * t.1
  let hU := unique_large_orbit hkm t.2.1 t.2.2.1
  let A : SubsetCard k m :=
    ⟨Finset.univ.filter (fun i : Fin k => (permOrbit g (i, 0)).card = m), hU.2.1⟩
  let a₀ : Fin k := minElem hm A
  have ha₀_mem : a₀ ∈ A.1 := minElem_mem hm A
  have ha₀_card : (permOrbit g (a₀, 0)).card = m := (Finset.mem_filter.mp ha₀_mem).2
  have hper := permOrbit_period g (a₀, 0)
  have hA_im : A.1 = (permOrbit g (a₀, 0)).image Prod.fst := hU.1 (a₀, 0) ha₀_card
  let f : Fin (m - 1) → {i : Fin k // i ∈ A.1.erase a₀} := fun j =>
    ⟨((g ^ (j.val + 1)) (a₀, 0)).1, by
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro heq
        have hmem0 : (a₀, 0) ∈ permOrbit g (a₀, 0) := mem_permOrbit.mpr ⟨0, by simp⟩
        have hmem1 : (g ^ (j.val + 1)) (a₀, 0) ∈ permOrbit g (a₀, 0) :=
          mem_permOrbit.mpr ⟨((j.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
        have hpt : (g ^ (j.val + 1)) (a₀, 0) = (a₀, 0) :=
          fst_injOn_permOrbit t.2.1 (a₀, 0) hmem1 hmem0 heq
        have h0 : (⟨j.val + 1, by omega⟩ : Fin (permOrbit g (a₀, 0)).card) =
            ⟨0, by omega⟩ := hper.2.1 (by simpa using hpt)
        have := congrArg Fin.val h0
        dsimp at this
        omega
      · rw [hA_im]
        exact Finset.mem_image_of_mem Prod.fst
          (mem_permOrbit.mpr ⟨((j.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hfst : ((g ^ (j₁.val + 1)) (a₀, 0)).1 = ((g ^ (j₂.val + 1)) (a₀, 0)).1 :=
      congrArg Subtype.val h
    have hmem1 : (g ^ (j₁.val + 1)) (a₀, 0) ∈ permOrbit g (a₀, 0) :=
      mem_permOrbit.mpr ⟨((j₁.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hmem2 : (g ^ (j₂.val + 1)) (a₀, 0) ∈ permOrbit g (a₀, 0) :=
      mem_permOrbit.mpr ⟨((j₂.val + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hpt := fst_injOn_permOrbit t.2.1 (a₀, 0) hmem1 hmem2 hfst
    have hfin : (⟨j₁.val + 1, by omega⟩ : Fin (permOrbit g (a₀, 0)).card) =
        ⟨j₂.val + 1, by omega⟩ := hper.2.1 hpt
    exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
  have hcard_eq : Fintype.card (Fin (m - 1)) = Fintype.card {i : Fin k // i ∈ A.1.erase a₀} := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem ha₀_mem, A.2]
  let π : Fin (m - 1) ≃ {i : Fin k // i ∈ A.1.erase a₀} :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
  let ε : Fin (m - 1) → Fin 2 := fun j => ((g ^ (j.val + 1)) (a₀, 0)).2
  have hρ_mem : ∀ p : {i : Fin k // i ∉ A.1} × Fin 2, (t.1 (p.1.1, p.2)).1 ∉ A.1 := by
    intro ⟨⟨i, hi⟩, b⟩ hmem
    exact hi ((hU.2.2.2 (i, b)).mpr hmem)
  let ρfun : Equiv.Perm ({i : Fin k // i ∉ A.1} × Fin 2) :=
    { toFun := fun p => (⟨(t.1 (p.1.1, p.2)).1, hρ_mem p⟩, (t.1 (p.1.1, p.2)).2)
      invFun := fun p => (⟨(t.1 (p.1.1, p.2)).1, hρ_mem p⟩, (t.1 (p.1.1, p.2)).2)
      left_inv := fun ⟨⟨i, hi⟩, b⟩ => by
        have h := fpf_apply_self t.2.1 (i, b)
        exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Fin k × Fin 2 → Fin k) h))
          (congrArg (Prod.snd : Fin k × Fin 2 → Fin 2) h)
      right_inv := fun ⟨⟨i, hi⟩, b⟩ => by
        have h := fpf_apply_self t.2.1 (i, b)
        exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Fin k × Fin 2 → Fin k) h))
          (congrArg (Prod.snd : Fin k × Fin 2 → Fin 2) h) }
  have hρ_fpf : IsFPFInv ρfun := by
    refine ⟨Equiv.ext fun p => ρfun.left_inv p, fun ⟨⟨i, hi⟩, b⟩ h => ?_⟩
    have h1 := congrArg (fun q : {i : Fin k // i ∉ A.1} × Fin 2 => (q.1.1, q.2)) h
    exact t.2.1.2 (i, b) h1
  exact ⟨A, π, ε, ⟨ρfun, hρ_fpf⟩⟩

private lemma toData_ofData {k m : ℕ} (hm : 0 < m) (hkm : k < 2 * m) (d : DataSet k m hm) :
    toData hm hkm (ofData hm hkm d) = d := by
  let t := ofData hm hkm d
  have hU := unique_large_orbit hkm (isFPFInv_ofDataFun d)
    ⟨(minElem hm d.1, 0), ofDataFun_orbit_card d⟩
  have hAeq : (toData hm hkm t).1 = d.1 := by
    apply Subtype.ext
    change Finset.univ.filter (fun i : Fin k =>
        (permOrbit (canonFlip (Fin k) * ofDataFun d) (i, 0)).card = m) = d.1.1
    rw [hU.1 (minElem hm d.1, 0) (ofDataFun_orbit_card d)]
    ext i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨n, rfl⟩ := mem_permOrbit.mp hp
      have hper : ((canonFlip (Fin k) * ofDataFun d) ^ m) (minElem hm d.1, 0) =
          (minElem hm d.1, 0) := by
        simpa [Nat.mod_self, idxEquiv, bitAt] using ofDataFun_g_pow d m
      rw [zpow_eq_pow_emod (canonFlip (Fin k) * ofDataFun d) _ hm hper n, ofDataFun_g_pow d]
      exact (idxEquiv hm d.1 d.2.1 _).2
    · intro hi
      let j := (idxEquiv hm d.1 d.2.1).symm ⟨i, hi⟩
      refine ⟨((idxEquiv hm d.1 d.2.1 j).1, bitAt d.2.2.1 j), ?_, ?_⟩
      · have hpow := ofDataFun_g_pow d j.val
        have hmod : (⟨j.val % m, Nat.mod_lt j.val hm⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
        rw [hmod] at hpow
        exact mem_permOrbit.mpr ⟨(j.val : ℤ), by rw [zpow_natCast]; exact hpow⟩
      · simp [j]
  have ha₀ : minElem hm (toData hm hkm t).1 = minElem hm d.1 := by
    rw [hAeq]
  apply dataSet_ext hAeq
  · intro j
    change (((canonFlip (Fin k) * ofDataFun d) ^ (j.val + 1))
        (minElem hm (toData hm hkm t).1, 0)).1 = (d.2.1 j).1
    rw [ha₀, ofDataFun_g_pow d (j.val + 1)]
    have hmod : (⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hmod]
    simp [idxEquiv]
  · funext j
    change (((canonFlip (Fin k) * ofDataFun d) ^ (j.val + 1))
        (minElem hm (toData hm hkm t).1, 0)).2 = d.2.2.1 j
    rw [ha₀, ofDataFun_g_pow d (j.val + 1)]
    have hmod : (⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hmod]
    simp [bitAt]
  · intro i hi₁ hi₂ b
    change (ofDataFun d (i, b)) = ((d.2.2.2.1 (⟨i, hi₂⟩, b)).1.1, (d.2.2.2.1 (⟨i, hi₂⟩, b)).2)
    exact ofDataFun_apply_inr d i hi₂ b

private lemma ofData_toData {k m : ℕ} (hm : 0 < m) (hkm : k < 2 * m) (t : TargetSet k m) :
    ofData hm hkm (toData hm hkm t) = t := by
  let d := toData hm hkm t
  let g := canonFlip (Fin k) * t.1
  let A := d.1
  let a₀ := minElem hm A
  have ha₀_mem : a₀ ∈ A.1 := minElem_mem hm A
  have ha₀_card : (permOrbit g (a₀, 0)).card = m := (Finset.mem_filter.mp ha₀_mem).2
  have hper_m : (g ^ m) (a₀, 0) = (a₀, 0) := by
    have := (permOrbit_period g (a₀, 0)).1
    rwa [ha₀_card] at this
  have hq : ∀ j : Fin m,
      ((idxEquiv hm d.1 d.2.1 j).1, bitAt d.2.2.1 j) = (g ^ j.val) (a₀, 0) := by
    intro j
    by_cases h0 : j.val = 0
    · simp only [idxEquiv, bitAt, Equiv.coe_fn_mk, h0, ↓reduceDIte, pow_zero, Equiv.Perm.one_apply]
      rfl
    · have hsub : j.val - 1 + 1 = j.val := by omega
      simp only [idxEquiv, bitAt, Equiv.coe_fn_mk, h0, ↓reduceDIte]
      change (((g ^ (j.val - 1 + 1)) (a₀, 0)).1, ((g ^ (j.val - 1 + 1)) (a₀, 0)).2) =
        (g ^ j.val) (a₀, 0)
      rw [hsub]
  have hτ_q : ∀ j : Fin m,
      t.1 ((idxEquiv hm d.1 d.2.1 j).1, bitAt d.2.2.1 j) =
        canonFlip (Fin k) ((idxEquiv hm d.1 d.2.1 (finRotate m j)).1,
          bitAt d.2.2.1 (finRotate m j)) := by
    intro j
    rw [hq j, hq (finRotate m j)]
    have hτg : t.1 ((g ^ j.val) (a₀, 0)) = canonFlip (Fin k) ((g ^ (j.val + 1)) (a₀, 0)) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp only [g, Equiv.Perm.mul_apply, fpf_apply_self (isFPFInv_canonFlip (Fin k))]
    rw [hτg]
    congr 1
    have hrot : (finRotate m j).val = (j.val + 1) % m := by
      cases m with
      | zero => omega
      | succ m' =>
        simp only [finRotate_apply, Fin.val_add, Fin.val_one']
        simp [Nat.add_mod]
    rw [hrot]
    by_cases hlt : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : j.val + 1 = m := by omega
      rw [heq, Nat.mod_self, hper_m, pow_zero, Equiv.Perm.one_apply]
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨i, b⟩
  by_cases hp : i ∈ A.1
  · let j : Fin m := (idxEquiv hm d.1 d.2.1).symm ⟨i, hp⟩
    have hjfst : (idxEquiv hm d.1 d.2.1 j).1 = i := by simp [j]
    by_cases hb : b = bitAt d.2.2.1 j
    · rw [hb, ← hjfst]
      change ofDataFun d _ = t.1 _
      rw [ofDataFun_apply_inl, hτ_q]
    · have hb' : b = bitAt d.2.2.1 j + 1 := fin2_eq_add_one_of_ne hb
      let j' : Fin m := (finRotate m).symm j
      have hrot : finRotate m j' = j := Equiv.apply_symm_apply (finRotate m) j
      have hpeq : (i, b) = canonFlip (Fin k) ((idxEquiv hm d.1 d.2.1 (finRotate m j')).1,
          bitAt d.2.2.1 (finRotate m j')) := by
        rw [hrot, hjfst, hb']
        rfl
      change ofDataFun d (i, b) = t.1 (i, b)
      rw [hpeq, ← ofDataFun_apply_inl d j', fpf_apply_self (isFPFInv_ofDataFun d),
        ofDataFun_apply_inl d j', ← hτ_q j', fpf_apply_self t.2.1]
  · change ofDataFun d (i, b) = t.1 (i, b)
    rw [ofDataFun_apply_inr d i hp b]
    rfl

private noncomputable def targetEquivData {k m : ℕ} (hm : 0 < m) (hkm : k < 2 * m) :
    TargetSet k m ≃ DataSet k m hm where
  toFun := toData hm hkm
  invFun := ofData hm hkm
  left_inv := ofData_toData hm hkm
  right_inv := toData_ofData hm hkm

private lemma card_dataSet {k m : ℕ} (hm : 0 < m) :
    Fintype.card (DataSet k m hm) =
      Nat.choose k m * 2 ^ (m - 1) * Nat.factorial (m - 1) *
        Nat.doubleFactorial (2 * (k - m) - 1) := by
  classical
  rw [Fintype.card_sigma]
  have hfiber : ∀ A : SubsetCard k m,
      Fintype.card (DataFiber k m hm A) =
        2 ^ (m - 1) * Nat.factorial (m - 1) * Nat.doubleFactorial (2 * (k - m) - 1) := by
    intro A
    rw [Fintype.card_prod, Fintype.card_prod]
    have hcard_er : Fintype.card {i : Fin k // i ∈ A.1.erase (minElem hm A)} = m - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (minElem_mem hm A), A.2]
    have heA : Nonempty ({i : Fin k // i ∈ A.1.erase (minElem hm A)} ≃ Fin (m - 1)) := by
      apply Fintype.card_eq.mp
      rw [hcard_er, Fintype.card_fin]
    obtain ⟨eA⟩ := heA
    have h1 : Fintype.card (Fin (m - 1) ≃ {i : Fin k // i ∈ A.1.erase (minElem hm A)}) =
        Nat.factorial (m - 1) := by
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (m - 1))) eA)]
      change Fintype.card (Equiv.Perm (Fin (m - 1))) = Nat.factorial (m - 1)
      rw [Fintype.card_perm, Fintype.card_fin]
    have h2 : Fintype.card (Fin (m - 1) → Fin 2) = 2 ^ (m - 1) := by
      simp
    have hcard_c : Fintype.card ({i : Fin k // i ∉ A.1} × Fin 2) = 2 * (k - m) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      have hsub : Fintype.card {i : Fin k // i ∉ A.1} = k - m := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, A.2]
      rw [hsub]
      ring
    have h3 : Fintype.card {ρ : Equiv.Perm ({i : Fin k // i ∉ A.1} × Fin 2) // IsFPFInv ρ} =
        Nat.doubleFactorial (2 * (k - m) - 1) := by
      rw [Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun σ : Equiv.Perm ({i : Fin k // i ∉ A.1} × Fin 2) =>
          IsFPFInv σ) =
        Finset.univ.filter (fun σ : Equiv.Perm ({i : Fin k // i ∉ A.1} × Fin 2) =>
          σ * σ = 1 ∧ ∀ x, σ x ≠ x) := by
        ext σ
        simp [IsFPFInv]
      rw [hfilt]
      exact OMA.R_arxiv_2110_02175_R1_H4_R1.card_fpf_inv (k - m)
        ({i : Fin k // i ∉ A.1} × Fin 2) hcard_c
    rw [h1, h2, h3]
    ring
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsub : Fintype.card (SubsetCard k m) = Nat.choose k m := by
    rw [Fintype.card_subtype]
    have hpow : Finset.univ.filter (fun A : Finset (Fin k) => A.card = m) =
        Finset.powersetCard m (Finset.univ : Finset (Fin k)) := by
      ext A
      simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hsub]
  ring

private lemma card_fiber_canon {k m : ℕ} (hm2 : 2 ≤ m) (hkm : k < 2 * m) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin k × Fin 2) =>
        IsFPFInv τ ∧ max ((canonFlip (Fin k) * τ).cycleType.sup) 1 = m)).card =
      Nat.choose k m * 2 ^ (m - 1) * Nat.factorial (m - 1) *
        Nat.doubleFactorial (2 * (k - m) - 1) := by
  classical
  have hm : 0 < m := by omega
  have heq : Finset.univ.filter (fun τ : Equiv.Perm (Fin k × Fin 2) =>
        IsFPFInv τ ∧ max ((canonFlip (Fin k) * τ).cycleType.sup) 1 = m) =
      Finset.univ.filter (fun τ : Equiv.Perm (Fin k × Fin 2) =>
        IsFPFInv τ ∧
        (∃ x : Fin k × Fin 2, (permOrbit (canonFlip (Fin k) * τ) x).card = m) ∧
        (∀ x : Fin k × Fin 2, (permOrbit (canonFlip (Fin k) * τ) x).card ≤ m)) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, max_cycleType_sup_eq_iff hm2]
  rw [heq, ← Fintype.card_subtype, Fintype.card_congr (targetEquivData hm hkm)]
  exact card_dataSet hm

private lemma card_fiber {k r : ℕ} (h2r : 2 * r < k) (hm2 : 2 ≤ k - r)
    (σ : Equiv.Perm (Fin (2 * k))) (hσ : IsPerfectMatching σ) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * k)) =>
        IsPerfectMatching τ ∧ k - max ((σ * τ).cycleType.sup) 1 = r)).card =
      Nat.choose k (k - r) * 2 ^ (k - r - 1) * Nat.factorial (k - r - 1) *
        Nat.doubleFactorial (2 * r - 1) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_canonFlip σ hσ
  have hle_k : ∀ τ : Equiv.Perm (Fin (2 * k)), IsPerfectMatching τ →
      max ((σ * τ).cycleType.sup) 1 ≤ k := by
    intro τ hτ
    have hsup : (σ * τ).cycleType.sup ≤ k := by
      rw [Multiset.sup_le]
      intro c hc
      obtain ⟨x, hx⟩ := exists_permOrbit_of_mem_cycleType hc
      have hinv : ∀ y ∈ (Finset.univ : Finset (Fin (2 * k))), σ y ∈ Finset.univ := fun _ _ => Finset.mem_univ _
      have hinv2 : ∀ y ∈ (Finset.univ : Finset (Fin (2 * k))), τ y ∈ Finset.univ := fun _ _ => Finset.mem_univ _
      have hbound := card_permOrbit_le_half_of_invariant hσ hτ hinv hinv2 (Finset.mem_univ x)
      rw [hx, Finset.card_univ, Fintype.card_fin] at hbound
      omega
    omega
  have hmax_iff : ∀ τ : Equiv.Perm (Fin (2 * k)), IsPerfectMatching τ →
      (k - max ((σ * τ).cycleType.sup) 1 = r ↔
        max ((canonFlip (Fin k) * e.permCongr τ).cycleType.sup) 1 = k - r) := by
    intro τ hτ
    have hle := hle_k τ hτ
    have hsub : k - max ((σ * τ).cycleType.sup) 1 = r ↔
        max ((σ * τ).cycleType.sup) 1 = k - r := by omega
    rw [hsub, max_cycleType_sup_eq_iff hm2, max_cycleType_sup_eq_iff hm2]
    have hmul : canonFlip (Fin k) * e.permCongr τ = e.permCongr (σ * τ) := by
      rw [← he]
      apply Equiv.ext
      intro p
      simp [Equiv.permCongr_apply]
    rw [hmul]
    constructor
    · rintro ⟨⟨x, hx⟩, hall⟩
      refine ⟨⟨e x, by rw [card_permOrbit_permCongr, hx]⟩, fun y => ?_⟩
      have := hall (e.symm y)
      rwa [← card_permOrbit_permCongr e (σ * τ) (e.symm y), Equiv.apply_symm_apply] at this
    · rintro ⟨⟨y, hy⟩, hall⟩
      refine ⟨⟨e.symm y, ?_⟩, fun x => ?_⟩
      · have := card_permOrbit_permCongr e (σ * τ) (e.symm y)
        rw [Equiv.apply_symm_apply] at this
        omega
      · rw [← card_permOrbit_permCongr e (σ * τ) x]
        exact hall (e x)
  have hbij :
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * k)) =>
        IsPerfectMatching τ ∧ k - max ((σ * τ).cycleType.sup) 1 = r)).card =
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin k × Fin 2) =>
        IsFPFInv τ ∧ max ((canonFlip (Fin k) * τ).cycleType.sup) 1 = k - r)).card := by
    refine Finset.card_bij (fun τ _ => e.permCongr τ) ?_ ?_ ?_
    · intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨_, hpm, hmax⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isFPFInv_permCongr e τ).mpr hpm, ?_⟩
      exact (hmax_iff τ hpm).mp hmax
    · intro τ₁ _ τ₂ _ h
      exact e.permCongr.injective h
    · intro τ' hτ'
      rcases Finset.mem_filter.mp hτ' with ⟨_, hfpf, hmax⟩
      refine ⟨e.permCongr.symm τ', ?_, e.permCongr.apply_symm_apply τ'⟩
      have hpm : IsPerfectMatching (e.permCongr.symm τ') := by
        have h1 : e.permCongr (e.permCongr.symm τ') = τ' := e.permCongr.apply_symm_apply τ'
        exact (isFPFInv_permCongr e _).mp (h1.symm ▸ hfpf)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm, ?_⟩
      exact (hmax_iff _ hpm).mpr (by rwa [e.permCongr.apply_symm_apply])
  rw [hbij, card_fiber_canon hm2 (by omega)]
  have hsub : k - (k - r) = r := by omega
  rw [hsub]

private lemma row_sum_eq (t k : ℕ) (ht : 3 ≤ t) (hkt : 2 * t ≤ k)
    (σ : Equiv.Perm (Fin (2 * k))) (hσ : IsPerfectMatching σ) :
    let M := Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * k)) => IsPerfectMatching τ)
    (∑ τ ∈ M, ∑ s ∈ Icc 1 t, ∑ r ∈ range s,
      if k - max ((σ * τ).cycleType.sup) 1 = r then
        (2 * ((k : ℝ) - 2 * s + 1) /
          ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
        ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))
      else 0) =
    (Nat.doubleFactorial (2 * k - 1) : ℝ) /
      ((Nat.doubleFactorial (2 * t - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * t - 1) : ℝ)) -
    1 := by
  intro M
  rw [Finset.sum_comm]
  have hstep : ∀ s ∈ Icc 1 t,
      (∑ τ ∈ M, ∑ r ∈ range s,
        if k - max ((σ * τ).cycleType.sup) 1 = r then
          (2 * ((k : ℝ) - 2 * s + 1) /
            ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
          ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))
        else 0) =
      (Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * s - 1) : ℝ) * (Nat.doubleFactorial (2 * k - 2 * s - 1) : ℝ)) -
      (Nat.doubleFactorial (2 * k - 1) : ℝ) /
        ((Nat.doubleFactorial (2 * (s - 1) - 1) : ℝ) *
          (Nat.doubleFactorial (2 * k - 2 * (s - 1) - 1) : ℝ)) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ range s,
        (∑ τ ∈ M,
          if k - max ((σ * τ).cycleType.sup) 1 = r then
            (2 * ((k : ℝ) - 2 * s + 1) /
              ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
            ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))
          else 0) =
        ((Nat.choose k (k - r) * 2 ^ (k - r - 1) * Nat.factorial (k - r - 1) *
            Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) *
          ((2 * ((k : ℝ) - 2 * s + 1) /
            ((Nat.doubleFactorial (2 * s - 1) : ℝ) * 2 ^ (k - s) * (Nat.factorial (k - s) : ℝ))) *
          ((Nat.choose (2 * (s - 1 - r)) (s - 1 - r) : ℝ) / 4 ^ (s - 1 - r))) := by
      intro r hr
      have hrlt : r < s := Finset.mem_range.mp hr
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt : M.filter (fun τ => k - max ((σ * τ).cycleType.sup) 1 = r) =
          Finset.univ.filter (fun τ : Equiv.Perm (Fin (2 * k)) =>
            IsPerfectMatching τ ∧ k - max ((σ * τ).cycleType.sup) 1 = r) := by
        ext τ
        simp [M]
      rw [hfilt, card_fiber (by omega) (by omega) σ hσ]
    rw [Finset.sum_congr rfl hinner]
    exact row_sum_step k s hs1 (by omega)
  rw [Finset.sum_congr rfl hstep]
  exact row_sum_telescope k t (by omega)

end OMA.P_arxiv_2110_02175_R1_H4_R1_H1

theorem OMA.solution : OMA.R_arxiv_2110_02175_R1_H4_R1.H1 := by
  classical
  intro t k ht hkt
  refine ⟨?_, ?_⟩
  · intro σ hσ τ hτ hint
    exact OMA.P_arxiv_2110_02175_R1_H4_R1_H1.support_vanishes t k ht hkt σ τ
      (Finset.mem_filter.mp hσ).2 (Finset.mem_filter.mp hτ).2 hint
  · intro σ hσ
    exact OMA.P_arxiv_2110_02175_R1_H4_R1_H1.row_sum_eq t k ht hkt σ
      (Finset.mem_filter.mp hσ).2
