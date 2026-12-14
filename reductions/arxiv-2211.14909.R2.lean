import OMAStatements.S_arxiv_2211_14909
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
Renewal transfer for fixed polyominoes. Use the vertical concatenation of
Bui, arXiv:2211.14909, Definition 4. The last ratio of the irreducible
counts need only dominate all earlier ratios from size five on.
The exceptional drop from 3/1 to 8/3 is handled by direct initial algebra.
-/
namespace OMA.R_arxiv_2211_14909_R2
open OMA.S_arxiv_2211_14909
section
open Finset
variable {a b : ℕ → ℤ}

theorem ratio (pos : ∀ i, 0 < a i) (n : ℕ)
    (step : ∀ j, 1 ≤ j → j ≤ n → a j ^ 2 ≤ a (j-1) * a (j+1)) :
    ∀ i ≤ n, a (i+1)*a n ≤ a i*a (n+1) := by
  induction n with
  | zero =>
    intro i hi
    simp [show i = 0 by omega,mul_comm]
  | succ n ih =>
    intro i hi
    by_cases h : i = n+1
    · subst i; exact le_of_eq (mul_comm _ _)
    have u := ih (fun j hj jn => step j hj (by omega)) i (by omega)
    have v := step (n+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at v
    apply le_of_mul_le_mul_left _ (pos n)
    nlinarith only [mul_le_mul_of_nonneg_right u (pos (n+1)).le,
      mul_le_mul_of_nonneg_left v (pos i).le]

theorem tails (rec : ∀ n, a (n+1) = ∑ i ∈ range (n+1), b i * a (n-i)) (m : ℕ) :
    (∑ i ∈ range (m+1), b (i+1)*a (m-i)) = a (m+2)-b 0*a (m+1) := by
  have h := rec (m+1)
  rw [sum_range_succ'] at h
  simp only [Nat.add_sub_add_right,Nat.sub_zero] at h
  exact eq_sub_of_add_eq h.symm

theorem step_transfer (rec : ∀ n, a (n+1) = ∑ i ∈ range (n+1), b i * a (n-i))
    (one : a 0 = 1) (pos : ∀ i, 0 < a i) (m : ℕ)
    (prev : ∀ j, 1 ≤ j → j ≤ m+1 → a j^2 ≤ a (j-1)*a (j+1))
    (bp : 0 < b (m+1))
    (top : ∀ i ≤ m, b (i+1)*b (m+1) ≤ b i*b (m+2)) :
    a (m+2)^2 ≤ a (m+1)*a (m+3) := by
  let E (i : ℕ) := a (m+2)*a (m-i)-a (m+1)*a (m+1-i)
  have nonneg (i) (hi : i ∈ range (m+1)) : 0 ≤ E i := by
    have := mem_range.mp hi
    have h := ratio pos (m+1) prev (m-i) (by omega)
    rw [show m-i+1 = m+1-i by omega] at h
    unfold E
    nlinarith only [h]
  have sum0 : (∑ i ∈ range (m+1), b i * E i) = a (m+1)*b (m+1) := by
    have h := rec (m+1)
    rw [sum_range_succ,Nat.sub_self,one,mul_one] at h
    simp only [E,mul_sub,mul_left_comm (b _) (a _) _,sum_sub_distrib,← mul_sum,← rec m]
    rw [show (∑ i ∈ range (m+1), b i * a (m+1-i)) = a (m+2) - b (m+1) from
      eq_sub_of_add_eq h.symm]
    ring
  have sum1 : (∑ i ∈ range (m+1), b (i+1) * E i) =
      a (m+2)^2-a (m+1)*a (m+3)+a (m+1)*b (m+2) := by
    have h := tails rec (m+1)
    rw [sum_range_succ,Nat.sub_self,one,mul_one] at h
    simp only [E,mul_sub,mul_left_comm (b _) (a _) _,sum_sub_distrib,← mul_sum,tails rec m]
    rw [show (∑ i ∈ range (m+1), b (i+1)*a (m+1-i)) =
      a (m+3)-b 0*a (m+2)-b (m+2) from eq_sub_of_add_eq h]
    ring
  have est := sum_le_sum (s := range (m+1)) (fun i hi =>
    mul_le_mul_of_nonneg_right (top i (Nat.le_of_lt_succ (mem_range.mp hi))) (nonneg i hi))
  simp only [mul_comm (b _) (b (m+1)),mul_comm (b _) (b (m+2)),mul_assoc,← mul_sum,sum0,sum1] at est
  apply le_of_mul_le_mul_left _ bp
  nlinarith only [est]
theorem renewal (rec : ∀ n, a (n+1) = ∑ i ∈ range (n+1), b i * a (n-i))
    (one : a 0 = 1)
    (b0 : b 0 = 1) (b1 : b 1 = 1) (b2 : b 2 = 3) (b3 : b 3 = 8) (b4 : b 4 = 24)
    (tail : ∀ j, 4 ≤ j → b j ^ 2 ≤ b (j-1) * b (j+1)) :
    ∀ j, 1 ≤ j → a j ^ 2 ≤ a (j-1)*a (j+1) := by
  have bp : ∀ j, 0 < b j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases small : j ≤ 4
      · interval_cases j <;> omega
      have u := ih (j-1) (by omega)
      have v := ih (j-2) (by omega)
      have h := tail (j-1) (by omega)
      rw [show j-1+1=j by omega,show j-1-1=j-2 by omega] at h
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos v.le hn]
  have ap : ∀ j, 0 < a j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => omega
      | succ j =>
        rw [rec j]
        exact sum_pos (fun i _ => mul_pos (bp i) (ih _ (by omega : j-i < j+1)))
          ⟨0,mem_range.mpr (by omega)⟩
  have top (j : ℕ) (hj : 3 ≤ j) : ∀ i < j, b (i+1)*b j ≤ b i*b (j+1) := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro i hi
      have : i ≤ 2 := by omega
      interval_cases i <;> norm_num [b0,b1,b2,b3,b4]
    | succ j hj ih =>
      intro i hi
      have h := tail (j+1) (by omega)
      rw [Nat.add_sub_cancel] at h
      by_cases eq : i = j
      · subst i; simpa [pow_two] using h
      have u := ih i (by omega)
      apply le_of_mul_le_mul_left _ (bp j)
      nlinarith only [mul_le_mul_of_nonneg_right u (bp (j+1)).le,
        mul_le_mul_of_nonneg_left h (bp i).le]
  have a1 : a 1 = 1 := by simpa [one,b0] using rec 0
  have a2 : a 2 = 2 := by simpa [sum_range_succ,one,a1,b0,b1] using rec 1
  have a3 : a 3 = 6 := by simpa [sum_range_succ,one,a1,a2,b0,b1,b2] using rec 2
  have a4 : a 4 = 19 := by simpa [sum_range_succ,one,a1,a2,a3,b0,b1,b2,b3] using rec 3
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases small : j ≤ 3
    · interval_cases j <;> norm_num [one,a1,a2,a3,a4]
    obtain ⟨m,rfl⟩ : ∃ m, j=m+2 := ⟨j-2,by omega⟩
    rw [show m+2-1=m+1 by omega]
    exact step_transfer rec one ap m (fun i hi lim => ih i (by omega) hi)
      (bp _) (fun i hi => top (m+1) (by omega) i (by omega))

end
open Finset

/-- Decomposition at the first horizontal seam, counting the empty tail once.
Here b i counts inconstructible objects with i+1 cells. -/
def H1 : Prop :=
  let b := fun i : ℕ => (Nat.card {S : Finset (ℤ × ℤ) //
    S.card = i+1 ∧ IsPoly S ∧ ¬ ∃ x y : ℤ,
      (x,y) ∈ S ∧ (x,y+1) ∈ S ∧
      (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧
      (∀ z ∈ S, z.2 = y+1 → x ≤ z.1)} : ℤ)
  let a := fun n : ℕ => if n = 0 then (1 : ℤ) else (P n : ℤ)
  ∀ n, a (n+1) = ∑ i ∈ range (n+1), b i * a (n-i)

/-- Small inconstructible counts, through five cells. -/
def H2 : Prop :=
  let b := fun i : ℕ => (Nat.card {S : Finset (ℤ × ℤ) //
    S.card = i+1 ∧ IsPoly S ∧ ¬ ∃ x y : ℤ,
      (x,y) ∈ S ∧ (x,y+1) ∈ S ∧
      (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧
      (∀ z ∈ S, z.2 = y+1 → x ≤ z.1)} : ℤ)
  b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 3 ∧ b 3 = 8 ∧ b 4 = 24

/-- Tail log-convexity of the inconstructible counts, starting at size five. -/
def H3 : Prop :=
  let b := fun i : ℕ => (Nat.card {S : Finset (ℤ × ℤ) //
    S.card = i+1 ∧ IsPoly S ∧ ¬ ∃ x y : ℤ,
      (x,y) ∈ S ∧ (x,y+1) ∈ S ∧
      (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧
      (∀ z ∈ S, z.2 = y+1 → x ≤ z.1)} : ℤ)
  ∀ j, 4 ≤ j → b j ^ 2 ≤ b (j-1) * b (j+1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2211_14909.main := by
  intro rec small tail n hn
  let b := fun i : ℕ => (Nat.card {S : Finset (ℤ × ℤ) //
    S.card = i+1 ∧ IsPoly S ∧ ¬ ∃ x y : ℤ,
      (x,y) ∈ S ∧ (x,y+1) ∈ S ∧
      (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧
      (∀ z ∈ S, z.2 = y+1 → x ≤ z.1)} : ℤ)
  let a := fun n : ℕ => if n = 0 then (1 : ℤ) else (P n : ℤ)
  obtain ⟨b0,b1,b2,b3,b4⟩ := small
  have h := renewal (a := a) (b := b) rec (by simp [a]) b0 b1 b2 b3 b4 tail n (by omega)
  simp only [a,if_neg (show n ≠ 0 by omega),if_neg (show n-1 ≠ 0 by omega),
    if_neg (show n+1 ≠ 0 by omega)] at h
  exact_mod_cast h

end OMA.R_arxiv_2211_14909_R2
