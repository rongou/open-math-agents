import OMAReductions.R_mo_491563_R1_H3_R1
import Mathlib

/-!
Step `mo-491563.R1.H3.R1.H2`: the central trinomial coefficients are log-convex from 4 on,

  `T (n + 1) ^ 2 ≤ T n * T (n + 2)` for `n ≥ 4`.

1. The three-term recurrence `(n + 2) T (n + 2) = (2 n + 3) T (n + 1) + 3 (n + 1) T n`
   (`recurrence`, by creative telescoping, the same proof as for step H1).
2. A sandwich for the ratio `T (n + 1) / T n`, for `n ≥ 5` (`sandwich`):
   `3 (2 n + 1) T n ≤ (2 n + 2) T (n + 1)` and `(2 n + 3) T (n + 1) ≤ 3 (2 n + 2) T n`.
   Induction on `n`. The lower bound at `n + 1` is the upper bound at `n` put into the
   recurrence. The upper bound at `n + 1` follows from the lower bound at `n`, with slack
   `(2 n - 1) T (n + 1)`.
3. The upper bound at `n` and the lower bound at `n + 1` give
   `(2 n + 3) ^ 2 T (n + 1) ^ 2 ≤ (2 n + 2) (2 n + 4) T n T (n + 2)`, and
   `(2 n + 2) (2 n + 4) < (2 n + 3) ^ 2`. The case `n = 4` is `51 ^ 2 ≤ 19 * 141`.
-/

namespace OMA.Proof_mo_491563_R1_H3_R1_H2

open OMA.S_mo_491563
open scoped BigOperators

/-- A linear relation between five binomial coefficients. -/
theorem binom_id (n i : ℕ) :
    ((n : ℤ) + 2) * ((n + 2).choose (i + 1) : ℤ) +
        4 * ((i : ℤ) + 2) * ((n + 1).choose (i + 2) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (i + 1) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) +
          ((i : ℤ) + 1) * ((n + 1).choose i : ℤ) := by
  by_cases hi : i ≤ n + 1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have h1n : (n + 2).choose (i + 1) = (n + 1).choose i + (n + 1).choose (i + 1) :=
      Nat.choose_succ_succ (n + 1) i
    have h2n : (n + 1).choose (i + 1) = n.choose i + n.choose (i + 1) :=
      Nat.choose_succ_succ n i
    have h3n : (n + 1) * n.choose (i + 1) = (n + 1).choose (i + 2) * (i + 2) :=
      Nat.add_one_mul_choose_eq n (i + 1)
    have h4n : n.choose i * (n + 1) = (n + 1).choose i * d := by
      have h := Nat.choose_mul_succ_eq n i
      rw [show n + 1 - i = d by omega] at h
      exact h
    have h1 : ((n + 2).choose (i + 1) : ℤ) =
        ((n + 1).choose i : ℤ) + ((n + 1).choose (i + 1) : ℤ) := by exact_mod_cast h1n
    have h2 : ((n + 1).choose (i + 1) : ℤ) = (n.choose i : ℤ) + (n.choose (i + 1) : ℤ) := by
      exact_mod_cast h2n
    have h3 : ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) =
        ((n + 1).choose (i + 2) : ℤ) * ((i : ℤ) + 2) := by exact_mod_cast h3n
    have h4 : (n.choose i : ℤ) * ((n : ℤ) + 1) = ((n + 1).choose i : ℤ) * (d : ℤ) := by
      exact_mod_cast h4n
    have h5 : (n : ℤ) + 1 = (i : ℤ) + (d : ℤ) := by exact_mod_cast hd
    linear_combination ((n : ℤ) + 2) * h1 - 4 * h3 - ((n : ℤ) + 1) * h2 +
      ((n + 1).choose i : ℤ) * h5 - h4
  · have hlt : n + 1 < i := by omega
    rw [Nat.choose_eq_zero_of_lt (show n + 2 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n < i + 1 by omega),
      Nat.choose_eq_zero_of_lt hlt]
    simp

/-- The summand of the central trinomial coefficient, as an integer. -/
def F (n k : ℕ) : ℤ := (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)

/-- The telescoping term. -/
def G (n k : ℕ) : ℤ :=
  4 * (2 * (k : ℤ) + 1) * ((n + 1).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ)

theorem term_id (n k : ℕ) :
    ((n : ℤ) + 2) * F (n + 2) (k + 1) + G n (k + 1) =
      (2 * (n : ℤ) + 3) * F (n + 1) (k + 1) + 3 * ((n : ℤ) + 1) * F n (k + 1) + G n k := by
  have hb : ((n : ℤ) + 2) * ((n + 2).choose (2 * (k + 1)) : ℤ) +
        4 * (2 * (k : ℤ) + 3) * ((n + 1).choose (2 * (k + 1) + 1) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (2 * (k + 1)) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (2 * (k + 1)) : ℤ) +
          (2 * (k : ℤ) + 2) * ((n + 1).choose (2 * k + 1) : ℤ) := by
    have h := binom_id n (2 * k + 1)
    have e1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [e1, e2] at h
    push_cast at h
    linear_combination h
  have hc : ((k : ℤ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by
    have h := Nat.succ_mul_centralBinom_succ k
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  simp only [F, G]
  push_cast
  linear_combination ((2 * (k + 1)).choose (k + 1) : ℤ) * hb +
    2 * ((n + 1).choose (2 * k + 1) : ℤ) * hc

theorem telescope (n N : ℕ) :
    ((n : ℤ) + 2) * ∑ k ∈ Finset.range (N + 1), F (n + 2) k + G n N =
      (2 * (n : ℤ) + 3) * ∑ k ∈ Finset.range (N + 1), F (n + 1) k +
        3 * ((n : ℤ) + 1) * ∑ k ∈ Finset.range (N + 1), F n k := by
  induction N with
  | zero =>
    have h0 : ∀ a : ℕ, F a 0 = 1 := by
      intro a
      simp [F]
    have hG : G n 0 = 4 * ((n : ℤ) + 1) := by simp [G]
    simp only [zero_add, Finset.sum_range_one]
    rw [h0, h0, h0, hG]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
      Finset.sum_range_succ _ (N + 1)]
    have ht := term_id n N
    linear_combination ih + ht

/-- Any range that covers `k ≤ n / 2` gives the central trinomial coefficient. -/
theorem sum_F (n N : ℕ) (h : n / 2 + 1 ≤ N) :
    ∑ k ∈ Finset.range N, F n k = (centralTrinomial n : ℤ) := by
  unfold centralTrinomial
  simp only [F]
  push_cast
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    have hlt : n < 2 * x := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

theorem recurrence (n : ℕ) :
    (n + 2) * centralTrinomial (n + 2) =
      (2 * n + 3) * centralTrinomial (n + 1) + 3 * (n + 1) * centralTrinomial n := by
  have h := telescope n (n / 2 + 1)
  rw [sum_F (n + 2) (n / 2 + 1 + 1) (by omega), sum_F (n + 1) (n / 2 + 1 + 1) (by omega),
    sum_F n (n / 2 + 1 + 1) (by omega)] at h
  have hlt : n + 1 < 2 * (n / 2 + 1) + 1 := by omega
  have hG : G n (n / 2 + 1) = 0 := by
    unfold G
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hG, add_zero] at h
  exact_mod_cast h

theorem trinomial_five : centralTrinomial 5 = 51 := by decide

theorem trinomial_six : centralTrinomial 6 = 141 := by decide

/-- The recurrence over the integers. -/
theorem recurrence_int (n : ℕ) :
    ((n : ℤ) + 2) * (centralTrinomial (n + 2) : ℤ) =
      (2 * (n : ℤ) + 3) * (centralTrinomial (n + 1) : ℤ) +
        3 * ((n : ℤ) + 1) * (centralTrinomial n : ℤ) := by
  exact_mod_cast recurrence n

/-- Lower and upper bound for the ratio `T (n + 1) / T n`. -/
theorem sandwich (n : ℕ) (hn : 5 ≤ n) :
    3 * (2 * (n : ℤ) + 1) * (centralTrinomial n : ℤ) ≤
        (2 * (n : ℤ) + 2) * (centralTrinomial (n + 1) : ℤ) ∧
      (2 * (n : ℤ) + 3) * (centralTrinomial (n + 1) : ℤ) ≤
        3 * (2 * (n : ℤ) + 2) * (centralTrinomial n : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e6 : centralTrinomial (5 + 1) = 141 := trinomial_six
    rw [trinomial_five, e6]
    norm_num
  | succ n hn ih =>
    obtain ⟨hA, hB⟩ := ih
    have hr := recurrence_int n
    have hu : (0 : ℤ) ≤ (centralTrinomial (n + 1) : ℤ) := Int.natCast_nonneg _
    have hn' : (5 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have e : n + 1 + 1 = n + 2 := rfl
    rw [e]
    push_cast
    constructor
    · linarith
    · have key : (2 * (n : ℤ) + 1) * ((n : ℤ) + 2) *
            (3 * (2 * ((n : ℤ) + 1) + 2) * (centralTrinomial (n + 1) : ℤ) -
              (2 * ((n : ℤ) + 1) + 3) * (centralTrinomial (n + 2) : ℤ)) =
          (2 * (n : ℤ) + 5) * ((n : ℤ) + 1) *
              ((2 * (n : ℤ) + 2) * (centralTrinomial (n + 1) : ℤ) -
                3 * (2 * (n : ℤ) + 1) * (centralTrinomial n : ℤ)) +
            (2 * (n : ℤ) - 1) * (centralTrinomial (n + 1) : ℤ) := by
        linear_combination (-(2 * (n : ℤ) + 1) * (2 * (n : ℤ) + 5)) * hr
      have p1 : (0 : ℤ) ≤ (2 * (n : ℤ) + 5) * ((n : ℤ) + 1) *
          ((2 * (n : ℤ) + 2) * (centralTrinomial (n + 1) : ℤ) -
            3 * (2 * (n : ℤ) + 1) * (centralTrinomial n : ℤ)) :=
        mul_nonneg (by positivity) (by linarith)
      have p2 : (0 : ℤ) ≤ (2 * (n : ℤ) - 1) * (centralTrinomial (n + 1) : ℤ) :=
        mul_nonneg (by linarith [hn']) hu
      have p3 : (0 : ℤ) ≤ (2 * (n : ℤ) + 1) * ((n : ℤ) + 2) *
          (3 * (2 * ((n : ℤ) + 1) + 2) * (centralTrinomial (n + 1) : ℤ) -
            (2 * ((n : ℤ) + 1) + 3) * (centralTrinomial (n + 2) : ℤ)) := by
        rw [key]
        linarith
      have p4 : (0 : ℤ) < (2 * (n : ℤ) + 1) * ((n : ℤ) + 2) := by positivity
      have p5 : (0 : ℤ) ≤ 3 * (2 * ((n : ℤ) + 1) + 2) * (centralTrinomial (n + 1) : ℤ) -
          (2 * ((n : ℤ) + 1) + 3) * (centralTrinomial (n + 2) : ℤ) :=
        le_of_mul_le_mul_left (by rw [mul_zero]; exact p3) p4
      linarith [p5]

theorem log_convex (n : ℕ) (hn : 4 ≤ n) :
    centralTrinomial (n + 1) ^ 2 ≤ centralTrinomial n * centralTrinomial (n + 2) := by
  rcases Nat.eq_or_lt_of_le hn with h4 | h5
  · rw [← h4]
    decide
  · have hB := (sandwich n h5).2
    have hA := (sandwich (n + 1) (by omega)).1
    have e : n + 1 + 1 = n + 2 := rfl
    rw [e] at hA
    push_cast at hA
    have ht : (0 : ℤ) ≤ (centralTrinomial n : ℤ) := Int.natCast_nonneg _
    have hA' : 3 * (2 * (n : ℤ) + 3) * (centralTrinomial (n + 1) : ℤ) ≤
        (2 * (n : ℤ) + 4) * (centralTrinomial (n + 2) : ℤ) := by linarith [hA]
    have hv : (0 : ℤ) ≤ (centralTrinomial (n + 2) : ℤ) := Int.natCast_nonneg _
    have s1 : ((2 * (n : ℤ) + 3) * (centralTrinomial (n + 1) : ℤ)) *
          ((2 * (n : ℤ) + 3) * (centralTrinomial (n + 1) : ℤ)) ≤
        (3 * (2 * (n : ℤ) + 2) * (centralTrinomial n : ℤ)) *
          ((2 * (n : ℤ) + 3) * (centralTrinomial (n + 1) : ℤ)) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    have s2 : ((2 * (n : ℤ) + 2) * (centralTrinomial n : ℤ)) *
          (3 * (2 * (n : ℤ) + 3) * (centralTrinomial (n + 1) : ℤ)) ≤
        ((2 * (n : ℤ) + 2) * (centralTrinomial n : ℤ)) *
          ((2 * (n : ℤ) + 4) * (centralTrinomial (n + 2) : ℤ)) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    have s3 : (0 : ℤ) ≤ (centralTrinomial n : ℤ) * (centralTrinomial (n + 2) : ℤ) :=
      mul_nonneg ht hv
    have s4 : (2 * (n : ℤ) + 3) ^ 2 * (centralTrinomial (n + 1) : ℤ) ^ 2 ≤
        (2 * (n : ℤ) + 3) ^ 2 *
          ((centralTrinomial n : ℤ) * (centralTrinomial (n + 2) : ℤ)) := by
      nlinarith [s1, s2, s3]
    have s5 : (0 : ℤ) < (2 * (n : ℤ) + 3) ^ 2 := by positivity
    have s6 := le_of_mul_le_mul_left s4 s5
    exact_mod_cast s6

end OMA.Proof_mo_491563_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_491563_R1_H3_R1.H2 := by
  unfold OMA.R_mo_491563_R1_H3_R1.H2
  intro n hn
  exact OMA.Proof_mo_491563_R1_H3_R1_H2.log_convex n hn
