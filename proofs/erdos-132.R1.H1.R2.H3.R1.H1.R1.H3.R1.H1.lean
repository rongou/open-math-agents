import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1

/-!
# The square and the four pentagon vertices have no completion with three further points

For a further point y, the Cayley–Menger relations of y with three of the four points leave only a few
patterns of squared distances (exact certificates, case by case). For the square these are eight points,
each tied to the third distance c by a quadratic; for the pentagon four points. For two further points
the six Cayley–Menger relations of the pair with two of the four points then rule out every pair, except
four pairs of the square, which form a four-cycle. A four-cycle has no triangle, so three further points
(pairwise at distance a, b or c) are impossible in both shapes, whatever the count of pairs at distance b.
-/

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1
-- Credit: `dist_sq_eq` and `cm_of` are used from the parent reduction file (@MisterElmo; `dist_sq_eq` from @yhay81).

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1 (dist_sq_eq cm_of)

namespace Erdos132SqPent

lemma sqr {x a b c : ℝ} (h : x = a ∨ x = b ∨ x = c) : x ^ 2 = a ^ 2 ∨ x ^ 2 = b ^ 2 ∨ x ^ 2 = c ^ 2 := by
  rcases h with h | h | h <;> simp [h]

set_option maxHeartbeats 4000000 in
lemma sqLeaf (A B C d0 d1 d2 d3 : ℝ) (hA : 0 < A) (hAB : A < B) (hBC : B < C) (hrel : B = 2 * A)
    (h0 : d0 = A ∨ d0 = B ∨ d0 = C) (h1 : d1 = A ∨ d1 = B ∨ d1 = C) (h2 : d2 = A ∨ d2 = B ∨ d2 = C) (h3 : d3 = A ∨ d3 = B ∨ d3 = C)
    (e012 : (-2)*(A)^2*(d2) + (-2)*(A)*(B)*(A) + 2*(A)*(B)*(d1) + 2*(A)*(B)*(d2) + 2*(A)*(d0)*(A) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(d2) + 2*(A)*(A)*(d2) + 2*(A)*(d1)*(d2) + (-2)*(A)*(d2)^2 + (-2)*(B)^2*(d1) + 2*(B)*(d0)*(A) + 2*(B)*(d0)*(d1) + (-2)*(B)*(d0)*(d2) + 2*(B)*(A)*(d1) + (-2)*(B)*(d1)^2 + 2*(B)*(d1)*(d2) + (-2)*(d0)^2*(A) + (-2)*(d0)*(A)^2 + 2*(d0)*(A)*(d1) + 2*(d0)*(A)*(d2) + (-2)*(A)*(d1)*(d2) = 0)
    (e013 : (-2)*(A)^2*(d3) + (-2)*(A)*(A)*(B) + 2*(A)*(A)*(d1) + 2*(A)*(A)*(d3) + 2*(A)*(d0)*(B) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(d3) + 2*(A)*(B)*(d3) + 2*(A)*(d1)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(A)^2*(d1) + 2*(A)*(d0)*(B) + 2*(A)*(d0)*(d1) + (-2)*(A)*(d0)*(d3) + 2*(A)*(B)*(d1) + (-2)*(A)*(d1)^2 + 2*(A)*(d1)*(d3) + (-2)*(d0)^2*(B) + (-2)*(d0)*(B)^2 + 2*(d0)*(B)*(d1) + 2*(d0)*(B)*(d3) + (-2)*(B)*(d1)*(d3) = 0)
    (e023 : (-2)*(B)^2*(d3) + (-2)*(B)*(A)*(A) + 2*(B)*(A)*(d2) + 2*(B)*(A)*(d3) + 2*(B)*(d0)*(A) + (-2)*(B)*(d0)*(d2) + 2*(B)*(d0)*(d3) + 2*(B)*(A)*(d3) + 2*(B)*(d2)*(d3) + (-2)*(B)*(d3)^2 + (-2)*(A)^2*(d2) + 2*(A)*(d0)*(A) + 2*(A)*(d0)*(d2) + (-2)*(A)*(d0)*(d3) + 2*(A)*(A)*(d2) + (-2)*(A)*(d2)^2 + 2*(A)*(d2)*(d3) + (-2)*(d0)^2*(A) + (-2)*(d0)*(A)^2 + 2*(d0)*(A)*(d2) + 2*(d0)*(A)*(d3) + (-2)*(A)*(d2)*(d3) = 0)
    (e123 : (-2)*(A)^2*(d3) + (-2)*(A)*(B)*(A) + 2*(A)*(B)*(d2) + 2*(A)*(B)*(d3) + 2*(A)*(d1)*(A) + (-2)*(A)*(d1)*(d2) + 2*(A)*(d1)*(d3) + 2*(A)*(A)*(d3) + 2*(A)*(d2)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(B)^2*(d2) + 2*(B)*(d1)*(A) + 2*(B)*(d1)*(d2) + (-2)*(B)*(d1)*(d3) + 2*(B)*(A)*(d2) + (-2)*(B)*(d2)^2 + 2*(B)*(d2)*(d3) + (-2)*(d1)^2*(A) + (-2)*(d1)*(A)^2 + 2*(d1)*(A)*(d2) + 2*(d1)*(A)*(d3) + (-2)*(A)*(d2)*(d3) = 0)
    : (d0 = A ∧ d1 = A ∧ d2 = C ∧ d3 = C ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (d0 = A ∧ d1 = C ∧ d2 = C ∧ d3 = A ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (d0 = C ∧ d1 = A ∧ d2 = A ∧ d3 = C ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (d0 = C ∧ d1 = C ∧ d2 = A ∧ d3 = A ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (d0 = B ∧ d1 = B ∧ d2 = C ∧ d3 = C ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (d0 = B ∧ d1 = C ∧ d2 = C ∧ d3 = B ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (d0 = C ∧ d1 = B ∧ d2 = B ∧ d3 = C ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (d0 = C ∧ d1 = C ∧ d2 = B ∧ d3 = B ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * e123 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * e012 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e023 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e012 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * e013 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e013 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (C ^ 2 - 4 * A * C + A ^ 2) = 0 := by linear_combination (-1/2) * e123 + (A*C - B*C) * hrel
    have hg : C ^ 2 - 4 * A * C + A ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    exact Or.inl (⟨rfl, rfl, rfl, rfl, hg⟩)
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/8) * e123 + (-A^2/2 - A*B/4 + B^2/4) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 2 * (C) = 0 := by linear_combination (1/4) * e013 + (-1/8) * e023 + (-A*C/2 + B*C/4 - C^2/4) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * e123 + (-A^2/2 - A*B/3 + B^2/6) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e012 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e013 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/8) * e013 + (-A^2/2 - A*B/4 + B^2/4) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-A/10 + C/15) * e012 + (7*A/30 - C/15) * e013 + (-2*A^3/5 - A^2*B/5 - 4*A^2*C/15 - 2*A*B^2/5 + 4*A*B*C/5 + 4*B^2*C/15 - 4*B*C^2/15) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * e023 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 2 * (C) = 0 := by linear_combination (-1/8) * e012 + (1/4) * e013 + (-A*C/2 + B*C/4 - C^2/4) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/8 - C/8) * e012 + (-A/8 + C/8) * e013 + (-A^3/2 - A^2*B/4 + A*B*C - B*C^2/4) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e023 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e023 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (5*A/14 - C/7) * e012 + (-3*A/14 + C/7) * e013 + (-6*A^3/7 + 2*A^2*B/7 + A^2*C/7) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (C ^ 2 - 4 * A * C + A ^ 2) = 0 := by linear_combination (-1/2) * e123 + (A*C - B*C) * hrel
    have hg : C ^ 2 - 4 * A * C + A ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    exact Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, hg⟩))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-1/2) * e012 + (1/2) * e013 + (-A*C) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/2) * e012 + (-1/4) * e013 + (-A^2 - A*B/2 + A*C + B*C - C^2/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * e123 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e012 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/8) * e023 + (-A^2/2 - A*B/4 + B^2/4) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/8) * e012 + (-A^2/2 - A*B/4 + B^2/4) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 2 * (C) = 0 := by linear_combination (1/4) * e023 + (-1/8) * e123 + (-A*C/2 + B*C/4 - C^2/4) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e013 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (7*A/30 - C/15) * e012 + (-A/10 + C/15) * e013 + (-2*A^3/5 - A^2*B/5 - 4*A^2*C/15 - 2*A*B^2/5 + 4*A*B*C/5 + 4*B^2*C/15 - 4*B*C^2/15) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/8) * e123 + (-A^2/2 - A*B/4 + B^2/4) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e012 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * e123 + (-A^2/2 - A*B/3 + B^2/6) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * e012 + (-A^2/2 - A*B/3 + B^2/6) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e013 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * e013 + (-A^2/2 - A*B/3 + B^2/6) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (C ^ 2 - 6 * A * C + 2 * A ^ 2) = 0 := by linear_combination (-1/2) * e123 + (-A^2 + 3*A*C - B*C) * hrel
    have hg : C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, hg⟩)))))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e023 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e023 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/14 - C/21) * e012 + (-A/14 + C/21) * e013 + (-5*A^3/7 + A^2*B/7 + A^2*C/21 - 2*A*B^2/7 + 8*A*B*C/21 + 4*B^2*C/21 - 4*B*C^2/21) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/8) * e023 + (-A^2/2 - A*B/4 + B^2/4) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * e023 + (-A^2/2 - A*B/3 + B^2/6) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A/6 - C/24) * e012 + (-A/12 + C/24) * e013 + (-A^3/2 - A^2*B/3 + A*B*C/6 + B^2*C/12 - B*C^2/12) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e012 + (-1/6) * e013 + (-A^2/3 - A*B/3 - A*C/3 - 2*B^2/3 + 2*B*C/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (C ^ 2 - 6 * A * C + 2 * A ^ 2) = 0 := by linear_combination (-1/2) * e123 + (-A^2 + 3*A*C - B*C) * hrel
    have hg : C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, hg⟩))))))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e012 + (-1/12) * e013 + (-A^2/2 - A*B/3 - B^2/3 + 2*B*C/3 - C^2/6) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * e123 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (C ^ 2 - 4 * A * C + A ^ 2) = 0 := by linear_combination (-1/2) * e123 + (-A*B + A*C) * hrel
    have hg : C ^ 2 - 4 * A * C + A ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    exact Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, hg⟩)))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 2 * (C) = 0 := by linear_combination (1/4) * e012 + (-1/8) * e013 + (-A*C/2 + B*C/4 - C^2/4) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/2) * e012 + (-1/2) * e013 + (-A*C) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-A/8 + C/8) * e012 + (3*A/8 - C/8) * e013 + (-A^3/2 - A^2*B/4 + A*B*C - B*C^2/4) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-3*A/14 + C/7) * e012 + (5*A/14 - C/7) * e013 + (-6*A^3/7 + 2*A^2*B/7 + A^2*C/7) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-1/4) * e012 + (1/2) * e013 + (-A^2 - A*B/2 + A*C + B*C - C^2/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/8) * e123 + (-A^2/2 - A*B/4 + B^2/4) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-1/6) * e012 + (1/6) * e013 + (-A^2/3 - A*B/3 - A*C/3 - 2*B^2/3 + 2*B*C/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * e123 + (-2*A^2/3 + B^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * e123 + (-A^2/2 - A*B/3 + B^2/6) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (C ^ 2 - 6 * A * C + 2 * A ^ 2) = 0 := by linear_combination (-1/2) * e123 + (-A^2 + 3*A*C - B^2) * hrel
    have hg : C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, hg⟩)))))))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-A/14 + C/21) * e012 + (3*A/14 - C/21) * e013 + (-5*A^3/7 + A^2*B/7 + A^2*C/21 - 2*A*B^2/7 + 8*A*B*C/21 + 4*B^2*C/21 - 4*B*C^2/21) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-A/12 + C/24) * e012 + (A/6 - C/24) * e013 + (-A^3/2 - A^2*B/3 + A*B*C/6 + B^2*C/12 - B*C^2/12) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-1/12) * e012 + (1/6) * e013 + (-A^2/2 - A*B/3 - B^2/3 + 2*B*C/3 - C^2/6) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (C ^ 2 - 4 * A * C + A ^ 2) = 0 := by linear_combination (-1/2) * e123 + (-A*B + A*C) * hrel
    have hg : C ^ 2 - 4 * A * C + A ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    exact Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, hg⟩))))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (11*A/6 - C/3) * e012 + (-7*A/6 + C/3) * e013 + (-7*A^3/3 + 4*A^2*C + 4*A*B*C/3 - 4*A*C^2/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (2*A/3) * e012 + (-7*A/12 + C/6) * e013 + (-7*A^3/6 + 4*A^2*C/3 + A*B*C/6 - 2*A*C^2/3 + B*C^2/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-7*A/6 + C/3) * e012 + (11*A/6 - C/3) * e013 + (-7*A^3/3 + 4*A^2*C + 4*A*B*C/3 - 4*A*C^2/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (C ^ 2 - 6 * A * C + 2 * A ^ 2) = 0 := by linear_combination (-1/2) * e123 + (-A^2 + 3*A*C - B^2) * hrel
    have hg : C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, hg⟩)))))))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (2*A/3) * e012 + (-11*A/12 + C/6) * e013 + (-A^3/2 - A*B*C/2 - 2*A*C^2/3 + B*C^2/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-7*A/12 + C/6) * e012 + (2*A/3) * e013 + (-7*A^3/6 + 4*A^2*C/3 + A*B*C/6 - 2*A*C^2/3 + B*C^2/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-11*A/12 + C/6) * e012 + (2*A/3) * e013 + (-A^3/2 - A*B*C/2 - 2*A*C^2/3 + B*C^2/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 2 * (-A/2 + C) = 0 := by linear_combination (1/8) * e123 + (A^2/4 - A*C/2 + B*C/4) * hrel
    have hg : -A/2 + C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith

set_option maxHeartbeats 4000000 in
lemma sqPair (A B C d0 d1 d2 d3 f0 f1 f2 f3 e : ℝ) (hA : 0 < A) (hAB : A < B) (hBC : B < C) (hrel : B = 2 * A)
    (hr : (d0 = A ∧ d1 = A ∧ d2 = C ∧ d3 = C ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (d0 = A ∧ d1 = C ∧ d2 = C ∧ d3 = A ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (d0 = C ∧ d1 = A ∧ d2 = A ∧ d3 = C ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (d0 = C ∧ d1 = C ∧ d2 = A ∧ d3 = A ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (d0 = B ∧ d1 = B ∧ d2 = C ∧ d3 = C ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (d0 = B ∧ d1 = C ∧ d2 = C ∧ d3 = B ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (d0 = C ∧ d1 = B ∧ d2 = B ∧ d3 = C ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (d0 = C ∧ d1 = C ∧ d2 = B ∧ d3 = B ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0))
    (hs : (f0 = A ∧ f1 = A ∧ f2 = C ∧ f3 = C ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (f0 = A ∧ f1 = C ∧ f2 = C ∧ f3 = A ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (f0 = C ∧ f1 = A ∧ f2 = A ∧ f3 = C ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (f0 = C ∧ f1 = C ∧ f2 = A ∧ f3 = A ∧ C ^ 2 - 4 * A * C + A ^ 2 = 0) ∨ (f0 = B ∧ f1 = B ∧ f2 = C ∧ f3 = C ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (f0 = B ∧ f1 = C ∧ f2 = C ∧ f3 = B ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (f0 = C ∧ f1 = B ∧ f2 = B ∧ f3 = C ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0) ∨ (f0 = C ∧ f1 = C ∧ f2 = B ∧ f3 = B ∧ C ^ 2 - 6 * A * C + 2 * A ^ 2 = 0))
    (he : e = A ∨ e = B ∨ e = C)
    (c01 : (-2)*(A)^2*(e) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(f1) + 2*(A)*(d0)*(e) + 2*(A)*(f0)*(d1) + (-2)*(A)*(f0)*(f1) + 2*(A)*(f0)*(e) + 2*(A)*(d1)*(e) + 2*(A)*(f1)*(e) + (-2)*(A)*(e)^2 + (-2)*(d0)^2*(f1) + 2*(d0)*(f0)*(d1) + 2*(d0)*(f0)*(f1) + (-2)*(d0)*(f0)*(e) + 2*(d0)*(d1)*(f1) + (-2)*(d0)*(f1)^2 + 2*(d0)*(f1)*(e) + (-2)*(f0)^2*(d1) + (-2)*(f0)*(d1)^2 + 2*(f0)*(d1)*(f1) + 2*(f0)*(d1)*(e) + (-2)*(d1)*(f1)*(e) = 0)
    (c02 : (-2)*(B)^2*(e) + (-2)*(B)*(d0)*(d2) + 2*(B)*(d0)*(f2) + 2*(B)*(d0)*(e) + 2*(B)*(f0)*(d2) + (-2)*(B)*(f0)*(f2) + 2*(B)*(f0)*(e) + 2*(B)*(d2)*(e) + 2*(B)*(f2)*(e) + (-2)*(B)*(e)^2 + (-2)*(d0)^2*(f2) + 2*(d0)*(f0)*(d2) + 2*(d0)*(f0)*(f2) + (-2)*(d0)*(f0)*(e) + 2*(d0)*(d2)*(f2) + (-2)*(d0)*(f2)^2 + 2*(d0)*(f2)*(e) + (-2)*(f0)^2*(d2) + (-2)*(f0)*(d2)^2 + 2*(f0)*(d2)*(f2) + 2*(f0)*(d2)*(e) + (-2)*(d2)*(f2)*(e) = 0)
    (c03 : (-2)*(A)^2*(e) + (-2)*(A)*(d0)*(d3) + 2*(A)*(d0)*(f3) + 2*(A)*(d0)*(e) + 2*(A)*(f0)*(d3) + (-2)*(A)*(f0)*(f3) + 2*(A)*(f0)*(e) + 2*(A)*(d3)*(e) + 2*(A)*(f3)*(e) + (-2)*(A)*(e)^2 + (-2)*(d0)^2*(f3) + 2*(d0)*(f0)*(d3) + 2*(d0)*(f0)*(f3) + (-2)*(d0)*(f0)*(e) + 2*(d0)*(d3)*(f3) + (-2)*(d0)*(f3)^2 + 2*(d0)*(f3)*(e) + (-2)*(f0)^2*(d3) + (-2)*(f0)*(d3)^2 + 2*(f0)*(d3)*(f3) + 2*(f0)*(d3)*(e) + (-2)*(d3)*(f3)*(e) = 0)
    (c12 : (-2)*(A)^2*(e) + (-2)*(A)*(d1)*(d2) + 2*(A)*(d1)*(f2) + 2*(A)*(d1)*(e) + 2*(A)*(f1)*(d2) + (-2)*(A)*(f1)*(f2) + 2*(A)*(f1)*(e) + 2*(A)*(d2)*(e) + 2*(A)*(f2)*(e) + (-2)*(A)*(e)^2 + (-2)*(d1)^2*(f2) + 2*(d1)*(f1)*(d2) + 2*(d1)*(f1)*(f2) + (-2)*(d1)*(f1)*(e) + 2*(d1)*(d2)*(f2) + (-2)*(d1)*(f2)^2 + 2*(d1)*(f2)*(e) + (-2)*(f1)^2*(d2) + (-2)*(f1)*(d2)^2 + 2*(f1)*(d2)*(f2) + 2*(f1)*(d2)*(e) + (-2)*(d2)*(f2)*(e) = 0)
    (c13 : (-2)*(B)^2*(e) + (-2)*(B)*(d1)*(d3) + 2*(B)*(d1)*(f3) + 2*(B)*(d1)*(e) + 2*(B)*(f1)*(d3) + (-2)*(B)*(f1)*(f3) + 2*(B)*(f1)*(e) + 2*(B)*(d3)*(e) + 2*(B)*(f3)*(e) + (-2)*(B)*(e)^2 + (-2)*(d1)^2*(f3) + 2*(d1)*(f1)*(d3) + 2*(d1)*(f1)*(f3) + (-2)*(d1)*(f1)*(e) + 2*(d1)*(d3)*(f3) + (-2)*(d1)*(f3)^2 + 2*(d1)*(f3)*(e) + (-2)*(f1)^2*(d3) + (-2)*(f1)*(d3)^2 + 2*(f1)*(d3)*(f3) + 2*(f1)*(d3)*(e) + (-2)*(d3)*(f3)*(e) = 0)
    (c23 : (-2)*(A)^2*(e) + (-2)*(A)*(d2)*(d3) + 2*(A)*(d2)*(f3) + 2*(A)*(d2)*(e) + 2*(A)*(f2)*(d3) + (-2)*(A)*(f2)*(f3) + 2*(A)*(f2)*(e) + 2*(A)*(d3)*(e) + 2*(A)*(f3)*(e) + (-2)*(A)*(e)^2 + (-2)*(d2)^2*(f3) + 2*(d2)*(f2)*(d3) + 2*(d2)*(f2)*(f3) + (-2)*(d2)*(f2)*(e) + 2*(d2)*(d3)*(f3) + (-2)*(d2)*(f3)^2 + 2*(d2)*(f3)*(e) + (-2)*(f2)^2*(d3) + (-2)*(f2)*(d3)^2 + 2*(f2)*(d3)*(f3) + 2*(f2)*(d3)*(e) + (-2)*(d3)*(f3)*(e) = 0)
    : (((d0 = A ∧ d1 = A ∧ d2 = C ∧ d3 = C) ∨ (d0 = C ∧ d1 = C ∧ d2 = A ∧ d3 = A)) ∧ ((f0 = A ∧ f1 = C ∧ f2 = C ∧ f3 = A) ∨ (f0 = C ∧ f1 = A ∧ f2 = A ∧ f3 = C))) ∨ (((d0 = A ∧ d1 = C ∧ d2 = C ∧ d3 = A) ∨ (d0 = C ∧ d1 = A ∧ d2 = A ∧ d3 = C)) ∧ ((f0 = A ∧ f1 = A ∧ f2 = C ∧ f3 = C) ∨ (f0 = C ∧ f1 = C ∧ f2 = A ∧ f3 = A))) := by
  rcases hr with ⟨h0, h1, h2, h3, g1⟩ | ⟨h0, h1, h2, h3, g1⟩ | ⟨h0, h1, h2, h3, g1⟩ | ⟨h0, h1, h2, h3, g1⟩ | ⟨h0, h1, h2, h3, g1⟩ | ⟨h0, h1, h2, h3, g1⟩ | ⟨h0, h1, h2, h3, g1⟩ | ⟨h0, h1, h2, h3, g1⟩ <;>
    rcases hs with ⟨k0, k1, k2, k3, g2⟩ | ⟨k0, k1, k2, k3, g2⟩ | ⟨k0, k1, k2, k3, g2⟩ | ⟨k0, k1, k2, k3, g2⟩ | ⟨k0, k1, k2, k3, g2⟩ | ⟨k0, k1, k2, k3, g2⟩ | ⟨k0, k1, k2, k3, g2⟩ | ⟨k0, k1, k2, k3, g2⟩ <;> rcases he with he | he | he
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c01
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c01 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 - A*C/2) * g2 + (3*A/4 - C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 - A*C/2) * g2 + (3*A/4 - C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A/3 - C/12) * c01 + (-A/12 + C/24) * c02 + (-5*A^3/6 + A^2*B/3 + 3*A^2*C/4 - A*B^2/3 + A*B*C/3 - A*C^2/2 + B^2*C/6 - B*C^2/6 + C^3/12) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exact Or.inl ⟨Or.inl (⟨rfl, rfl, rfl, rfl⟩), Or.inl (⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 - A*C/2) * g2 + (3*A/4 - C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (A^2/8 + A*C/6 - C^2/24) * c01 + (-5*A^2/48 + A*C/48) * c02 + (-5*A^4/12 - A^3*B/6 - A^3*C/6 - 5*A^2*B^2/12 + 5*A^2*B*C/6 + A^2*C^2/12 + A*B^2*C/12 - A*B*C^2/6) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exact Or.inl ⟨Or.inl (⟨rfl, rfl, rfl, rfl⟩), Or.inr (⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (7*A^2/24 + 23*A*C/24 - 5*C^2/12) * c01 + (-19*A^2/24 + 5*A*C/24) * c02 + (-19*A^3*B/12 + 5*A^2*B*C/12 + 19*A^2*C^2/12 - 5*A*C^3/12) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A^2/4 + A*C/4) * g2 + (-3*A/8 + C/8) * c01 + (-3*A^3/4 - 3*A^2*B/4 + 7*A^2*C/4 + A*B*C/4 - A*C^2/2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-9*A^2/2) * g2 + (-11*A/4 + 3*C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * c01 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/10) * c01 + (-3*A^2/5) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 - A*C/2) * g2 + (3*A/4 - C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A/3 - C/12) * c01 + (-A/12 + C/24) * c02 + (-5*A^3/6 + A^2*B/3 + 3*A^2*C/4 - A*B^2/3 + A*B*C/3 - A*C^2/2 + B^2*C/6 - B*C^2/6 + C^3/12) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exact Or.inr ⟨Or.inl (⟨rfl, rfl, rfl, rfl⟩), Or.inl (⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c03
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c03 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 + 4*A*C - 3*C^2/2) * g2 + (11*A/4 - 3*C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 + 4*A*C - 7*C^2/3) * g2 + (13*A/6 - 7*C/12) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-7*A^2/12 - 23*A*C/12 + 5*C^2/6) * g2 + (-19*A/24 + 5*C/24) * c01 + (-19*A^2*B/12 + 5*A*B*C/12 + 19*A*C^2/12 - 5*C^3/12) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-13*A^2/6 - 3*A*C/2 + 5*C^2/6) * g2 + (-19*A/12 + 5*C/12) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-13*A^2/6 - 3*A*C/2 + 5*C^2/6) * g2 + (-19*A/12 + 5*C/12) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-2*A^2/3 - A*C/4 + C^2/12) * g2 + (-5*A/24 + C/24) * c01 + (-5*A^3/6 - 5*A^2*B/12 + 17*A^2*C/12 + A*B*C/12 - A*C^2/4) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exact Or.inr ⟨Or.inl (⟨rfl, rfl, rfl, rfl⟩), Or.inr (⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * c03 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/10) * c03 + (-3*A^2/5) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 - A*C/2) * g2 + (3*A/4 - C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (A^2/8 + A*C/6 - C^2/24) * c01 + (-5*A^2/48 + A*C/48) * c02 + (-5*A^4/12 - A^3*B/6 - A^3*C/6 - 5*A^2*B^2/12 + 5*A^2*B*C/6 + A^2*C^2/12 + A*B^2*C/12 - A*B*C^2/6) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exact Or.inr ⟨Or.inr (⟨rfl, rfl, rfl, rfl⟩), Or.inl (⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 + 4*A*C - 7*C^2/3) * g2 + (13*A/6 - 7*C/12) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-7*A^2/12 - 23*A*C/12 + 5*C^2/6) * g2 + (-19*A/24 + 5*C/24) * c01 + (-19*A^2*B/12 + 5*A*B*C/12 + 19*A*C^2/12 - 5*C^3/12) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-13*A^2/6 - 3*A*C/2 + 5*C^2/6) * g2 + (-19*A/12 + 5*C/12) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c12
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c12 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 + 4*A*C - 3*C^2/2) * g2 + (11*A/4 - 3*C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-13*A^2/6 - 3*A*C/2 + 5*C^2/6) * g2 + (-19*A/12 + 5*C/12) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-2*A^2/3 - A*C/4 + C^2/12) * g2 + (-5*A/24 + C/24) * c01 + (-5*A^3/6 - 5*A^2*B/12 + 17*A^2*C/12 + A*B*C/12 - A*C^2/4) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exact Or.inr ⟨Or.inr (⟨rfl, rfl, rfl, rfl⟩), Or.inr (⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * c12 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/10) * c12 + (-3*A^2/5) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (7*A^2/24 + 23*A*C/24 - 5*C^2/12) * c01 + (-19*A^2/24 + 5*A*C/24) * c02 + (-19*A^3*B/12 + 5*A^2*B*C/12 + 19*A^2*C^2/12 - 5*A*C^3/12) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A^2/4 + A*C/4) * g2 + (-3*A/8 + C/8) * c01 + (-3*A^3/4 - 3*A^2*B/4 + 7*A^2*C/4 + A*B*C/4 - A*C^2/2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-9*A^2/2) * g2 + (-11*A/4 + 3*C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-13*A^2/6 - 3*A*C/2 + 5*C^2/6) * g2 + (-19*A/12 + 5*C/12) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-2*A^2/3 - A*C/4 + C^2/12) * g2 + (-5*A/24 + C/24) * c01 + (-5*A^3/6 - 5*A^2*B/12 + 17*A^2*C/12 + A*B*C/12 - A*C^2/4) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exact Or.inl ⟨Or.inr (⟨rfl, rfl, rfl, rfl⟩), Or.inl (⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-13*A^2/6 - 3*A*C/2 + 5*C^2/6) * g2 + (-19*A/12 + 5*C/12) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-2*A^2/3 - A*C/4 + C^2/12) * g2 + (-5*A/24 + C/24) * c01 + (-5*A^3/6 - 5*A^2*B/12 + 17*A^2*C/12 + A*B*C/12 - A*C^2/4) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exact Or.inl ⟨Or.inr (⟨rfl, rfl, rfl, rfl⟩), Or.inr (⟨rfl, rfl, rfl, rfl⟩)⟩
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c23
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c23 + (-A^2/2 + A*B/2) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2 - 33*A*C/2) * g2 + (-41*A/4 + 11*C/4) * c01
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * c23 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/10) * c23 + (-3*A^2/5) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (-11*A/3 + 2*C/3) * g1 + (7*A/3 - 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * c01 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/10) * c01 + (-3*A^2/5) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * c01 + (-2*A^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/20) * c01 + (-A^2/2 - 3*A*B/10) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 - A*C/18) * g2 + (2*A/9 - C/36) * c01 + (-16*A^2*C/9 + 2*A*C^2/9) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-3*A^2/2 + A*C/3) * g2 + (-A/2 + C/12) * c01 + (-A^3 - 2*A^2*B + 25*A^2*C/6 - A*B^2 + 7*A*B*C/3 - 5*A*C^2/3 + B^2*C/6 - B*C^2/3 + C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A^2/3 - A*C/3) * g2 + (5*A/12 - C/12) * c01 + (5*A^3/6 - 13*A^2*C/3 + 5*A*B^2/6 - 5*A*B*C/3 + 5*A*C^2/3 - B^2*C/6 + B*C^2/3 - C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A^2/6 + A*C/3) * g2 + (-A/6 + C/12) * c01 + (-4*A^3/3 - 2*A^2*B/3 + 3*A^2*C - A*B^2/3 + A*B*C - 3*A*C^2/2 + B^2*C/6 - B*C^2/3 + C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-3*A^2/2 + A*C/3) * g2 + (-A/2 + C/12) * c01 + (-A^3 - 2*A^2*B + 25*A^2*C/6 - A*B^2 + 7*A*B*C/3 - 5*A*C^2/3 + B^2*C/6 - B*C^2/3 + C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A^2/3 - A*C/3) * g2 + (5*A/12 - C/12) * c01 + (5*A^3/6 - 13*A^2*C/3 + 5*A*B^2/6 - 5*A*B*C/3 + 5*A*C^2/3 - B^2*C/6 + B*C^2/3 - C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A^2/6 + A*C/3) * g2 + (-A/6 + C/12) * c01 + (-4*A^3/3 - 2*A^2*B/3 + 3*A^2*C - A*B^2/3 + A*B*C - 3*A*C^2/2 + B^2*C/6 - B*C^2/3 + C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (4*A^2/21 + 83*A*C/168 - 13*C^2/84) * c01 + (-37*A^2/84 + 13*A*C/168) * c02 + (-37*A^4/42 + 8*A^3*B/21 - 17*A^3*C/28 - 37*A^2*B^2/42 + 83*A^2*B*C/84 + 2*A^2*C^2/3 + 13*A*B^2*C/84 - 13*A*B*C^2/42 + 13*A*C^3/84) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (2*A^2 - A*C/4) * g2 + (3*A/4 - C/8) * c01 + (3*A^3/2 - 25*A^2*C/4 + A*C^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-49*A^2/54) * g2 + (-19*A/54 + 7*C/108) * c01 + (-38*A^3/27 - 19*A^2*B/27 + 83*A^2*C/27 + 7*A*B*C/54 - 14*A*C^2/27) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * c03 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/10) * c03 + (-3*A^2/5) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-3*A^2/2 + A*C/3) * g2 + (-A/2 + C/12) * c01 + (-A^3 - 2*A^2*B + 25*A^2*C/6 - A*B^2 + 7*A*B*C/3 - 5*A*C^2/3 + B^2*C/6 - B*C^2/3 + C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A^2/3 - A*C/3) * g2 + (5*A/12 - C/12) * c01 + (5*A^3/6 - 13*A^2*C/3 + 5*A*B^2/6 - 5*A*B*C/3 + 5*A*C^2/3 - B^2*C/6 + B*C^2/3 - C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A^2/6 + A*C/3) * g2 + (-A/6 + C/12) * c01 + (-4*A^3/3 - 2*A^2*B/3 + 3*A^2*C - A*B^2/3 + A*B*C - 3*A*C^2/2 + B^2*C/6 - B*C^2/3 + C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * c03 + (-2*A^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/20) * c03 + (-A^2/2 - 3*A*B/10) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 + 23*A*C/6 - 5*C^2/6) * g2 + (7*A/3 - 5*C/12) * c01 + (14*A*B*C/3 - 28*A*C^2/3 - 5*B*C^2/6 + 5*C^3/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-4*A^2/21 - 2*A*C/9 + 5*C^2/63) * g2 + (-29*A/252 + 5*C/252) * c01 + (-29*A^3/63 - 29*A^2*B/63 + 5*A^2*C/63 - 29*A*B^2/63 + 34*A*B*C/63 + 29*A*C^2/63 + 5*B^2*C/63 - 5*B*C^2/63 - 5*C^3/63) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-8*A^2/21 - 83*A*C/84 + 13*C^2/42) * g2 + (-37*A/84 + 13*C/168) * c01 + (-37*A^3/42 + 13*A^2*C/84 - 37*A*B^2/42 + 37*A*C^2/14 + 13*B^2*C/84 - 13*C^3/28) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-53*A^2/174 - 13*A*C/261 + 11*C^2/522) * g2 + (-35*A/522 + 11*C/1044) * c01 + (-70*A^3/87 - 35*A^2*B/87 + 27*A^2*C/29 - 70*A*B^2/261 + 27*A*B*C/58 - 11*A*C^2/87 + 11*B^2*C/261 - 11*B*C^2/174) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 + 20*A*C/3 - 11*C^2/6) * g2 + (31*A/6 - 11*C/12) * c01 + (-31*A^3/3 + 45*A^2*C/2 + 31*A*B*C/3 - 73*A*C^2/3 - 11*B*C^2/6 + 11*C^3/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-7*A^2/9 - 5*A*C/6 + 2*C^2/9) * g2 + (-23*A/36 + C/9) * c01 + (-23*A^3/18 + 3*A^2*C/2 - 23*A*B*C/18 + 7*A*C^2/3 + 2*B*C^2/9 - 4*C^3/9) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 - 3*A*C + C^2/2) * g2 + (-3*A/2 + C/4) * c01 + (-3*A^2*C - 3*A*B*C + 13*A*C^2/2 + B*C^2/2 - C^3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * c12 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/10) * c12 + (-3*A^2/5) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-3*A^2/2 + A*C/3) * g2 + (-A/2 + C/12) * c01 + (-A^3 - 2*A^2*B + 25*A^2*C/6 - A*B^2 + 7*A*B*C/3 - 5*A*C^2/3 + B^2*C/6 - B*C^2/3 + C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A^2/3 - A*C/3) * g2 + (5*A/12 - C/12) * c01 + (5*A^3/6 - 13*A^2*C/3 + 5*A*B^2/6 - 5*A*B*C/3 + 5*A*C^2/3 - B^2*C/6 + B*C^2/3 - C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A^2/6 + A*C/3) * g2 + (-A/6 + C/12) * c01 + (-4*A^3/3 - 2*A^2*B/3 + 3*A^2*C - A*B^2/3 + A*B*C - 3*A*C^2/2 + B^2*C/6 - B*C^2/3 + C^3/6) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-4*A^2/21 - 2*A*C/9 + 5*C^2/63) * g2 + (-29*A/252 + 5*C/252) * c01 + (-29*A^3/63 - 29*A^2*B/63 + 5*A^2*C/63 - 29*A*B^2/63 + 34*A*B*C/63 + 29*A*C^2/63 + 5*B^2*C/63 - 5*B*C^2/63 - 5*C^3/63) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-8*A^2/21 - 83*A*C/84 + 13*C^2/42) * g2 + (-37*A/84 + 13*C/168) * c01 + (-37*A^3/42 + 13*A^2*C/84 - 37*A*B^2/42 + 37*A*C^2/14 + 13*B^2*C/84 - 13*C^3/28) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-53*A^2/174 - 13*A*C/261 + 11*C^2/522) * g2 + (-35*A/522 + 11*C/1044) * c01 + (-70*A^3/87 - 35*A^2*B/87 + 27*A^2*C/29 - 70*A*B^2/261 + 27*A*B*C/58 - 11*A*C^2/87 + 11*B^2*C/261 - 11*B*C^2/174) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * c12 + (-2*A^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/20) * c12 + (-A^2/2 - 3*A*B/10) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 + 23*A*C/6 - 5*C^2/6) * g2 + (7*A/3 - 5*C/12) * c01 + (14*A*B*C/3 - 28*A*C^2/3 - 5*B*C^2/6 + 5*C^3/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 + 20*A*C/3 - 11*C^2/6) * g2 + (31*A/6 - 11*C/12) * c01 + (-31*A^3/3 + 45*A^2*C/2 + 31*A*B*C/3 - 73*A*C^2/3 - 11*B*C^2/6 + 11*C^3/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-7*A^2/9 - 5*A*C/6 + 2*C^2/9) * g2 + (-23*A/36 + C/9) * c01 + (-23*A^3/18 + 3*A^2*C/2 - 23*A*B*C/18 + 7*A*C^2/3 + 2*B*C^2/9 - 4*C^3/9) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 - 3*A*C + C^2/2) * g2 + (-3*A/2 + C/4) * c01 + (-3*A^2*C - 3*A*B*C + 13*A*C^2/2 + B*C^2/2 - C^3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/6) * c23 + (-2*A^2/3 + A*B/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/10) * c23 + (-3*A^2/5) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (7*A/3 - 2*C/3) * g1 + (-11*A/3 + 2*C/3) * g2
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (4*A^2/21 + 83*A*C/168 - 13*C^2/84) * c01 + (-37*A^2/84 + 13*A*C/168) * c02 + (-37*A^4/42 + 8*A^3*B/21 - 17*A^3*C/28 - 37*A^2*B^2/42 + 83*A^2*B*C/84 + 2*A^2*C^2/3 + 13*A*B^2*C/84 - 13*A*B*C^2/42 + 13*A*C^3/84) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (2*A^2 - A*C/4) * g2 + (3*A/4 - C/8) * c01 + (3*A^3/2 - 25*A^2*C/4 + A*C^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-49*A^2/54) * g2 + (-19*A/54 + 7*C/108) * c01 + (-38*A^3/27 - 19*A^2*B/27 + 83*A^2*C/27 + 7*A*B*C/54 - 14*A*C^2/27) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 + 20*A*C/3 - 11*C^2/6) * g2 + (31*A/6 - 11*C/12) * c01 + (-31*A^3/3 + 45*A^2*C/2 + 31*A*B*C/3 - 73*A*C^2/3 - 11*B*C^2/6 + 11*C^3/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-7*A^2/9 - 5*A*C/6 + 2*C^2/9) * g2 + (-23*A/36 + C/9) * c01 + (-23*A^3/18 + 3*A^2*C/2 - 23*A*B*C/18 + 7*A*C^2/3 + 2*B*C^2/9 - 4*C^3/9) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 - 3*A*C + C^2/2) * g2 + (-3*A/2 + C/4) * c01 + (-3*A^2*C - 3*A*B*C + 13*A*C^2/2 + B*C^2/2 - C^3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 + 20*A*C/3 - 11*C^2/6) * g2 + (31*A/6 - 11*C/12) * c01 + (-31*A^3/3 + 45*A^2*C/2 + 31*A*B*C/3 - 73*A*C^2/3 - 11*B*C^2/6 + 11*C^3/3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-7*A^2/9 - 5*A*C/6 + 2*C^2/9) * g2 + (-23*A/36 + C/9) * c01 + (-23*A^3/18 + 3*A^2*C/2 - 23*A*B*C/18 + 7*A*C^2/3 + 2*B*C^2/9 - 4*C^3/9) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 - 3*A*C + C^2/2) * g2 + (-3*A/2 + C/4) * c01 + (-3*A^2*C - 3*A*B*C + 13*A*C^2/2 + B*C^2/2 - C^3) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/12) * c23 + (-2*A^2/3) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/20) * c23 + (-A^2/2 - 3*A*B/10) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A^2/2 + 51*A*C/2) * g2 + (24*A - 17*C/4) * c01
    exact (pow_pos hA 4).ne' h

lemma sqDj (A B C d0 d1 d2 d3 : ℝ) (hA : 0 < A) (hAB : A < B) (hBC : B < C)
    (hx : (d0 = A ∧ d1 = A ∧ d2 = C ∧ d3 = C) ∨ (d0 = C ∧ d1 = C ∧ d2 = A ∧ d3 = A)) (hy : (d0 = A ∧ d1 = C ∧ d2 = C ∧ d3 = A) ∨ (d0 = C ∧ d1 = A ∧ d2 = A ∧ d3 = C)) : False := by
  rcases hx with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;> rcases hy with ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ <;> linarith

set_option maxHeartbeats 4000000 in
lemma peLeaf (A B C d0 d1 d2 d3 : ℝ) (hA : 0 < A) (hAB : A < B) (hBC : B < C) (hrel : B ^ 2 - 3 * A * B + A ^ 2 = 0)
    (h0 : d0 = A ∨ d0 = B ∨ d0 = C) (h1 : d1 = A ∨ d1 = B ∨ d1 = C) (h2 : d2 = A ∨ d2 = B ∨ d2 = C) (h3 : d3 = A ∨ d3 = B ∨ d3 = C)
    (e012 : (-2)*(A)^2*(d2) + (-2)*(A)*(B)*(A) + 2*(A)*(B)*(d1) + 2*(A)*(B)*(d2) + 2*(A)*(d0)*(A) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(d2) + 2*(A)*(A)*(d2) + 2*(A)*(d1)*(d2) + (-2)*(A)*(d2)^2 + (-2)*(B)^2*(d1) + 2*(B)*(d0)*(A) + 2*(B)*(d0)*(d1) + (-2)*(B)*(d0)*(d2) + 2*(B)*(A)*(d1) + (-2)*(B)*(d1)^2 + 2*(B)*(d1)*(d2) + (-2)*(d0)^2*(A) + (-2)*(d0)*(A)^2 + 2*(d0)*(A)*(d1) + 2*(d0)*(A)*(d2) + (-2)*(A)*(d1)*(d2) = 0)
    (e013 : (-2)*(A)^2*(d3) + (-2)*(A)*(B)*(B) + 2*(A)*(B)*(d1) + 2*(A)*(B)*(d3) + 2*(A)*(d0)*(B) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(d3) + 2*(A)*(B)*(d3) + 2*(A)*(d1)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(B)^2*(d1) + 2*(B)*(d0)*(B) + 2*(B)*(d0)*(d1) + (-2)*(B)*(d0)*(d3) + 2*(B)*(B)*(d1) + (-2)*(B)*(d1)^2 + 2*(B)*(d1)*(d3) + (-2)*(d0)^2*(B) + (-2)*(d0)*(B)^2 + 2*(d0)*(B)*(d1) + 2*(d0)*(B)*(d3) + (-2)*(B)*(d1)*(d3) = 0)
    (e023 : (-2)*(B)^2*(d3) + (-2)*(B)*(B)*(A) + 2*(B)*(B)*(d2) + 2*(B)*(B)*(d3) + 2*(B)*(d0)*(A) + (-2)*(B)*(d0)*(d2) + 2*(B)*(d0)*(d3) + 2*(B)*(A)*(d3) + 2*(B)*(d2)*(d3) + (-2)*(B)*(d3)^2 + (-2)*(B)^2*(d2) + 2*(B)*(d0)*(A) + 2*(B)*(d0)*(d2) + (-2)*(B)*(d0)*(d3) + 2*(B)*(A)*(d2) + (-2)*(B)*(d2)^2 + 2*(B)*(d2)*(d3) + (-2)*(d0)^2*(A) + (-2)*(d0)*(A)^2 + 2*(d0)*(A)*(d2) + 2*(d0)*(A)*(d3) + (-2)*(A)*(d2)*(d3) = 0)
    (e123 : (-2)*(A)^2*(d3) + (-2)*(A)*(B)*(A) + 2*(A)*(B)*(d2) + 2*(A)*(B)*(d3) + 2*(A)*(d1)*(A) + (-2)*(A)*(d1)*(d2) + 2*(A)*(d1)*(d3) + 2*(A)*(A)*(d3) + 2*(A)*(d2)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(B)^2*(d2) + 2*(B)*(d1)*(A) + 2*(B)*(d1)*(d2) + (-2)*(B)*(d1)*(d3) + 2*(B)*(A)*(d2) + (-2)*(B)*(d2)^2 + 2*(B)*(d2)*(d3) + (-2)*(d1)^2*(A) + (-2)*(d1)*(A)^2 + 2*(d1)*(A)*(d2) + 2*(d1)*(A)*(d3) + (-2)*(A)*(d2)*(d3) = 0)
    : (d0 = A ∧ d1 = B ∧ d2 = B ∧ d3 = A) ∨ (d0 = B ∧ d1 = C ∧ d2 = C ∧ d3 = B) ∨ (d0 = C ∧ d1 = A ∧ d2 = A ∧ d3 = C) ∨ (d0 = C ∧ d1 = B ∧ d2 = B ∧ d3 = C ∧ C - 3 * B + A = 0) := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/2) * e123 + (A) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/2) * e012 + (A) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (5*A/4 - B/2) * e123 + (A^2 + 3*A*B - 2*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A/4 + B/2) * e023 + (-4*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e012 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e013 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e013 + (9*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (9*A^2/2 - 2*A*B - 5*A*C/2 + B*C) * e012 + (-6*A^2 + 5*A*B/2 + 5*A*C/2 - B*C) * e013 + (-2*A^3 + A^2*B - 6*A^2*C + 2*A*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (A^2 + 3*A*B - B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (5*A/4 - B/2) * e012 + (A^2 + 3*A*B - 2*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exact Or.inl (⟨rfl, rfl, rfl, rfl⟩)
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e123 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (-A + C) = 0 := by linear_combination (-3*A/10 + B/5) * e013 + (7*A/10 - 3*B/10) * e023 + (9*A^2/5 - 3*A*B/5 - 2*A*C/5 - B^2/5 + 6*B*C/5 - 3*C^2/5) * hrel
    have hg : -A + C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (-B + C) = 0 := by linear_combination (-7*A/10 + 3*B/10) * e012 + (9*A/5 - 7*B/10) * e023 + (11*A^2/5 - 12*A*B/5 + 19*A*C/5 + 6*B^2/5 - 3*B*C/5 - 7*C^2/5) * hrel
    have hg : -B + C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e013 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-2*A^2 + 3*A*B/4 + 13*A*C/4 - 5*B*C/4) * e012 + (21*A^2/4 - 2*A*B - 13*A*C/4 + 5*B*C/4) * e013 + (-3*A^3 + 3*A^2*B + 29*A^2*C/2 - A*B^2 - 13*A*C^2/2 - 5*B^2*C/2 + 5*B*C^2/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e023 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (C) = 0 := by linear_combination (7*A/10 - 3*B/10) * e012 + (-7*A/10 + 3*B/10) * e013 + (-2*A*C/5 - 3*B*C/5) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (8*A^2/3 - 5*A*B/6 - A*C + B*C/3) * e012 + (-4*A^2 + 3*A*B/2 + A*C - B*C/3) * e013 + (A^3 + 3*A^2*B - 8*A^2*C - 7*A*B*C/3 + 2*A*C^2 + 2*B*C^2/3) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (-B + C) = 0 := by linear_combination (9*A/5 - 7*B/10) * e013 + (-7*A/10 + 3*B/10) * e123 + (11*A^2/5 - 12*A*B/5 + 19*A*C/5 + 6*B^2/5 - 3*B*C/5 - 7*C^2/5) * hrel
    have hg : -B + C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A/4 + B/2) * e023 + (-4*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-7*A^2/2 + 3*A*B/2 + 5*A*C/2 - B*C) * e012 + (5*A^2 - 2*A*B - 5*A*C/2 + B*C) * e013 + (-6*A^3 - A^2*B + 15*A^2*C - 5*A*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 1 * (A^2 - 3*A*C + C^2) = 0 := by linear_combination (-1/2) * e123 + (-C) * hrel
    have hg : A^2 - 3*A*C + C^2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    rcases mul_eq_zero.1 (show (C - B) * (C - (3 * A - B)) = 0 by linear_combination hg + (-1) * hrel) with h | h
    · linarith
    · nlinarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-A^2/2 + 3*A*C/4 - B*C/4) * e012 + (19*A^2/4 - 7*A*B/4 - 2*A*C + 3*B*C/4) * e013 + (13*A^2*C - 8*A*C^2 - B*C^2/2 + 3*C^3/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-3*A^2/2 + A*B + A*C - B*C/2) * e012 + (5*A^2 - 2*A*B - 5*A*C/2 + B*C) * e013 + (-2*A^3 - 4*A^2*B + 18*A^2*C + 4*A*B*C - 12*A*C^2 - B*C^2 + 2*C^3) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/2) * e123 + (A) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e012 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (5*A/4 - B/2) * e123 + (A^2 + 3*A*B - 2*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (21*A/2 - 4*B) * e023 + (A^2 + 24*A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e012 + (A^2 + 3*A*B - B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (C) = 0 := by linear_combination (-7*A/10 + 3*B/10) * e023 + (7*A/10 - 3*B/10) * e123 + (-2*A*C/5 - 3*B*C/5) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e013 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (7*A^2/2 - 5*A*B/4 - 2*A*C + 3*B*C/4) * e012 + (-4*A^2 + 3*A*B/2 + 2*A*C - 3*B*C/4) * e013 + (A^3 - 5*A^2*B + 3*A*B^2 - A*C^2 - 3*B^2*C/2 + 3*B*C^2/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (A^2 + 3*A*B - B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (C) = 0 := by linear_combination (-7*A/10 + 3*B/10) * e013 + (9*A/5 - 7*B/10) * e023 + (16*A*C/5 - 7*C^2/5) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e023 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e123 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e012 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A/4 + B/2) * e013 + (-4*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (21*A/2 - 4*B) * e013 + (A^2 + 24*A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-4*A^2 + 3*A*B/2 + 55*A*C/4 - 21*B*C/4) * e012 + (25*A^2/2 - 19*A*B/4 - 55*A*C/4 + 21*B*C/4) * e013 + (A^3 - 5*A^2*B + 25*A^2*C + 3*A*B^2 + 17*A*B*C - 21*A*C^2/2 - 21*B^2*C/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e023 + (9*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e023 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-27*A^2/8 + 11*A*B/8 + 39*A*C/8 - 15*B*C/8) * e012 + (99*A^2/8 - 19*A*B/4 - 39*A*C/8 + 15*B*C/8) * e013 + (-23*A^3/4 - A^2*B + 69*A^2*C/2 - 19*A*B^2/2 + 67*A*B*C/4 - 39*A*C^2/4 + 15*B^2*C/4 - 15*B*C^2/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e023 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (21*A/2 - 4*B) * e023 + (A^2 + 24*A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-65*A^2/2 + 25*A*B/2 + 34*A*C - 13*B*C) * e012 + (149*A^2/2 - 57*A*B/2 - 34*A*C + 13*B*C) * e013 + (A^3 - 62*A^2*B + 149*A^2*C - 32*A*B^2 + 141*A*B*C - 68*A*C^2 - 26*B*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (17*A^2/6 - A*B - 4*A*C/3 + B*C/2) * e012 + (-11*A^2/6 + 2*A*B/3 + 7*A*C/2 - 4*B*C/3) * e013 + (-19*A^3/3 + A^2*B/3 + 53*A^2*C/3 + 4*A*B^2/3 - 17*A*B*C/3 - 4*A*C^2/3 - 8*B^2*C/3 + 19*B*C^2/3 - 8*C^3/3) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exact Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl⟩))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-5*A^2 + 2*A*B + 13*A*C/2 - 5*B*C/2) * e012 + (47*A^2/2 - 9*A*B - 17*A*C + 13*B*C/2) * e013 + (A^3 - 7*A^2*B + 47*A^2*C - 18*A*B^2 + 45*A*B*C - 44*A*C^2 + 13*B^2*C - 31*B*C^2 + 13*C^3) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/2) * e123 + (A) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exact Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl⟩)))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (5*A/4 - B/2) * e123 + (A^2 + 3*A*B - 2*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (C) = 0 := by linear_combination (9*A/5 - 7*B/10) * e013 + (-7*A/10 + 3*B/10) * e023 + (16*A*C/5 - 7*C^2/5) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (3*A^2 - A*B - 3*A*C/2 + B*C/2) * e012 + (-4*A^2 + 3*A*B/2 + 4*A*C - 3*B*C/2) * e013 + (A^3 + 3*A^2*B - 8*A^2*C - 5*A*B*C + 14*A*C^2 + B*C^2 - 3*C^3) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (7*A^2/4 - 3*A*B/4 - A*C/2 + B*C/4) * e012 + (-9*A^2/4 + A*B + A*C/2 - B*C/4) * e013 + (-7*A^3/2 + A^2*B/2 + A^2*C) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-4*A^2 + 3*A*B/2 + 13*A*C/4 - 5*B*C/4) * e012 + (25*A^2/2 - 19*A*B/4 - 13*A*C/4 + 5*B*C/4) * e013 + (A^3 + 3*A^2*B + 25*A^2*C - 5*A*B*C/2 - 13*A*C^2/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (6*A^2 - 5*A*B/2 - 5*A*C/2 + B*C) * e012 + (-10*A^2 + 4*A*B + 5*A*C/2 - B*C) * e013 + (A^3 + 3*A^2*B - 20*A^2*C + 5*A*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * e123 + (A^2 + 3*A*B - B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-2*A^2 + 3*A*B/4 + 13*A*C/4 - 5*B*C/4) * e012 + (55*A^2/4 - 21*A*B/4 - 17*A*C/2 + 13*B*C/4) * e013 + (-3*A^3 - 15*A^2*B/2 + 42*A^2*C - 15*A*B^2/2 + 55*A*B*C/2 - 34*A*C^2 + 3*B^2*C/2 - 21*B*C^2/2 + 13*C^3/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (-A + C) = 0 := by linear_combination (-3*A/10 + B/5) * e012 + (7*A/10 - 3*B/10) * e013 + (9*A^2/5 - 3*A*B/5 - 2*A*C/5 - B^2/5 + 6*B*C/5 - 3*C^2/5) * hrel
    have hg : -A + C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * e123 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    have h : A ^ 1 * (-A^2 + 3*A*B - 3*B*C + C^2) = 0 := by linear_combination (-1/2) * e123 + (-A - B) * hrel
    have hg : -A^2 + 3*A*B - 3*B*C + C^2 = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    rcases mul_eq_zero.1 (show (C - A) * (C - 3 * B + A) = 0 by linear_combination hg) with h | h
    · exfalso; linarith
    · exact Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, h⟩)))
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-3*A^2/4 + A*B/4 + 2*A*C - 3*B*C/4) * e012 + (-A^2/2 + A*B/4 - 2*A*C + 3*B*C/4) * e013 + (-A^3 - A^2*B/2 - 7*A^2*C + 3*A*B^2/2 + A*B*C/2 + 4*A*C^2 - 3*B^2*C/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (17*A^2 - 13*A*B/2 - 21*A*C/2 + 4*B*C) * e012 + (-55*A^2/2 + 21*A*B/2 + 21*A*C/2 - 4*B*C) * e013 + (A^3 - 18*A^2*B - 5*A*B^2 - 13*A*B*C + 8*B^2*C) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-25*A^2/2 + 19*A*B/4 + 55*A*C/4 - 21*B*C/4) * e012 + (139*A^2/4 - 53*A*B/4 - 55*A*C/4 + 21*B*C/4) * e013 + (A^3 - 22*A^2*B + 139*A^2*C/2 - 15*A*B^2/2 + 51*A*B*C - 55*A*C^2/2 - 21*B^2*C/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A + B/4 - C/4) * e012 + (-5*A/4 + B/4 + C/4) * e013 + (-2*A^2 + A*B/2 + 3*A*C/2 + B*C/2 - C^2/2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-5*A^2 + 5*A*B/4 + 19*A*C/4 - 7*B*C/4) * e012 + (49*A^2/4 - 9*A*B/2 - 19*A*C/4 + 7*B*C/4) * e013 + (-9*A^3 + 59*A^2*C/2 + 5*A*B*C/2 - 9*A*C^2/2 - 7*B*C^2/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-5*A^2/2 + 5*A*B/4) * e012 + (49*A^2/4 - 19*A*B/4 - 9*A*C/2 + 7*B*C/4) * e013 + (-4*A^3 - 19*A^2*B/2 + 69*A^2*C/2 + 6*A*B*C - 14*A*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (5*A^2/2 - A*B/2 - 3*A*C/2 + B*C/2) * e012 + (-A^2 + 3*A*C/2 - B*C/2) * e013 + (-3*A^3 + 10*A^2*C - 2*A*B*C - 3*A*C^2 + B*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (10*A^2 - 4*A*B - 13*A*C/2 + 5*B*C/2) * e012 + (-23*A^2/2 + 9*A*B/2 + 13*A*C/2 - 5*B*C/2) * e013 + (A^3 - 8*A*B*C - 3*A*C^2 + 5*B*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (20*A^2 - 15*A*B/2) * e012 + (-113*A^2/2 + 43*A*B/2 + 38*A*C - 29*B*C/2) * e013 + (A^3 + 43*A^2*B - 113*A^2*C - 44*A*B*C + 116*A*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (63*A^2/38 - 18*A*B/19 - 12*A*C/19 + 11*B*C/38) * e012 + (-35*A^2/38 + 10*A*B/19) * e013 + (-51*A^3/19 + 20*A^2*B/19 + 70*A^2*C/19 - 36*A*B*C/19 - 35*A*C^2/19 + 11*B*C^2/19) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (59*A^2/4 - 23*A*B/4 - 47*A*C/4 + 9*B*C/2) * e012 + (-65*A^2/4 + 25*A*B/4) * e013 + (A^3 - 23*A*B*C/2 - 65*A*C^2/2 + 9*B*C^2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3
    exfalso
    have h : A ^ 3 * (-A/5 - B/5 + C) = 0 := by linear_combination (2*A/5 - B/10) * e123 + (-A^2/5 + A*C - B*C/5) * hrel
    have hg : -A/5 - B/5 + C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith

set_option maxHeartbeats 4000000 in
lemma pePair (A B C d0 d1 d2 d3 f0 f1 f2 f3 e : ℝ) (hA : 0 < A) (hAB : A < B) (hBC : B < C) (hrel : B ^ 2 - 3 * A * B + A ^ 2 = 0)
    (hr : (d0 = A ∧ d1 = B ∧ d2 = B ∧ d3 = A) ∨ (d0 = B ∧ d1 = C ∧ d2 = C ∧ d3 = B) ∨ (d0 = C ∧ d1 = A ∧ d2 = A ∧ d3 = C) ∨ (d0 = C ∧ d1 = B ∧ d2 = B ∧ d3 = C ∧ C - 3 * B + A = 0))
    (hs : (f0 = A ∧ f1 = B ∧ f2 = B ∧ f3 = A) ∨ (f0 = B ∧ f1 = C ∧ f2 = C ∧ f3 = B) ∨ (f0 = C ∧ f1 = A ∧ f2 = A ∧ f3 = C) ∨ (f0 = C ∧ f1 = B ∧ f2 = B ∧ f3 = C ∧ C - 3 * B + A = 0))
    (he : e = A ∨ e = B ∨ e = C)
    (c01 : (-2)*(A)^2*(e) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(f1) + 2*(A)*(d0)*(e) + 2*(A)*(f0)*(d1) + (-2)*(A)*(f0)*(f1) + 2*(A)*(f0)*(e) + 2*(A)*(d1)*(e) + 2*(A)*(f1)*(e) + (-2)*(A)*(e)^2 + (-2)*(d0)^2*(f1) + 2*(d0)*(f0)*(d1) + 2*(d0)*(f0)*(f1) + (-2)*(d0)*(f0)*(e) + 2*(d0)*(d1)*(f1) + (-2)*(d0)*(f1)^2 + 2*(d0)*(f1)*(e) + (-2)*(f0)^2*(d1) + (-2)*(f0)*(d1)^2 + 2*(f0)*(d1)*(f1) + 2*(f0)*(d1)*(e) + (-2)*(d1)*(f1)*(e) = 0)
    (c02 : (-2)*(B)^2*(e) + (-2)*(B)*(d0)*(d2) + 2*(B)*(d0)*(f2) + 2*(B)*(d0)*(e) + 2*(B)*(f0)*(d2) + (-2)*(B)*(f0)*(f2) + 2*(B)*(f0)*(e) + 2*(B)*(d2)*(e) + 2*(B)*(f2)*(e) + (-2)*(B)*(e)^2 + (-2)*(d0)^2*(f2) + 2*(d0)*(f0)*(d2) + 2*(d0)*(f0)*(f2) + (-2)*(d0)*(f0)*(e) + 2*(d0)*(d2)*(f2) + (-2)*(d0)*(f2)^2 + 2*(d0)*(f2)*(e) + (-2)*(f0)^2*(d2) + (-2)*(f0)*(d2)^2 + 2*(f0)*(d2)*(f2) + 2*(f0)*(d2)*(e) + (-2)*(d2)*(f2)*(e) = 0)
    (c03 : (-2)*(B)^2*(e) + (-2)*(B)*(d0)*(d3) + 2*(B)*(d0)*(f3) + 2*(B)*(d0)*(e) + 2*(B)*(f0)*(d3) + (-2)*(B)*(f0)*(f3) + 2*(B)*(f0)*(e) + 2*(B)*(d3)*(e) + 2*(B)*(f3)*(e) + (-2)*(B)*(e)^2 + (-2)*(d0)^2*(f3) + 2*(d0)*(f0)*(d3) + 2*(d0)*(f0)*(f3) + (-2)*(d0)*(f0)*(e) + 2*(d0)*(d3)*(f3) + (-2)*(d0)*(f3)^2 + 2*(d0)*(f3)*(e) + (-2)*(f0)^2*(d3) + (-2)*(f0)*(d3)^2 + 2*(f0)*(d3)*(f3) + 2*(f0)*(d3)*(e) + (-2)*(d3)*(f3)*(e) = 0)
    (c12 : (-2)*(A)^2*(e) + (-2)*(A)*(d1)*(d2) + 2*(A)*(d1)*(f2) + 2*(A)*(d1)*(e) + 2*(A)*(f1)*(d2) + (-2)*(A)*(f1)*(f2) + 2*(A)*(f1)*(e) + 2*(A)*(d2)*(e) + 2*(A)*(f2)*(e) + (-2)*(A)*(e)^2 + (-2)*(d1)^2*(f2) + 2*(d1)*(f1)*(d2) + 2*(d1)*(f1)*(f2) + (-2)*(d1)*(f1)*(e) + 2*(d1)*(d2)*(f2) + (-2)*(d1)*(f2)^2 + 2*(d1)*(f2)*(e) + (-2)*(f1)^2*(d2) + (-2)*(f1)*(d2)^2 + 2*(f1)*(d2)*(f2) + 2*(f1)*(d2)*(e) + (-2)*(d2)*(f2)*(e) = 0)
    (c13 : (-2)*(B)^2*(e) + (-2)*(B)*(d1)*(d3) + 2*(B)*(d1)*(f3) + 2*(B)*(d1)*(e) + 2*(B)*(f1)*(d3) + (-2)*(B)*(f1)*(f3) + 2*(B)*(f1)*(e) + 2*(B)*(d3)*(e) + 2*(B)*(f3)*(e) + (-2)*(B)*(e)^2 + (-2)*(d1)^2*(f3) + 2*(d1)*(f1)*(d3) + 2*(d1)*(f1)*(f3) + (-2)*(d1)*(f1)*(e) + 2*(d1)*(d3)*(f3) + (-2)*(d1)*(f3)^2 + 2*(d1)*(f3)*(e) + (-2)*(f1)^2*(d3) + (-2)*(f1)*(d3)^2 + 2*(f1)*(d3)*(f3) + 2*(f1)*(d3)*(e) + (-2)*(d3)*(f3)*(e) = 0)
    (c23 : (-2)*(A)^2*(e) + (-2)*(A)*(d2)*(d3) + 2*(A)*(d2)*(f3) + 2*(A)*(d2)*(e) + 2*(A)*(f2)*(d3) + (-2)*(A)*(f2)*(f3) + 2*(A)*(f2)*(e) + 2*(A)*(d3)*(e) + 2*(A)*(f3)*(e) + (-2)*(A)*(e)^2 + (-2)*(d2)^2*(f3) + 2*(d2)*(f2)*(d3) + 2*(d2)*(f2)*(f3) + (-2)*(d2)*(f2)*(e) + 2*(d2)*(d3)*(f3) + (-2)*(d2)*(f3)^2 + 2*(d2)*(f3)*(e) + (-2)*(f2)^2*(d3) + (-2)*(f2)*(d3)^2 + 2*(f2)*(d3)*(f3) + 2*(f2)*(d3)*(e) + (-2)*(d3)*(f3)*(e) = 0)
    : False := by
  rcases hr with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3, g1⟩ <;>
    rcases hs with ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3, g2⟩ <;> rcases he with he | he | he
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * c23 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * c23 + (A^2 + 3*A*B - B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 * (C) = 0 := by linear_combination (-7*A/10 + 3*B/10) * c02 + (7*A/10 - 3*B/10) * c03 + (-2*A*C/5 - 3*B*C/5) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * c03 + (A^2 + 3*A*B - B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * c03 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-25*A^2/2 + 19*A*B/4 + 55*A*C/4 - 21*B*C/4) * c01 + (139*A^2/4 - 53*A*B/4 - 55*A*C/4 + 21*B*C/4) * c02 + (A^3 - 22*A^2*B + 139*A^2*C/2 - 15*A*B^2/2 + 51*A*B*C - 55*A*C^2/2 - 21*B^2*C/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * c12 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * c12 + (9*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A + B/4 - C/4) * c01 + (-5*A/4 + B/4 + C/4) * c02 + (-2*A^2 + A*B/2 + 3*A*C/2 + B*C/2 - C^2/2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A/4 + B/2) * c12 + (-4*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (21*A/2 - 4*B) * c12 + (A^2 + 24*A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (13*A^3 - 5*A^2*B - 8*A^2*C + 3*A*B*C) * g2 + (-4*A + 3*B/2) * c01 + (-12*A^2 - 5*A*C + 3*B*C) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * c03 + (A^2 + 3*A*B - B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * c03 + (A^2 + 11*A*B - 3*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 5 = 0 := by linear_combination (-25*A^2/2 + 19*A*B/4 + 55*A*C/4 - 21*B*C/4) * c01 + (139*A^2/4 - 53*A*B/4 - 55*A*C/4 + 21*B*C/4) * c02 + (A^3 - 22*A^2*B + 139*A^2*C/2 - 15*A*B^2/2 + 51*A*B*C - 55*A*C^2/2 - 21*B^2*C/2) * hrel
    exact (pow_pos hA 5).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (21*A/2 - 4*B) * c03 + (A^2 + 24*A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (21*A/4 - 2*B) * c03 + (A^2 + 3*A*B + 8*B^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 * (C) = 0 := by linear_combination (-3*A^2/2 + A*B/2 + 29*A*C/10 - 11*B*C/10) * c01 + (33*A^2/10 - 6*A*B/5 - 29*A*C/10 + 11*B*C/10) * c02 + (-2*A^2*C + A*B*C + 44*A*C^2/5 - 11*B*C^2/5 - 11*C^3/5) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 6 = 0 := by linear_combination (-3*A^3/2 + A^2*B/2 - 97*A^2*C/33 + 34*A*B*C/33 + 42*A*C^2/11 - 47*B*C^2/33) * c01 + (97*A^3/33 - 34*A^2*B/33 + 91*A^2*C/22 - 50*A*B*C/33 - 42*A*C^2/11 + 47*B*C^2/33) * c02 + (-2*A^4 + A^3*B + 434*A^2*C^2/33 - 194*A*B*C^2/33 - 26*A*C^3/33 + 94*B*C^3/33 - 94*C^4/33) * hrel
    exact (pow_pos hA 6).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 6 = 0 := by linear_combination (167*A^3/33 - 62*A^2*B/33 + 205*A^2*C/22 - 233*A*B*C/66 - 425*A*C^2/33 + 54*B*C^2/11) * c01 + (-4*A^3 + 3*A^2*B/2 - 439*A^2*C/33 + 167*A*B*C/33 + 425*A*C^2/33 - 54*B*C^2/11) * c02 + (A^4 - 5*A^3*B + 334*A^3*C/33 + 3*A^2*B^2 - 668*A^2*B*C/33 + 211*A^2*C^2/33 + 334*A*B^2*C/33 + 293*A*B*C^2/33 - 354*A*C^3/11 - 108*B^2*C^2/11 + 108*B*C^3/11 + 108*C^4/11) * hrel
    exact (pow_pos hA 6).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 6 = 0 := by linear_combination (103*A^3/16 - 81*A^2*B/32 + 19*A^2*C/8 - 31*A*B*C/32 - 169*A*C^2/32 + 65*B*C^2/32) * c01 + (-129*A^3/32 + 53*A^2*B/32 - 71*A^2*C/8 + 109*A*B*C/32 + 169*A*C^2/32 - 65*B*C^2/32) * c02 + (A^4 - 81*A^3*B/16 + 103*A^3*C/8 + 11*A^2*B*C/8 - 21*A^2*C^2 + 87*A*B*C^2/8 - 61*A*C^3/4 - 65*B*C^3/16 + 65*C^4/8) * hrel
    exact (pow_pos hA 6).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A^3/2 - 5*A^2*B/8 + 13*A^2*C/4 - 5*A*B*C/4 - 21*A*C^2/8 + B*C^2) * g2 + (-21*A/32 + B/4) * c01 + (-25*A^2/8 - 5*A*B/8 - 17*A*C/8 + B^2 - B*C + 2*C^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A^3 - 6*A^2*B/5 + 102*A^2*C/5 - 39*A*B*C/5 - 22*A*C^2 + 42*B*C^2/5) * g2 + (-11*A/2 + 21*B/10) * c01 + (-2*A^2 - 34*A*B/5 - 117*A*C/5 + 21*B^2/5 + 63*C^2/5) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-42*A^3 + 16*A^2*B + 267*A^2*C - 102*A*B*C - 144*A*C^2 + 55*B*C^2) * g2 + (-72*A + 55*B/2) * c01 + (43*A^2 - 13*A*B - 369*A*C + 110*B^2 - 165*B*C + 165*C^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * c12 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * c12 + (9*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (A + B/4 - C/4) * c01 + (-5*A/4 + B/4 + C/4) * c02 + (-2*A^2 + A*B/2 + 3*A*C/2 + B*C/2 - C^2/2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 6 = 0 := by linear_combination (-3*A^3/2 + A^2*B/2 - 97*A^2*C/33 + 34*A*B*C/33 + 42*A*C^2/11 - 47*B*C^2/33) * c01 + (97*A^3/33 - 34*A^2*B/33 + 91*A^2*C/22 - 50*A*B*C/33 - 42*A*C^2/11 + 47*B*C^2/33) * c02 + (-2*A^4 + A^3*B + 434*A^2*C^2/33 - 194*A*B*C^2/33 - 26*A*C^3/33 + 94*B*C^3/33 - 94*C^4/33) * hrel
    exact (pow_pos hA 6).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 6 = 0 := by linear_combination (167*A^3/33 - 62*A^2*B/33 + 205*A^2*C/22 - 233*A*B*C/66 - 425*A*C^2/33 + 54*B*C^2/11) * c01 + (-4*A^3 + 3*A^2*B/2 - 439*A^2*C/33 + 167*A*B*C/33 + 425*A*C^2/33 - 54*B*C^2/11) * c02 + (A^4 - 5*A^3*B + 334*A^3*C/33 + 3*A^2*B^2 - 668*A^2*B*C/33 + 211*A^2*C^2/33 + 334*A*B^2*C/33 + 293*A*B*C^2/33 - 354*A*C^3/11 - 108*B^2*C^2/11 + 108*B*C^3/11 + 108*C^4/11) * hrel
    exact (pow_pos hA 6).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 6 = 0 := by linear_combination (103*A^3/16 - 81*A^2*B/32 + 19*A^2*C/8 - 31*A*B*C/32 - 169*A*C^2/32 + 65*B*C^2/32) * c01 + (-129*A^3/32 + 53*A^2*B/32 - 71*A^2*C/8 + 109*A*B*C/32 + 169*A*C^2/32 - 65*B*C^2/32) * c02 + (A^4 - 81*A^3*B/16 + 103*A^3*C/8 + 11*A^2*B*C/8 - 21*A^2*C^2 + 87*A*B*C^2/8 - 61*A*C^3/4 - 65*B*C^3/16 + 65*C^4/8) * hrel
    exact (pow_pos hA 6).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/4) * c12
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 3 = 0 := by linear_combination (1/2) * c12 + (A) * hrel
    exact (pow_pos hA 3).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 * (C) = 0 := by linear_combination (6*A^2/5 - 3*A*B/10 - 2*A*C/5 + B*C/10) * c01 + (-3*A^2/2 + A*B/2 + 2*A*C/5 - B*C/10) * c02 + (-2*A^2*C + A*B*C - 2*A*C^2/5 - B*C^2/5 + C^3/5) * hrel
    have hg : C = 0 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hA.ne')
    linarith
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * c12 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * c12 + (9*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-8*A^3 + 3*A^2*B + 322*A^2*C - 123*A*B*C - 144*A*C^2 + 55*B*C^2) * g2 + (-72*A + 55*B/2) * c01 + (9*A^2 - 458*A*C + 55*B*C + 110*C^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A/4 + B/2) * c12 + (-4*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (21*A/2 - 4*B) * c12 + (A^2 + 24*A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (13*A^3 - 5*A^2*B - 8*A^2*C + 3*A*B*C) * g1 + (-4*A + 3*B/2) * c01 + (-12*A^2 - 5*A*C + 3*B*C) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A^3/2 - 5*A^2*B/8 + 13*A^2*C/4 - 5*A*B*C/4 - 21*A*C^2/8 + B*C^2) * g1 + (-21*A/32 + B/4) * c01 + (-25*A^2/8 - 5*A*B/8 - 17*A*C/8 + B^2 - B*C + 2*C^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A^3 - 6*A^2*B/5 + 102*A^2*C/5 - 39*A*B*C/5 - 22*A*C^2 + 42*B*C^2/5) * g1 + (-11*A/2 + 21*B/10) * c01 + (-2*A^2 - 34*A*B/5 - 117*A*C/5 + 21*B^2/5 + 63*C^2/5) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-42*A^3 + 16*A^2*B + 267*A^2*C - 102*A*B*C - 144*A*C^2 + 55*B*C^2) * g1 + (-72*A + 55*B/2) * c01 + (43*A^2 - 13*A*B - 369*A*C + 110*B^2 - 165*B*C + 165*C^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (3*A/2 - B/2) * c12 + (4*A^2 - A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (4*A - 3*B/2) * c12 + (9*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-8*A^3 + 3*A^2*B + 322*A^2*C - 123*A*B*C - 144*A*C^2 + 55*B*C^2) * g1 + (-72*A + 55*B/2) * c01 + (9*A^2 - 458*A*C + 55*B*C + 110*C^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-5*A/4 + B/2) * c12 + (-4*A^2) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (21*A/2 - 4*B) * c12 + (A^2 + 24*A*B) * hrel
    exact (pow_pos hA 4).ne' h
  · subst d0 d1 d2 d3 f0 f1 f2 f3 e
    exfalso
    have h : A ^ 4 = 0 := by linear_combination (-8*A^3 + 3*A^2*B + 89*A^2*C - 34*A*B*C - 55*A*C^2 + 21*B*C^2) * g2 + (-55*A/2 + 21*B/2) * c01 + (9*A^2 - 136*A*C + 21*B*C + 21*C^2) * hrel
    exact (pow_pos hA 4).ne' h

end Erdos132SqPent

open Erdos132SqPent in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro S a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hb h01 h02 h03 h12 h13 h23 hPR t12 t13 t23 hS hcnt
    have hA : 0 < a ^ 2 := pow_pos ha 2
    have hAB : a ^ 2 < b ^ 2 := by nlinarith
    have hBC : b ^ 2 < c ^ 2 := by nlinarith
    have s01 : dist p0 p1 ^ 2 = a ^ 2 := by rw [h01]
    have s02 : dist p0 p2 ^ 2 = b ^ 2 := by rw [h02]
    have s03 : dist p0 p3 ^ 2 = a ^ 2 := by rw [h03]
    have s12 : dist p1 p2 ^ 2 = a ^ 2 := by rw [h12]
    have s13 : dist p1 p3 ^ 2 = b ^ 2 := by rw [h13]
    have s23 : dist p2 p3 ^ 2 = a ^ 2 := by rw [h23]
    have L1 := sqLeaf (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r1 ^ 2) (dist p1 r1 ^ 2) (dist p2 r1 ^ 2) (dist p3 r1 ^ 2) hA hAB hBC hb
      (sqr (hPR p0 (by simp) r1 (by simp))) (sqr (hPR p1 (by simp) r1 (by simp))) (sqr (hPR p2 (by simp) r1 (by simp))) (sqr (hPR p3 (by simp) r1 (by simp)))
      (cm_of s01 s02 rfl s12 rfl rfl) (cm_of s01 s03 rfl s13 rfl rfl) (cm_of s02 s03 rfl s23 rfl rfl) (cm_of s12 s13 rfl s23 rfl rfl)
    have L2 := sqLeaf (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r2 ^ 2) (dist p1 r2 ^ 2) (dist p2 r2 ^ 2) (dist p3 r2 ^ 2) hA hAB hBC hb
      (sqr (hPR p0 (by simp) r2 (by simp))) (sqr (hPR p1 (by simp) r2 (by simp))) (sqr (hPR p2 (by simp) r2 (by simp))) (sqr (hPR p3 (by simp) r2 (by simp)))
      (cm_of s01 s02 rfl s12 rfl rfl) (cm_of s01 s03 rfl s13 rfl rfl) (cm_of s02 s03 rfl s23 rfl rfl) (cm_of s12 s13 rfl s23 rfl rfl)
    have L3 := sqLeaf (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r3 ^ 2) (dist p1 r3 ^ 2) (dist p2 r3 ^ 2) (dist p3 r3 ^ 2) hA hAB hBC hb
      (sqr (hPR p0 (by simp) r3 (by simp))) (sqr (hPR p1 (by simp) r3 (by simp))) (sqr (hPR p2 (by simp) r3 (by simp))) (sqr (hPR p3 (by simp) r3 (by simp)))
      (cm_of s01 s02 rfl s12 rfl rfl) (cm_of s01 s03 rfl s13 rfl rfl) (cm_of s02 s03 rfl s23 rfl rfl) (cm_of s12 s13 rfl s23 rfl rfl)
    have P12 := sqPair (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r1 ^ 2) (dist p1 r1 ^ 2) (dist p2 r1 ^ 2) (dist p3 r1 ^ 2)
      (dist p0 r2 ^ 2) (dist p1 r2 ^ 2) (dist p2 r2 ^ 2) (dist p3 r2 ^ 2) (dist r1 r2 ^ 2) hA hAB hBC hb L1 L2 (sqr t12)
      (cm_of s01 rfl rfl rfl rfl rfl) (cm_of s02 rfl rfl rfl rfl rfl) (cm_of s03 rfl rfl rfl rfl rfl) (cm_of s12 rfl rfl rfl rfl rfl) (cm_of s13 rfl rfl rfl rfl rfl) (cm_of s23 rfl rfl rfl rfl rfl)
    have P13 := sqPair (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r1 ^ 2) (dist p1 r1 ^ 2) (dist p2 r1 ^ 2) (dist p3 r1 ^ 2)
      (dist p0 r3 ^ 2) (dist p1 r3 ^ 2) (dist p2 r3 ^ 2) (dist p3 r3 ^ 2) (dist r1 r3 ^ 2) hA hAB hBC hb L1 L3 (sqr t13)
      (cm_of s01 rfl rfl rfl rfl rfl) (cm_of s02 rfl rfl rfl rfl rfl) (cm_of s03 rfl rfl rfl rfl rfl) (cm_of s12 rfl rfl rfl rfl rfl) (cm_of s13 rfl rfl rfl rfl rfl) (cm_of s23 rfl rfl rfl rfl rfl)
    have P23 := sqPair (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r2 ^ 2) (dist p1 r2 ^ 2) (dist p2 r2 ^ 2) (dist p3 r2 ^ 2)
      (dist p0 r3 ^ 2) (dist p1 r3 ^ 2) (dist p2 r3 ^ 2) (dist p3 r3 ^ 2) (dist r2 r3 ^ 2) hA hAB hBC hb L2 L3 (sqr t23)
      (cm_of s01 rfl rfl rfl rfl rfl) (cm_of s02 rfl rfl rfl rfl rfl) (cm_of s03 rfl rfl rfl rfl rfl) (cm_of s12 rfl rfl rfl rfl rfl) (cm_of s13 rfl rfl rfl rfl rfl) (cm_of s23 rfl rfl rfl rfl rfl)
    rcases P12 with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases P13 with ⟨v1, v3⟩ | ⟨v1, v3⟩ <;> rcases P23 with ⟨w2, w3⟩ | ⟨w2, w3⟩
    · exact sqDj _ _ _ _ _ _ _ hA hAB hBC w2 u2
    · exact sqDj _ _ _ _ _ _ _ hA hAB hBC w3 v3
    · exact sqDj _ _ _ _ _ _ _ hA hAB hBC u1 v1
    · exact sqDj _ _ _ _ _ _ _ hA hAB hBC u1 v1
    · exact sqDj _ _ _ _ _ _ _ hA hAB hBC v1 u1
    · exact sqDj _ _ _ _ _ _ _ hA hAB hBC v1 u1
    · exact sqDj _ _ _ _ _ _ _ hA hAB hBC v3 w3
    · exact sqDj _ _ _ _ _ _ _ hA hAB hBC u2 w2
  · intro S a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hb h01 h02 h03 h12 h13 h23 hPR t12 t13 t23 hS hcnt
    have hA : 0 < a ^ 2 := pow_pos ha 2
    have hAB : a ^ 2 < b ^ 2 := by nlinarith
    have hBC : b ^ 2 < c ^ 2 := by nlinarith
    have s01 : dist p0 p1 ^ 2 = a ^ 2 := by rw [h01]
    have s02 : dist p0 p2 ^ 2 = b ^ 2 := by rw [h02]
    have s03 : dist p0 p3 ^ 2 = b ^ 2 := by rw [h03]
    have s12 : dist p1 p2 ^ 2 = a ^ 2 := by rw [h12]
    have s13 : dist p1 p3 ^ 2 = b ^ 2 := by rw [h13]
    have s23 : dist p2 p3 ^ 2 = a ^ 2 := by rw [h23]
    have L1 := peLeaf (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r1 ^ 2) (dist p1 r1 ^ 2) (dist p2 r1 ^ 2) (dist p3 r1 ^ 2) hA hAB hBC hb
      (sqr (hPR p0 (by simp) r1 (by simp))) (sqr (hPR p1 (by simp) r1 (by simp))) (sqr (hPR p2 (by simp) r1 (by simp))) (sqr (hPR p3 (by simp) r1 (by simp)))
      (cm_of s01 s02 rfl s12 rfl rfl) (cm_of s01 s03 rfl s13 rfl rfl) (cm_of s02 s03 rfl s23 rfl rfl) (cm_of s12 s13 rfl s23 rfl rfl)
    have L2 := peLeaf (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r2 ^ 2) (dist p1 r2 ^ 2) (dist p2 r2 ^ 2) (dist p3 r2 ^ 2) hA hAB hBC hb
      (sqr (hPR p0 (by simp) r2 (by simp))) (sqr (hPR p1 (by simp) r2 (by simp))) (sqr (hPR p2 (by simp) r2 (by simp))) (sqr (hPR p3 (by simp) r2 (by simp)))
      (cm_of s01 s02 rfl s12 rfl rfl) (cm_of s01 s03 rfl s13 rfl rfl) (cm_of s02 s03 rfl s23 rfl rfl) (cm_of s12 s13 rfl s23 rfl rfl)
    exact pePair (a ^ 2) (b ^ 2) (c ^ 2) (dist p0 r1 ^ 2) (dist p1 r1 ^ 2) (dist p2 r1 ^ 2) (dist p3 r1 ^ 2)
      (dist p0 r2 ^ 2) (dist p1 r2 ^ 2) (dist p2 r2 ^ 2) (dist p3 r2 ^ 2) (dist r1 r2 ^ 2) hA hAB hBC hb L1 L2 (sqr t12)
      (cm_of s01 rfl rfl rfl rfl rfl) (cm_of s02 rfl rfl rfl rfl rfl) (cm_of s03 rfl rfl rfl rfl rfl) (cm_of s12 rfl rfl rfl rfl rfl) (cm_of s13 rfl rfl rfl rfl rfl) (cm_of s23 rfl rfl rfl rfl rfl)
