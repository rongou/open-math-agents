import OMAStatements.S_oeis_a049608
import Mathlib

-- Credit: @hermitokatt (Lean proof with Claude Code)

/-!
Proof of R. J. Mathar's recurrence for A049608 (`a(n) = T(n, n+2)`, A049600).

With `F m j = C(m+3+j, j) C(m, j)`, `a(m+1) = Σ_j F m j` (the terms vanish for `j > m`).
Zeilberger's algorithm gives, with `N = m + 1`,
`N(N+3)(2N+5) F(m, j) - 12(N+1)(N+2)(N+3) F(m+1, j) + (N+1)(N+4)(2N+3) F(m+2, j) = G(j+1) - G(j)`,
`G(j) = -2(N+2)(2N+3)(2N+5) / ((N+1)(N+3)) · j^2 C(N+2+j, j) C(N+1, j)`.
This is checked for each `j ≤ m + 2` as a rational identity, after writing all binomials through
`C(m+3+j, j)` and `C(m+2, j)` (Pascal-type ratio identities from Mathlib). Summing over `j`,
`G` vanishes at both ends, which is the recurrence for `n = m + 3`; `n = 2` is checked directly.
-/

namespace OMA.A049608Proof

open OMA.S_oeis_a049608

/-- The summand of `a (m+1)`: `F m j = C(m+3+j, j) C(m, j)`. -/
def F (m j : ℕ) : ℚ := ((m + 3 + j).choose j : ℚ) * (m.choose j : ℚ)

/-- Zeilberger's certificate (with `N = m + 1`). -/
def G (m j : ℕ) : ℚ := (-2*((m:ℚ)+3)*(2*(m:ℚ)+5)*(2*(m:ℚ)+7)/(((m:ℚ)+4)*((m:ℚ)+2))) * (j : ℚ) ^ 2 * ((m + 3 + j).choose j : ℚ) * ((m + 2).choose j : ℚ)

theorem F_zero (m j : ℕ) (h : m < j) : F m j = 0 := by
  unfold F
  rw [Nat.choose_eq_zero_of_lt h]
  simp

/-- The telescoping identity, for `j ≤ m + 2`. -/
theorem tele (m j : ℕ) (hj : j ≤ m + 2) :
    ((m:ℚ)+1)*((m:ℚ)+4)*(2*(m:ℚ)+7) * F m j + (-12*((m:ℚ)+2)*((m:ℚ)+3)*((m:ℚ)+4)) * F (m + 1) j + ((m:ℚ)+2)*((m:ℚ)+5)*(2*(m:ℚ)+5) * F (m + 2) j = G m (j + 1) - G m j := by
  have hX := Nat.choose_mul_succ_eq (m + 3 + j) j
  have hP := Nat.choose_mul_succ_eq (m + 4 + j) j
  have hQ := Nat.choose_mul_succ_eq (m + 1) j
  have hR := Nat.choose_mul_succ_eq m j
  have hS1 := Nat.add_one_mul_choose_eq (m + 3 + j) j
  have hY1 := Nat.choose_succ_right_eq (m + 2) j
  rw [show m + 3 + j + 1 = m + 4 + j by ring, show m + 4 + j - j = m + 4 by omega] at hX
  rw [show m + 4 + j + 1 = m + 5 + j by ring, show m + 5 + j - j = m + 5 by omega] at hP
  rw [show m + 1 + 1 = m + 2 by ring] at hQ
  rw [show m + 3 + j + 1 = m + 4 + j by ring] at hS1
  have eX : ((m + 4 + j).choose j : ℚ) = ((m + 3 + j).choose j : ℚ) * ((m : ℚ) + 4 + j) / ((m : ℚ) + 4) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast hX.symm
  have eP : ((m + 5 + j).choose j : ℚ) = ((m + 4 + j).choose j : ℚ) * ((m : ℚ) + 5 + j) / ((m : ℚ) + 5) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast hP.symm
  have eQ : ((m + 1).choose j : ℚ) = ((m + 2).choose j : ℚ) * ((m : ℚ) + 2 - j) / ((m : ℚ) + 2) := by
    rw [eq_div_iff (by positivity)]
    have := congrArg (Nat.cast : ℕ → ℚ) hQ
    push_cast [Nat.cast_sub hj] at this
    linear_combination this
  have eR : (m.choose j : ℚ) = ((m + 1).choose j : ℚ) * ((m : ℚ) + 1 - j) / ((m : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    rcases Nat.lt_or_ge (m + 1) j with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : m < j)]
      simp
    · have := congrArg (Nat.cast : ℕ → ℚ) hR
      push_cast [Nat.cast_sub h] at this
      linear_combination this
  have eS1 : ((m + 4 + j).choose (j + 1) : ℚ) = ((m : ℚ) + 4 + j) * ((m + 3 + j).choose j : ℚ) / ((j : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast hS1.symm
  have eY1 : ((m + 2).choose (j + 1) : ℚ) = ((m + 2).choose j : ℚ) * ((m : ℚ) + 2 - j) / ((j : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    have := congrArg (Nat.cast : ℕ → ℚ) hY1
    push_cast [Nat.cast_sub hj] at this
    linear_combination this
  unfold F G
  rw [show m + 1 + 3 + j = m + 4 + j by ring, show m + 2 + 3 + j = m + 5 + j by ring,
    show m + 3 + (j + 1) = m + 4 + j by ring]
  rw [eR, eQ, eP, eX, eS1, eY1]
  push_cast
  have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have h3 : ((m : ℚ) + 4) ≠ 0 := by positivity
  have h4 : ((m : ℚ) + 5) ≠ 0 := by positivity
  have h5 : ((j : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem a_eq (m : ℕ) : (a (m + 1) : ℚ) = ∑ j ∈ Finset.range (m + 1), F m j := by
  unfold a T
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold F
  first
    | rfl
    | rw [show m + 1 + 2 + j = m + 3 + j by ring, Nat.add_sub_cancel]

theorem sum_ext (m d : ℕ) :
    ∑ j ∈ Finset.range (m + 1 + d), F m j = ∑ j ∈ Finset.range (m + 1), F m j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, Finset.sum_range_succ, ih, F_zero m (m + 1 + d) (by omega), add_zero]

theorem a0 (m : ℕ) : (a (m + 1) : ℚ) = ∑ j ∈ Finset.range (m + 3), F m j := by
  rw [a_eq, ← sum_ext m 2]

theorem a1 (m : ℕ) : (a (m + 2) : ℚ) = ∑ j ∈ Finset.range (m + 3), F (m + 1) j := by
  have h := a_eq (m + 1)
  rw [show m + 2 = m + 1 + 1 by ring, h, ← sum_ext (m + 1) 1]

theorem a2 (m : ℕ) : (a (m + 3) : ℚ) = ∑ j ∈ Finset.range (m + 3), F (m + 2) j := by
  have h := a_eq (m + 2)
  rw [show m + 3 = m + 2 + 1 by ring]
  exact h

/-- The recurrence at `N = m + 1`, summed. -/
theorem sumZ (m : ℕ) :
    ((m:ℚ)+1)*((m:ℚ)+4)*(2*(m:ℚ)+7) * (a (m + 1) : ℚ) + (-12*((m:ℚ)+2)*((m:ℚ)+3)*((m:ℚ)+4)) * (a (m + 2) : ℚ) + ((m:ℚ)+2)*((m:ℚ)+5)*(2*(m:ℚ)+5) * (a (m + 3) : ℚ) = 0 := by
  rw [a0, a1, a2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun j hj => tele m j (by rw [Finset.mem_range] at hj; omega)),
    Finset.sum_range_sub]
  unfold G
  rw [Nat.choose_eq_zero_of_lt (show m + 2 < m + 3 by omega)]
  simp

end OMA.A049608Proof

open OMA.S_oeis_a049608 OMA.A049608Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a049608.main := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : n = 2 := by omega
    decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    have key := sumZ m
    rw [← Int.cast_inj (α := ℚ)]
    push_cast
    linear_combination key
