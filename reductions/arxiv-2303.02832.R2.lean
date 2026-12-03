import OMAStatements.S_arxiv_2303_02832
import Mathlib

/-!
For successive orders the increments obey
`Δ h_{j+1}(n) = Δ h_j(n) / h_j(n)`.
A logarithm telescopes the resulting right-endpoint sum to give
`h_{j+1}(n) < 1 + log (h_j(n))` for `n ≥ 2`.

Thus any integer value `z` at order `j ≥ 2` forces the first harmonic
number above the `(j-1)`-fold iterate of `x ↦ exp (x - 1)` at `z`.
The residual is split into the candidate `2` and larger integers.

Source: Ash, Ash, Ash and Plaza, *Iterated harmonic numbers*,
arXiv:2303.02832v2, Section 2 and Conjecture 3. The journal version
with McNew retains the conjecture and asks about order monotonicity in
Section 9 (doi:10.1080/07468342.2026.2621673).
-/

namespace OMA.R_arxiv_2303_02832_R2

open OMA.S_arxiv_2303_02832
open scoped BigOperators

private theorem prefix_succ (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n+1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n+1) := by
  have hs : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

private theorem prod_nonneg (j n : ℕ) : 0 ≤ P j n := by
  induction j generalizing n with
  | zero => simp [P]
  | succ j ih =>
    exact mul_nonneg (ih n) (Finset.sum_nonneg fun k _ =>
      div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg k) (ih k)))

private theorem prod_one (j : ℕ) : P j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [P, ih]

private theorem sum_ge_one (j n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℚ) * P j k) := by
  have hi : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,hn⟩
  have hsum := Finset.single_le_sum
    (f := fun k : ℕ => (1 : ℚ) / ((k : ℚ) * P j k))
    (fun k _ => div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg k) (prod_nonneg j k))) hi
  simpa [prod_one] using hsum

private theorem prod_pos (j n : ℕ) (hn : 1 ≤ n) : 0 < P j n := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    exact mul_pos ih (zero_lt_one.trans_le (sum_ge_one j n hn))

private theorem h_one (j : ℕ) : h j 1 = 1 := by
  simp [h,prod_one]

private theorem h_ge_one (j n : ℕ) (hn : 1 ≤ n) : 1 ≤ h j n :=
  sum_ge_one (j-1) n hn

private theorem h_arg_succ (j n : ℕ) :
    h j (n+1) = h j n + 1 / (((n+1 : ℕ) : ℚ) * P (j-1) (n+1)) := by
  exact prefix_succ _ n

private theorem h_arg_lt (j n : ℕ) : h j n < h j (n+1) := by
  rw [h_arg_succ]
  exact lt_add_of_pos_right _ (div_pos (by norm_num)
    (mul_pos (by positivity) (prod_pos _ _ (by omega))))

private theorem h_gt_one (j n : ℕ) (hn : 2 ≤ n) : 1 < h j n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (h_ge_one j m (by omega)).trans_lt (h_arg_lt j m)

private theorem step_ratio (d n : ℕ) :
    h (d+2) (n+1) = h (d+2) n +
      (h (d+1) (n+1) - h (d+1) n) / h (d+1) (n+1) := by
  have hp : P (d+1) (n+1) = P d (n+1) * h (d+1) (n+1) := by
    simp only [P,h,Nat.add_sub_cancel]
  rw [h_arg_succ (d+2) n, show d+2-1 = d+1 by omega, hp]
  have hval := h_arg_succ (d+1) n
  rw [Nat.add_sub_cancel] at hval
  have hh : h (d+1) (n+1) - h (d+1) n =
      1 / (((n+1 : ℕ) : ℚ)*P d (n+1)) := by linarith only [hval]
  rw [hh,div_div]
  ring

private theorem log_step (d n : ℕ) (hn : 1 ≤ n) :
    (h (d+2) n : ℝ) ≤ 1 + Real.log (h (d+1) n : ℝ) ∧
      (2 ≤ n → (h (d+2) n : ℝ) < 1 + Real.log (h (d+1) n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => simp [h_one]
  | succ m hm ih =>
    have hr' : (h (d+2) (m+1) : ℝ) = (h (d+2) m : ℝ) +
        ((h (d+1) (m+1) : ℝ) - (h (d+1) m : ℝ)) / (h (d+1) (m+1) : ℝ) := by
      exact_mod_cast (step_ratio d m)
    have hx : (0 : ℝ) < (h (d+1) m : ℝ) := by
      exact_mod_cast (zero_lt_one.trans_le (h_ge_one (d+1) m hm))
    have hxy : (h (d+1) m : ℝ) < (h (d+1) (m+1) : ℝ) := by
      exact_mod_cast (h_arg_lt (d+1) m)
    have hy := hx.trans hxy
    have hne : (h (d+1) m : ℝ) / (h (d+1) (m+1) : ℝ) ≠ 1 := by
      exact ne_of_lt ((div_lt_iff₀ hy).mpr (by simpa using hxy))
    have hl := Real.log_lt_sub_one_of_pos (div_pos hx hy) hne
    rw [Real.log_div hx.ne' hy.ne'] at hl
    have hs : (h (d+2) (m+1) : ℝ) < 1 + Real.log (h (d+1) (m+1) : ℝ) := by
      rw [hr',sub_div,div_self hy.ne']
      linarith only [ih.1,hl]
    exact ⟨hs.le,fun _ => hs⟩

end OMA.R_arxiv_2303_02832_R2

namespace OMA.R_arxiv_2303_02832_R2

open OMA.S_arxiv_2303_02832

private theorem lift_lt (d n : ℕ) (hn : 2 ≤ n) {z : ℝ}
    (hz : z ≤ (h (d+2) n : ℝ)) : Real.exp (z - 1) < (h (d+1) n : ℝ) := by
  have hs := (log_step d n (by omega)).2 hn
  have hp : 0 < (h (d+1) n : ℝ) := by
    exact_mod_cast (zero_lt_one.trans_le (h_ge_one (d+1) n (by omega)))
  calc
    Real.exp (z-1) < Real.exp (Real.log (h (d+1) n : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith only [hz,hs])
    _ = _ := Real.exp_log hp

private theorem base_threshold (d n : ℕ) (hn : 2 ≤ n) :
    ∀ z : ℝ, z < (h (d+1) n : ℝ) →
      (fun r : ℝ => Real.exp (r - 1))^[d] z < (h 1 n : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro z hz
    rw [Function.iterate_succ_apply]
    exact ih _ (lift_lt d n hn hz.le)

/-- An upper bound on h₁ by an exponential tower excludes integrality
of the iterated harmonic number at the corresponding depth. -/
theorem necessary_threshold (j n : ℕ) (hj : 2 ≤ j) (hn : 2 ≤ n) {z : ℝ}
    (hz : z ≤ (h j n : ℝ)) :
    (fun r : ℝ => Real.exp (r - 1))^[j-1] z < (h 1 n : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = d + 2 := ⟨j-2,by omega⟩
  rw [show d+2-1 = d+1 by omega, Function.iterate_succ_apply]
  exact base_threshold d n hn _ (lift_lt d n hn hz)

/-- At fixed `n ≥ 2`, increasing the positive order strictly decreases
the iterated harmonic number. -/
theorem depth_decreases (j n : ℕ) (hj : 1 ≤ j) (hn : 2 ≤ n) :
    h (j+1) n < h j n := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, j = d+1 := ⟨j-1,by omega⟩
  have hle := (log_step d n (by omega)).2 hn
  have hpos : (0 : ℝ) < (h (d+1) n : ℝ) := by
    exact_mod_cast (zero_lt_one.trans_le (h_ge_one (d+1) n (by omega)))
  have hs := Real.log_le_sub_one_of_pos hpos
  exact_mod_cast (show (h (d+2) n : ℝ) < (h (d+1) n : ℝ) by linarith only [hle,hs])

private theorem h1_eq_harmonic (n : ℕ) : h 1 n = harmonic n := by
  induction n with
  | zero => simp [h, harmonic_zero]
  | succ n ih =>
    simp [h_arg_succ, harmonic_succ, ih, P, one_div]

/-- The obstruction can also be stated directly as a lower bound on
the argument `n`, adding one exponential iteration. -/
theorem argument_threshold (j n : ℕ) (hj : 2 ≤ j) (hn : 2 ≤ n) {z : ℝ}
    (hz : z ≤ (h j n : ℝ)) :
    (fun r : ℝ => Real.exp (r - 1))^[j] z < (n : ℝ) := by
  have hh := necessary_threshold j n hj hn hz
  rw [h1_eq_harmonic] at hh
  have hl := harmonic_le_one_add_log n
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  conv_lhs => rw [show j = j-1+1 by omega, Function.iterate_succ_apply']
  calc
    Real.exp ((fun r : ℝ => Real.exp (r - 1))^[j-1] z - 1) <
        Real.exp (Real.log n) := Real.exp_lt_exp.mpr (by linarith only [hh,hl])
    _ = _ := Real.exp_log hp

/-- Exclude the integer two above the exponential threshold. -/
def H1 : Prop :=
  ∀ j n : ℕ, 2 ≤ j → 2 ≤ n →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] 2 < (h 1 n : ℝ) →
      h j n ≠ 2

/-- Exclude the larger integer candidates above their exponential thresholds. -/
def H2 : Prop :=
  ∀ j n : ℕ, 2 ≤ j → 2 ≤ n → ∀ z : ℤ, 3 ≤ z →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] (z : ℝ) < (h 1 n : ℝ) →
      h j n ≠ (z : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_02832.main := by
  intro h1 h2 j hj n hn ⟨z,hz⟩
  have hpos := h_gt_one j n hn
  rw [hz] at hpos
  have hz₂ : 2 ≤ z := by
    have hz₁ : 1 < z := by exact_mod_cast hpos
    omega
  have hreal : (z : ℝ) ≤ (h j n : ℝ) := by exact_mod_cast hz.ge
  have hbound := necessary_threshold j n hj hn hreal
  by_cases he : z = 2
  · subst z
    exact h1 j n hj hn (by simpa using hbound) (by simpa using hz)
  · exact h2 j n hj hn z (by omega) hbound hz

end OMA.R_arxiv_2303_02832_R2
