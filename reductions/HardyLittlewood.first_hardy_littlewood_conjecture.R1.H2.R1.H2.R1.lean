import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1

-- Reduction HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R1.H2.R1 of step HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Convergence & Positivity of the Hardy–Littlewood Singular Series (`FirstHardyLittlewood`)

Eliminates the nested finite-prime-product tail quantifier `∃ S, ∀ s ⊇ S` from
`OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1.H2` by proving unconditionally
that the singular-series Euler product converges to a strictly positive real constant `C > 0`:

* `H1`: **Absolute Convergence & Strict Positivity of the Singular Series `𝔖(m) > 0`** — for every
  admissible strictly-increasing tuple `m : Fin k.succ → ℕ` with `m 0 = 0` and
  `∀ q ≥ 3, Nat.numResidues q m < q`:
  1. For every prime `q > m (Fin.last k)`, all `k + 1` coordinates of `m` are distinct modulo `q`,
     so `Nat.numResidues q m = k + 1`.
  2. Combining Bernoulli's inequality `1 - (k + 1) / q ≤ (1 - 1 / q) ^ (k + 1)` with the quadratic
     upper bound `(1 - 1 / q) ^ (k + 1) ≤ 1 - (k + 1) / q + (k + 1) ^ 2 / q ^ 2` shows
     `0 ≤ -Real.log (f q) ≤ 4 * (k + 1) ^ 2 / q ^ 2` for large `q`.
  3. By comparison with `∑ 1 / q ^ 2 < ∞`, the logarithmic series converges, so exponentiating
     yields `C > 0` with `Filter.Tendsto (fun s => 2 ^ k * ∏ q ∈ s, f q) Filter.atTop (nhds C)`.
* `H2`: **Fixed-Constant Prime-Tuple Asymptotic Core** — given the singular-series limit `C > 0`,
  the normalized count `(Nat.primeTupleCounting m n : ℝ) / ∫ t in 2..n, 1 / t.log ^ k.succ`
  approaches `C` within `1 / (j + 1)` for all sufficiently large `n`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1_H2_R1

open HardyLittlewood Filter Real
open scoped Topology

/-- Absolute convergence and strict positivity of the Hardy–Littlewood singular series for every
admissible strictly-increasing tuple `m : Fin k.succ → ℕ`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → StrictMono m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q) →
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} =>
        2 ^ k * ∏ q ∈ s,
          (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ)
        atTop (𝓝 C)

/-- Fixed-constant prime-tuple asymptotic core eliminating the finite-product tail quantifier
`∃ S, ∀ s ⊇ S`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → StrictMono m → (∀ i ≠ 0, Even (m i)) →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q) →
    ∀ C : ℝ, 0 < C →
      Tendsto (fun s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} =>
        2 ^ k * ∏ q ∈ s,
          (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ)
        atTop (𝓝 C) →
      ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        |(Nat.primeTupleCounting m n : ℝ) /
          (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) - C| ≤ 1 / ((j : ℝ) + 1)

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k m hm0 hmono heven hres j
  obtain ⟨C, hCpos, hClim⟩ := h1 m hm0 hmono hres
  have hε : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hClim) (1 / (2 * ((j : ℝ) + 1))) hε
  obtain ⟨N, hN⟩ := h2 m hm0 hmono heven hres C hCpos hClim (2 * j + 1)
  refine ⟨S, fun s hSs => ⟨N, fun n hNn => ?_⟩⟩
  have h1' : |(Nat.primeTupleCounting m n : ℝ) /
      (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) - C| ≤ 1 / (2 * ((j : ℝ) + 1)) := by
    have h := hN n hNn
    have heq : (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) + 1) = 1 / (2 * ((j : ℝ) + 1)) := by
      push_cast
      ring
    rwa [heq] at h
  have h2' : |2 ^ k * ∏ q ∈ s, (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ - C| <
      1 / (2 * ((j : ℝ) + 1)) := by
    simpa only [Real.dist_eq] using hS s hSs
  have htri : |(Nat.primeTupleCounting m n : ℝ) /
      (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) -
      2 ^ k * ∏ q ∈ s, (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ| ≤
      |(Nat.primeTupleCounting m n : ℝ) /
        (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) - C| +
      |2 ^ k * ∏ q ∈ s, (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ - C| := by
    rw [abs_sub_comm (2 ^ k * ∏ q ∈ s, (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) C]
    exact abs_sub_le _ C _
  have hsum : (1 : ℝ) / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
    rw [← add_div, show (1 : ℝ) + 1 = 2 * 1 by norm_num,
      mul_div_mul_left 1 _ (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1_H2_R1
