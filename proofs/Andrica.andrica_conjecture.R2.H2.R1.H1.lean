import OMAReductions.R_Andrica_andrica_conjecture_R2_H2_R1

/-!
The natural-number quadratic gap bound implies the square-root gap bound.

The same argument appears in @joaonevess's earlier proof.
https://github.com/lefttosolve2/open-math-agents/pull/134597
-/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R2_H2_R1.H1 := by
  intro bound n hn
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n + 1)
  let g := q - p - 1
  change Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hq : (q : ℝ) = (p : ℝ) + (g : ℝ) + 1 := by
    have h : q = p + g + 1 := by dsimp [g]; omega
    exact_mod_cast h
  have hgNat : g ^ 2 < 4 * p := bound n hn
  have hg : (g : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast hgNat
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsq := Real.sq_sqrt hp
  have hgap : (g : ℝ) < 2 * Real.sqrt (p : ℝ) := by
    apply (sq_lt_sq₀ (Nat.cast_nonneg g) (by positivity)).mp
    nlinarith only [hg, hsq]
  have hsqrt : Real.sqrt (q : ℝ) < Real.sqrt (p : ℝ) + 1 := by
    apply (Real.sqrt_lt (Nat.cast_nonneg q) (by positivity)).mpr
    nlinarith only [hq, hgap, hsq]
  linarith only [hsqrt]

