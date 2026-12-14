import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1

/-!
Reduction `DeterminantalConjecture.determinantal_conjecture.R1.H2.R2` of the Marcus-de Oliveira
determinantal conjecture (`R1.H2`).

Unconditionally proves:
1. Exact weight-sum normalization `∑ σ : Equiv.Perm n, w σ = 1`: using `Matrix.det_apply` and
   unitarity `U * U* = 1`, `∑ σ, sign(σ) * (∏ i, U i (σ i)) * det(U*) = det(U) * det(U*) = 1`,
   whose real part is `1`.
2. Equivalence of the target inequality `0 ≤ ∑ σ, w σ * (f (v s) - f (v σ))` with the convex
   expectation bound `∑ σ, w σ * f (v σ) ≤ f (v s)`.
3. Dimension lower bound `3 ≤ Fintype.card n` (from `3 ≤ T.card`).

Splits the remaining frontier by dimension `Fintype.card n`:
- `H1`: Minimal dimension `Fintype.card n = 3` (where `T = Finset.univ`).
- `H2`: Higher dimensions `4 ≤ Fintype.card n`.
-/

-- Reduction DeterminantalConjecture.determinantal_conjecture.R1.H2.R2 of step DeterminantalConjecture.determinantal_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R2

open scoped NNReal

private lemma sum_weights_eq_one {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) :
    ∑ σ : Equiv.Perm n,
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re = 1 := by
  have hsum_c :
      (∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det) = 1 := by
    rw [← Finset.sum_mul]
    have hdet :
        (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, U.val i (σ i)) =
          U.val.det := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      apply Finset.sum_congr rfl
      intro σ _
      simp [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
    rw [hdet, ← Matrix.det_mul]
    have hmul : U.val * star U.val = 1 := (Matrix.mem_unitaryGroup_iff.mp U.2)
    rw [hmul, Matrix.det_one]
  have hre : (∑ σ : Equiv.Perm n,
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re) =
      (∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re := by
    rw [Complex.re_sum]
  rw [hre, hsum_c, Complex.one_re]

private lemma target_of_weighted_le {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (g : Equiv.Perm n → ℝ) (c : ℝ)
    (hle : ∑ σ : Equiv.Perm n,
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re * g σ ≤ c) :
    0 ≤ ∑ σ : Equiv.Perm n,
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re * (c - g σ) := by
  have h1 := sum_weights_eq_one U
  have hsplit :
      (∑ σ : Equiv.Perm n,
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re * (c - g σ)) =
      (∑ σ : Equiv.Perm n,
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re) * c -
      (∑ σ : Equiv.Perm n,
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re * g σ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  rw [hsplit, h1, one_mul]
  linarith

/-- Minimal dimension `Fintype.card n = 3` (hence `T = Finset.univ`) in normalized form
`∑ σ, w σ * f (v σ) ≤ f (v s)`. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (a b : n → ℂ)
    (U : unitary (Matrix n n ℂ)) (k : n), Fintype.card n = 3 →
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let v (σ : Equiv.Perm n) : ℂ × ℂ :=
      let p := ∏ i ∈ Finset.univ.erase k, (a i + b (σ i))
      (p, b (σ k) * p)
    let block (IJ : Finset n × Finset n) (σ : Equiv.Perm n) : ℝ :=
      if ∀ i ∈ IJ.1, σ i ∈ IJ.2 then 1 else 0
    ∀ (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Equiv.Perm n), (∃ z : ℂ, f (0, z) ≠ 0) →
      (∀ σ, f (v σ) ≤ f (v s)) →
      (∀ g : (ℂ × ℂ) →ₗ[ℝ] ℝ,
        (∀ σ, f (v σ) = f (v s) → g (v σ) = g (v s)) →
        ∃ r : ℝ, ∀ σ, g (v σ) - g (v s) = r * (f (v σ) - f (v s))) →
      (∃ σ, w σ < 0 ∧ f (v σ) < f (v s)) →
      (fun σ => f (v s) - f (v σ)) ∉ Submodule.span ℝ≥0 (Set.range block) →
      ∑ σ, w σ * f (v σ) ≤ f (v s)

/-- Higher dimensions `4 ≤ Fintype.card n` in normalized form `∑ σ, w σ * f (v σ) ≤ f (v s)`. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (a b : n → ℂ)
    (U : unitary (Matrix n n ℂ)) (T : Finset n) (k : n),
    4 ≤ Fintype.card n → 3 ≤ T.card → k ∈ T →
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let v (σ : Equiv.Perm n) : ℂ × ℂ :=
      let p := ∏ i ∈ T.erase k, (a i + b (σ i))
      (p, b (σ k) * p)
    let block (IJ : Finset n × Finset n) (σ : Equiv.Perm n) : ℝ :=
      if ∀ i ∈ IJ.1, σ i ∈ IJ.2 then 1 else 0
    ∀ (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Equiv.Perm n), (∃ z : ℂ, f (0, z) ≠ 0) →
      (∀ σ, f (v σ) ≤ f (v s)) →
      (∀ g : (ℂ × ℂ) →ₗ[ℝ] ℝ,
        (∀ σ, f (v σ) = f (v s) → g (v σ) = g (v s)) →
        ∃ r : ℝ, ∀ σ, g (v σ) - g (v s) = r * (f (v σ) - f (v s))) →
      (∃ σ, w σ < 0 ∧ f (v σ) < f (v s)) →
      (fun σ => f (v s) - f (v σ)) ∉ Submodule.span ℝ≥0 (Set.range block) →
      ∑ σ, w σ * f (v σ) ≤ f (v s)

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R1.H2 := by
  intro h1 h2 n _ _ a b U T k hT3 hkT w v block f s hfz hmax hextr hneg hblock
  have hcard3 : 3 ≤ Fintype.card n := le_trans hT3 (Finset.card_le_univ T)
  apply target_of_weighted_le U
  by_cases h3 : Fintype.card n = 3
  · have hTuniv : T = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := Finset.card_le_univ T
      omega
    subst hTuniv
    exact h1 n a b U k h3 f s hfz hmax hextr hneg hblock
  · exact h2 n a b U T k (by omega) hT3 hkT f s hfz hmax hextr hneg hblock

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R2
