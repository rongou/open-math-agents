import OMAStatements.S_mo_474231
import Mathlib

/-!
# Proof of MathOverflow 474231 (A real conjugate of a singular modulus)

## Attribution
The modular polynomial infrastructure (`Chudnovsky.j`, `Chudnovsky.orbitPoly`,
`Chudnovsky.exists_PhiZ_closed`, `Chudnovsky.diagPhiZ_natDegree_and_leadingCoeff`, and supporting
lemmas) is adapted from `LeanPool/lean-pool`
(https://github.com/LeanPool/lean-pool, commit `96955412ac2930de8a5250bc25bc1147a141f2dc`),
Copyright (c) 2026 Xuanji Li and Lean Pool contributors, licensed under the Apache License,
Version 2.0.
Files inlined: `LeanPool/Chudnovsky/{Basic, BernoulliValues, Periodicity}.lean` and
`LeanPool/Chudnovsky/SingularModuli/{JFunction, CosetOrbit, ModularPolynomialQ,
ModularPolynomialZ, Kronecker}.lean`.
Changes made for Lean v4.33.1 single-file compatibility:
- stripped `module`, `public import`, `@[expose] public section`, `public section`, and inner
  `noncomputable section` declarations;
- wrapped each inlined file in a `section ... end` block;
- the port uses `if_pos`, `if_neg` and `Finset.HasAntidiagonal.antidiagonal`, defines a private
  `Function.Periodic.cuspFunction_eq_of_ne_zero`, and passes `(algebraMap ℚ ℂ).injective` to
  `isIntegral_algebraMap_iff`;
- updated the inlined status notes that predate the donor's own later sections: both analytic
  gates of `Sk_eq_poly_j` are proved (`liouvilleBaseCase`, `poleReduction`, giving
  `Sk_eq_poly_j_closed`), and Kronecker's lemma is `diagPhiZ_natDegree_and_leadingCoeff`.

On top of this, this file proves:
1. Kronecker's congruence modulo every prime `p`:
   `Φ_p(X, Y) ≡ (X - Y^p)(X^p - Y) (mod p)` (`Chudnovsky.kronecker_congruence`).
2. Identification of `OMA.S_mo_474231.modularJ` with `Chudnovsky.j` via `E₄` Lambert series and
   `discriminant_eq_q_prod`.
3. Prime-only algebraicity of the principal singular modulus (`isAlgebraic_principal`), binary
   quadratic form reduction and CRT prime-chain connectivity (`finite_reduced_forms`,
   `coprime_rep`, `prime_chain_exists`), and (`minpoly_transport_prime`): for each negative
   discriminant `D ≡ 0 or 1 (mod 4)` there is a positive `M` divisible by `|D|` such that, for every
   prime `p ∤ M` and every `p`-linked pair `α, β ∈ JSet D`, if `α` is a root of the principal
   singular modulus's minimal polynomial over `ℚ`, then so is `β`.
-/

noncomputable section

private lemma Function.Periodic.cuspFunction_eq_of_ne_zero
    (h : ℝ) (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    Function.Periodic.cuspFunction h f z = f (Function.Periodic.invQParam h z) := by
  simp [Function.Periodic.cuspFunction, Function.update_of_ne hz]



-- ==================== Basic.lean ====================

section PortFile_0

/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
-/


/-!
# Basic definitions for the Chudnovsky formula project

Shared definitions for the formalization of Milla's proof of the Chudnovsky formula
(arXiv:1809.00533v6), targeting Mathlib's `proof_wanted chudnovskySum_eq_pi_inv`.

We define, on top of Mathlib's `UpperHalfPlane`, `PeriodPair`, `E₄`, `E₆` and `E2`:

* `Chudnovsky.Lτ` : the period pair `(1, τ)` for `τ : ℍ`, giving the lattice `ℤ + ℤτ`;
* `Chudnovsky.q` : the nome `q = exp (2πiτ)` (Mathlib's `Periodic.qParam 1`);
* `Chudnovsky.J` : Klein's `J`-invariant `E₄³ / (E₄³ - E₆²)`;
* `Chudnovsky.E₂star` : the non-holomorphic Eisenstein series `E₂*(τ) = E₂(τ) - 3/(π Im τ)`;
* `Chudnovsky.s₂` : Ramanujan's function `s₂ = (E₄/E₆)·E₂*`;
* `Chudnovsky.τ₁₆₃`, `Chudnovsky.τ₈` : the CM points `(1+i√163)/2` and `i√2`.

Following the plan in `PLAN.md`, `J` is defined directly in terms of Eisenstein series; the
lattice-theoretic description `g₂³/Δ` becomes a lemma (proved in `Fourier.lean`).
-/



namespace Chudnovsky

open UpperHalfPlane Complex ModularForm EisensteinSeries

open scoped Real ComplexOrder

/-- The period pair `(1, τ)` generating the lattice `L_τ = ℤ + ℤτ` for `τ` in the upper
half-plane. -/
def Lτ (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := (LinearIndependent.pair_iff' one_ne_zero).mpr fun a ha ↦ by
    have h := congrArg Complex.im ha
    simp only [Complex.smul_im, Complex.one_im, smul_zero, coe_im] at h
    exact τ.im_pos.ne' h.symm

@[simp] lemma Lτ_ω₁ (τ : ℍ) : (Lτ τ).ω₁ = 1 := rfl

@[simp] lemma Lτ_ω₂ (τ : ℍ) : (Lτ τ).ω₂ = τ := rfl

/-- The nome `q = exp (2πiτ)`, as Mathlib's `Periodic.qParam` with period `1`. -/
def q (τ : ℍ) : ℂ := Function.Periodic.qParam 1 τ

lemma q_eq (τ : ℍ) : q τ = Complex.exp (2 * π * Complex.I * τ) := by
  simp only [q, Function.Periodic.qParam, ofReal_one, div_one]

lemma norm_q (τ : ℍ) : ‖q τ‖ = Real.exp (-(2 * π * τ.im)) := by
  rw [q, Function.Periodic.norm_qParam]
  simp only [neg_mul, coe_im, div_one]

lemma norm_q_lt_one (τ : ℍ) : ‖q τ‖ < 1 := by
  rw [norm_q, Real.exp_lt_one_iff, neg_lt_zero]
  positivity

/-- Klein's `J`-invariant, defined via Eisenstein series: `J = E₄³ / (E₄³ - E₆²)`.
The classical lattice description `J = g₂³ / Δ` is proved in `Fourier.lean`. -/
def J (τ : ℍ) : ℂ := E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2)

/-- The denominator of `J` never vanishes: `E₄³ - E₆² = 1728·Δ` and `Δ ≠ 0`. -/
lemma E₄_cube_sub_E₆_sq_ne_zero (τ : ℍ) : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := by
  have h := discriminant_eq_E₄_cube_sub_E₆_sq τ
  have hΔ := discriminant_ne_zero τ
  intro hc
  rw [hc] at h
  simp only [zero_div] at h
  exact hΔ h

lemma E₄_cube_sub_E₆_sq_eq_discriminant (τ : ℍ) :
    E₄ τ ^ 3 - E₆ τ ^ 2 = 1728 * discriminant τ := by
  rw [discriminant_eq_E₄_cube_sub_E₆_sq τ]
  ring

/-- `1728·J = E₄³/Δ`. -/
lemma mul_J_eq (τ : ℍ) : 1728 * J τ = E₄ τ ^ 3 / discriminant τ := by
  have hΔ := discriminant_ne_zero τ
  rw [J, E₄_cube_sub_E₆_sq_eq_discriminant]
  field_simp

/-- The non-holomorphic (quasi-modular) Eisenstein series
`E₂*(τ) = E₂(τ) - 3 / (π · Im τ)`. -/
def E₂star (τ : ℍ) : ℂ := E2 τ - 3 / (π * τ.im)

/-- Ramanujan's function `s₂(τ) = (E₄(τ)/E₆(τ)) · E₂*(τ)`. -/
def s₂ (τ : ℍ) : ℂ := E₄ τ / E₆ τ * E₂star τ

/-- The CM point `τ₁₆₃ = (1 + i√163)/2` of discriminant `-163`. -/
def τ₁₆₃ : ℍ := ⟨⟨1 / 2, Real.sqrt 163 / 2⟩,
  div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos⟩

lemma τ₁₆₃_re : (τ₁₆₃ : ℂ).re = 1 / 2 := rfl

@[simp] lemma τ₁₆₃_im : τ₁₆₃.im = Real.sqrt 163 / 2 := rfl

/-- The CM point `τ₈ = i√2` of discriminant `-8`, used for the branch-of-square-root
argument in the Main Theorem. -/
def τ₈ : ℍ := ⟨⟨0, Real.sqrt 2⟩, Real.sqrt_pos.mpr (by norm_num)⟩

lemma τ₈_re : (τ₈ : ℂ).re = 0 := rfl

@[simp] lemma τ₈_im : τ₈.im = Real.sqrt 2 := rfl

/-- All estimates in the paper hold on the region `Im τ > 1.25`. -/
def Region : Set ℍ := {τ : ℍ | 5 / 4 < τ.im}

lemma τ₁₆₃_mem_Region : τ₁₆₃ ∈ Region := by
  simp only [Region, Set.mem_ofPred_eq, τ₁₆₃_im]
  nlinarith only [Real.sq_sqrt (by norm_num : (163 : ℝ) ≥ 0).le, Real.sqrt_nonneg (163 : ℝ)]

lemma τ₈_mem_Region : τ₈ ∈ Region := by
  simp only [Region, Set.mem_ofPred_eq, τ₈_im]
  nlinarith only [Real.sq_sqrt (by norm_num : (2 : ℝ) ≥ 0).le, Real.sqrt_nonneg (2 : ℝ)]

end Chudnovsky

end PortFile_0


-- ==================== BernoulliValues.lean ====================

section PortFile_1

/-
Copyright (c) 2026 Xuanji Li and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li, Lean Pool contributors
-/


/-!
# Bernoulli values used in the Chudnovsky formula

Evaluate the two small Bernoulli numbers once, without unfolding their recursive definitions
inside the analytic developments that use them.
-/


namespace Chudnovsky

/-- The fourth Bernoulli number, using the known value of `bernoulli'`. -/
lemma bernoulli_four_value : bernoulli 4 = -1 / 30 := by
  rw [bernoulli, bernoulli'_four]
  norm_num

/-- The sixth Bernoulli number, evaluated from the preceding values. -/
lemma bernoulli_six_value : bernoulli 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num1)
  have h6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, h5]
    norm_num only [Nat.choose]
  rw [bernoulli, h6]
  norm_num1

end Chudnovsky

end PortFile_1


-- ==================== Periodicity.lean ====================

section PortFile_2

/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
-/


/-!
# Periodicity after extension from the upper half-plane

This elementary bridge is shared by the modular-function and derivative developments.
Keeping it separate lets the modular-function modules build without the derivative theory.
-/


namespace Chudnovsky

open UpperHalfPlane Complex Function

/-- A `1`-translation-invariant function on `ℍ` extends to a `1`-periodic function on `ℂ`. -/
lemma periodic_comp_ofComplex_of_vadd {f : ℍ → ℂ} (hf : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) :
    Periodic (f ∘ ofComplex) 1 := by
  intro w
  rcases lt_or_ge 0 w.im with hw | hw
  · have hw1 : 0 < (w + 1).im := by simpa only [add_im, one_im, add_zero] using hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    have h := hf ⟨w, hw⟩
    convert h using 2
    ext
    simp only [coe_vadd, ofReal_one, add_comm]
  · have hw1 : (w + 1).im ≤ 0 := by simpa only [add_im, one_im, add_zero] using hw
    simp only [comp_apply]
    rw [ofComplex_apply_eq_of_im_nonpos hw1 (by simpa using hw)]

end Chudnovsky

end PortFile_2


-- ==================== SingularModuli\JFunction.lean ====================

section PortFile_3

/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
-/


/-!
# The `j`-function: definition, invariance, analyticity, q-expansion (Phase C, chunk B1)

This is the first file of Track 1 of Phase C (see `Playground/Pi/PhaseC-PLAN.md`, §3.1,
sub-lemma `(B1)`). It packages the elementary function-theoretic facts about the modular
`j`-invariant `j = 1728·J = E₄³/Δ` that the modular-polynomial pipeline
(`CosetOrbit.lean`, `ModularPolynomialQ.lean`, `CMRelations.lean`) consumes:

* `Chudnovsky.j` : the normalization `j τ = 1728 · J τ` (kept definitionally equal to the
  `1728 * J τ` that `SingularModuli.lean`'s pinned statements refer to);
* `j_eq`, `j_mul_discriminant` : the algebraic backbone `j = E₄³/Δ`, `j·Δ = E₄³`;
* modular invariance `j (γ • τ) = j τ` for `γ ∈ SL(2,ℤ)`, plus the `S`/`T` generator
  specializations;
* analyticity `MDifferentiable … j` on `ℍ` (from `E₄`, `E₆` holomorphic and `Δ ≠ 0`);
* integrality of the `E₄` and `E₄³` q-expansion coefficients (the ℤ-side building blocks
  of `(B1)`, feeding the ℤ-refinement of `ModularPolynomialZ.lean`);
* **the `(B1)` headline**: `j·q ∈ 1 + q·ℤ⟦q⟧`, delivered as
  - `Chudnovsky.jqInt : PowerSeries ℤ` with `constantCoeff_jqInt : constantCoeff jqInt = 1`,
  - `qExpansion_j_mul_q : qExpansion 1 (fun τ ↦ j τ * q τ) = jqInt.map (Int.castRingHom ℂ)`,
  - `hasSum_j_mul_q : HasSum (fun n ↦ (jqInt.coeff n : ℂ) * q τ ^ n) (j τ * q τ)` for every
    `τ : ℍ` (so `j = q⁻¹·(1 + 744q + …)` with integer coefficients — the pole-order-1
    structure at the cusp),
  together with the same package for `Δ` itself (`deltaInt`, `qExpansion_discriminant_int`,
  `deltaInt_coeff_zero/one`) which `CosetOrbit.lean`/`ModularPolynomialZ.lean` can reuse.

## Deviation from the plan's decision point 4

The plan recommends the η-product route (option (a)) for the ℤ-integrality of the `Δ`
q-expansion. Here we instead use option (b), the `1728`-congruence: Mathlib gives the exact
q-expansions of `E₄`, `E₆` with coefficients `240·σ₃(n)`, `-504·σ₅(n)`, and the coefficientwise
divisibility `1728 ∣ (E₄³ - E₆²)-coefficients` reduces (via `σ₅(n) ≡ σ₃(n) mod 24`, i.e.
`d⁵ ≡ d³ mod 24` for every `d`, a `decide` on `ZMod 24`) to finite arithmetic. Reason for the
deviation: option (a) needs "Taylor coefficients of a locally uniform limit of the partial
η-products", an analytic limit-interchange with no direct Mathlib support, while option (b) is
pure `PowerSeries ℤ` algebra glued to Mathlib's `qExpansion` API by `qExpansion_mul/sub/smul`
and `qExpansion_coeff_unique` — no analytic estimate at all. (The η-product still appears once,
harmlessly, in the *boundedness* of `j·q` at the cusp, via
`tendsto_atImInfty_tprod_one_sub_eta_q_pow`.)
-/



namespace Chudnovsky

open UpperHalfPlane Complex ModularForm EisensteinSeries
open scoped Real ComplexOrder Manifold MatrixGroups

/-! ## Definition and the algebraic backbone `j = E₄³/Δ` -/

/-- The modular `j`-invariant in this project's normalization, `j = 1728·J = E₄³/Δ`.
Kept definitionally equal to the `1728 * J τ` appearing in `SingularModuli.lean`'s pinned
statements. -/
def j (τ : ℍ) : ℂ := 1728 * J τ

@[simp] lemma j_def (τ : ℍ) : j τ = 1728 * J τ := rfl

/-- `j = E₄³/Δ`. -/
lemma j_eq (τ : ℍ) : j τ = E₄ τ ^ 3 / discriminant τ := by
  rw [j_def, mul_J_eq]

/-- The algebraic backbone `j·Δ = E₄³`. -/
lemma j_mul_discriminant (τ : ℍ) : j τ * discriminant τ = E₄ τ ^ 3 := by
  rw [j_eq, div_mul_cancel₀ _ (discriminant_ne_zero τ)]

/-! ## Modular invariance -/

/-- The `SL(2,ℤ)` transformation law of a level-one modular form of weight `k`:
`f (γ • τ) = (denom γ τ)ᵏ · f τ`. (General `γ` version of `Ramanujan.modularForm_S_smul`.) -/
lemma modularForm_SL_smul {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (τ : ℍ) :
    f (γ • τ) = (denom γ τ) ^ k * f τ := by
  have h0 : (⇑f) ∣[k] γ = ⇑f :=
    f.slash_action_eq' _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  have h := congr_fun h0 τ
  rw [SL_slash_apply, zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero k (denom_ne_zero γ τ))] at h
  rw [h, mul_comm]

/-- Klein's `J` is `SL(2,ℤ)`-invariant. -/
theorem J_smul (γ : SL(2, ℤ)) (τ : ℍ) : J (γ • τ) = J τ := by
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hE₄ : E₄ (γ • τ) = denom γ τ ^ 4 * E₄ τ := by
    have h := modularForm_SL_smul E₄ γ τ
    rwa [zpow_ofNat] at h
  have hE₆ : E₆ (γ • τ) = denom γ τ ^ 6 * E₆ τ := by
    have h := modularForm_SL_smul E₆ γ τ
    rwa [zpow_ofNat] at h
  rw [J, J, hE₄, hE₆, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  norm_num only [Nat.reduceMul]
  rw [← mul_sub, mul_div_mul_left _ _ (pow_ne_zero 12 hd)]

/-- The `j`-invariant is `SL(2,ℤ)`-invariant: `j (γ • τ) = j τ`. -/
theorem j_smul (γ : SL(2, ℤ)) (τ : ℍ) : j (γ • τ) = j τ := by
  rw [j_def, j_def, J_smul]

/-- `T`-invariance: `j (τ + 1) = j τ`. -/
theorem j_vadd_one (τ : ℍ) : j ((1 : ℝ) +ᵥ τ) = j τ := by
  have hE₄ : E₄ ((1 : ℝ) +ᵥ τ) = E₄ τ :=
    SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ τ one_mem_strictPeriods_SL
  have hE₆ : E₆ ((1 : ℝ) +ᵥ τ) = E₆ τ :=
    SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₆ τ one_mem_strictPeriods_SL
  rw [j_def, j_def, J, J, hE₄, hE₆]

/-- `S`-invariance: `j (-1/τ) = j τ`. -/
theorem j_S_smul (τ : ℍ) : j (ModularGroup.S • τ) = j τ := j_smul ModularGroup.S τ

/-! ## Analyticity -/

/-- Klein's `J` is holomorphic on `ℍ`. -/
lemma mdifferentiable_J : MDiff (fun τ : ℍ ↦ J τ) := by
  have hnum : MDiff (fun τ : ℍ ↦ E₄ τ ^ 3) := (ModularFormClass.holo E₄).pow 3
  have hden : MDiff (fun τ : ℍ ↦ E₄ τ ^ 3 - E₆ τ ^ 2) :=
    ((ModularFormClass.holo E₄).pow 3).sub ((ModularFormClass.holo E₆).pow 2)
  exact hnum.div hden (fun τ ↦ E₄_cube_sub_E₆_sq_ne_zero τ)

/-- The `j`-invariant is holomorphic on `ℍ`. -/
lemma mdifferentiable_j : MDiff (fun τ : ℍ ↦ j τ) :=
  (mdifferentiable_const).mul mdifferentiable_J

/-! ## Integrality of the Eisenstein q-expansion coefficients

The ℤ-side building blocks of `(B1)`: `E₄` (hence `E₄³`) has integer q-expansion
coefficients. These feed the ℤ-refinement `ModularPolynomialZ.lean` downstream. -/

/-- Every q-expansion coefficient of `E₄` is an integer (`1` at `n = 0`, `240·σ₃(n)` else). -/
lemma E₄_qExpansion_coeff_int (n : ℕ) :
    ∃ c : ℤ, (qExpansion 1 E₄).coeff n = (c : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num only) (by decide) n
  have hb : bernoulli 4 = -1 / 30 := bernoulli_four_value
  rw [hb, show (4 : ℕ) - 1 = 3 from rfl] at h
  by_cases hn : n = 0
  · exact ⟨1, by rw [h, if_pos hn]; norm_num only⟩
  · refine ⟨240 * ArithmeticFunction.sigma 3 n, ?_⟩
    rw [h, if_neg hn]
    push_cast
    norm_num only

/-- Every q-expansion coefficient of the cube `(qExpansion E₄)³` — i.e. of `E₄³` — is an
integer. This is the numerator side of `j = E₄³/Δ`. -/
lemma E₄_qExpansion_pow_three_coeff_int (n : ℕ) :
    ∃ c : ℤ, ((qExpansion 1 E₄) ^ 3).coeff n = (c : ℂ) := by
  choose c hc using E₄_qExpansion_coeff_int
  have hmap : qExpansion 1 E₄ = (PowerSeries.mk c).map (Int.castRingHom ℂ) := by
    ext m
    simp only [hc m, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
  refine ⟨((PowerSeries.mk c) ^ 3).coeff n, ?_⟩
  rw [hmap, ← map_pow, PowerSeries.coeff_map]
  rfl

/-! ## The formal ℤ-side: `E₄`, `E₆`, `Δ` as integer power series

We build the integer q-expansions formally in `PowerSeries ℤ` and identify them with
Mathlib's analytic `qExpansion`s. The only arithmetic input is the classical congruence
`1728 ∣ (E₄³ - E₆²)`-coefficients, which reduces to `d⁵ ≡ d³ (mod 24)`. -/

section IntegerQExpansion

/-- The formal power series `∑_{n ≥ 1} σ_k(n) Xⁿ` over `ℤ`. -/
def sigmaPS (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (ArithmeticFunction.sigma k n : ℤ)

/-- The integer q-expansion `1 + 240·∑ σ₃(n) qⁿ` of `E₄`. -/
def E4Z : PowerSeries ℤ := 1 + 240 * sigmaPS 3

/-- The integer q-expansion `1 - 504·∑ σ₅(n) qⁿ` of `E₆`. -/
def E6Z : PowerSeries ℤ := 1 - 504 * sigmaPS 5

/-- Extract a numeral factor out of a power-series coefficient. -/
private lemma coeff_ofNat_mul {a : ℕ} [a.AtLeastTwo] (φ : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((OfNat.ofNat a : PowerSeries ℤ) * φ)
      = OfNat.ofNat a * PowerSeries.coeff n φ := by
  rw [← map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ) a, PowerSeries.coeff_C_mul]

private lemma coeff_E4Z (n : ℕ) :
    PowerSeries.coeff n E4Z
      = if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ) := by
  rw [E4Z, map_add, coeff_ofNat_mul, PowerSeries.coeff_one, sigmaPS, PowerSeries.coeff_mk]
  split <;> simp

private lemma coeff_E6Z (n : ℕ) :
    PowerSeries.coeff n E6Z
      = if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℤ) := by
  rw [E6Z, map_sub, coeff_ofNat_mul, PowerSeries.coeff_one, sigmaPS, PowerSeries.coeff_mk]
  split <;> ring

/-- The Bernoulli number `B₆ = 1/42` (not in Mathlib as a literal). -/
private lemma bernoulli_six : bernoulli 6 = 1 / 42 :=
  bernoulli_six_value

/-- Analytic identification: Mathlib's q-expansion of `E₄` is the formal series `E4Z`. -/
private lemma qExpansion_E₄_eq :
    qExpansion 1 ⇑E₄ = PowerSeries.map (Int.castRingHom ℂ) E4Z := by
  ext n
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) (by decide) n
  have hb : bernoulli 4 = -1 / 30 := bernoulli_four_value
  rw [hb, show (4 : ℕ) - 1 = 3 from rfl] at h
  rw [PowerSeries.coeff_map, coeff_E4Z, h]
  split_ifs
  · norm_num
  · push_cast
    norm_num

/-- Analytic identification: Mathlib's q-expansion of `E₆` is the formal series `E6Z`. -/
private lemma qExpansion_E₆_eq :
    qExpansion 1 ⇑E₆ = PowerSeries.map (Int.castRingHom ℂ) E6Z := by
  ext n
  have h := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) (by decide) n
  rw [bernoulli_six, show (6 : ℕ) - 1 = 5 from rfl] at h
  rw [PowerSeries.coeff_map, coeff_E6Z, h]
  split_ifs
  · norm_num
  · push_cast
    norm_num

/-- `d⁵ = d³` in `ZMod 24` — the arithmetic kernel of the `1728`-congruence. -/
private lemma zmod24_pow_five : ∀ x : ZMod 24, x ^ 5 = x ^ 3 := by decide

/-- `24 ∣ σ₅(n) - σ₃(n)`, coefficientwise input to the `1728`-divisibility. -/
private lemma dvd_sigma_sub (n : ℕ) :
    (24 : ℤ) ∣ (ArithmeticFunction.sigma 5 n : ℤ) - (ArithmeticFunction.sigma 3 n : ℤ) := by
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun d _ ↦ ?_
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((d : ℤ) ^ 5 - (d : ℤ) ^ 3) 24).mp ?_
  push_cast
  rw [sub_eq_zero]
  exact zmod24_pow_five _

/-- Kronecker's normalization: every coefficient of `E₄³ - E₆²` is divisible by `1728`. -/
private lemma dvd_1728_coeff (m : ℕ) :
    (1728 : ℤ) ∣ PowerSeries.coeff m (E4Z ^ 3 - E6Z ^ 2) := by
  have hring : E4Z ^ 3 - E6Z ^ 2 =
      1728 * (sigmaPS 3 + 100 * sigmaPS 3 ^ 2 + 8000 * sigmaPS 3 ^ 3 - 147 * sigmaPS 5 ^ 2)
        + 1008 * (sigmaPS 5 - sigmaPS 3) := by
    rw [E4Z, E6Z]; ring
  rw [hring, map_add, coeff_ofNat_mul, coeff_ofNat_mul]
  refine dvd_add (dvd_mul_right 1728 _) ?_
  have h24 : (24 : ℤ) ∣ PowerSeries.coeff m (sigmaPS 5 - sigmaPS 3) := by
    rw [map_sub, sigmaPS, sigmaPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs
    · simp only [sub_self, dvd_zero]
    · exact dvd_sigma_sub m
  obtain ⟨c, hc⟩ := h24
  exact ⟨14 * c, by rw [hc]; ac_rfl⟩

private lemma exists_delta_coeff (m : ℕ) :
    ∃ t : ℤ, PowerSeries.coeff m (E4Z ^ 3 - E6Z ^ 2) = 1728 * t := dvd_1728_coeff m

/-- The integer q-expansion of the discriminant `Δ = q·∏(1-qⁿ)²⁴ = ∑ τ(n) qⁿ`
(Ramanujan-τ coefficients), obtained as `(E₄³ - E₆²)/1728` in `ℤ⟦q⟧`. -/
def deltaInt : PowerSeries ℤ := PowerSeries.mk fun m ↦ (private_decl% (exists_delta_coeff m)).choose

private lemma deltaInt_spec (m : ℕ) :
    PowerSeries.coeff m (E4Z ^ 3 - E6Z ^ 2) = 1728 * PowerSeries.coeff m deltaInt := by
  rw [deltaInt, PowerSeries.coeff_mk]
  exact (private_decl% (exists_delta_coeff m)).choose_spec

/-! ### Analytic identification of `deltaInt` -/

private lemma analyticAt_E₄pow : AnalyticAt ℂ (cuspFunction 1 ⇑(E₄.pow 3)) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero (E₄.pow 3) one_pos one_mem_strictPeriods_SL

private lemma analyticAt_E₆pow : AnalyticAt ℂ (cuspFunction 1 ⇑(E₆.pow 2)) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero (E₆.pow 2) one_pos one_mem_strictPeriods_SL

private lemma analyticAt_discriminant : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma qExpansion_E₄pow_eq :
    qExpansion 1 ⇑(E₄.pow 3) = PowerSeries.map (Int.castRingHom ℂ) (E4Z ^ 3) := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3, qExpansion_E₄_eq,
    map_pow]

private lemma qExpansion_E₆pow_eq :
    qExpansion 1 ⇑(E₆.pow 2) = PowerSeries.map (Int.castRingHom ℂ) (E6Z ^ 2) := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₆ 2, qExpansion_E₆_eq,
    map_pow]

/-- **`Δ` has integer q-expansion coefficients**: Mathlib's `qExpansion 1 Δ` is the
`ℤ`-power-series `deltaInt`, cast to `ℂ`. -/
theorem qExpansion_discriminant_int :
    qExpansion 1 discriminant = PowerSeries.map (Int.castRingHom ℂ) deltaInt := by
  have hfun : (⇑(E₄.pow 3) : ℍ → ℂ) - ⇑(E₆.pow 2) = (1728 : ℂ) • discriminant := by
    funext τ
    simp only [Pi.sub_apply, ModularForm.coe_pow, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    exact E₄_cube_sub_E₆_sq_eq_discriminant τ
  have hsub := qExpansion_sub analyticAt_E₄pow analyticAt_E₆pow
  rw [hfun, qExpansion_smul analyticAt_discriminant, qExpansion_E₄pow_eq, qExpansion_E₆pow_eq,
    ← map_sub] at hsub
  ext m
  have h1 := congrArg (PowerSeries.coeff m) hsub
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_map, deltaInt_spec, map_mul, map_ofNat] at h1
  rw [PowerSeries.coeff_map]
  exact mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) h1

/-- `Δ` vanishes at the cusp: constant q-expansion coefficient `0`. -/
theorem deltaInt_coeff_zero : PowerSeries.coeff 0 deltaInt = 0 := by
  have h := deltaInt_spec 0
  have h0 : PowerSeries.coeff 0 (E4Z ^ 3 - E6Z ^ 2) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [E4Z, E6Z, sigmaPS, PowerSeries.constantCoeff_mk]
  rw [h0] at h
  omega

/-- `Δ = q + O(q²)`: the leading q-expansion coefficient of `Δ` is `1`. -/
theorem deltaInt_coeff_one : PowerSeries.coeff 1 deltaInt = 1 := by
  have h := congrArg (PowerSeries.coeff 1) qExpansion_discriminant_int
  rw [ModularForm.discriminant_qExpansion_coeff_one, PowerSeries.coeff_map, eq_intCast] at h
  exact_mod_cast h.symm

/-- The unit part `Δ/q ∈ ℤ⟦q⟧`: `deltaInt = X · deltaTail` with `deltaTail(0) = 1`. -/
def deltaTail : PowerSeries ℤ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) deltaInt

theorem deltaInt_eq_X_mul_deltaTail : deltaInt = PowerSeries.X * deltaTail := by
  ext m
  cases m with
  | zero =>
    rw [deltaInt_coeff_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  | succ n => rw [PowerSeries.coeff_succ_X_mul, deltaTail, PowerSeries.coeff_mk]

theorem constantCoeff_deltaTail : PowerSeries.constantCoeff deltaTail = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, deltaTail, PowerSeries.coeff_mk]
  exact deltaInt_coeff_one

/-- **The integer q-expansion of `j·q`**: `E₄³·(Δ/q)⁻¹` computed in `ℤ⟦q⟧` — the formal
series `1 + 744q + 196884q² + …`. -/
def jqInt : PowerSeries ℤ := E4Z ^ 3 * deltaTail.invOfUnit 1

/-- `j·q ∈ 1 + q·ℤ⟦q⟧`, formal part: the constant coefficient of `jqInt` is `1`. -/
theorem constantCoeff_jqInt : PowerSeries.constantCoeff jqInt = 1 := by
  rw [jqInt, map_mul, map_pow, PowerSeries.constantCoeff_invOfUnit]
  have h4 : PowerSeries.constantCoeff E4Z = 1 := by
    simp [E4Z, sigmaPS, PowerSeries.constantCoeff_mk]
  rw [h4]
  simp

/-! ### The analytic side: `τ ↦ q τ` and `τ ↦ j τ · q τ` -/

/-- The nome is `1`-periodic on `ℍ`. -/
lemma q_vadd_one (τ : ℍ) : q ((1 : ℝ) +ᵥ τ) = q τ := by
  rw [q_eq, q_eq]
  have hcoe : ((((1 : ℝ) +ᵥ τ) : ℍ) : ℂ) = 1 + (τ : ℂ) := by
    rw [UpperHalfPlane.coe_vadd]; norm_num
  rw [hcoe, mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, one_mul]

private lemma periodic_qfun : Function.Periodic ((fun τ : ℍ ↦ q τ) ∘ ofComplex) 1 :=
  periodic_comp_ofComplex_of_vadd q_vadd_one

/-- The nome `q : ℍ → ℂ` is holomorphic. -/
lemma mdifferentiable_q : MDiff (fun τ : ℍ ↦ q τ) := by
  have heq : (fun τ : ℍ ↦ q τ)
      = (fun z : ℂ ↦ Complex.exp (2 * ↑π * Complex.I * z)) ∘ (fun τ : ℍ ↦ (τ : ℂ)) := by
    funext τ
    simp [q_eq, Function.comp]
  rw [heq]
  exact Differentiable.comp_mdifferentiable (by fun_prop) mdifferentiable_coe

private lemma isBoundedAtImInfty_qfun : IsBoundedAtImInfty (fun τ : ℍ ↦ q τ) := by
  have h : Filter.Tendsto (fun τ : ℍ ↦ q τ) atImInfty (nhds 0) :=
    qParam_tendsto_atImInfty one_pos
  change (fun τ : ℍ ↦ q τ) =O[atImInfty] (1 : ℍ → ℝ)
  exact h.isBigO_one ℝ

private lemma analyticAt_cuspFunction_qfun :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ q τ)) 0 :=
  analyticAt_cuspFunction_zero one_pos periodic_qfun mdifferentiable_q isBoundedAtImInfty_qfun

private lemma isZeroAtImInfty_qfun : IsZeroAtImInfty (fun τ : ℍ ↦ q τ) :=
  qParam_tendsto_atImInfty one_pos

/-- The cusp function of the nome is the identity on the open unit disc. -/
private lemma cuspFunction_qfun_eqOn :
    Set.EqOn (cuspFunction 1 (fun τ : ℍ ↦ q τ)) id (Metric.ball 0 1) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    simpa only [id_eq] using isZeroAtImInfty_qfun.cuspFunction_apply_zero one_pos
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz) hz0
    simp only [cuspFunction, q, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hz0,
      Function.comp_apply, ofComplex_apply_of_im_pos him,
      Function.Periodic.qParam_right_inv one_ne_zero hz0, id_eq]

/-- The q-expansion of the nome itself is the series `X`. -/
private lemma qExpansion_qfun_eq : qExpansion 1 (fun τ : ℍ ↦ q τ) = PowerSeries.X := by
  have heq : cuspFunction 1 (fun τ : ℍ ↦ q τ) =ᶠ[nhds 0] id :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) cuspFunction_qfun_eqOn
  ext m
  rw [qExpansion_coeff, PowerSeries.coeff_X, Filter.EventuallyEq.iteratedDeriv_eq m heq]
  match m with
  | 0 => simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, id_eq, mul_zero,
    zero_ne_one, ↓reduceIte]
  | 1 => simp only [Nat.factorial_one, Nat.cast_one, inv_one, iteratedDeriv_one, deriv_id', mul_one,
    ↓reduceIte]
  | (k + 2) =>
    have hconst : iteratedDeriv (k + 2) (id : ℂ → ℂ) 0 = 0 := by
      rw [iteratedDeriv_succ', deriv_id']
      simp only [iteratedDeriv_const, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [hconst]
    simp only [mul_zero, Nat.reduceEqDiff, ↓reduceIte]

/-- `j·q` is invariant under `τ ↦ τ + 1`. -/
private lemma jq_vadd_one (τ : ℍ) : j ((1 : ℝ) +ᵥ τ) * q ((1 : ℝ) +ᵥ τ) = j τ * q τ := by
  rw [j_vadd_one, q_vadd_one]

private lemma periodic_jq : Function.Periodic ((fun τ : ℍ ↦ j τ * q τ) ∘ ofComplex) 1 :=
  periodic_comp_ofComplex_of_vadd jq_vadd_one

/-- `j·q` is holomorphic on `ℍ`. -/
lemma mdifferentiable_j_mul_q : MDiff (fun τ : ℍ ↦ j τ * q τ) :=
  mdifferentiable_j.mul mdifferentiable_q

/-- `j·q = E₄³/∏(1-qⁿ)²⁴` — the pole of `j` is exactly cancelled by the zero of `q`. -/
private lemma jq_eq_inv (τ : ℍ) :
    j τ * q τ = E₄ τ ^ 3 * (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹ := by
  have hΔ : discriminant τ = q τ * ∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24 :=
    discriminant_eq_q_prod τ
  have hP0 : (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24) ≠ 0 := fun h0 ↦
    discriminant_ne_zero τ (by rw [hΔ, h0, mul_zero])
  rw [eq_mul_inv_iff_mul_eq₀ hP0, mul_assoc, ← hΔ]
  exact j_mul_discriminant τ

/-- `j·q` is bounded at the cusp (it tends to `1`). -/
private lemma isBoundedAtImInfty_jq : IsBoundedAtImInfty (fun τ : ℍ ↦ j τ * q τ) := by
  have heq : (fun τ : ℍ ↦ j τ * q τ)
      = ⇑E₄ * (⇑E₄ * (⇑E₄ * fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹)) := by
    funext τ
    simp only [Pi.mul_apply]
    rw [jq_eq_inv τ]
    ring
  rw [heq]
  have hE : IsBoundedAtImInfty ⇑E₄ := ModularFormClass.bdd_at_infty E₄
  have hPinv : Filter.Tendsto (fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹)
      atImInfty (nhds 1) := by
    simpa only [inv_one] using tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  have hPb : IsBoundedAtImInfty (fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹) :=
    hPinv.isBigO_one ℝ
  exact Filter.BoundedAtFilter.mul hE (Filter.BoundedAtFilter.mul hE
    (Filter.BoundedAtFilter.mul hE hPb))

private lemma analyticAt_cuspFunction_jq :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ j τ * q τ)) 0 :=
  analyticAt_cuspFunction_zero one_pos periodic_jq mdifferentiable_j_mul_q
    isBoundedAtImInfty_jq

/-! ### The keystone: `qExpansion (j·q) = jqInt` -/

private lemma qExpansion_jq_mul_discriminant :
    qExpansion 1 (fun τ : ℍ ↦ j τ * q τ) * qExpansion 1 discriminant
      = PowerSeries.map (Int.castRingHom ℂ) (E4Z ^ 3) * PowerSeries.X := by
  have hfun : (fun τ : ℍ ↦ j τ * q τ) * discriminant
      = ⇑(E₄.pow 3) * fun τ : ℍ ↦ q τ := by
    funext τ
    simp only [Pi.mul_apply, ModularForm.coe_pow, Pi.pow_apply]
    rw [mul_right_comm, j_mul_discriminant]
  calc qExpansion 1 (fun τ : ℍ ↦ j τ * q τ) * qExpansion 1 discriminant
      = qExpansion 1 ((fun τ : ℍ ↦ j τ * q τ) * discriminant) :=
        (qExpansion_mul analyticAt_cuspFunction_jq analyticAt_discriminant).symm
    _ = qExpansion 1 (⇑(E₄.pow 3) * fun τ : ℍ ↦ q τ) := by rw [hfun]
    _ = qExpansion 1 ⇑(E₄.pow 3) * qExpansion 1 (fun τ : ℍ ↦ q τ) :=
        qExpansion_mul analyticAt_E₄pow analyticAt_cuspFunction_qfun
    _ = _ := by rw [qExpansion_E₄pow_eq, qExpansion_qfun_eq]

/-- **(B1) headline, q-expansion form**: the q-expansion of `j·q` is the integer power
series `jqInt` (so `j·q ∈ 1 + q·ℤ⟦q⟧`, and `j` has a simple pole with residue-coefficient
`1` at the cusp). -/
theorem qExpansion_j_mul_q :
    qExpansion 1 (fun τ : ℍ ↦ j τ * q τ) = PowerSeries.map (Int.castRingHom ℂ) jqInt := by
  have hkey := qExpansion_jq_mul_discriminant
  rw [qExpansion_discriminant_int, deltaInt_eq_X_mul_deltaTail, map_mul,
    PowerSeries.map_X] at hkey
  -- cancel the factor `X`
  rw [← mul_assoc, mul_right_comm] at hkey
  have hcancel := mul_right_cancel₀ PowerSeries.X_ne_zero hkey
  -- multiply by the inverse of the unit `deltaTail`
  have hunit : PowerSeries.map (Int.castRingHom ℂ) deltaTail
      * PowerSeries.map (Int.castRingHom ℂ) (deltaTail.invOfUnit 1) = 1 := by
    rw [← map_mul,
      PowerSeries.mul_invOfUnit deltaTail 1 (by rw [constantCoeff_deltaTail]; rfl), map_one]
  calc qExpansion 1 (fun τ : ℍ ↦ j τ * q τ)
      = qExpansion 1 (fun τ : ℍ ↦ j τ * q τ)
        * (PowerSeries.map (Int.castRingHom ℂ) deltaTail
          * PowerSeries.map (Int.castRingHom ℂ) (deltaTail.invOfUnit 1)) := by
        rw [hunit, mul_one]
    _ = (qExpansion 1 (fun τ : ℍ ↦ j τ * q τ)
          * PowerSeries.map (Int.castRingHom ℂ) deltaTail)
        * PowerSeries.map (Int.castRingHom ℂ) (deltaTail.invOfUnit 1) := (mul_assoc _ _ _).symm
    _ = PowerSeries.map (Int.castRingHom ℂ) (E4Z ^ 3)
        * PowerSeries.map (Int.castRingHom ℂ) (deltaTail.invOfUnit 1) := by rw [hcancel]
    _ = PowerSeries.map (Int.castRingHom ℂ) jqInt := by rw [jqInt, map_mul]

/-- **(B1) headline, convergent-sum form**: for every `τ ∈ ℍ`,
`j(τ)·q(τ) = ∑ c(n)·q(τ)ⁿ` with the integer coefficients `c = jqInt.coeff`. -/
theorem hasSum_j_mul_q (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n jqInt : ℤ) : ℂ) * q τ ^ n) (j τ * q τ) := by
  have h := hasSum_qExpansion one_pos periodic_jq mdifferentiable_j_mul_q
    isBoundedAtImInfty_jq τ
  rw [qExpansion_j_mul_q] at h
  have heq : (fun n : ℕ ↦ ((PowerSeries.coeff n jqInt : ℤ) : ℂ) * q τ ^ n)
      = fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) jqInt)
          • Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    funext m
    rw [PowerSeries.coeff_map, smul_eq_mul]
    rfl
  rw [heq]
  exact h

/-- Every q-expansion coefficient of `j·q` is an integer. -/
theorem j_mul_q_qExpansion_coeff_int (n : ℕ) :
    ∃ c : ℤ, PowerSeries.coeff n (qExpansion 1 (fun τ : ℍ ↦ j τ * q τ)) = (c : ℂ) :=
  ⟨PowerSeries.coeff n jqInt, by rw [qExpansion_j_mul_q, PowerSeries.coeff_map]; rfl⟩

/-- The q-expansion of `j·q` has constant coefficient `1` (equivalently, `j ~ 1/q` at the
cusp with leading coefficient `1` — the pole-order-1 structure needed downstream). -/
theorem j_mul_q_qExpansion_coeff_zero :
    PowerSeries.coeff 0 (qExpansion 1 (fun τ : ℍ ↦ j τ * q τ)) = 1 := by
  rw [qExpansion_j_mul_q, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_jqInt]
  simp only [eq_intCast, Int.cast_one]

/-- **(B1) headline, existential packaging**: `j·q ∈ 1 + q·ℤ⟦q⟧` — there are integers
`c 0 = 1, c 1 = 744, c 2 = 196884, …` with `j τ · q τ = ∑ c n · q τ ^ n` for all `τ : ℍ`. -/
theorem j_mul_q_hasSum_int :
    ∃ c : ℕ → ℤ, c 0 = 1 ∧
      ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (c n : ℂ) * q τ ^ n) (j τ * q τ) :=
  ⟨fun n ↦ PowerSeries.coeff n jqInt,
    by
      change PowerSeries.coeff 0 jqInt = 1
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_jqInt],
    hasSum_j_mul_q⟩

end IntegerQExpansion

end Chudnovsky

end PortFile_3


-- ==================== SingularModuli\CosetOrbit.lean ====================

section PortFile_4

/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
-/


/-!
# The `m`-isogeny coset orbit of `j` (Phase C, chunk B2)

Second file of Track 1 of Phase C (see `Playground/Pi/PhaseC-PLAN.md`, §3.1 sub-lemma
`(B2)` and §6.5 decision point 2). For a **prime** `m` (kept generic; the project
instantiates `m ∈ {41, 43, 61, 163}` later) this file builds the degree-`m` isogeny orbit
of the `j`-invariant: the `m + 1` functions

* `f_∞(τ) = j (m·τ)` — from the Hermite-normal-form matrix `[[m,0],[0,1]]`;
* `f_b(τ) = j ((τ + b)/m)` for `b = 0, …, m-1` — from the matrices `[[1,b],[0,m]]`.

indexed by `Option (ZMod m)` (`none ↦ f_∞`, `some b ↦ f_b`). The point maps are realized
through Mathlib's `GL (Fin 2) ℝ`-action on `ℍ` (`UpperHalfPlane.MoebiusAction`), the choice
recommended by the plan's trap list ("pick one action early and stick to it").

The `(B2)` deliverables:

* `f` : the `m + 1` orbit functions, and `mdifferentiable_f` : each is holomorphic on `ℍ`;
* `f_some_congr` : well-definedness mod `m` (the `some`-index really lives on `ZMod m`);
* **`T`-permutation** `f_T_smul`: `f i (T • τ) = f (σ_T i) τ` with `σ_T` the rotation
  `none ↦ none`, `some b ↦ some (b + 1)`;
* **`S`-permutation** `f_S_smul`: `f i (S • τ) = f (σ_S i) τ` with `σ_S` the involution
  `none ↔ some 0`, `some b ↦ some (-b⁻¹)` (`b ≠ 0`; needs `m` prime for the field inverse);
* the master statement `f_SL_perm` : the multiset `{f i τ}` is permuted by every `S`/`T`
  generator (hence `SL(2,ℤ)`-invariant), packaged as the pair of permutation lemmas.

## q-expansions in the base variable `w = exp(2πiτ/m)` (decision point 2)

Rather than Puiseux series in `q^{1/m}`, we follow the clean formulation flagged in the
plan brief: introduce the honest holomorphic function `w = wParam m τ = exp(2πiτ/m)` (a
genuine power series variable, **no root-taking**) and the constant `ζ = zetaM m = exp(2πi/m)`.
The nome factorizes on each coset point:

* `q_Acol_smul` : `q ((τ+b)/m) = ζ^b · w`;
* `q_AInf_smul` : `q (m·τ) = w^{m²}`,

so composing `JFunction`'s integer expansion `hasSum_j_mul_q` gives, for every `τ`,

* `hasSum_f_some` : `HasSum (fun n ↦ c n · (ζ^b·w)^n) (f (some b) τ · ζ^b·w)`;
* `hasSum_f_none` : `HasSum (fun n ↦ c n · (w^{m²})^n) (f none τ · w^{m²})`,

with `c n = jqInt.coeff n ∈ ℤ` the integer `j`-coefficients. The `b`-dependence is exactly
`ζ^{bn}`, which is what powers the root-of-unity averaging of `ModularPolynomialQ.lean`'s
`(B3)`.
-/



namespace Chudnovsky

open UpperHalfPlane Complex ModularForm
open scoped Real Manifold MatrixGroups

variable {m : ℕ}

/-! ## The coset matrices and their action on `ℍ` -/

/-- The Hermite-normal-form matrix `[[m,0],[0,1]]` of determinant `m`, as an element of
`GL (Fin 2) ℝ`; its Möbius action is `τ ↦ m·τ`. -/
def AInf (m : ℕ) [NeZero m] : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![(m : ℝ), 0; 0, 1] (by
    simp [Matrix.det_fin_two_of, Nat.cast_ne_zero.mpr (NeZero.ne m)])

/-- The Hermite-normal-form matrix `[[1,b],[0,m]]` of determinant `m`, as an element of
`GL (Fin 2) ℝ`; its Möbius action is `τ ↦ (τ + b)/m`. -/
def Acol (m : ℕ) [NeZero m] (b : ℤ) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![1, (b : ℝ); 0, (m : ℝ)] (by
    simp [Matrix.det_fin_two_of, Nat.cast_ne_zero.mpr (NeZero.ne m)])

@[simp] lemma val_AInf [NeZero m] : (AInf m).val = !![(m : ℝ), 0; 0, 1] := rfl

@[simp] lemma val_Acol [NeZero m] (b : ℤ) : (Acol m b).val = !![1, (b : ℝ); 0, (m : ℝ)] := rfl

lemma det_AInf_pos [NeZero m] : 0 < (AInf m).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_AInf, Matrix.det_fin_two_of]
  simpa only [mul_one, mul_zero, sub_zero,
    Nat.cast_pos] using (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m)) : (0 : ℝ) < m)

lemma det_Acol_pos [NeZero m] (b : ℤ) : 0 < (Acol m b).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_Acol, Matrix.det_fin_two_of]
  simpa only [one_mul, mul_zero, sub_zero,
    Nat.cast_pos] using (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m)) : (0 : ℝ) < m)

/-- The `∞`-coset point: `AInf m • τ = m·τ`. -/
lemma coe_AInf_smul [NeZero m] (τ : ℍ) : (↑(AInf m • τ) : ℂ) = m * τ := by
  rw [coe_smul_of_det_pos det_AInf_pos τ, num, denom, val_AInf]
  simp

/-- The `b`-coset point: `Acol m b • τ = (τ + b)/m`. -/
lemma coe_Acol_smul [NeZero m] (b : ℤ) (τ : ℍ) :
    (↑(Acol m b • τ) : ℂ) = (↑τ + b) / m := by
  rw [coe_smul_of_det_pos (det_Acol_pos b) τ, num, denom, val_Acol]
  simp

/-! ## The orbit functions and holomorphy -/

/-- The `m + 1` coset-orbit functions: `f none τ = j (m·τ)` and `f (some b) τ = j ((τ+b)/m)`.
Indexed by `Option (ZMod m)`. -/
def f (m : ℕ) [NeZero m] : Option (ZMod m) → ℍ → ℂ
  | none, τ => j (AInf m • τ)
  | some b, τ => j (Acol m b.val • τ)

@[simp] lemma f_none [NeZero m] (τ : ℍ) : f m none τ = j (AInf m • τ) := rfl

@[simp] lemma f_some [NeZero m] (b : ZMod m) (τ : ℍ) :
    f m (some b) τ = j (Acol m b.val • τ) := rfl

/-- Each orbit function is holomorphic on `ℍ`. -/
lemma mdifferentiable_f [NeZero m] (i : Option (ZMod m)) : MDiff (f m i) := by
  cases i with
  | none => exact mdifferentiable_j.comp (mdifferentiable_smul det_AInf_pos)
  | some b => exact mdifferentiable_j.comp (mdifferentiable_smul (det_Acol_pos b.val))

/-! ## `j` under integer translation and well-definedness of the `b`-cosets mod `m` -/

/-- `j` is invariant under translation by any integer: `j (n +ᵥ τ) = j τ`. -/
lemma j_vadd_int (n : ℤ) (τ : ℍ) : j ((n : ℝ) +ᵥ τ) = j τ := by
  rw [← modular_T_zpow_smul, j_smul]

/-- The `b`-coset function depends only on `b mod m`: if `m ∣ a' - a` then
`j ((τ+a')/m) = j ((τ+a)/m)` (adding `m` to the offset shifts the point by an integer,
which `j` absorbs). -/
lemma j_Acol_smul_congr [NeZero m] {a a' : ℤ} (h : (m : ℤ) ∣ a' - a) (τ : ℍ) :
    j (Acol m a' • τ) = j (Acol m a • τ) := by
  obtain ⟨k, hk⟩ := h
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hpt : Acol m a' • τ = (k : ℝ) +ᵥ (Acol m a • τ) := by
    apply UpperHalfPlane.ext
    rw [coe_Acol_smul, UpperHalfPlane.coe_vadd, coe_Acol_smul]
    have hc : (a' : ℂ) = a + m * k := by
      have : a' = a + (m : ℤ) * k := by omega
      exact_mod_cast this
    rw [hc]; push_cast; field_simp; ring
  rw [hpt, j_vadd_int]

/-- `((b.val : ℤ) + c)` reduces to `b + c` in `ZMod m`, giving the divisibility feeding
`j_Acol_smul_congr`. -/
private lemma dvd_val_add [NeZero m] (b : ZMod m) (c : ℤ) :
    (m : ℤ) ∣ ((b.val : ℤ) + c) - ((b + (c : ZMod m)).val : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [ZMod.natCast_val, ZMod.intCast_cast, ZMod.ringHom_map_cast]
  simp

/-! ## The `T`-permutation

`T • τ = τ + 1` cyclically permutes the `b`-cosets (`b ↦ b + 1`) and fixes `f_∞`. -/

/-- The permutation of the orbit induced by `T`: rotation `some b ↦ some (b+1)`, `none` fixed. -/
def σT (m : ℕ) : Equiv.Perm (Option (ZMod m)) := Equiv.optionCongr (Equiv.addRight (1 : ZMod m))

@[simp] lemma σT_none : σT m none = none := rfl
@[simp] lemma σT_some (b : ZMod m) : σT m (some b) = some (b + 1) := rfl

/-- **`T`-permutation**: `f i (T • τ) = f (σT i) τ`, i.e. `f i (τ + 1) = f (σT i) τ`. -/
lemma f_T_smul [NeZero m] (i : Option (ZMod m)) (τ : ℍ) :
    f m i ((1 : ℝ) +ᵥ τ) = f m (σT m i) τ := by
  cases i with
  | none =>
    simp only [f_none, σT_none]
    have hpt : AInf m • ((1 : ℝ) +ᵥ τ) = (m : ℝ) +ᵥ (AInf m • τ) := by
      apply UpperHalfPlane.ext
      simp only [coe_AInf_smul, UpperHalfPlane.coe_vadd]
      push_cast; ring
    rw [hpt]
    simpa only [j_def, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false,
      Int.cast_natCast] using j_vadd_int (m : ℤ) (AInf m • τ)
  | some b =>
    simp only [f_some, σT_some]
    -- first move the `+1` inside the coset offset: point equality
    have hpt : Acol m b.val • ((1 : ℝ) +ᵥ τ) = Acol m (b.val + 1) • τ := by
      apply UpperHalfPlane.ext
      simp only [coe_Acol_smul, UpperHalfPlane.coe_vadd]
      push_cast; ac_rfl
    rw [hpt]
    -- then reduce `(b.val + 1)` to `(b+1).val` mod m
    exact j_Acol_smul_congr (by simpa only [ZMod.natCast_val, Int.cast_one] using dvd_val_add b 1) τ

/-! ## The `S`-permutation

`S • τ = -1/τ`. The key transfer lemma: if the `GL`-matrix `A` factors as `↑γ * B` with
`γ ∈ SL(2,ℤ)`, then `j (A • τ) = j (B • τ)` (the `SL(2,ℤ)`-factor is absorbed by
`j_smul`). All `S`-orbit identities are instances of a single matrix identity
`coset i · S = γ' · coset (σS i)`. -/

/-- Absorb an `SL(2,ℤ)` left factor of a `GL`-matrix into `j`-invariance. -/
lemma j_matrix_transfer (γ : SL(2, ℤ)) (A B : GL (Fin 2) ℝ) (τ : ℍ)
    (h : A = (γ : GL (Fin 2) ℝ) * B) : j (A • τ) = j (B • τ) := by
  rw [h, mul_smul, ← ModularGroup.sl_moeb]
  exact j_smul γ (B • τ)

/-- Rewrite `f i (S • τ)` as `j` of a single `GL`-matrix acting on `τ` (`coset i · S`). -/
private lemma j_smul_S_mul (A : GL (Fin 2) ℝ) (τ : ℍ) :
    j (A • (ModularGroup.S • τ)) = j ((A * (ModularGroup.S : GL (Fin 2) ℝ)) • τ) := by
  rw [ModularGroup.sl_moeb, mul_smul]

/-- The permutation of the orbit induced by `S`: the involution swapping `none ↔ some 0` and
sending `some b ↦ some (-b⁻¹)` for `b ≠ 0` (needs `m` prime for the field inverse). -/
def sSfun (m : ℕ) [Fact m.Prime] : Option (ZMod m) → Option (ZMod m)
  | none => some 0
  | some b => if b = 0 then none else some (-b⁻¹)

lemma sSfun_involutive [Fact m.Prime] : Function.Involutive (sSfun m) := by
  intro i
  cases i with
  | none => simp [sSfun]
  | some b =>
    by_cases hb : b = 0
    · simp [sSfun, hb]
    · have hb' : -b⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb)
      simp [sSfun, hb, hb', inv_neg, inv_inv]

/-- The `S`-permutation as an `Equiv.Perm`. -/
def σS (m : ℕ) [Fact m.Prime] : Equiv.Perm (Option (ZMod m)) := sSfun_involutive.toPerm

@[simp] lemma σS_apply [Fact m.Prime] (i : Option (ZMod m)) : σS m i = sSfun m i := rfl

/-- **`S`-permutation**: `f i (S • τ) = f (σS i) τ`, i.e. `f i (-1/τ) = f (σS i) τ`.
This is what makes the elementary symmetric functions of the orbit `SL(2,ℤ)`-invariant. -/
lemma f_S_smul [Fact m.Prime] (i : Option (ZMod m)) (τ : ℍ) :
    f m i (ModularGroup.S • τ) = f m (σS m i) τ := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  cases i with
  | none =>
    have htarget : σS m none = some 0 := rfl
    rw [f_none, j_smul_S_mul, htarget, f_some]
    -- matrix identity  AInf · S = S · Acol 0
    refine j_matrix_transfer ModularGroup.S _ (Acol m ((0 : ZMod m).val)) τ ?_
    apply Matrix.GeneralLinearGroup.ext
    simp [Fin.forall_fin_two, val_AInf, val_Acol, Matrix.mul_apply, Fin.sum_univ_two,
      ModularGroup.coe_S]
  | some b =>
    by_cases hb : b = 0
    · subst hb
      have htarget : σS m (some (0 : ZMod m)) = none := by simp [σS, sSfun]
      rw [f_some, j_smul_S_mul, htarget, f_none]
      -- matrix identity  Acol 0 · S = S · AInf
      refine j_matrix_transfer ModularGroup.S _ (AInf m) τ ?_
      apply Matrix.GeneralLinearGroup.ext
      simp [Fin.forall_fin_two, val_AInf, val_Acol, Matrix.mul_apply, Fin.sum_univ_two,
        ModularGroup.coe_S]
    · have htarget : σS m (some b) = some (-b⁻¹) := by simp [σS, sSfun, hb]
      rw [f_some, j_smul_S_mul, htarget, f_some]
      -- integers  B = b.val,  B' = (-b⁻¹).val,  and the quotient q with  B·B' + 1 = m·q
      set B : ℤ := (b.val : ℤ) with hB
      set B' : ℤ := ((-b⁻¹).val : ℤ) with hB'
      obtain ⟨q, hq⟩ : (m : ℤ) ∣ B * B' + 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hB, hB']
        push_cast [ZMod.natCast_zmod_val]
        rw [mul_neg, mul_inv_cancel₀ hb]; ring
      -- the SL(2,ℤ) transfer matrix  γ' = [[B, -q],[m, -B']],  det = 1
      have hdet : Matrix.det !![B, -q; (m : ℤ), -B'] = 1 := by
        rw [Matrix.det_fin_two_of]; linear_combination -hq
      set γ' : SL(2, ℤ) := ⟨!![B, -q; (m : ℤ), -B'], hdet⟩ with hγ'
      have hγ'coe : (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![B, -q; (m : ℤ), -B'] := by rw [hγ']
      refine j_matrix_transfer γ' _ (Acol m B') τ ?_
      have hqR : (B : ℝ) * (B' : ℝ) - (q : ℝ) * (m : ℝ) = -1 := by
        have h : (B : ℝ) * B' + 1 = m * q := by exact_mod_cast hq
        linear_combination h
      -- matrix identity  Acol B · S = γ' · Acol B'
      apply Matrix.GeneralLinearGroup.ext
      simp [Fin.forall_fin_two, val_Acol, Matrix.mul_apply, Fin.sum_univ_two,
        ModularGroup.coe_S, hγ'coe, mul_comm]
      simpa only [sub_eq_add_neg] using hqR.symm

/-! ## q-expansions in the base variable `w = exp(2πiτ/m)`

The clean formulation of decision point 2: everything is a genuine power series in the
honest holomorphic function `w = wParam m τ = exp(2πiτ/m)` (no root-taking), with the
`m`-th root of unity `ζ = zetaM m = exp(2πi/m)`. The nome factorizes on each coset point,
and composing `JFunction`'s integer expansion `hasSum_j_mul_q` yields the coefficientwise
`HasSum` statements consumed by `ModularPolynomialQ.lean`'s `(B3)`. -/

/-- The base variable `w = exp(2πiτ/m)`: an honest holomorphic function of `τ`
(no `q^{1/m}`), with `w^m = q τ`. -/
def wParam (m : ℕ) (τ : ℍ) : ℂ := Complex.exp (2 * π * Complex.I * (τ : ℂ) / m)

/-- The `m`-th root of unity `ζ = exp(2πi/m)`. -/
def zetaM (m : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / m)

lemma wParam_ne_zero (τ : ℍ) : wParam m τ ≠ 0 := Complex.exp_ne_zero _

lemma zetaM_ne_zero : zetaM m ≠ 0 := Complex.exp_ne_zero _

/-- `w^m = q τ`: raising the base variable to the `m`-th power recovers the ordinary nome. -/
lemma wParam_pow_m [NeZero m] (τ : ℍ) : wParam m τ ^ m = q τ := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [wParam, q_eq, ← Complex.exp_nat_mul]
  congr 1
  field_simp

/-- `ζ^m = 1`. -/
lemma zetaM_pow_m [NeZero m] : zetaM m ^ m = 1 := by
  rw [zetaM, ← Complex.exp_nat_mul]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [show (m : ℂ) * (2 * π * Complex.I / m) = 2 * π * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

/-- The nome on the `b`-coset point factorizes as `ζ^b · w`: `q ((τ+b)/m) = ζ^b · w`. -/
lemma q_Acol_smul [NeZero m] (b : ℤ) (τ : ℍ) :
    q (Acol m b • τ) = zetaM m ^ b * wParam m τ := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [q_eq, coe_Acol_smul, zetaM, wParam, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- The nome on the `∞`-coset point is `w^{m²}`: `q (m·τ) = w^{m²}`. -/
lemma q_AInf_smul [NeZero m] (τ : ℍ) :
    q (AInf m • τ) = wParam m τ ^ (m ^ 2) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [q_eq, coe_AInf_smul, wParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- **q-expansion of the `b`-coset function** in `(ζ^b·w)`: the `HasSum` obtained from
`JFunction`'s integer `j`-expansion. The `b`-dependence is exactly `ζ^{b·n}` inside
`(ζ^b w)^n`, which powers the root-of-unity averaging of `(B3)`. -/
lemma hasSum_f_some [NeZero m] (b : ZMod m) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n jqInt : ℤ) : ℂ)
        * (zetaM m ^ (b.val : ℤ) * wParam m τ) ^ n)
      (f m (some b) τ * (zetaM m ^ (b.val : ℤ) * wParam m τ)) := by
  have h := hasSum_j_mul_q (Acol m (b.val : ℤ) • τ)
  rw [q_Acol_smul] at h
  simpa only [f_some] using h

/-- **q-expansion of the `∞`-coset function** in `w^{m²}`. -/
lemma hasSum_f_none [NeZero m] (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n jqInt : ℤ) : ℂ) * (wParam m τ ^ (m ^ 2)) ^ n)
      (f m none τ * wParam m τ ^ (m ^ 2)) := by
  have h := hasSum_j_mul_q (AInf m • τ)
  rw [q_AInf_smul] at h
  simpa only [f_none] using h

/-! ## Master statement: `SL(2,ℤ)`-invariance of the orbit's symmetric functions

Since `S` and `T` generate `SL(2,ℤ)`, the fact that both permute the multiset `{f i τ}`
(the `S`/`T`-permutation lemmas above) makes every symmetric function of the orbit
`SL(2,ℤ)`-invariant. We record the two consequences `ModularPolynomialQ.lean`'s `(B3)`/`(B4)`
consume directly: any product (e.g. `∏ (X - f i)`, the elementary symmetric generating
polynomial) and any sum (e.g. `∑ (f i)^k`, the power sums) of the orbit values is unchanged
by each generator. -/

/-- Any product over the orbit is `T`-invariant. -/
lemma prod_orbit_T_smul [NeZero m] {M : Type*} [CommMonoid M] (g : ℂ → M) (τ : ℍ) :
    ∏ i, g (f m i ((1 : ℝ) +ᵥ τ)) = ∏ i, g (f m i τ) := by
  simp_rw [f_T_smul]
  exact Equiv.prod_comp (σT m) (fun i ↦ g (f m i τ))

/-- Any sum over the orbit is `T`-invariant (e.g. the power sums `∑ (f i)^k`). -/
lemma sum_orbit_T_smul [NeZero m] {M : Type*} [AddCommMonoid M] (g : ℂ → M) (τ : ℍ) :
    ∑ i, g (f m i ((1 : ℝ) +ᵥ τ)) = ∑ i, g (f m i τ) := by
  simp_rw [f_T_smul]
  exact Equiv.sum_comp (σT m) (fun i ↦ g (f m i τ))

/-- Any product over the orbit is `S`-invariant. -/
lemma prod_orbit_S_smul [Fact m.Prime] {M : Type*} [CommMonoid M] (g : ℂ → M) (τ : ℍ) :
    ∏ i, g (f m i (ModularGroup.S • τ)) = ∏ i, g (f m i τ) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  simp_rw [f_S_smul]
  exact Equiv.prod_comp (σS m) (fun i ↦ g (f m i τ))

/-- Any sum over the orbit is `S`-invariant (e.g. the power sums `∑ (f i)^k`). -/
lemma sum_orbit_S_smul [Fact m.Prime] {M : Type*} [AddCommMonoid M] (g : ℂ → M) (τ : ℍ) :
    ∑ i, g (f m i (ModularGroup.S • τ)) = ∑ i, g (f m i τ) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  simp_rw [f_S_smul]
  exact Equiv.sum_comp (σS m) (fun i ↦ g (f m i τ))

end Chudnovsky

end PortFile_4


-- ==================== SingularModuli\ModularPolynomialQ.lean ====================

section PortFile_5

/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
-/


/-!
# The modular polynomial `Φ_m ∈ ℚ[X, Y]` (Phase C, chunks B3–B5)

Third file of Track 1 of Phase C (see `Playground/Pi/PhaseC-PLAN.md`, §3.1 sub-lemmas
`(B3)`–`(B5)`, §6.4). This is the **keystone** of the whole singular-moduli program: every
downstream statement funnels through the identity `Φ_m(X, j τ) = ∏_i (X − f_i τ)` with
`ℚ`-coefficients, and no route avoids it.

For a **prime** `m` (`m` is kept generic here) the file
builds, from the `m`-isogeny coset orbit `f m i` of `CosetOrbit.lean`:

* **(A) Root-of-unity averaging** `sum_zetaM_zpow_mul`
  (`∑_{b : ZMod m} ζ^{b·n} = m·[m ∣ n]`), the arithmetic heart of `(B3)`: it kills every
  power of the base variable `w` that is not a genuine power of the nome `q = w^m`. Proved
  in full.
* **(B) Power sums** `powerSum m k τ = ∑_i (f m i τ)^k`: `SL(2,ℤ)`-invariance
  (`powerSum_smul`, from the `S`/`T`-permutations of the orbit) and holomorphy
  (`mdifferentiable_powerSum`). Proved in full. Likewise the orbit polynomial
  `orbitPoly m τ = ∏_i (X − f_i τ)` and the `SL(2,ℤ)`-invariance / holomorphy of its
  coefficients (the elementary symmetric functions of the orbit).
* **(B4/B5) The q-expansion principle** `Sk_eq_poly_j` (the critical lemma): an
  `SL(2,ℤ)`-invariant, holomorphic function that is *meromorphic of finite order at the
  cusp with coefficients in a subring `R ⊆ ℂ`* is a polynomial in `j` of bounded degree
  with `R`-coefficients. Proved by **pole-order induction with coefficient tracking**; the
  algebraic heart (leading-coefficient cancellation against `j^N`, coefficients staying in
  `R`) is unconditional, and the two genuinely-analytic primitives — the *removable
  singularity / pole-reduction* step and the *Liouville base case* (bounded + invariant +
  holomorphic ⇒ constant) — are **gated behind explicit hypotheses**, `Valence.lean`-style,
  with their routes documented. (See `PhaseC-PLAN.md` §6.4 / §6.6: the base case is the
  plan-sanctioned single gate.)
* **(B5) Assembly** `PhiQ`: gated on `Sk_eq_poly_j` + the `(B3)` q-expansion structure, the
  modular polynomial `Φ_m ∈ ℚ[X][Y]` with `Φ_m(X, j τ) = ∏_i (X − f_i τ)`.

## Status of the analytic gates (see `PhaseC-PLAN.md` §6.4)

`Sk_eq_poly_j` takes the two analytic facts below as hypotheses; both are proved later in
this file (`liouvilleBaseCase`, `poleReduction`), which gives the unconditional
`Sk_eq_poly_j_closed`. The pieces and their routes:

1. `poleReduction` — the removable-singularity step: subtracting `c·j^N` from a pole-order-`N`
   cusp-meromorphic function yields a pole-order-`(N−1)` one. Route: the cusp function of
   `(h − c j^N)·q^N` is analytic at `0` with value `0`, hence `= w·(analytic)`, so dividing
   by one power of the nome stays bounded. Mathlib: `AnalyticAt`, `cuspFunction`, the
   `qExpansion` ring-hom API of `NumberTheory/ModularForms/QExpansion.lean`.
2. `liouvilleBaseCase` — bounded + `SL(2,ℤ)`-invariant + holomorphic ⇒ constant. Route
   (`PhaseC-PLAN.md` §6.4): descend to the disc via the cusp function, use
   `exists_smul_mem_fd_j` (from `Valence.lean`) to reduce every value to a compact truncation
   of the fundamental domain, and conclude via the open-mapping / clopen argument.
3. `(B3)` q-expansion structure of the power sums (the `w`-averaging producing the honest
   `q`-Laurent expansion with `ℚ`-coefficients and finite pole order) — the input to `PhiQ`,
   documented at `PhiQ`.
-/



namespace Chudnovsky

open UpperHalfPlane Complex ModularForm Finset Polynomial
open scoped Real Manifold MatrixGroups

variable {m : ℕ}

/-! ## (A) Root-of-unity averaging

The clean arithmetic fact powering `(B3)`: summing `ζ^{b·n}` over `b : ZMod m` (with
`ζ = zetaM m = exp(2πi/m)`) gives `m` when `m ∣ n` and `0` otherwise. In the `w`-expansion
of the orbit this averages the coset variable `ζ^b·w` down to the honest nome `q = w^m`. -/

/-- Reindex a sum over `ZMod m` by `ZMod.val` to a sum over `Finset.range m`. -/
lemma sum_zmod_eq_range {M : Type*} [AddCommMonoid M] (m : ℕ) [NeZero m] (g : ℕ → M) :
    ∑ b : ZMod m, g b.val = ∑ k ∈ Finset.range m, g k := by
  apply Finset.sum_nbij' (fun b : ZMod m ↦ b.val) (fun k : ℕ ↦ (k : ZMod m))
  · intro b _; exact Finset.mem_range.mpr (ZMod.val_lt b)
  · intro k _; exact Finset.mem_univ _
  · intro b _; exact ZMod.natCast_rightInverse b
  · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
  · intro b _; rfl

/-- `ζ^n = 1 ↔ m ∣ n` for `ζ = zetaM m` a primitive `m`-th root of unity. -/
lemma zetaM_zpow_eq_one_iff [NeZero m] (n : ℤ) : zetaM m ^ n = 1 ↔ (m : ℤ) ∣ n := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc : (2 * π * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpow : zetaM m ^ n = Complex.exp ((n : ℂ) * (2 * π * Complex.I / m)) := by
    rw [zetaM, ← Complex.exp_int_mul]
  rw [hpow, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (n : ℂ) / m = (k : ℂ) := by
      apply mul_right_cancel₀ hc
      rw [← hk]; ring
    have h3 : (n : ℂ) = ((m * k : ℤ) : ℂ) := by
      rw [(div_eq_iff hm).mp h2]; push_cast; ring
    exact_mod_cast h3
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp

/-- **Root-of-unity averaging** `∑_{b : ZMod m} ζ^{b·n} = m·[m ∣ n]`. The `ζ^{bn}` factor
is exactly the `b`-dependence of the `w`-expansion of the coset orbit (`hasSum_f_some`), so
this lemma is what makes the power sums have honest `q`-Laurent expansions in `(B3)`. -/
lemma sum_zetaM_zpow_mul [NeZero m] (n : ℤ) :
    ∑ b : ZMod m, zetaM m ^ ((b.val : ℤ) * n) = if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have hval : ∀ b : ZMod m, zetaM m ^ ((b.val : ℤ) * n) = (zetaM m ^ n) ^ b.val := by
    intro b
    rw [mul_comm, zpow_mul, zpow_natCast]
  simp_rw [hval]
  rw [sum_zmod_eq_range m (fun k ↦ (zetaM m ^ n) ^ k)]
  by_cases hdvd : (m : ℤ) ∣ n
  · rw [if_pos hdvd, (zetaM_zpow_eq_one_iff n).mpr hdvd]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hdvd]
    have hx1 : zetaM m ^ n ≠ 1 := fun h ↦ hdvd ((zetaM_zpow_eq_one_iff n).mp h)
    rw [geom_sum_eq hx1]
    have hxm : (zetaM m ^ n) ^ m = 1 := by
      rw [← zpow_natCast (zetaM m ^ n) m, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        zetaM_pow_m, one_zpow]
    rw [hxm, sub_self, zero_div]

/-! ## `SL(2,ℤ)`-invariance from the `S`, `T` generators

A plain function `h : ℍ → ℂ` invariant under the two generators `S`, `T` is invariant under
all of `SL(2,ℤ)` — the invariant matrices form a subgroup containing the generators. -/

/-- If `h` is invariant under `S` and `T` then it is invariant under all of `SL(2,ℤ)`. -/
lemma invariant_of_S_T {h : ℍ → ℂ}
    (hS : ∀ τ : ℍ, h (ModularGroup.S • τ) = h τ)
    (hT : ∀ τ : ℍ, h (ModularGroup.T • τ) = h τ)
    (γ : SL(2, ℤ)) (τ : ℍ) : h (γ • τ) = h τ := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∀ σ : ℍ, h (g • σ) = h σ}
      one_mem' := fun σ ↦ by rw [one_smul]
      mul_mem' := fun {a b} ha hb σ ↦ by rw [mul_smul, ha, hb]
      inv_mem' := fun {a} ha σ ↦ by
        have hh := ha (a⁻¹ • σ)
        rw [smul_inv_smul] at hh
        exact hh.symm }
  have hle : Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) ≤ H := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact hle (Subgroup.mem_top γ) τ

/-! ## (B) Power sums of the orbit

`powerSum m k τ = ∑_i (f m i τ)^k`. Being a symmetric function of the `SL(2,ℤ)`-permuted
orbit, it is `SL(2,ℤ)`-invariant; being a finite sum of powers of the holomorphic `f_i`, it
is holomorphic. -/

/-- The `k`-th power sum `∑_i (f m i τ)^k` of the coset orbit. -/
def powerSum (m : ℕ) [NeZero m] (k : ℕ) (τ : ℍ) : ℂ := ∑ i : Option (ZMod m), (f m i τ) ^ k

/-- `T`-invariance of the power sums (from `sum_orbit_T_smul`). -/
lemma powerSum_T [NeZero m] (k : ℕ) (τ : ℍ) :
    powerSum m k (ModularGroup.T • τ) = powerSum m k τ := by
  rw [modular_T_smul]
  exact sum_orbit_T_smul (fun z ↦ z ^ k) τ

/-- `S`-invariance of the power sums (from `sum_orbit_S_smul`; needs `m` prime). -/
lemma powerSum_S [Fact m.Prime] (k : ℕ) (τ : ℍ) :
    powerSum m k (ModularGroup.S • τ) = powerSum m k τ := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  exact sum_orbit_S_smul (fun z ↦ z ^ k) τ

/-- **`SL(2,ℤ)`-invariance of the power sums.** -/
lemma powerSum_smul [Fact m.Prime] (k : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    powerSum m k (γ • τ) = powerSum m k τ :=
  invariant_of_S_T (powerSum_S k) (powerSum_T k) γ τ

/-- Each power sum is holomorphic on `ℍ`. -/
lemma mdifferentiable_powerSum [NeZero m] (k : ℕ) : MDiff (powerSum m k) := by
  have heq : powerSum m k = ∑ i : Option (ZMod m), (fun τ : ℍ ↦ (f m i τ) ^ k) := by
    funext τ; simp only [powerSum, Fintype.sum_option, f_none, j_def, f_some, ZMod.natCast_val,
      Finset.sum_apply]
  rw [heq]
  exact MDifferentiable.sum (fun i _ ↦ (mdifferentiable_f i).pow k)

/-! ## (B) The orbit polynomial `∏_i (X − f_i τ)`

The generating polynomial of the orbit; its coefficients are (up to sign) the elementary
symmetric functions of `{f_i τ}`, which are `SL(2,ℤ)`-invariant and holomorphic. -/

/-- The orbit polynomial `∏_i (X − f_i τ) ∈ ℂ[X]`. -/
def orbitPoly (m : ℕ) [NeZero m] (τ : ℍ) : Polynomial ℂ :=
  ∏ i : Option (ZMod m), (X - C (f m i τ))

/-- The orbit polynomial is monic of degree `m + 1`. -/
lemma orbitPoly_monic [NeZero m] (τ : ℍ) : (orbitPoly m τ).Monic :=
  monic_prod_X_sub_C _ _

/-- The orbit polynomial is `S`-invariant. -/
lemma orbitPoly_S [Fact m.Prime] (τ : ℍ) :
    orbitPoly m (ModularGroup.S • τ) = orbitPoly m τ :=
  prod_orbit_S_smul (fun z ↦ X - C z) τ

/-- The orbit polynomial is `T`-invariant. -/
lemma orbitPoly_T [NeZero m] (τ : ℍ) :
    orbitPoly m (ModularGroup.T • τ) = orbitPoly m τ := by
  rw [modular_T_smul]; exact prod_orbit_T_smul (fun z ↦ X - C z) τ

/-- **`SL(2,ℤ)`-invariance of every coefficient** of the orbit polynomial: the coset orbit is
permuted by `γ`, so the product `∏_i (X − f_i τ)` — and hence each coefficient (an elementary
symmetric function of the orbit) — is unchanged. -/
lemma orbitPoly_smul [Fact m.Prime] (γ : SL(2, ℤ)) (τ : ℍ) :
    orbitPoly m (γ • τ) = orbitPoly m τ := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  ext n
  refine invariant_of_S_T (h := fun σ ↦ (orbitPoly m σ).coeff n) ?_ ?_ γ τ
  · intro σ; rw [orbitPoly_S σ]
  · intro σ; rw [orbitPoly_T σ]

/-! ### Holomorphy of the elementary symmetric functions

Each coefficient of `∏_i (X − C (a i τ))` is a polynomial expression in the holomorphic
`a i τ`, hence holomorphic. Proved by induction on the index finset (all coefficients at
once). -/

/-- Every coefficient of a product `∏_{i ∈ s} (X − C (a i τ))` of monic linear factors with
holomorphic roots `a i` is a holomorphic function of `τ`. -/
lemma mdifferentiable_coeff_prod_X_sub_C {ι : Type*} (a : ι → ℍ → ℂ)
    (ha : ∀ i, MDiff (a i)) (s : Finset ι) :
    ∀ n : ℕ, MDiff (fun τ : ℍ ↦ ((∏ i ∈ s, (X - C (a i τ))).coeff n : ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro n
    have hconst : (fun τ : ℍ ↦ ((∏ i ∈ (∅ : Finset ι), (X - C (a i τ))).coeff n : ℂ))
        = fun _ : ℍ ↦ (if n = 0 then (1 : ℂ) else 0) := by
      funext τ; simp only [prod_empty, coeff_one]
    rw [hconst]
    exact mdifferentiable_const
  | insert j s hj ih =>
    intro n
    -- coefficient of a linear factor is holomorphic
    have hc : ∀ p : ℕ, MDiff (fun τ : ℍ ↦ ((X - C (a j τ)).coeff p : ℂ)) := by
      intro p
      have heq : (fun τ : ℍ ↦ ((X - C (a j τ)).coeff p : ℂ))
          = fun τ : ℍ ↦ ((if 1 = p then (1 : ℂ) else 0) - (if p = 0 then a j τ else 0)) := by
        funext τ; simp only [coeff_sub, coeff_X, coeff_C]
      rw [heq]
      have h1 : MDiff (fun _ : ℍ ↦ (if 1 = p then (1 : ℂ) else 0)) := mdifferentiable_const
      have h2 : MDiff (fun τ : ℍ ↦ (if p = 0 then a j τ else 0)) := by
        by_cases hp0 : p = 0
        · simp only [hp0, ite_true]; exact ha j
        · simp only [hp0, ite_false]; exact mdifferentiable_const
      exact h1.sub h2
    -- expand the product coefficient via `coeff_mul` into a Pi-sum of holomorphic terms
    have hexp : (fun τ : ℍ ↦ ((∏ i ∈ insert j s, (X - C (a i τ))).coeff n : ℂ))
        = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            (fun τ : ℍ ↦ (X - C (a j τ)).coeff x.1 * (∏ i ∈ s, (X - C (a i τ))).coeff x.2) := by
      funext τ
      rw [Finset.prod_insert hj, coeff_mul, Finset.sum_apply]
    rw [hexp]
    exact MDifferentiable.sum (fun (x : ℕ × ℕ) _ ↦ (hc x.1).mul (ih x.2))

/-- Each coefficient of the orbit polynomial is a holomorphic function of `τ`. -/
lemma mdifferentiable_orbitPoly_coeff [NeZero m] (n : ℕ) :
    MDiff (fun τ : ℍ ↦ (orbitPoly m τ).coeff n) :=
  mdifferentiable_coeff_prod_X_sub_C (fun i ↦ f m i)
    (fun i ↦ mdifferentiable_f i) Finset.univ n

/-! ## (B4/B5) The q-expansion principle `Sk_eq_poly_j`

The critical lemma of the whole singular-moduli program (`PhaseC-PLAN.md` §6.4). It says:
an `SL(2,ℤ)`-invariant, holomorphic function that is *meromorphic of finite order at the
cusp with coefficients in a subring `R ⊆ ℂ`* equals a polynomial in `j` of bounded degree
with `R`-coefficients. The proof is a **pole-order downward induction with coefficient
tracking**: the leading Laurent coefficient `c` lies in `R`; since `j = q⁻¹(1 + 744q + …)`
is monic with integer q-expansion, `h − c·jᴺ` has strictly smaller pole order while keeping
`R`-coefficients; the base case `N = 0` is bounded + invariant + holomorphic, hence
constant (Liouville).

### Cusp-meromorphy data

We package "meromorphic at the cusp, pole order `≤ N`, coefficients in `R`" as the property
that `τ ↦ h τ · q τ ^ N` is a genuine holomorphic q-expansion function (`1`-periodic on the
disc side, holomorphic on `ℍ`, bounded at `i∞`) whose q-expansion has all coefficients in
`R`. Then `h = q⁻ᴺ · (that holomorphic function)` is exactly a Laurent series of pole order
`≤ N` with `R`-coefficients. -/

/-- `h` is *cusp-meromorphic of pole order `≤ N` with `R`-coefficients*: the product
`h · qᴺ` is a holomorphic function with a `q`-expansion whose coefficients all lie in the
subring `R ⊆ ℂ`. -/
structure IsCuspMeroR (h : ℍ → ℂ) (N : ℕ) (R : Subring ℂ) : Prop where
  periodic : Function.Periodic ((fun τ : ℍ ↦ h τ * q τ ^ N) ∘ ofComplex) 1
  holo : MDiff (fun τ : ℍ ↦ h τ * q τ ^ N)
  bdd : IsBoundedAtImInfty (fun τ : ℍ ↦ h τ * q τ ^ N)
  coeff_mem : ∀ n, (qExpansion 1 (fun τ : ℍ ↦ h τ * q τ ^ N)).coeff n ∈ R

/-- The leading Laurent coefficient of a cusp-meromorphic function of pole order `≤ N`:
the constant q-expansion coefficient of `h · qᴺ` (i.e. the coefficient of `q⁻ᴺ` in `h`). -/
def cuspLeadCoeff (h : ℍ → ℂ) (N : ℕ) : ℂ :=
  (qExpansion 1 (fun τ : ℍ ↦ h τ * q τ ^ N)).coeff 0

/-
Analytic gate 1 — the Liouville base case (`PhaseC-PLAN.md` §6.4), proved below as `liouvilleBaseCase`.

`liouvilleBaseCase` below is the plan-sanctioned base-case gate (`PhaseC-PLAN.md` §6.4): a
bounded, `SL(2,ℤ)`-invariant, holomorphic function on `ℍ` is constant. Route to discharge it:

  * `IsCuspMeroR h 0 R` gives that `h` itself is `1`-periodic, holomorphic and bounded at
    `i∞`, so its cusp function `H := cuspFunction 1 h` is analytic on the unit disc
    (`analyticAt_cuspFunction_zero`) and `h τ = H (q τ)` with `q τ → 0` at `i∞`.
  * `SL(2,ℤ)`-invariance + `exists_smul_mem_fd_j` (`Valence.lean`) reduce every value of `h`
    to the closed fundamental domain; splitting `𝒟` into the compact truncation
    `𝒟 ∩ {Im ≤ T}` and the cusp neighbourhood `{Im > T}` (where `h = H ∘ q` with `q` in a
    small disc), `h(ℍ)` is contained in a compact set.
  * If `h` were nonconstant, `H` would be a nonconstant analytic function, hence open
    (open-mapping theorem), so `H(disc)` — which contains `h(ℍ)` — would be open; a nonempty
    open *and* compact subset of the connected space `ℂ` is impossible. Hence `h` is constant,
    equal to its q-expansion constant term `= cuspLeadCoeff h 0 ∈ R`.

Mathlib assets: `analyticAt_cuspFunction_zero`, `cuspFunction_apply_zero`,
`AnalyticAt.eventually_eq_or_...`/open-mapping (`Analysis/Complex/OpenMapping`),
`ModularGroup.exists_smul_mem_fd`, compactness of the truncated fundamental domain.

Analytic gate 2 — the pole-reduction / removable-singularity step, proved further below as `poleReduction`.

`poleReduction` below states that subtracting `c · j^{N+1}` (with `c` the leading Laurent
coefficient) from a pole-order-`(N+1)` cusp-meromorphic function yields a pole-order-`N`
one, still with `R`-coefficients. Route: the cusp function of `(h − c·j^{N+1})·q^{N+1}`
equals `cuspFunction(h·q^{N+1}) − c·(jqInt)^{N+1}`-expansion, which is analytic at `0` with
value `c − c·1 = 0` (using `constantCoeff_jqInt = 1` from `JFunction.lean`); an analytic
germ vanishing at `0` is `w · (analytic)`, so dividing by one power of the nome keeps the
function bounded, giving `IsCuspMeroR … N R`. Coefficient tracking: the `q`-expansion of the
reduced `h·q^{N+1}` is `qExpansion(h·q^{N+1}) − c·(jqInt)^{N+1}` (a difference of `R`-series,
since `jqInt` has ℤ-coefficients and `ℤ ⊆ R`), and dividing by `X` shifts coefficients,
staying in `R`. Mathlib assets: the `qExpansion` ring-hom API (`qExpansion_mul`,
`qExpansion_sub`, `qExpansion_smul`) of `NumberTheory/ModularForms/QExpansion.lean`, and
`PowerSeries.X`-cancellation. This is the "coefficient-tracking" bookkeeping of §6.4.
-/

/-- **Liouville base case (analytic gate 1 — now discharged).** A holomorphic, `SL(2,ℤ)`-invariant
function on `ℍ` that is cusp-meromorphic of pole order `≤ 0` with `R`-coefficients (i.e.
`1`-periodic, holomorphic and bounded at `i∞`, its q-expansion having coefficients in `R`)
is **constant**, and its
value is the q-expansion constant term, which lies in `R`.

**Route** (maximum modulus, `PhaseC-PLAN.md` §6.4). Descend to the unit disc via the cusp function
`H := cuspFunction 1 h`, which is analytic on `Metric.ball 0 1`
(`differentiableOn_cuspFunction_ball`) and satisfies `H (q τ) = h τ` (`eq_cuspFunction`). By
`SL(2,ℤ)`-invariance and the fundamental-domain
reduction `ModularGroup.exists_smul_mem_fd`, every value `H z` on the punctured disc is *matched in
modulus* by a value `H w` with `‖w‖ ≤ e^{-π}`: the pre-image `τ` of `z ≠ 0` moves into `𝒟`, where
`3 ≤ 4·(Im)²` forces `Im ≥ 1/2` and hence `‖q‖ ≤ e^{-π}`. The maximum-modulus principle in the form
`Complex.eq_const_of_exists_le` then makes `H` constant on the whole disc, so `h τ = H 0`; and
`H 0 = (qExpansion 1 h).coeff 0 ∈ R` by `cuspFunction_apply_zero` / `qExpansion_coeff_zero`. -/
theorem liouvilleBaseCase (R : Subring ℂ) (h : ℍ → ℂ)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ) (hholo : MDiff h)
    (hmero : IsCuspMeroR h 0 R) :
    ∃ c ∈ R, ∀ τ : ℍ, h τ = c := by
  -- `IsCuspMeroR h 0 R` is data about `h` itself (the `q⁰` factor is `1`)
  have hfun : (fun τ : ℍ ↦ h τ * q τ ^ 0) = h := by funext τ; rw [pow_zero, mul_one]
  have hper : Function.Periodic (h ∘ ofComplex) 1 := by
    have := hmero.periodic; rwa [hfun] at this
  have hbdd : IsBoundedAtImInfty h := by
    have := hmero.bdd; rwa [hfun] at this
  have hcoeff : (qExpansion 1 h).coeff 0 ∈ R := by
    have := hmero.coeff_mem 0; rwa [hfun] at this
  -- the cusp function `H = cuspFunction 1 h` and the identity `H (q τ) = h τ`
  have heqH : ∀ τ : ℍ, cuspFunction 1 h (q τ) = h τ := fun τ ↦
    eq_cuspFunction τ one_ne_zero hper
  have hanaAt : AnalyticAt ℂ (cuspFunction 1 h) 0 :=
    analyticAt_cuspFunction_zero one_pos hper hholo hbdd
  have hdiff : DifferentiableOn ℂ (cuspFunction 1 h) (Metric.ball 0 1) :=
    differentiableOn_cuspFunction_ball one_pos hper hholo hbdd
  -- radius data for the truncated fundamental domain
  have hr_nn : (0 : ℝ) ≤ Real.exp (-π) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-π) < 1 := by
    rw [Real.exp_lt_one_iff]; exact neg_lt_zero.mpr Real.pi_pos
  -- the maximum-modulus hypothesis: every disc value is matched on `closedBall 0 e^{-π}`
  have hmax : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ w ∈ Metric.closedBall (0 : ℂ) (Real.exp (-π)),
      ‖cuspFunction 1 h z‖ ≤ ‖cuspFunction 1 h w‖ := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    by_cases hz0 : z = 0
    · exact ⟨0, Metric.mem_closedBall_self hr_nn, le_of_eq (by rw [hz0])⟩
    · -- realise `z` as `q τ`, then reduce `τ` into the fundamental domain `𝒟`
      have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hz hz0
      have hqτ : q (UpperHalfPlane.mk (Function.Periodic.invQParam 1 z) him) = z := by
        change Function.Periodic.qParam 1
          ((UpperHalfPlane.mk (Function.Periodic.invQParam 1 z) him : ℍ) : ℂ) = z
        rw [UpperHalfPlane.coe_mk]
        exact Function.Periodic.qParam_right_inv one_ne_zero hz0
      set τ : ℍ := UpperHalfPlane.mk (Function.Periodic.invQParam 1 z) him
      obtain ⟨γ, hmem⟩ := ModularGroup.exists_smul_mem_fd τ
      refine ⟨q (γ • τ), ?_, ?_⟩
      · -- `Im (γ • τ) ≥ 1/2` in `𝒟`, hence `‖q (γ • τ)‖ ≤ e^{-π}`
        rw [mem_closedBall_zero_iff, norm_q]
        have him_half : (1 : ℝ) / 2 ≤ (γ • τ).im := by
          nlinarith only [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hmem, (γ • τ).im_pos]
        apply Real.exp_le_exp.mpr
        linear_combination 2 * mul_le_mul_of_nonneg_left him_half Real.pi_pos.le
      · -- moduli match: `‖H z‖ = ‖h τ‖ = ‖h (γ • τ)‖ = ‖H (q (γ • τ))‖`
        rw [← hqτ, heqH τ, heqH (γ • τ), hinv γ τ]
  -- maximum modulus principle: `H` is constant on the disc with value `H 0`
  have hconst := eq_const_of_exists_le hdiff hr_nn hr_lt hmax
  -- identify `H 0` with the `q`-expansion constant term (which lies in `R`)
  have hH0 : cuspFunction 1 h 0 = (qExpansion 1 h).coeff 0 := by
    rw [cuspFunction_apply_zero one_pos hanaAt hper, qExpansion_coeff_zero one_pos hanaAt hper]
  refine ⟨(qExpansion 1 h).coeff 0, hcoeff, fun τ ↦ ?_⟩
  have hzb : q τ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (norm_q_lt_one τ)
  have hval := hconst hzb
  rw [Function.const_apply] at hval
  rw [← heqH τ, hval, hH0]

/-- **The q-expansion principle (critical lemma `Sk_eq_poly_j`), gated on the two analytic
primitives.** Any `SL(2,ℤ)`-invariant holomorphic function `h` that is cusp-meromorphic of
pole order `≤ N` with `R`-coefficients equals a polynomial in `j` of degree `≤ N` with all
coefficients in the subring `R`. The **pole-order downward induction with coefficient
tracking** is proved here in full; the two genuinely-analytic inputs — the Liouville base
case (`base`) and the removable-singularity pole-reduction step (`step`) — are taken as
hypotheses here (routes in the gate notes above); `Sk_eq_poly_j_closed` below supplies both. -/
theorem Sk_eq_poly_j
    (base : ∀ (R : Subring ℂ) (h : ℍ → ℂ),
      (∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ) → MDiff h → IsCuspMeroR h 0 R →
        ∃ c ∈ R, ∀ τ : ℍ, h τ = c)
    (step : ∀ (N : ℕ) (R : Subring ℂ) (h : ℍ → ℂ),
      (∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ) → MDiff h → IsCuspMeroR h (N + 1) R →
        IsCuspMeroR (fun τ ↦ h τ - cuspLeadCoeff h (N + 1) * (j τ) ^ (N + 1)) N R) :
    ∀ (N : ℕ) (R : Subring ℂ) (h : ℍ → ℂ),
      (∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ) → MDiff h → IsCuspMeroR h N R →
      ∃ P : Polynomial ℂ, (∀ i, P.coeff i ∈ R) ∧ P.natDegree ≤ N ∧
        ∀ τ : ℍ, h τ = P.eval (j τ) := by
  intro N
  induction N with
  | zero =>
    intro R h hinv hholo hmero
    obtain ⟨c, hcR, hc⟩ := base R h hinv hholo hmero
    refine ⟨C c, ?_, ?_, ?_⟩
    · intro i
      rw [coeff_C]
      split
      · exact hcR
      · exact R.zero_mem
    · simp [natDegree_C]
    · intro τ; rw [hc τ, eval_C]
  | succ N ih =>
    intro R h hinv hholo hmero
    set c : ℂ := cuspLeadCoeff h (N + 1) with hc_def
    have hcR : c ∈ R := hmero.coeff_mem 0
    -- the reduced function `h' = h - c·j^{N+1}`
    set h' : ℍ → ℂ := fun τ ↦ h τ - c * (j τ) ^ (N + 1) with hh'_def
    have hinv' : ∀ (γ : SL(2, ℤ)) (τ : ℍ), h' (γ • τ) = h' τ := by
      intro γ τ
      simp only [hh'_def, hinv γ τ, j_smul γ τ]
    have hholo' : MDiff h' := by
      have : MDiff (fun τ : ℍ ↦ c * (j τ) ^ (N + 1)) :=
        mdifferentiable_const.mul (mdifferentiable_j.pow (N + 1))
      exact hholo.sub this
    have hmero' : IsCuspMeroR h' N R := step N R h hinv hholo hmero
    obtain ⟨P', hP'coeff, hP'deg, hP'eval⟩ := ih R h' hinv' hholo' hmero'
    -- assemble `P = P' + c·X^{N+1}`
    refine ⟨P' + C c * X ^ (N + 1), ?_, ?_, ?_⟩
    · intro i
      rw [coeff_add, coeff_C_mul, coeff_X_pow]
      refine R.add_mem (hP'coeff i) (R.mul_mem hcR ?_)
      split
      · exact R.one_mem
      · exact R.zero_mem
    · refine (natDegree_add_le _ _).trans ?_
      refine max_le (hP'deg.trans (Nat.le_succ N)) ?_
      refine (natDegree_mul_le).trans ?_
      simp [natDegree_C]
    · intro τ
      rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, ← hP'eval τ]
      simp only [hh'_def]
      ring

/-- **The q-expansion principle with the Liouville base case discharged.** Since
`liouvilleBaseCase` closes the base-case gate of `Sk_eq_poly_j`, only the pole-reduction /
removable-singularity step `step` remains as a hypothesis: any `SL(2,ℤ)`-invariant holomorphic `h`
that is cusp-meromorphic of pole order `≤ N` with `R`-coefficients equals a degree-`≤ N` polynomial
in `j` with coefficients in `R`. -/
theorem Sk_eq_poly_j_of_step
    (step : ∀ (N : ℕ) (R : Subring ℂ) (h : ℍ → ℂ),
      (∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ) → MDiff h → IsCuspMeroR h (N + 1) R →
        IsCuspMeroR (fun τ ↦ h τ - cuspLeadCoeff h (N + 1) * (j τ) ^ (N + 1)) N R) :
    ∀ (N : ℕ) (R : Subring ℂ) (h : ℍ → ℂ),
      (∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ) → MDiff h → IsCuspMeroR h N R →
      ∃ P : Polynomial ℂ, (∀ i, P.coeff i ∈ R) ∧ P.natDegree ≤ N ∧
        ∀ τ : ℍ, h τ = P.eval (j τ) :=
  Sk_eq_poly_j liouvilleBaseCase step

/-! ## (B5) Assembly: the modular polynomial `Φ_m ∈ ℚ[X][Y]`

The `SL(2,ℤ)`-invariant coefficients of `orbitPoly m τ = ∏_i (X − f_i τ)` are the elementary
symmetric functions of the orbit. Feeding each (via Newton's identities from the power sums,
plus `Sk_eq_poly_j`) to the q-expansion principle expresses it as a `ℚ`-polynomial in `j`.
Packaging those `ℚ`-polynomials as the `Y`-coefficients yields `Φ_m ∈ ℚ[Y][X]` with the
defining identity `Φ_m(X, j τ) = ∏_i (X − f_i τ)`.

Here we deliver the **final packaging step** unconditionally: given the per-coefficient
`ℚ`-rationality (`hrat`, the output of `(B3)` + `Sk_eq_poly_j`), we build `Φ_m` and prove the
identity. -/

/-- Specialization of a `ℚ[Y][X]`-polynomial at `Y = Y₀ ∈ ℂ`: map each `ℚ[Y]`-coefficient to
its value at `Y₀`, landing in `ℂ[X]`. Applied at `Y₀ = j τ` this is `Φ_m(X, j τ)`. -/
def specializeY (Y₀ : ℂ) : Polynomial (Polynomial ℚ) →+* Polynomial ℂ :=
  Polynomial.mapRingHom (Polynomial.aeval Y₀).toRingHom

/-- The degree of the orbit polynomial is at most `m + 1` (it is the product of `m + 1`
linear factors). -/
lemma orbitPoly_natDegree_le [NeZero m] (τ : ℍ) : (orbitPoly m τ).natDegree ≤ m + 1 := by
  rw [orbitPoly]
  refine (natDegree_prod_le Finset.univ (fun i ↦ X - C (f m i τ))).trans ?_
  refine (Finset.sum_le_sum (fun i _ ↦ natDegree_X_sub_C_le (f m i τ))).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_option, ZMod.card]

/-- **The modular polynomial `Φ_m ∈ ℚ[Y][X]`, assembled from the per-coefficient
`ℚ`-rationality.** Given that each coefficient of `∏_i (X − f_i τ)` is a `ℚ`-polynomial in
`j τ` (the output of `(B3)` + `Sk_eq_poly_j`), there is `Φ_m ∈ ℚ[Y][X]` with the keystone
identity `∏_i (X − f_i τ) = Φ_m(X, j τ)` for every `τ`. This is the object consumed by
`ModularPolynomialZ.lean` / `Rationality.lean` / `MasserA1.lean`. -/
theorem exists_PhiQ [Fact m.Prime]
    (hrat : ∀ n : ℕ, ∃ Q : Polynomial ℚ, ∀ τ : ℍ,
      (orbitPoly m τ).coeff n = (Polynomial.aeval (j τ)) Q) :
    ∃ PhiQ : Polynomial (Polynomial ℚ),
      ∀ τ : ℍ, orbitPoly m τ = specializeY (j τ) PhiQ := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  choose Q hQ using hrat
  refine ⟨∑ n ∈ Finset.range (m + 2), C (Q n) * X ^ n, ?_⟩
  -- coefficients of the packaged polynomial
  have hPcoeff : ∀ k : ℕ, (∑ n ∈ Finset.range (m + 2), C (Q n) * X ^ n).coeff k
      = if k < m + 2 then Q k else 0 := by
    intro k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
  intro τ
  ext k
  rw [specializeY, coe_mapRingHom, coeff_map, hPcoeff]
  by_cases hk : k < m + 2
  · rw [if_pos hk]
    exact hQ k τ
  · rw [if_neg hk, map_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (orbitPoly_natDegree_le τ) (by omega))

end Chudnovsky

/-! ## Analytic gate 2 (pole reduction): `poleReduction`

This appended section discharges the `step` hypothesis of `Sk_eq_poly_j` — the
removable-singularity / pole-order-reduction step. Given `h` cusp-meromorphic of pole order
`≤ N+1` with `R`-coefficients and leading Laurent coefficient `c = cuspLeadCoeff h (N+1)`, the
function `h − c·j^{N+1}` is cusp-meromorphic of pole order `≤ N` with `R`-coefficients.

The analytic heart is the general lemma `divByQ`: if `F` is a holomorphic `q`-expansion function
whose expansion has zero constant term, then `F/q` is again such a function, with `q`-expansion
coefficients shifted down by one (`dslope`/removable-singularity at the cusp). The algebraic heart
(`j·q` has integer `q`-expansion with leading coefficient `1`, so the `q^{-(N+1)}` term cancels and
all coefficients stay in `R`) is done via the `qExpansion` ring-hom API from `JFunction.lean`. -/

namespace Chudnovsky

open UpperHalfPlane Complex ModularForm EisensteinSeries Finset Polynomial
open scoped Real Manifold MatrixGroups

/-- Raw-function version of `qExpansion_coeff_unique`: if `cuspFunction 1 F` is analytic at `0`
and `F τ = ∑ c n · q τ ^ n` for all `τ`, then `c n` is the `n`-th `q`-expansion coefficient. -/
lemma qExpansion_coeff_unique_raw {F : ℍ → ℂ} {c : ℕ → ℂ}
    (hFan : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (hFper : Function.Periodic (F ∘ ofComplex) 1) (hFholo : MDiff F)
    (hFbdd : IsBoundedAtImInfty F)
    (hF : ∀ τ : ℍ, HasSum (fun n ↦ c n • q τ ^ n) (F τ)) (n : ℕ) :
    c n = (qExpansion 1 F).coeff n := by
  have hball1 := hasFPowerSeriesOnBall_cuspFunction one_pos hFan hF
  have hsum2 : ∀ τ : ℍ, HasSum (fun m ↦ (qExpansion 1 F).coeff m • q τ ^ m) (F τ) :=
    hasSum_qExpansion one_pos hFper hFholo hFbdd
  have hball2 := hasFPowerSeriesOnBall_cuspFunction one_pos hFan hsum2
  have heq := hball1.hasFPowerSeriesAt.eq_formalMultilinearSeries hball2.hasFPowerSeriesAt
  have hcoeff := congr_arg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) heq
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using hcoeff

/-- The cusp function of the constant function `1` is the constant function `1`. -/
lemma cuspFunction_one_eq : cuspFunction 1 (1 : ℍ → ℂ) = 1 := by
  ext w
  rcases eq_or_ne w 0 with rfl | hw
  · simpa only [cuspFunction, Function.Periodic.cuspFunction, Pi.one_comp, Function.update_self,
    Pi.one_apply]
      using! tendsto_const_nhds.limUnder_eq
  · simp only [cuspFunction, Pi.one_comp, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hw,
    Pi.one_apply]

/-- Powers preserve cusp-analyticity, and the `q`-expansion of a power is the power of the
`q`-expansion. -/
lemma qExpansion_pow_of_analytic {F : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction 1 F) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (cuspFunction 1 (F ^ n)) 0 ∧
      qExpansion 1 (F ^ n) = qExpansion 1 F ^ n := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero, cuspFunction_one_eq]; exact analyticAt_const
    · rw [pow_zero, pow_zero, qExpansion_one]
  | succ n ih =>
    obtain ⟨ihan, ihq⟩ := ih
    have hcf : cuspFunction 1 (F ^ (n + 1)) = cuspFunction 1 (F ^ n) * cuspFunction 1 F := by
      rw [pow_succ F n]; exact cuspFunction_mul ihan.continuousAt hF.continuousAt
    refine ⟨?_, ?_⟩
    · rw [hcf]; exact ihan.mul hF
    · rw [pow_succ F n, qExpansion_mul ihan hF, ihq, pow_succ]

/-- **The pole-reduction primitive.** If `F` is `1`-periodic, holomorphic and bounded at `i∞`,
its `q`-expansion has zero constant term, and `G·q = F`, then `G` is bounded at `i∞` and its
`q`-expansion is that of `F` shifted down by one coefficient. Proof: `G τ = dslope (cuspFunction
1 F) 0 (q τ)`, which is analytic/continuous at `0` since `cuspFunction 1 F 0 = 0` (removable
singularity); boundedness follows by continuity, and the coefficient shift from the `HasSum`
expansion of `F` after dividing by `q`. -/
lemma divByQ {F G : ℍ → ℂ}
    (hFper : Function.Periodic (F ∘ ofComplex) 1) (hFholo : MDiff F)
    (hFbdd : IsBoundedAtImInfty F) (hF0 : (qExpansion 1 F).coeff 0 = 0)
    (hGper : Function.Periodic (G ∘ ofComplex) 1) (hGholo : MDiff G)
    (hGF : ∀ τ : ℍ, G τ * q τ = F τ) :
    IsBoundedAtImInfty G ∧ ∀ n, (qExpansion 1 G).coeff n = (qExpansion 1 F).coeff (n + 1) := by
  have hFan : AnalyticAt ℂ (cuspFunction 1 F) 0 :=
    analyticAt_cuspFunction_zero one_pos hFper hFholo hFbdd
  have hΦ0 : cuspFunction 1 F 0 = 0 := by
    rw [cuspFunction_apply_zero one_pos hFan hFper, ← qExpansion_coeff_zero one_pos hFan hFper]
    exact hF0
  have hqne : ∀ τ : ℍ, q τ ≠ 0 := fun τ ↦ by rw [q_eq]; exact Complex.exp_ne_zero _
  have hcf : ∀ τ : ℍ, cuspFunction 1 F (q τ) = F τ := fun τ ↦ eq_cuspFunction τ one_ne_zero hFper
  have hGeq : ∀ τ : ℍ, G τ = dslope (cuspFunction 1 F) 0 (q τ) := by
    intro τ
    rw [dslope_of_ne _ (hqne τ), slope_def_field, hΦ0, sub_zero, sub_zero, hcf τ,
      eq_div_iff (hqne τ)]
    exact hGF τ
  have hcont : ContinuousAt (dslope (cuspFunction 1 F) 0) 0 :=
    continuousAt_dslope_same.mpr hFan.differentiableAt
  have htendq : Filter.Tendsto (fun τ : ℍ ↦ q τ) atImInfty (nhds 0) :=
    qParam_tendsto_atImInfty one_pos
  have hGbdd : IsBoundedAtImInfty G := by
    have htendG : Filter.Tendsto G atImInfty (nhds (dslope (cuspFunction 1 F) 0 0)) := by
      rw [funext hGeq]; exact hcont.tendsto.comp htendq
    exact htendG.isBigO_one ℝ
  refine ⟨hGbdd, ?_⟩
  have hGan : AnalyticAt ℂ (cuspFunction 1 G) 0 :=
    analyticAt_cuspFunction_zero one_pos hGper hGholo hGbdd
  intro n
  have hFsum : ∀ τ : ℍ, HasSum (fun m ↦ (qExpansion 1 F).coeff m • q τ ^ m) (F τ) :=
    hasSum_qExpansion one_pos hFper hFholo hFbdd
  have hGsum : ∀ τ : ℍ,
      HasSum (fun k ↦ (qExpansion 1 F).coeff (k + 1) • q τ ^ k) (G τ) := by
    intro τ
    have h1 : HasSum (fun k ↦ (qExpansion 1 F).coeff (k + 1) • q τ ^ (k + 1)) (F τ) := by
      have hraw := (hasSum_nat_add_iff' 1).mpr (hFsum τ)
      simpa only [smul_eq_mul, range_one, sum_singleton, hF0, pow_zero, mul_one,
        sub_zero] using hraw
    have h2 := h1.mul_right (q τ)⁻¹
    have hsimp : (fun k ↦ ((qExpansion 1 F).coeff (k + 1) • q τ ^ (k + 1)) * (q τ)⁻¹)
        = fun k ↦ (qExpansion 1 F).coeff (k + 1) • q τ ^ k := by
      funext k
      rw [smul_mul_assoc, pow_succ, mul_assoc, mul_inv_cancel₀ (hqne τ), mul_one]
    rw [hsimp] at h2
    have hFG : F τ * (q τ)⁻¹ = G τ := by
      rw [← hGF τ, mul_assoc, mul_inv_cancel₀ (hqne τ), mul_one]
    rwa [hFG] at h2
  exact (qExpansion_coeff_unique_raw hGan hGper hGholo hGbdd hGsum n).symm

/-- `j·q = E₄³ · (∏ₙ (1 − qⁿ)²⁴)⁻¹` : the simple pole of `j` is cancelled by the zero of `q`
(reconstructed from `discriminant_eq_q_prod` and `j_mul_discriminant`, all public). -/
private lemma jq_eq_inv_recon (τ : ℍ) :
    j τ * q τ = E₄ τ ^ 3 * (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹ := by
  have hΔ : discriminant τ = q τ * ∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24 := discriminant_eq_q_prod τ
  have hP0 : (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24) ≠ 0 := fun h0 ↦
    discriminant_ne_zero τ (by rw [hΔ, h0, mul_zero])
  rw [eq_mul_inv_iff_mul_eq₀ hP0, mul_assoc, ← hΔ]
  exact j_mul_discriminant τ

/-- `j·q` is bounded at the cusp (it tends to `1`). -/
private lemma isBoundedAtImInfty_jq_recon : IsBoundedAtImInfty (fun τ : ℍ ↦ j τ * q τ) := by
  have heq : (fun τ : ℍ ↦ j τ * q τ)
      = ⇑E₄ * (⇑E₄ * (⇑E₄ * fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹)) := by
    funext τ
    simp only [Pi.mul_apply]
    rw [jq_eq_inv_recon τ]
    ring
  rw [heq]
  have hE : IsBoundedAtImInfty ⇑E₄ := ModularFormClass.bdd_at_infty E₄
  have hPinv : Filter.Tendsto (fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹)
      atImInfty (nhds 1) := by
    simpa only [inv_one] using tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  have hPb : IsBoundedAtImInfty (fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹) :=
    hPinv.isBigO_one ℝ
  exact Filter.BoundedAtFilter.mul hE (Filter.BoundedAtFilter.mul hE
    (Filter.BoundedAtFilter.mul hE hPb))

private lemma periodic_jq_recon :
    Function.Periodic ((fun τ : ℍ ↦ j τ * q τ) ∘ ofComplex) 1 :=
  periodic_comp_ofComplex_of_vadd (fun τ ↦ by rw [j_vadd_one, q_vadd_one])

private lemma analyticAt_cuspFunction_jq_recon :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ j τ * q τ)) 0 :=
  analyticAt_cuspFunction_zero one_pos periodic_jq_recon mdifferentiable_j_mul_q
    isBoundedAtImInfty_jq_recon

/-- Every power of `j·q` is bounded at the cusp. -/
private lemma isBoundedAtImInfty_jq_pow (n : ℕ) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ (j τ * q τ) ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  | succ n ih =>
    have hmul : (fun τ : ℍ ↦ (j τ * q τ) ^ (n + 1))
        = (fun τ : ℍ ↦ (j τ * q τ) ^ n) * (fun τ : ℍ ↦ j τ * q τ) := by
      funext τ; simp [pow_succ]
    rw [hmul]
    exact Filter.BoundedAtFilter.mul ih isBoundedAtImInfty_jq_recon

/-- **Analytic gate 2 — the pole-reduction step of `Sk_eq_poly_j`.** Subtracting the leading
Laurent term `c·j^{N+1}` (with `c = cuspLeadCoeff h (N+1)`) from a pole-order-`(N+1)`
cusp-meromorphic function of `R`-coefficients yields a pole-order-`N` one, still with
`R`-coefficients. This closes the `step` hypothesis of `Sk_eq_poly_j`. -/
theorem poleReduction (N : ℕ) (R : Subring ℂ) (h : ℍ → ℂ)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ) (hholo : MDiff h)
    (hmero : IsCuspMeroR h (N + 1) R) :
    IsCuspMeroR (fun τ ↦ h τ - cuspLeadCoeff h (N + 1) * (j τ) ^ (N + 1)) N R := by
  set c : ℂ := cuspLeadCoeff h (N + 1) with hc_def
  have hcR : c ∈ R := hmero.coeff_mem 0
  -- `T`-periodicity of `h`
  have hhvadd : ∀ τ : ℍ, h ((1 : ℝ) +ᵥ τ) = h τ := by
    intro τ
    have := hinv ModularGroup.T τ
    rwa [modular_T_smul] at this
  -- analytic data for `g = h·q^{N+1}` and `(j·q)^{N+1}`
  have gan : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ h τ * q τ ^ (N + 1))) 0 :=
    analyticAt_cuspFunction_zero one_pos hmero.periodic hmero.holo hmero.bdd
  have jq_an : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ j τ * q τ)) 0 :=
    analyticAt_cuspFunction_jq_recon
  have hJpeq : (fun τ : ℍ ↦ (j τ * q τ) ^ (N + 1)) = (fun τ : ℍ ↦ j τ * q τ) ^ (N + 1) := by
    funext τ; simp only [Pi.pow_apply]
  have hpow := qExpansion_pow_of_analytic jq_an (N + 1)
  rw [← hJpeq] at hpow
  obtain ⟨jqpow_an, hjqpow_qexp⟩ := hpow
  rw [qExpansion_j_mul_q] at hjqpow_qexp
  -- decomposition `F = g − c·(j·q)^{N+1}`
  have hFdecomp : (fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ (N + 1))
      = (fun τ : ℍ ↦ h τ * q τ ^ (N + 1)) - c • (fun τ : ℍ ↦ (j τ * q τ) ^ (N + 1)) := by
    funext τ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcsmul_an : AnalyticAt ℂ (cuspFunction 1 (c • (fun τ : ℍ ↦ (j τ * q τ) ^ (N + 1)))) 0 := by
    rw [cuspFunction_smul jqpow_an.continuousAt]
    exact jqpow_an.const_smul
  have hFqexp : qExpansion 1 (fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ (N + 1))
      = qExpansion 1 (fun τ : ℍ ↦ h τ * q τ ^ (N + 1))
        - c • (PowerSeries.map (Int.castRingHom ℂ) jqInt) ^ (N + 1) := by
    rw [hFdecomp, qExpansion_sub gan hcsmul_an, qExpansion_smul jqpow_an c, hjqpow_qexp]
  -- leading-coefficient facts
  have hcoeffA0 : PowerSeries.coeff 0 (qExpansion 1 (fun τ : ℍ ↦ h τ * q τ ^ (N + 1))) = c := by
    rw [hc_def]; rfl
  have hmap0 : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℂ) jqInt) = 1 := by
    have := j_mul_q_qExpansion_coeff_zero
    rwa [qExpansion_j_mul_q, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  have hcoeffJ0 :
      PowerSeries.coeff 0 ((PowerSeries.map (Int.castRingHom ℂ) jqInt) ^ (N + 1)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hmap0, one_pow]
  -- the `F`-side hypotheses of `divByQ`
  have hFper : Function.Periodic
      ((fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ (N + 1)) ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd (fun τ ↦ by
      simp only [hhvadd, j_vadd_one, q_vadd_one])
  have hh'holo : MDiff (fun τ : ℍ ↦ h τ - c * (j τ) ^ (N + 1)) :=
    hholo.sub (mdifferentiable_const.mul (mdifferentiable_j.pow (N + 1)))
  have hFholo : MDiff (fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ (N + 1)) :=
    hh'holo.mul (mdifferentiable_q.pow (N + 1))
  have hFbdd : IsBoundedAtImInfty
      (fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ (N + 1)) := by
    rw [hFdecomp, sub_eq_add_neg]
    exact hmero.bdd.add ((isBoundedAtImInfty_jq_pow (N + 1)).smul c).neg
  have hF0 : (qExpansion 1
      (fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ (N + 1))).coeff 0 = 0 := by
    rw [hFqexp, map_sub, PowerSeries.coeff_smul, hcoeffJ0, hcoeffA0]
    simp
  -- the `G`-side hypotheses of `divByQ`
  have hGper : Function.Periodic
      ((fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ N) ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd (fun τ ↦ by
      simp only [hhvadd, j_vadd_one, q_vadd_one])
  have hGholo : MDiff (fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ N) :=
    hh'holo.mul (mdifferentiable_q.pow N)
  have hGF : ∀ τ : ℍ,
      (fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ N) τ * q τ
        = (fun τ : ℍ ↦ (h τ - c * (j τ) ^ (N + 1)) * q τ ^ (N + 1)) τ := by
    intro τ
    change (h τ - c * (j τ) ^ (N + 1)) * q τ ^ N * q τ
      = (h τ - c * (j τ) ^ (N + 1)) * q τ ^ (N + 1)
    rw [mul_assoc, ← pow_succ]
  obtain ⟨hGbdd, hGcoeff⟩ := divByQ hFper hFholo hFbdd hF0 hGper hGholo hGF
  -- assemble the reduced cusp-meromorphy datum
  refine ⟨hGper, hGholo, hGbdd, fun n ↦ ?_⟩
  have hc := hGcoeff n
  rw [hFqexp] at hc
  rw [hc, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  refine R.sub_mem (hmero.coeff_mem (n + 1)) (R.mul_mem hcR ?_)
  rw [← map_pow, PowerSeries.coeff_map, eq_intCast (Int.castRingHom ℂ)]
  exact intCast_mem R _

/-- **The q-expansion principle, fully unconditional.** Both analytic gates of `Sk_eq_poly_j`
are now discharged — the Liouville base case (`liouvilleBaseCase`) and the pole-reduction step
(`poleReduction`) — so an `SL(2,ℤ)`-invariant holomorphic `h` that is cusp-meromorphic of pole
order `≤ N` with `R`-coefficients equals a degree-`≤ N` polynomial in `j` with `R`-coefficients,
with no remaining hypotheses. -/
theorem Sk_eq_poly_j_closed :
    ∀ (N : ℕ) (R : Subring ℂ) (h : ℍ → ℂ),
      (∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ) → MDiff h → IsCuspMeroR h N R →
      ∃ P : Polynomial ℂ, (∀ i, P.coeff i ∈ R) ∧ P.natDegree ≤ N ∧
        ∀ τ : ℍ, h τ = P.eval (j τ) :=
  Sk_eq_poly_j liouvilleBaseCase poleReduction

/-! ## (B3) The power sums are cusp-meromorphic with `ℚ`-coefficients

This appended section discharges the last remaining gate of the keystone: the `hrat` input of
`exists_PhiQ`. For a **prime** `m`, every power sum `powerSum m k` is `SL(2,ℤ)`-invariant,
holomorphic and cusp-meromorphic of pole order `≤ m·k` with `ℚ` (indeed `ℤ`)-coefficients, hence
(via `Sk_eq_poly_j_closed`) a `ℚ`-polynomial in `j`. Newton's identities then push this to the
elementary symmetric functions (the orbit-polynomial coefficients), delivering the unconditional
keystone `exists_PhiQ_closed`.

The analytic heart is the **root-of-unity averaging** `sum_zetaM_zpow_mul`: writing each orbit
value's `q`-expansion in the honest base variable `w = wParam m τ` (with `w^m = q τ`), the
coset points contribute `w`-powers `ζ^{b·n}` whose `b`-sum collapses to a genuine `q`-Laurent
series. -/

variable {m : ℕ}

/-- The subring `ℚ ⊆ ℂ` (image of the rational cast). -/
def RQ : Subring ℂ := (Rat.castHom ℂ).range

lemma intCast_mem_RQ (n : ℤ) : (n : ℂ) ∈ RQ := intCast_mem RQ n

/-- `w^{m²·k} = q^{m·k}`: the top `w`-power equals the `q`-power that clears the pole. -/
lemma wParam_pow_mk [NeZero m] (k : ℕ) (τ : ℍ) :
    wParam m τ ^ (m ^ 2 * k) = q τ ^ (m * k) := by
  rw [show m ^ 2 * k = m * (m * k) by ring, pow_mul, wParam_pow_m]

/-- **Per-point `k`-fold `q`-expansion of `j·q`.** For any `σ : ℍ`,
`(j σ · q σ)^k = ∑ₙ (jqInt^k)ₙ · q σ ^ n` with the integer coefficients of `jqInt^k`. -/
lemma hasSum_jqPow_at (k : ℕ) (σ : ℍ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ) * q σ ^ n)
      ((j σ * q σ) ^ k) := by
  have hper : Function.Periodic (((fun τ : ℍ ↦ j τ * q τ) ^ k) ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd (fun τ ↦ by
      simp only [Pi.pow_apply, j_vadd_one, q_vadd_one])
  have hholo : MDiff ((fun τ : ℍ ↦ j τ * q τ) ^ k) := mdifferentiable_j_mul_q.pow k
  have hbdd : IsBoundedAtImInfty ((fun τ : ℍ ↦ j τ * q τ) ^ k) := isBoundedAtImInfty_jq_pow k
  have hqe : qExpansion 1 ((fun τ : ℍ ↦ j τ * q τ) ^ k)
      = PowerSeries.map (Int.castRingHom ℂ) (jqInt ^ k) := by
    rw [(qExpansion_pow_of_analytic analyticAt_cuspFunction_jq_recon k).2, qExpansion_j_mul_q,
      map_pow]
  have h := hasSum_qExpansion one_pos hper hholo hbdd σ
  rw [hqe] at h
  simpa only [Pi.pow_apply, PowerSeries.coeff_map, eq_intCast, smul_eq_mul, q] using h

/-- `‖wParam m τ‖ ≤ 1` (since `‖wParam‖^m = ‖q τ‖ < 1`). -/
lemma norm_wParam_le_one [NeZero m] (τ : ℍ) : ‖wParam m τ‖ ≤ 1 := by
  have hm : m ≠ 0 := NeZero.ne m
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) hm, ← norm_pow, wParam_pow_m]
  exact (norm_q_lt_one τ).le

/-- `‖zetaM m‖ = 1` (a root of unity). -/
lemma norm_zetaM_eq_one [NeZero m] : ‖zetaM m‖ = 1 := by
  have hm : m ≠ 0 := NeZero.ne m
  have h : ‖zetaM m‖ ^ m = 1 := by rw [← norm_pow, zetaM_pow_m, norm_one]
  refine le_antisymm ?_ ?_
  · rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) hm, h]
  · rw [← one_le_pow_iff_of_nonneg (norm_nonneg _) hm, h]

/-- `‖gB‖ ≤ 1`, where `gB` is the bounded multiplier appearing in the `some b` orbit term. -/
lemma norm_gB_le_one [NeZero m] (k : ℕ) (b : ZMod m) (τ : ℍ) :
    ‖zetaM m ^ (-(↑b.val * ↑k : ℤ)) * wParam m τ ^ ((m ^ 2 - 1) * k)‖ ≤ 1 := by
  rw [norm_mul, norm_zpow, norm_pow, norm_zetaM_eq_one, one_zpow, one_mul]
  exact pow_le_one₀ (norm_nonneg _) (norm_wParam_le_one τ)

/-- The `none` orbit term of `powerSum·q^{mk}` is `(j·q)ᵏ` composed with the isogeny `τ ↦ m·τ`. -/
lemma Fi_none_eq [NeZero m] (k : ℕ) (τ : ℍ) :
    (f m none τ) ^ k * q τ ^ (m * k) = (j (AInf m • τ) * q (AInf m • τ)) ^ k := by
  rw [f_none, mul_pow, q_AInf_smul, ← pow_mul, wParam_pow_mk]

/-- The `some b` orbit term of `powerSum·q^{mk}` factors as `(j·q)ᵏ∘(coset) · gB` with `‖gB‖≤1`. -/
lemma Fi_some_eq [NeZero m] (k : ℕ) (b : ZMod m) (τ : ℍ) :
    (f m (some b) τ) ^ k * q τ ^ (m * k)
      = (j (Acol m b.val • τ) * q (Acol m b.val • τ)) ^ k
        * (zetaM m ^ (-(↑b.val * ↑k : ℤ)) * wParam m τ ^ ((m ^ 2 - 1) * k)) := by
  have hz : zetaM m ≠ 0 := zetaM_ne_zero
  rw [f_some, ← wParam_pow_mk k τ, q_Acol_smul]
  have key : wParam m τ ^ (m ^ 2 * k)
      = (zetaM m ^ (↑b.val : ℤ) * wParam m τ) ^ k
        * (zetaM m ^ (-(↑b.val * ↑k : ℤ)) * wParam m τ ^ ((m ^ 2 - 1) * k)) := by
    rw [mul_pow, show (zetaM m ^ (↑b.val : ℤ)) ^ k = zetaM m ^ ((↑b.val : ℤ) * ↑k) from by
        rw [← zpow_natCast (zetaM m ^ (↑b.val : ℤ)) k, ← zpow_mul], mul_mul_mul_comm,
      ← zpow_add₀ hz, add_neg_cancel, zpow_zero, one_mul, ← pow_add]
    congr 1
    have hM : 1 ≤ m ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (NeZero.ne m))
    have hk : k ≤ m ^ 2 * k := Nat.le_mul_of_pos_left k (by omega)
    rw [Nat.sub_one_mul]; omega
  rw [mul_pow, key]; ring

/-- A function bounded by `1` in norm is bounded at `i∞`. -/
lemma isBoundedAtImInfty_of_norm_le_one {g : ℍ → ℂ} (hg : ∀ τ, ‖g τ‖ ≤ 1) :
    IsBoundedAtImInfty g :=
  Asymptotics.isBigO_of_le atImInfty (fun τ ↦ by simpa only [Pi.one_apply, norm_one] using hg τ)

/-- `(j·q)ᵏ` composed with an upper-triangular isogeny `A` (lower-left entry `0`) is bounded at
`i∞`, since the isogeny pushes towards the cusp. -/
lemma isBoundedAtImInfty_jqPow_comp (k : ℕ) (A : GL (Fin 2) ℝ) (hA : A 1 0 = 0) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ (j (A • τ) * q (A • τ)) ^ k) := by
  have hb : (fun σ : ℍ ↦ (j σ * q σ) ^ k) =O[atImInfty] (1 : ℍ → ℝ) := isBoundedAtImInfty_jq_pow k
  have ht : Filter.Tendsto (fun τ : ℍ ↦ A • τ) atImInfty atImInfty := tendsto_smul_atImInfty hA
  change (fun τ : ℍ ↦ (j (A • τ) * q (A • τ)) ^ k) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ))
  have h := hb.comp_tendsto ht
  simpa only [Function.comp_def, Pi.one_apply] using h

/-- **Boundedness at the cusp.** `powerSum m k · q^{mk}` is bounded at `i∞`: each orbit term is a
bounded `(j·q)ᵏ`-value (composed with an isogeny) times a factor of norm `≤ 1`. -/
lemma isBoundedAtImInfty_powerSum_mul_qpow [Fact m.Prime] (k : ℕ) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ powerSum m k τ * q τ ^ (m * k)) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have hsum : (fun τ : ℍ ↦ powerSum m k τ * q τ ^ (m * k))
      = ∑ i : Option (ZMod m), (fun τ : ℍ ↦ (f m i τ) ^ k * q τ ^ (m * k)) := by
    funext τ; simp only [powerSum, Finset.sum_apply, Finset.sum_mul]
  rw [hsum]
  refine (Filter.boundedFilterSubalgebra ℂ atImInfty).sum_mem (fun i _ ↦ ?_)
  cases i with
  | none =>
    change IsBoundedAtImInfty (fun τ : ℍ ↦ (f m none τ) ^ k * q τ ^ (m * k))
    rw [funext (fun τ ↦ Fi_none_eq k τ)]
    have hAI : (AInf m) 1 0 = 0 := by simp only [Fin.isValue, val_AInf, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    exact isBoundedAtImInfty_jqPow_comp k (AInf m) hAI
  | some b =>
    change IsBoundedAtImInfty (fun τ : ℍ ↦ (f m (some b) τ) ^ k * q τ ^ (m * k))
    have heq : (fun τ : ℍ ↦ (f m (some b) τ) ^ k * q τ ^ (m * k))
        = (fun τ : ℍ ↦ (j (Acol m b.val • τ) * q (Acol m b.val • τ)) ^ k)
          * (fun τ : ℍ ↦ zetaM m ^ (-(↑b.val * ↑k : ℤ)) * wParam m τ ^ ((m ^ 2 - 1) * k)) := by
      funext τ; simp only [Pi.mul_apply]; exact Fi_some_eq k b τ
    have hAc : (Acol m b.val) 1 0 = 0 := by simp [val_Acol]
    rw [heq]
    exact Filter.BoundedAtFilter.mul (isBoundedAtImInfty_jqPow_comp k (Acol m b.val) hAc)
      (isBoundedAtImInfty_of_norm_le_one (fun τ ↦ norm_gB_le_one k b τ))

/-! ### The averaging: `q`-series of the `some b` orbit terms -/

/-- The summand identity feeding the root-of-unity average: the `n`-th term of the `some b`
orbit `q`-expansion, rewritten so the `b`-dependence is exactly `ζ^{b·(n-k)}`. -/
lemma coset_summand_eq (k : ℕ) (b : ZMod m) (τ : ℍ) (n : ℕ) :
    ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
        * (zetaM m ^ (↑b.val : ℤ) * wParam m τ) ^ n
        * (zetaM m ^ (-(↑b.val * ↑k : ℤ)) * wParam m τ ^ ((m ^ 2 - 1) * k))
      = ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
        * zetaM m ^ ((↑b.val : ℤ) * ((n : ℤ) - (k : ℤ))) * wParam m τ ^ ((m ^ 2 - 1) * k + n) := by
  have hz : zetaM m ≠ 0 := zetaM_ne_zero
  rw [show (zetaM m ^ (↑b.val : ℤ) * wParam m τ) ^ n
        = zetaM m ^ ((↑b.val : ℤ) * ↑n) * wParam m τ ^ n from by
      rw [mul_pow, ← zpow_natCast (zetaM m ^ (↑b.val : ℤ)) n, ← zpow_mul],
    show (m ^ 2 - 1) * k + n = n + (m ^ 2 - 1) * k from by ring, pow_add,
    show ((↑b.val : ℤ) * ((n : ℤ) - (k : ℤ)))
        = (↑b.val : ℤ) * ↑n + (-(↑b.val * ↑k : ℤ)) from by ring,
    zpow_add₀ hz]
  ring

/-- **Per-coset `q`-expansion of the `some b` orbit term.** After multiplying `(j·q)ᵏ∘(coset)`
by the pole-clearing factor, the `n`-th coefficient carries the `b`-dependence `ζ^{b·(n-k)}`. -/
lemma hasSum_coset_some [NeZero m] (k : ℕ) (b : ZMod m) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
        * zetaM m ^ ((↑b.val : ℤ) * ((n : ℤ) - (k : ℤ))) * wParam m τ ^ ((m ^ 2 - 1) * k + n))
      ((f m (some b) τ) ^ k * q τ ^ (m * k)) := by
  have h0 := hasSum_jqPow_at k (Acol m (b.val : ℤ) • τ)
  have h1 := h0.mul_right (zetaM m ^ (-(↑b.val * ↑k : ℤ)) * wParam m τ ^ ((m ^ 2 - 1) * k))
  rw [← Fi_some_eq k b τ] at h1
  simp only [q_Acol_smul] at h1
  have hfun : (fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
        * zetaM m ^ ((↑b.val : ℤ) * ((n : ℤ) - (k : ℤ))) * wParam m τ ^ ((m ^ 2 - 1) * k + n))
      = fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
        * (zetaM m ^ (↑b.val : ℤ) * wParam m τ) ^ n
        * (zetaM m ^ (-(↑b.val * ↑k : ℤ)) * wParam m τ ^ ((m ^ 2 - 1) * k)) :=
    funext (fun n ↦ (coset_summand_eq k b τ n).symm)
  rw [hfun]; exact h1

/-- Integer `q`-coefficients of the averaged coset contribution `∑_b (f_b)ᵏ·q^{mk}`. -/
def CAint (m k p : ℕ) : ℤ :=
  if (m ^ 2 - 1) * k ≤ m * p then (m : ℤ) * PowerSeries.coeff (m * p - (m ^ 2 - 1) * k) (jqInt ^ k)
  else 0

/-- Integer `q`-coefficients of the `∞`-coset contribution `(f_∞)ᵏ·q^{mk}`. -/
def CIint (m k p : ℕ) : ℤ :=
  if m ∣ p then PowerSeries.coeff (p / m) (jqInt ^ k) else 0

lemma aux_kadd [NeZero m] (k : ℕ) : k + (m ^ 2 - 1) * k = m ^ 2 * k := by
  have hM : 1 ≤ m ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (NeZero.ne m))
  have hk : k ≤ m ^ 2 * k := Nat.le_mul_of_pos_left k (by omega)
  rw [Nat.sub_one_mul]; omega

/-- **`q`-expansion of the `∞`-coset term.** `(f_∞)ᵏ·q^{mk}` is the honest `q`-series with
integer coefficients `CIint`. -/
lemma hasSum_I [NeZero m] (k : ℕ) (τ : ℍ) :
    HasSum (fun p : ℕ ↦ (CIint m k p : ℂ) * q τ ^ p) ((f m none τ) ^ k * q τ ^ (m * k)) := by
  have h0 := hasSum_jqPow_at k (AInf m • τ)
  rw [← Fi_none_eq k τ] at h0
  have hqAInf : q (AInf m • τ) = q τ ^ m := by
    rw [q_AInf_smul, pow_two, pow_mul, wParam_pow_m]
  have hI_n : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ) * q τ ^ (m * n))
      ((f m none τ) ^ k * q τ ^ (m * k)) := by
    convert h0 using 2 with n
    rw [hqAInf, ← pow_mul]
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hz : ∀ p ∉ Set.range (fun n : ℕ ↦ m * n),
      (fun p : ℕ ↦ (CIint m k p : ℂ) * q τ ^ p) p = 0 := by
    intro p hp
    have hnd : ¬ m ∣ p := fun hd ↦ hp (by obtain ⟨n, hn⟩ := hd; exact ⟨n, hn.symm⟩)
    simp only [CIint, if_neg hnd, Int.cast_zero, zero_mul]
  have hcomp : ((fun p : ℕ ↦ (CIint m k p : ℂ) * q τ ^ p) ∘ fun n : ℕ ↦ m * n)
      = fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ) * q τ ^ (m * n) := by
    funext n
    simp only [Function.comp_apply, CIint, if_pos (dvd_mul_right m n),
      Nat.mul_div_cancel_left n hmpos]
  rw [← Function.Injective.hasSum_iff (fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hmpos hab) hz, hcomp]
  exact hI_n

/-- Cast helper: `((m²-1)·k : ℤ) = m²·k − k`. -/
lemma cast_c [NeZero m] (k : ℕ) :
    (((m ^ 2 - 1) * k : ℕ) : ℤ) = (m : ℤ) ^ 2 * (k : ℤ) - (k : ℤ) := by
  have hkle : k ≤ m ^ 2 * k :=
    Nat.le_mul_of_pos_left k (pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) 2)
  rw [Nat.sub_one_mul, Nat.cast_sub hkle]; push_cast; ac_rfl

/-- **`q`-expansion of the averaged coset contribution `∑_b (f_b)ᵏ·q^{mk}`.** The root-of-unity
average `sum_zetaM_zpow_mul` collapses the `b`-dependence, leaving an honest `q`-series with
integer coefficients `CAint`. -/
lemma hasSum_A [NeZero m] (k : ℕ) (τ : ℍ) :
    HasSum (fun p : ℕ ↦ (CAint m k p : ℂ) * q τ ^ p)
      (∑ b : ZMod m, (f m (some b) τ) ^ k * q τ ^ (m * k)) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hqm : ∀ p : ℕ, wParam m τ ^ (m * p) = q τ ^ p := fun p ↦ by
    rw [pow_mul, wParam_pow_m]
  -- (1) sum the per-coset HasSums
  have hsum := hasSum_sum (s := (Finset.univ : Finset (ZMod m)))
    (fun b _ ↦ hasSum_coset_some k b τ)
  -- (2) collapse the b-average
  have hA_n : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
        * (if (m : ℤ) ∣ ((n : ℤ) - (k : ℤ)) then (m : ℂ) else 0)
        * wParam m τ ^ ((m ^ 2 - 1) * k + n))
      (∑ b : ZMod m, (f m (some b) τ) ^ k * q τ ^ (m * k)) := by
    have hfun : (fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
          * (if (m : ℤ) ∣ ((n : ℤ) - (k : ℤ)) then (m : ℂ) else 0)
          * wParam m τ ^ ((m ^ 2 - 1) * k + n))
        = fun n : ℕ ↦ ∑ b : ZMod m, ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
          * zetaM m ^ ((↑b.val : ℤ) * ((n : ℤ) - (k : ℤ)))
            * wParam m τ ^ ((m ^ 2 - 1) * k + n) := by
      funext n
      rw [Finset.sum_congr rfl (fun b _ ↦
          show ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
              * zetaM m ^ ((↑b.val : ℤ) * ((n : ℤ) - (k : ℤ))) * wParam m τ ^ ((m ^ 2 - 1) * k + n)
            = (((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ) * wParam m τ ^ ((m ^ 2 - 1) * k + n))
              * zetaM m ^ ((↑b.val : ℤ) * ((n : ℤ) - (k : ℤ))) from by ring),
        ← Finset.mul_sum, sum_zetaM_zpow_mul]
      ring
    rw [hfun]; exact hsum
  -- (3) reindex the collapsed series to honest q-powers
  refine (hasSum_iff_hasSum_of_ne_zero_bij
      (f := fun n : ℕ ↦ ((PowerSeries.coeff n (jqInt ^ k) : ℤ) : ℂ)
        * (if (m : ℤ) ∣ ((n : ℤ) - (k : ℤ)) then (m : ℂ) else 0)
        * wParam m τ ^ ((m ^ 2 - 1) * k + n))
      (fun x : Function.support (fun p : ℕ ↦ (CAint m k p : ℂ) * q τ ^ p) ↦
        m * (x : ℕ) - (m ^ 2 - 1) * k) ?_ ?_ ?_).mp hA_n
  · -- injectivity
    intro x y hxy
    have hx : (m ^ 2 - 1) * k ≤ m * (x : ℕ) := by
      by_contra hlt; exact x.2 (by simp only [CAint, if_neg hlt, Int.cast_zero, zero_mul])
    have hy : (m ^ 2 - 1) * k ≤ m * (y : ℕ) := by
      by_contra hlt; exact y.2 (by simp only [CAint, if_neg hlt, Int.cast_zero, zero_mul])
    simp only at hxy
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hmpos (by omega))
  · -- support of the collapsed series is covered
    intro n hn
    have hdvd : (m : ℤ) ∣ ((n : ℤ) - (k : ℤ)) := by
      by_contra hnd; exact hn (by simp only [if_neg hnd, mul_zero, zero_mul])
    have hcoeff_ne : PowerSeries.coeff n (jqInt ^ k) ≠ 0 := by
      intro h0; exact hn (by simp only [h0, Int.cast_zero, zero_mul])
    obtain ⟨s, hs⟩ := hdvd
    have hdvdN : m ∣ (n + (m ^ 2 - 1) * k) := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_add, cast_c]
      exact ⟨s + (m : ℤ) * k, by linear_combination hs⟩
    have hmp : m * ((n + (m ^ 2 - 1) * k) / m) = n + (m ^ 2 - 1) * k := Nat.mul_div_cancel' hdvdN
    refine Set.mem_range.mpr ⟨⟨(n + (m ^ 2 - 1) * k) / m, ?_⟩, ?_⟩
    · -- the preimage lies in the support
      change (CAint m k ((n + (m ^ 2 - 1) * k) / m) : ℂ) * q τ ^ _ ≠ 0
      have hle : (m ^ 2 - 1) * k ≤ m * ((n + (m ^ 2 - 1) * k) / m) := by omega
      rw [CAint, if_pos hle, hmp, Nat.add_sub_cancel]
      simp only [ne_eq, mul_eq_zero, not_or]
      refine ⟨?_, pow_ne_zero _ (by rw [q_eq]; exact Complex.exp_ne_zero _)⟩
      exact_mod_cast mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)) hcoeff_ne
    · -- the index maps back to `n`
      change m * ((n + (m ^ 2 - 1) * k) / m) - (m ^ 2 - 1) * k = n
      rw [hmp, Nat.add_sub_cancel]
  · -- the coefficient identity on the support
    rintro ⟨p, hp⟩
    have hle : (m ^ 2 - 1) * k ≤ m * p := by
      by_contra hlt; exact hp (by simp only [CAint, if_neg hlt, Int.cast_zero, zero_mul])
    have hdvd : (m : ℤ) ∣ (((m * p - (m ^ 2 - 1) * k : ℕ) : ℤ) - (k : ℤ)) :=
      ⟨(p : ℤ) - (m : ℤ) * k, by rw [Nat.cast_sub hle, cast_c]; push_cast; ring⟩
    have hexp : (m ^ 2 - 1) * k + (m * p - (m ^ 2 - 1) * k) = m * p := Nat.add_sub_cancel' hle
    dsimp only
    rw [hexp, hqm, if_pos hdvd, CAint, if_pos hle]
    push_cast
    ring

/-- Integer `q`-coefficients of `powerSum·q^{mk}`. -/
def Cq (m k p : ℕ) : ℤ := CAint m k p + CIint m k p

/-- **The full `q`-series for `powerSum·q^{mk}`.** -/
lemma hasSum_powerSum_mul_qpow [Fact m.Prime] (k : ℕ) (τ : ℍ) :
    HasSum (fun p : ℕ ↦ (Cq m k p : ℂ) * q τ ^ p) (powerSum m k τ * q τ ^ (m * k)) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have hval : powerSum m k τ * q τ ^ (m * k)
      = (f m none τ) ^ k * q τ ^ (m * k)
        + ∑ b : ZMod m, (f m (some b) τ) ^ k * q τ ^ (m * k) := by
    simp only [powerSum, Fintype.sum_option, add_mul, Finset.sum_mul]
  rw [hval, show (fun p : ℕ ↦ (Cq m k p : ℂ) * q τ ^ p)
      = fun p : ℕ ↦ (CIint m k p : ℂ) * q τ ^ p + (CAint m k p : ℂ) * q τ ^ p from by
    funext p; rw [Cq]; push_cast; ring]
  exact (hasSum_I k τ).add (hasSum_A k τ)

/-- **(B3) The power sums are cusp-meromorphic of pole order `≤ m·k` with `ℚ`-coefficients.** -/
lemma powerSum_isCuspMeroR [Fact m.Prime] (k : ℕ) : IsCuspMeroR (powerSum m k) (m * k) RQ := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have hpvadd : ∀ τ : ℍ, powerSum m k ((1 : ℝ) +ᵥ τ) = powerSum m k τ := fun τ ↦ by
    rw [← modular_T_smul]; exact powerSum_T k τ
  have hFper : Function.Periodic ((fun τ : ℍ ↦ powerSum m k τ * q τ ^ (m * k)) ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd (fun τ ↦ by simp only [hpvadd, q_vadd_one])
  have hFholo : MDiff (fun τ : ℍ ↦ powerSum m k τ * q τ ^ (m * k)) :=
    (mdifferentiable_powerSum k).mul (mdifferentiable_q.pow (m * k))
  have hFbdd : IsBoundedAtImInfty (fun τ : ℍ ↦ powerSum m k τ * q τ ^ (m * k)) :=
    isBoundedAtImInfty_powerSum_mul_qpow k
  have hFan : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ powerSum m k τ * q τ ^ (m * k))) 0 :=
    analyticAt_cuspFunction_zero one_pos hFper hFholo hFbdd
  refine ⟨hFper, hFholo, hFbdd, fun n ↦ ?_⟩
  have huniq := qExpansion_coeff_unique_raw hFan hFper hFholo hFbdd
    (fun τ ↦ by simpa only [smul_eq_mul] using hasSum_powerSum_mul_qpow k τ) n
  rw [← huniq]
  exact intCast_mem_RQ (Cq m k n)

/-- **(B3) conclusion:** each power sum of the coset orbit is a `ℚ`-polynomial in `j`. -/
lemma powerSum_eq_aeval_j [Fact m.Prime] (k : ℕ) :
    ∃ Q : Polynomial ℚ, ∀ τ : ℍ, powerSum m k τ = (Polynomial.aeval (j τ)) Q := by
  obtain ⟨P, hPcoeff, _, hPeval⟩ :=
    Sk_eq_poly_j_closed (m * k) RQ (powerSum m k) (fun γ τ ↦ powerSum_smul k γ τ)
      (mdifferentiable_powerSum k) (powerSum_isCuspMeroR k)
  have hlift : P ∈ Polynomial.lifts (Rat.castHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n ↦ Set.mem_range.mpr (RingHom.mem_range.mp (hPcoeff n))
  obtain ⟨Q, hQ⟩ := hlift
  refine ⟨Q, fun τ ↦ ?_⟩
  rw [hPeval τ, ← hQ, Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.aeval_def]
  congr 1

/-! ### (B4/B5) Newton's identities: the orbit-polynomial coefficients are `ℚ`-polynomials in `j` -/

/-- The `ℚ`-subalgebra of `ℍ → ℂ` of functions that are `ℚ`-polynomials in `j`. -/
def polyJ : Subalgebra ℚ (ℍ → ℂ) := (Polynomial.aeval (fun τ : ℍ ↦ j τ)).range

/-- Evaluating `aeval (τ ↦ j τ) Q` at a point `τ` gives `aeval (j τ) Q`. -/
lemma aeval_j_apply (Q : Polynomial ℚ) (τ : ℍ) :
    (Polynomial.aeval (fun τ : ℍ ↦ j τ) Q) τ = Polynomial.aeval (j τ) Q := by
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) (fun τ : ℍ ↦ j τ) Q
  simpa only [j_def, Pi.evalAlgHom_apply] using this.symm

lemma mem_polyJ_iff {g : ℍ → ℂ} :
    g ∈ polyJ ↔ ∃ Q : Polynomial ℚ, ∀ τ, g τ = Polynomial.aeval (j τ) Q := by
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, fun τ ↦ ?_⟩
    rw [← aeval_j_apply Q τ]
    exact congrFun hQ.symm τ
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, funext fun τ ↦ ?_⟩
    change (Polynomial.aeval (fun τ : ℍ ↦ j τ) Q) τ = g τ
    rw [aeval_j_apply]; exact (hQ τ).symm

/-- Each power sum lies in `polyJ`. -/
lemma powerSum_mem_polyJ [Fact m.Prime] (l : ℕ) : powerSum m l ∈ polyJ :=
  mem_polyJ_iff.mpr (powerSum_eq_aeval_j l)

/-- The elementary symmetric functions of the orbit values, as functions of `τ`. -/
def esf (m : ℕ) [NeZero m] (l : ℕ) (τ : ℍ) : ℂ :=
  MvPolynomial.aeval (fun i : Option (ZMod m) ↦ f m i τ) (MvPolynomial.esymm (Option (ZMod m)) ℂ l)

/-- `aeval` of a power sum polynomial is the orbit power sum. -/
lemma aeval_psum_eq_powerSum [NeZero m] (l : ℕ) (τ : ℍ) :
    MvPolynomial.aeval (fun i : Option (ZMod m) ↦ f m i τ)
        (MvPolynomial.psum (Option (ZMod m)) ℂ l) = powerSum m l τ := by
  rw [MvPolynomial.psum, map_sum]
  simp only [map_pow, MvPolynomial.aeval_X]
  rfl

/-- **Newton's identity for the orbit** (pointwise), obtained by evaluating
`MvPolynomial.mul_esymm_eq_sum` at the orbit values. -/
lemma newton_esf [NeZero m] (l : ℕ) (τ : ℍ) :
    (l : ℂ) * esf m l τ
      = (-1) ^ (l + 1) * ∑ a ∈ Finset.HasAntidiagonal.antidiagonal l with a.1 < l,
          (-1) ^ a.1 * esf m a.1 τ * powerSum m a.2 τ := by
  have h := congrArg (MvPolynomial.aeval (fun i : Option (ZMod m) ↦ f m i τ))
    (MvPolynomial.mul_esymm_eq_sum (Option (ZMod m)) ℂ l)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    aeval_psum_eq_powerSum] at h
  simpa only [esf] using h

/-- `algebraMap ℚ (ℍ → ℂ)` evaluated at `τ` is the rational cast. -/
lemma algebraMap_polyJ_apply (c : ℚ) (τ : ℍ) : (algebraMap ℚ (ℍ → ℂ) c) τ = (c : ℂ) :=
  eq_ratCast (Pi.evalRingHom (fun _ : ℍ ↦ ℂ) τ|>.comp (algebraMap ℚ (ℍ → ℂ))) c

/-- Each elementary symmetric function of the orbit lies in `polyJ` (Newton induction). -/
lemma esf_mem_polyJ [Fact m.Prime] (l : ℕ) : (fun τ ↦ esf m l τ) ∈ polyJ := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases Nat.eq_zero_or_pos l with hl | hl
    · subst hl
      have h0 : (fun τ ↦ esf m 0 τ) = (1 : ℍ → ℂ) := by
        funext τ; simp [esf, MvPolynomial.esymm_zero]
      rw [h0]; exact one_mem _
    · have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
      have hfun : (fun τ ↦ esf m l τ)
          = algebraMap ℚ (ℍ → ℂ) ((l : ℚ)⁻¹ * (-1) ^ (l + 1))
            * ∑ a ∈ Finset.HasAntidiagonal.antidiagonal l with a.1 < l,
              algebraMap ℚ (ℍ → ℂ) ((-1) ^ a.1) * (fun τ ↦ esf m a.1 τ) * powerSum m a.2 := by
        funext τ
        have hN := newton_esf (m := m) l τ
        simp only [Pi.mul_apply, Finset.sum_apply, algebraMap_polyJ_apply]
        push_cast
        field_simp
        linear_combination hN
      rw [hfun]
      refine mul_mem (Subalgebra.algebraMap_mem _ _) (sum_mem (fun a ha ↦ ?_))
      exact mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
        (ih a.1 (Finset.mem_filter.mp ha).2)) (powerSum_mem_polyJ a.2)

/-- Each coefficient of the orbit polynomial lies in `polyJ`. -/
lemma orbitPoly_coeff_mem_polyJ [Fact m.Prime] (n : ℕ) :
    (fun τ ↦ (orbitPoly m τ).coeff n) ∈ polyJ := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  by_cases hn : n ≤ m + 1
  · have hfun : (fun τ ↦ (orbitPoly m τ).coeff n)
        = algebraMap ℚ (ℍ → ℂ) ((-1) ^ ((m + 1) - n)) * (fun τ ↦ esf m ((m + 1) - n) τ) := by
      funext τ
      have hop : orbitPoly m τ
          = (Multiset.map (fun t ↦ X - C t) (Finset.univ.val.map (fun i ↦ f m i τ))).prod := by
        rw [orbitPoly, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
      have hcard : Multiset.card (Finset.univ.val.map (fun i : Option (ZMod m) ↦ f m i τ))
          = m + 1 := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_option, ZMod.card]
      have hle : n ≤ Multiset.card (Finset.univ.val.map (fun i : Option (ZMod m) ↦ f m i τ)) := by
        rw [hcard]; exact hn
      rw [Pi.mul_apply, algebraMap_polyJ_apply, hop, Multiset.prod_X_sub_C_coeff _ hle, hcard]
      simp only [esf, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      push_cast
      ring
    rw [hfun]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (esf_mem_polyJ ((m + 1) - n))
  · have h0 : (fun τ ↦ (orbitPoly m τ).coeff n) = (0 : ℍ → ℂ) := by
      funext τ
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (orbitPoly_natDegree_le τ) (by omega))
    rw [h0]; exact zero_mem _

/-- **The unconditional keystone.** For a prime `m`, the modular polynomial `Φ_m ∈ ℚ[Y][X]`
exists with the defining identity `∏_i (X − f_i τ) = Φ_m(X, j τ)` for every `τ`. All analytic
gates are discharged: the `hrat` input is now proved via the `(B3)` root-of-unity averaging,
`Sk_eq_poly_j_closed`, and Newton's identities. -/
theorem exists_PhiQ_closed [Fact m.Prime] :
    ∃ PhiQ : Polynomial (Polynomial ℚ),
      ∀ τ : ℍ, orbitPoly m τ = specializeY (j τ) PhiQ :=
  exists_PhiQ (fun n ↦ mem_polyJ_iff.mp (orbitPoly_coeff_mem_polyJ n))

end Chudnovsky

end PortFile_5


-- ==================== SingularModuli\ModularPolynomialZ.lean ====================

section PortFile_6

/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
-/


/-!
# The modular polynomial `Φ_m ∈ ℤ[X, Y]` and Kronecker's lemma (Phase C, chunks B6–B7)

Fourth file of Track 1 of Phase C (see `Playground/Pi/PhaseC-PLAN.md`, §3.1 sub-lemmas
`(B6)`–`(B7)`). It refines the `ℚ`-coefficient modular polynomial of `ModularPolynomialQ.lean`
to a **`ℤ`-coefficient** one (needed for `m = 41`, the smallest usable index), and packages
Kronecker's unit-leading-coefficient lemma into the form `Integrality.lean` consumes.

## What is delivered

* **(ℤ[ζ_m] ∩ ℚ = ℤ)** `isInt_of_integral_of_rat` / `mem_bot_of_integral_of_rat`: a
  self-contained algebra tool — a complex number that is *both* rational and an algebraic
  integer lies in the image of `ℤ` (i.e. in the bottom subring `⊥ ⊆ ℂ`). This is the pointwise
  mechanism by which the `ℤ[ζ_m]`-integrality of the un-averaged `w`-expansion coefficients, once
  combined with the rationality of the *averaged* `q`-coefficients (the `(B3)`/`Sk_eq_poly_j`
  output), upgrades a coefficient from `ℚ` to `ℤ`. Provided now, standalone.

* **(B6)** `exists_PhiZ`: given that each coefficient of the orbit polynomial
  `∏_i (X − f_i τ)` is *cusp-meromorphic of finite order with coefficients in `⊥`* (the
  hypothesis `hZ`, mirroring the `hrat` gate of `ModularPolynomialQ.lean`'s `exists_PhiQ`, but
  with the integer subring `⊥` in place of a `ℚ`-subring — the `hrat`-closing machinery yields
  **both**, since the coefficient-tracking of `Sk_eq_poly_j` is generic in the subring `R`), the
  file produces `PhiZ : Polynomial (Polynomial ℤ)` with the keystone identity
  `∏_i (X − f_i τ) = Φ_m(X, j τ)` (`orbitPoly m τ = specializeZ (j τ) PhiZ`). The proof runs the
  *unconditional* `Sk_eq_poly_j_closed` at `R = ⊥` and lifts each `⊥`-coefficient polynomial to
  `ℤ`.

* **API for `Rationality.lean` / `MasserA1.lean` / `Integrality.lean`**:
  - `orbitPoly_eval_eq_prod` : `(∏_i (X − f_i τ)).eval z = ∏_i (z − f_i τ)`;
  - `PhiQ_eval_j_root` (the bridge `§4.2`/`§5` consume): if `j σ = f m i τ` for some coset
    index `i`, then `Φ_m(j σ, j τ) = 0` — one factor of the orbit product vanishes. Stated
    against an abstract `PhiQ` + its defining identity, so that plugging in the parallel agent's
    `exists_PhiQ_closed` is a three-line follow-up;
  - `diagPhiZ` and `diagPhiZ_map_eval` : the diagonal polynomial `G_m(X) := Φ_m(X, X) ∈ ℤ[X]`
    with `G_m(j τ) = ∏_i (j τ − f_i τ)`;
  - `isIntegral_of_kronecker` : the `(B9)` bridge — if `G_m` has leading coefficient `±1`
    (Kronecker) and `j τ` is a root of `G_m` (a CM relation), then `IsIntegral ℤ (j τ)`.

## Status of the two remaining deep inputs (zero `sorry`)

1. **DISCHARGED** (see the appended `w`-expansion section, `orbitPoly_coeff_isCuspMeroR_bot`,
   yielding `exists_PhiZ_closed`). The `⊥`-coefficient cusp-meromorphy hypothesis `hZ` of
   `exists_PhiZ` was originally taken as an argument; it is now closed unconditionally.
   Route (per `PhaseC-PLAN.md` §3.1 (B6)): each `q`-expansion coefficient of
   `(orbitPoly m τ).coeff n · qᴺ` is (i) rational — the `(B3)` root-of-unity averaging /
   `Sk_eq_poly_j` output, exactly the datum the parallel agent produces for `exists_PhiQ`; and
   (ii) an algebraic integer — the un-averaged `w = exp(2πiτ/m)`-expansion of each orbit piece
   `f_i` has coefficients in the subring `ℤ[ζ_m] ⊆ ℂ` (substitute `q ↦ ζ^{b}·wⁿ` into `jqInt`'s
   *integer* coefficients, `hasSum_f_some`/`hasSum_f_none` of `CosetOrbit.lean`), whose elements
   are integral over `ℤ` (`ζ_m` is a root of unity; the integral elements form a subring). By
   `mem_bot_of_integral_of_rat` each coefficient then lies in `⊥`. No Galois descent is used —
   this is the plan's main simplification (§6.6): rationality from averaging, integrality from
   ring closure, combined pointwise.

2. **(B7) Kronecker `G_m.leadingCoeff = ±1`** is taken as the hypothesis `hlead` of
   `isIntegral_of_kronecker`. Route (per `PhaseC-PLAN.md` §3.1 (B7); `m` non-square, here the
   prime `41`): the product `D(τ) = ∏_i (j τ − f_i τ) = G_m(j τ)` has a leading `q`-Laurent term
   computable from the `w`-expansions of `CosetOrbit.lean`. With `q = wᵐ`:
   `j ~ w^{-m}` (leading coeff `1`, from `jqInt.coeff 0 = 1`), `f_b ~ ζ^{-b} w^{-1}`
   (from `hasSum_f_some`, `jqInt.coeff 0 = 1`), `f_∞ ~ w^{-m²}` (from `hasSum_f_none`). As
   `m ≥ 2`: `j − f_b ~ w^{-m}` (leading coeff `1`) and `j − f_∞ ~ −w^{-m²}` (leading coeff
   `−1`); the product is `−w^{-2m²}·(1 + O(w)) = −q^{-2m}·(1 + …)`, so `D ~ −(j)^{2m}`. Since
   `G_m(j τ) = D(τ)` and `j` has a simple pole with leading coefficient `1`, matching the most
   negative `q`-powers gives `natDegree G_m = 2m` and `G_m.leadingCoeff = −1` (a `±1`, up to the
   sign bookkeeping `ζ^{−Σb} = ζ^{−m(m−1)/2} = 1` for `m` odd). Formalizing the leading-term
   extraction of the product `D` and matching against `∑ a_r (j)^r` is the `cuspLeadCoeff`-level
   work flagged in the plan (§6.3, "ModularPolynomialZ + Kronecker", medium risk). Everything
   *downstream* of `±1` (the monic-up-to-sign annihilator ⇒ `IsIntegral`) is proved here in full,
   so once the extraction lands, `hlead` is discharged and `Integrality.lean` closes.

The `(B8)` CM relation `∃ i, j τ₁₆₃ = f m i τ₁₆₃` that feeds both the root bridge and Kronecker
lives in `CMRelations.lean` (a two-line Möbius computation), consumed via `diagPhiZ_eval_eq_zero`
/ `PhiQ_eval_j_root`.
-/



namespace Chudnovsky

open UpperHalfPlane Complex ModularForm Finset Polynomial
open scoped Real Manifold MatrixGroups

variable {m : ℕ}

/-! ## (ℤ[ζ_m] ∩ ℚ = ℤ) : rational + algebraic-integer ⇒ integer

The self-contained algebra tool. A complex number that is rational and integral over `ℤ` is an
integer (`IsIntegrallyClosed` for `ℤ ⊆ ℚ`); packaged as membership in the bottom subring `⊥ ⊆ ℂ`
(which, by `Subring.mem_bot`, is exactly the image of `ℤ`). Re-derived from Mathlib here (the
identical fact is `private` in `Coefficients.lean`). -/

/-- **Rational algebraic integer is an integer.** If `x : ℂ` is integral over `ℤ` and equals a
rational `r`, then `x = (m : ℂ)` for some `m : ℤ`. -/
theorem isInt_of_integral_of_rat {x : ℂ} (hint : IsIntegral ℤ x) {r : ℚ}
    (hr : x = (r : ℂ)) : ∃ m : ℤ, x = (m : ℂ) := by
  have h1 : IsIntegral ℤ (algebraMap ℚ ℂ r) := by
    have hx : algebraMap ℚ ℂ r = x := by rw [hr]; simp
    rw [hx]; exact hint
  have h2 : IsIntegral ℤ r := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp h1
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  exact ⟨n, by rw [hr, ← hn]; simp⟩

/-- **`ℤ[ζ_m] ∩ ℚ = ℤ`, packaged.** A complex number that is integral over `ℤ` (e.g. an element
of `ℤ[ζ_m]`) and rational lies in the bottom subring `⊥ ⊆ ℂ` (the image of `ℤ`). This is the
pointwise upgrade `ℚ`-coefficient ⇒ `ℤ`-coefficient of `(B6)`. -/
theorem mem_bot_of_integral_of_rat {x : ℂ} (hint : IsIntegral ℤ x)
    (hrat : ∃ r : ℚ, x = (r : ℂ)) : x ∈ (⊥ : Subring ℂ) := by
  obtain ⟨r, hr⟩ := hrat
  obtain ⟨n, hn⟩ := isInt_of_integral_of_rat hint hr
  exact Subring.mem_bot.mpr ⟨n, hn.symm⟩

/-! ## Lifting `⊥`-coefficient complex polynomials to `ℤ`

A `Polynomial ℂ` all of whose coefficients lie in `⊥` (i.e. are integers) is the image of a
`Polynomial ℤ` under `Int.castRingHom ℂ`. -/

/-- If every coefficient of `P : ℂ[X]` lies in `⊥` (is an integer), then `P = Q.map (ℤ → ℂ)` for
some `Q : ℤ[X]`. -/
theorem exists_intPoly_of_coeff_mem_bot {P : Polynomial ℂ}
    (hP : ∀ i, P.coeff i ∈ (⊥ : Subring ℂ)) :
    ∃ Q : Polynomial ℤ, P = Q.map (Int.castRingHom ℂ) := by
  choose c hc using fun i ↦ Subring.mem_bot.mp (hP i)
  -- `hc i : (c i : ℂ) = P.coeff i`
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), C (c i) * X ^ i, ?_⟩
  have hQcoeff : ∀ k : ℕ,
      (∑ i ∈ Finset.range (P.natDegree + 1), C (c i) * X ^ i).coeff k
        = if k < P.natDegree + 1 then c k else 0 := by
    intro k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
  ext k
  rw [coeff_map, hQcoeff]
  by_cases hk : k < P.natDegree + 1
  · rw [if_pos hk, eq_intCast (Int.castRingHom ℂ) (c k)]
    exact (hc k).symm
  · rw [if_neg hk, map_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-! ## (B6) The modular polynomial `Φ_m ∈ ℤ[Y][X]`

The `ℤ`-analogue of `ModularPolynomialQ.lean`'s `specializeY` / `exists_PhiQ`. -/

/-- Specialization of a `ℤ[Y][X]`-polynomial at `Y = Y₀ ∈ ℂ`: map each `ℤ[Y]`-coefficient to its
value at `Y₀` under `ℤ → ℂ`, landing in `ℂ[X]`. Applied at `Y₀ = j τ` this is `Φ_m(X, j τ)`. -/
def specializeZ (Y₀ : ℂ) : Polynomial (Polynomial ℤ) →+* Polynomial ℂ :=
  Polynomial.mapRingHom (Polynomial.eval₂RingHom (Int.castRingHom ℂ) Y₀)

/-- Per-coefficient `ℤ`-refinement: assuming the coefficient `(orbitPoly m τ).coeff n` is
cusp-meromorphic of finite order with coefficients in `⊥`, it equals a `ℤ`-polynomial in `j τ`.
Uses the unconditional `Sk_eq_poly_j_closed` at `R = ⊥` and lifts the resulting `⊥`-coefficient
polynomial to `ℤ`. -/
theorem orbitPoly_coeff_intPoly [Fact m.Prime]
    (hZ : ∀ n : ℕ, ∃ N : ℕ,
      IsCuspMeroR (fun τ : ℍ ↦ (orbitPoly m τ).coeff n) N (⊥ : Subring ℂ))
    (n : ℕ) :
    ∃ Q : Polynomial ℤ, ∀ τ : ℍ,
      (orbitPoly m τ).coeff n = Q.eval₂ (Int.castRingHom ℂ) (j τ) := by
  obtain ⟨N, hmero⟩ := hZ n
  obtain ⟨P, hPmem, _, hPeval⟩ :=
    Sk_eq_poly_j_closed N (⊥ : Subring ℂ) (fun τ : ℍ ↦ (orbitPoly m τ).coeff n)
      (fun γ τ ↦ congrArg (fun p : Polynomial ℂ ↦ p.coeff n) (orbitPoly_smul γ τ))
      (mdifferentiable_orbitPoly_coeff n) hmero
  obtain ⟨Q, hQ⟩ := exists_intPoly_of_coeff_mem_bot hPmem
  refine ⟨Q, fun τ ↦ ?_⟩
  rw [hPeval τ, hQ, eval_map]

/-- **(B6) The modular polynomial `Φ_m ∈ ℤ[Y][X]`.** Given the `⊥`-coefficient cusp-meromorphy of
every orbit-polynomial coefficient (`hZ`), there is `PhiZ : Polynomial (Polynomial ℤ)` with the
keystone identity `∏_i (X − f_i τ) = Φ_m(X, j τ)` for every `τ`. This is the object consumed by
`Integrality.lean` (through `diagPhiZ` / Kronecker). -/
theorem exists_PhiZ [Fact m.Prime]
    (hZ : ∀ n : ℕ, ∃ N : ℕ,
      IsCuspMeroR (fun τ : ℍ ↦ (orbitPoly m τ).coeff n) N (⊥ : Subring ℂ)) :
    ∃ PhiZ : Polynomial (Polynomial ℤ),
      ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  choose Q hQ using orbitPoly_coeff_intPoly hZ
  refine ⟨∑ n ∈ Finset.range (m + 2), C (Q n) * X ^ n, ?_⟩
  have hPcoeff : ∀ k : ℕ, (∑ n ∈ Finset.range (m + 2), C (Q n) * X ^ n).coeff k
      = if k < m + 2 then Q k else 0 := by
    intro k
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
  intro τ
  ext k
  rw [specializeZ, coe_mapRingHom, coeff_map, hPcoeff]
  by_cases hk : k < m + 2
  · rw [if_pos hk, coe_eval₂RingHom]
    exact hQ k τ
  · rw [if_neg hk, map_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (orbitPoly_natDegree_le τ) (by omega))

/-! ## Evaluation of the orbit polynomial and the root bridge

The keystone identity `orbitPoly m τ = Φ_m(X, j τ)` turns coset coincidences `j σ = f_i τ` into
roots `Φ_m(j σ, j τ) = 0`. Stated against an abstract `PhiQ` + its defining property (so the
parallel agent's `exists_PhiQ_closed`, of the same shape as `exists_PhiQ`, discharges it in three
lines), and mirrored for `PhiZ`. -/

/-- Evaluating the orbit polynomial at `z : ℂ` gives the product `∏_i (z − f_i τ)`. -/
theorem orbitPoly_eval_eq_prod [NeZero m] (τ : ℍ) (z : ℂ) :
    (orbitPoly m τ).eval z = ∏ i : Option (ZMod m), (z - f m i τ) := by
  rw [orbitPoly, eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [eval_sub, eval_X, eval_C]

/-- If `j σ = f m i τ` for some coset index `i`, then `j σ` is a root of the orbit polynomial
`∏_i (X − f_i τ)`. -/
theorem orbitPoly_eval_eq_zero [NeZero m] {τ σ : ℍ} {i : Option (ZMod m)}
    (h : j σ = f m i τ) : (orbitPoly m τ).eval (j σ) = 0 := by
  rw [orbitPoly_eval_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, sub_self])

/-- **The root bridge (`§4.2`/`§5`), `ℚ`-version.** If `j σ` coincides with some coset value
`f m i τ` (a CM relation), then `Φ_m(j σ, j τ) = 0`. Consumed by `Rationality.lean` (`C2`, applied
under a field embedding `σ : ℚ(j₀) → ℂ`) and `MasserA1.lean` (`F(z) = Φ₁₆₃(j(Λz), j z) ≡ 0`).

Stated against an abstract `PhiQ : Polynomial (Polynomial ℚ)` together with its defining identity
`hPhiQ` — exactly the pair produced by `ModularPolynomialQ.exists_PhiQ`; supply the parallel
agent's `exists_PhiQ_closed` to obtain it unconditionally. -/
theorem PhiQ_eval_j_root [NeZero m] (PhiQ : Polynomial (Polynomial ℚ))
    (hPhiQ : ∀ τ : ℍ, orbitPoly m τ = specializeY (j τ) PhiQ)
    {τ σ : ℍ} {i : Option (ZMod m)} (h : j σ = f m i τ) :
    (specializeY (j τ) PhiQ).eval (j σ) = 0 := by
  rw [← hPhiQ τ]; exact orbitPoly_eval_eq_zero h

/-! ## (B7) The diagonal polynomial `G_m(X) = Φ_m(X, X)` and Kronecker's lemma -/

/-- The diagonal polynomial `G_m(X) := Φ_m(X, X) ∈ ℤ[X]`, obtained by substituting the coefficient
variable `Y` by the outer variable `X` (evaluating the outer `PhiZ` at `X : ℤ[X]`). -/
def diagPhiZ (PhiZ : Polynomial (Polynomial ℤ)) : Polynomial ℤ :=
  PhiZ.eval (X : Polynomial ℤ)

/-- The diagonal substitution commutes with `Y ↦ z`: evaluating `G_m` (mapped to `ℂ`) at `z`
equals evaluating `Φ_m(X, z)` at `z`. Both are the two ways to compute `Φ_m(z, z)`. -/
theorem diag_eval₂_eq (PhiZ : Polynomial (Polynomial ℤ)) (z : ℂ) :
    (PhiZ.eval (X : Polynomial ℤ)).eval₂ (Int.castRingHom ℂ) z
      = (specializeZ z PhiZ).eval z := by
  have key : (eval₂RingHom (Int.castRingHom ℂ) z).comp (evalRingHom (X : Polynomial ℤ))
      = eval₂RingHom (eval₂RingHom (Int.castRingHom ℂ) z) z := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp only [RingHom.comp_apply, coe_evalRingHom, coe_eval₂RingHom, eval_C, eval₂_C]
    · simp only [RingHom.comp_apply, coe_evalRingHom, coe_eval₂RingHom, eval_X, eval₂_X]
  have h := DFunLike.congr_fun key PhiZ
  simp only [RingHom.comp_apply, coe_evalRingHom, coe_eval₂RingHom] at h
  rw [specializeZ, coe_mapRingHom, eval_map]
  exact h

/-- **`G_m(j τ) = ∏_i (j τ − f_i τ)`.** Evaluating the diagonal polynomial (mapped to `ℂ`) at
`j τ` recovers the orbit product. The bridge Kronecker / `Integrality.lean` extract from. -/
theorem diagPhiZ_map_eval [NeZero m] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhiZ : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) (τ : ℍ) :
    (diagPhiZ PhiZ).eval₂ (Int.castRingHom ℂ) (j τ) = ∏ i : Option (ZMod m), (j τ - f m i τ) := by
  rw [diagPhiZ, diag_eval₂_eq, ← hPhiZ τ, orbitPoly_eval_eq_prod]

/-- **The diagonal CM root.** If `j τ = f m i τ` for some coset index `i` (a fixing relation at a
CM point), then `j τ` is a root of `G_m` (mapped to `ℂ`). Combined with Kronecker's `±1` leading
coefficient this yields integrality. -/
theorem diagPhiZ_eval_eq_zero [NeZero m] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhiZ : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ)
    {τ : ℍ} {i : Option (ZMod m)} (h : j τ = f m i τ) :
    (diagPhiZ PhiZ).eval₂ (Int.castRingHom ℂ) (j τ) = 0 := by
  rw [diagPhiZ_map_eval hPhiZ]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, sub_self])

/-- **(B9) The integrality bridge.** If `G_m = Φ_m(X, X)` has leading coefficient `±1`
(Kronecker's lemma, `(B7)`, proved as `diagPhiZ_natDegree_and_leadingCoeff`) and `j τ` is a root of `G_m`
(a CM relation `(B8)`, from `CMRelations.lean` via `diagPhiZ_eval_eq_zero`), then `j τ` is
integral over `ℤ`. This is exactly the shape `Integrality.lean` needs for `isIntegral_j_τ₁₆₃` at
`m = 41`. The `±1` monic-up-to-sign annihilator argument is proved here in full. -/
theorem isIntegral_of_kronecker {PhiZ : Polynomial (Polynomial ℤ)}
    (hlead : (diagPhiZ PhiZ).leadingCoeff = 1 ∨ (diagPhiZ PhiZ).leadingCoeff = -1)
    {τ : ℍ}
    (hroot : (diagPhiZ PhiZ).eval₂ (Int.castRingHom ℂ) (j τ) = 0) :
    IsIntegral ℤ (j τ) := by
  rcases hlead with h1 | h1
  · refine ⟨diagPhiZ PhiZ, h1, ?_⟩
    rw [algebraMap_int_eq]; exact hroot
  · refine ⟨-(diagPhiZ PhiZ), ?_, ?_⟩
    · change (-(diagPhiZ PhiZ)).leadingCoeff = 1
      rw [leadingCoeff_neg, h1]; norm_num
    · rw [algebraMap_int_eq, eval₂_neg, hroot, neg_zero]

end Chudnovsky

/-! ## Discharging the `hZ` gate of `exists_PhiZ`: the `w`-expansion integrality machinery

This appended section closes the `hZ` hypothesis of `exists_PhiZ` unconditionally, yielding
`exists_PhiZ_closed`. Each `q`-coefficient of `(orbitPoly m τ).coeff n · qᴺ` is (i) **rational**
(the `ℚ`-averaging of `ModularPolynomialQ.lean`, via a generic `qExpansion`-ring-hom toolkit
`GoodQ`) and (ii) an **algebraic integer** (the un-averaged width-`m` `w = wParam m`-expansion of
`∏_i (X − f_i)` has coefficients in `ℤ[ζ_m]`, matched to the `q`-coefficient at index `m·p` by
a width-`m` uniqueness argument). By `mem_bot_of_integral_of_rat` each coefficient lies in `⊥`. -/

namespace Chudnovsky

open UpperHalfPlane Complex ModularForm Finset Polynomial
open scoped Real Manifold MatrixGroups

variable {m : ℕ}


/-- Cusp-analytic with q-expansion coefficients in `R`, at width `h`. -/
structure GoodQ (h : ℝ) (R : Subring ℂ) (g : ℍ → ℂ) : Prop where
  per : Function.Periodic (g ∘ ofComplex) h
  holo : MDiff g
  bdd : IsBoundedAtImInfty g
  mem : ∀ n, (qExpansion h g).coeff n ∈ R

lemma GoodQ.ana {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {g : ℍ → ℂ} (hg : GoodQ h R g) :
    AnalyticAt ℂ (cuspFunction h g) 0 :=
  analyticAt_cuspFunction_zero hh hg.per hg.holo hg.bdd

lemma GoodQ.add {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {g₁ g₂ : ℍ → ℂ}
    (h₁ : GoodQ h R g₁) (h₂ : GoodQ h R g₂) : GoodQ h R (fun τ ↦ g₁ τ + g₂ τ) where
  per := by
    have := h₁.per.add h₂.per; simpa only [Function.Periodic, Function.comp_apply,
      Function.comp_def, Pi.add_apply] using this
  holo := h₁.holo.add h₂.holo
  bdd := h₁.bdd.add h₂.bdd
  mem n := by
    have : (fun τ ↦ g₁ τ + g₂ τ) = g₁ + g₂ := rfl
    rw [this, qExpansion_add (h₁.ana hh) (h₂.ana hh), map_add]
    exact R.add_mem (h₁.mem n) (h₂.mem n)

lemma GoodQ.mul {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {g₁ g₂ : ℍ → ℂ}
    (h₁ : GoodQ h R g₁) (h₂ : GoodQ h R g₂) : GoodQ h R (fun τ ↦ g₁ τ * g₂ τ) where
  per := by
    have := h₁.per.mul h₂.per; simpa only [Function.Periodic, Function.comp_apply,
      Function.comp_def, Pi.mul_apply] using this
  holo := h₁.holo.mul h₂.holo
  bdd := h₁.bdd.mul h₂.bdd
  mem n := by
    have : (fun τ ↦ g₁ τ * g₂ τ) = g₁ * g₂ := rfl
    rw [this, qExpansion_mul (h₁.ana hh) (h₂.ana hh), PowerSeries.coeff_mul]
    exact R.sum_mem (fun p _ ↦ R.mul_mem (h₁.mem p.1) (h₂.mem p.2))

lemma goodQ_one {h : ℝ} (_hh : 0 < h) {R : Subring ℂ} : GoodQ h R (fun _ : ℍ ↦ (1:ℂ)) where
  per := by simp only [Function.Periodic, Function.comp_apply, implies_true]
  holo := mdifferentiable_const
  bdd := Filter.const_boundedAtFilter atImInfty (1 : ℂ)
  mem n := by
    have h1 : (fun _ : ℍ ↦ (1:ℂ)) = (1 : ℍ → ℂ) := rfl
    rw [h1, qExpansion_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [PowerSeries.coeff_one, ↓reduceIte, one_mem]
    · rw [PowerSeries.coeff_one, if_neg hn]; exact R.zero_mem

lemma goodQ_smul {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {g : ℍ → ℂ} (hg : GoodQ h R g)
    {c : ℂ} (hc : c ∈ R) : GoodQ h R (fun τ ↦ c * g τ) where
  per := fun z ↦ by
    change c * (g ∘ ofComplex) (z + h) = c * (g ∘ ofComplex) z
    rw [hg.per z]
  holo := mdifferentiable_const.mul hg.holo
  bdd := hg.bdd.const_mul_left c
  mem n := by
    have he : (fun τ ↦ c * g τ) = c • g := by funext τ; simp [Pi.smul_apply, smul_eq_mul]
    rw [he, qExpansion_smul (hg.ana hh) c, PowerSeries.coeff_smul, smul_eq_mul]
    exact R.mul_mem hc (hg.mem n)

lemma goodQ_const {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    GoodQ h R (fun _ : ℍ ↦ c) := by
  have := goodQ_smul hh (goodQ_one hh (R := R)) hc
  simpa using this

lemma GoodQ.neg {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {g : ℍ → ℂ} (hg : GoodQ h R g) :
    GoodQ h R (fun τ ↦ - g τ) := by
  have := goodQ_smul hh hg (c := -1) (R.neg_mem R.one_mem)
  simpa using this

lemma GoodQ.sub {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {g₁ g₂ : ℍ → ℂ}
    (h₁ : GoodQ h R g₁) (h₂ : GoodQ h R g₂) : GoodQ h R (fun τ ↦ g₁ τ - g₂ τ) := by
  have := h₁.add hh (h₂.neg hh)
  simpa only [sub_eq_add_neg] using this

/-- `wParam` is holomorphic. -/
lemma mdifferentiable_wParam : MDiff (fun τ : ℍ ↦ wParam m τ) := by
  have heq : (fun τ : ℍ ↦ wParam m τ)
      = (fun z : ℂ ↦ Complex.exp (2 * ↑π * Complex.I * z / m)) ∘ (fun τ : ℍ ↦ (τ : ℂ)) := by
    funext τ; simp only [wParam, Function.comp]
  rw [heq]
  exact Differentiable.comp_mdifferentiable (by fun_prop) mdifferentiable_coe

/-- `(j·q)^k` is bounded at `i∞` (public, via the identity isogeny). -/
lemma isBoundedAtImInfty_jqPow (k : ℕ) :
    IsBoundedAtImInfty (fun τ : ℍ ↦ (j τ * q τ) ^ k) := by
  have hA : (1 : GL (Fin 2) ℝ) 1 0 = 0 := by
    simp only [Fin.isValue, Units.val_one, ne_eq, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne]
  have h := isBoundedAtImInfty_jqPow_comp k 1 hA
  simpa only [one_smul] using h

/-- `q` is bounded at `i∞`. -/
lemma isBoundedAtImInfty_q : IsBoundedAtImInfty (fun τ : ℍ ↦ q τ) :=
  (qParam_tendsto_atImInfty one_pos).isBigO_one ℝ

/-- Powers preserve `GoodQ`. -/
lemma GoodQ.pow {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {g : ℍ → ℂ} (hg : GoodQ h R g) :
    ∀ k : ℕ, GoodQ h R (fun τ ↦ g τ ^ k)
  | 0 => by simpa using goodQ_one hh (R := R)
  | (k+1) => by
    have := (hg.pow hh k).mul hh hg
    simpa [pow_succ] using this

lemma goodQ_q (R : Subring ℂ) : GoodQ 1 R (fun τ : ℍ ↦ q τ) where
  per := periodic_comp_ofComplex_of_vadd q_vadd_one
  holo := mdifferentiable_q
  bdd := isBoundedAtImInfty_q
  mem n := by
    have hHS : ∀ τ : ℍ, HasSum (fun k ↦ (if k = 1 then (1:ℂ) else 0) • q τ ^ k) (q τ) := by
      intro τ
      have := hasSum_ite_eq (1 : ℕ) (q τ)
      refine this.congr_fun (fun k ↦ ?_)
      by_cases hk : k = 1
      · subst hk; simp
      · simp [hk]
    have := qExpansion_coeff_unique_raw
      (analyticAt_cuspFunction_zero one_pos (periodic_comp_ofComplex_of_vadd q_vadd_one)
        mdifferentiable_q isBoundedAtImInfty_q)
      (periodic_comp_ofComplex_of_vadd q_vadd_one) mdifferentiable_q isBoundedAtImInfty_q hHS n
    rw [← this]
    by_cases hn : n = 1
    · rw [if_pos hn]; exact R.one_mem
    · rw [if_neg hn]; exact R.zero_mem

lemma goodQ_jq (R : Subring ℂ) : GoodQ 1 R (fun τ : ℍ ↦ j τ * q τ) where
  per := periodic_comp_ofComplex_of_vadd (fun τ ↦ by rw [j_vadd_one, q_vadd_one])
  holo := mdifferentiable_j_mul_q
  bdd := by simpa using isBoundedAtImInfty_jqPow 1
  mem n := by
    rw [qExpansion_j_mul_q, PowerSeries.coeff_map, eq_intCast (Int.castRingHom ℂ)]
    exact intCast_mem R _

lemma GoodQ.of_eq {h : ℝ} {R : Subring ℂ} {g g' : ℍ → ℂ} (hg : GoodQ h R g)
    (he : ∀ τ, g' τ = g τ) : GoodQ h R g' := by
  have : g' = g := funext he; rw [this]; exact hg

lemma goodQ_sum {h : ℝ} (hh : 0 < h) {R : Subring ℂ} {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, GoodQ h R (g i)) : GoodQ h R (fun τ ↦ ∑ i ∈ s, g i τ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [sum_empty] using goodQ_const hh (R := R) R.zero_mem
  | @insert a s ha ih =>
    have hrw : (fun τ ↦ ∑ i ∈ insert a s, g i τ)
        = (fun τ ↦ g a τ + ∑ i ∈ s, g i τ) := by
      funext τ; rw [Finset.sum_insert ha]
    rw [hrw]
    exact (hg a (Finset.mem_insert_self a s)).add hh
      (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

/-- **Rationality of the orbit-polynomial coefficients (structure + `ℚ`-coefficients).**
If `(orbitPoly m τ).coeff n = aeval (j τ) P` for a `ℚ`-polynomial `P` of degree `≤ N`, then that
coefficient is cusp-meromorphic of pole order `≤ N` with `ℚ`-coefficients. -/
lemma orbitPoly_coeff_isCuspMeroR_RQ [NeZero m] (n : ℕ) (P : Polynomial ℚ)
    (hP : ∀ τ : ℍ, (orbitPoly m τ).coeff n = aeval (j τ) P) (N : ℕ) (hN : P.natDegree ≤ N) :
    IsCuspMeroR (fun τ : ℍ ↦ (orbitPoly m τ).coeff n) N RQ := by
  have hsummand : ∀ k, GoodQ 1 RQ
      (fun τ ↦ ((P.coeff k : ℚ) : ℂ) * ((j τ * q τ) ^ k * q τ ^ (N - k))) := by
    intro k
    refine goodQ_smul one_pos ?_ (RingHom.mem_range.mpr ⟨P.coeff k, rfl⟩)
    exact ((goodQ_jq RQ).pow one_pos k).mul one_pos ((goodQ_q RQ).pow one_pos (N - k))
  have hgood : GoodQ 1 RQ (fun τ ↦ (orbitPoly m τ).coeff n * q τ ^ N) := by
    refine (goodQ_sum one_pos (Finset.range (N + 1)) _ (fun k _ ↦ hsummand k)).of_eq (fun τ ↦ ?_)
    rw [hP τ, aeval_def, eval₂_eq_sum_range' (algebraMap ℚ ℂ) (Nat.lt_succ_of_le hN),
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk ↦ ?_)
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : algebraMap ℚ ℂ (P.coeff k) = ((P.coeff k : ℚ) : ℂ) := by simp only [eq_ratCast]
    have hdist : (j τ) ^ k * q τ ^ N = (j τ * q τ) ^ k * q τ ^ (N - k) := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk']
    rw [hcast, mul_assoc, hdist]
  exact ⟨hgood.per, hgood.holo, hgood.bdd, hgood.mem⟩

/-- The base variable `w = wParam m τ` is the width-`m` `q`-parameter. -/
lemma wParam_eq_qParam (τ : ℍ) : wParam m τ = Function.Periodic.qParam (m : ℝ) (τ:ℂ) := by
  rw [wParam, Function.Periodic.qParam]; push_cast; ring_nf

/-- **Width-`m` raw `w`-expansion coefficient uniqueness** (mirrors `qExpansion_coeff_unique_raw`
at width `m`, with `w = wParam m` in place of `q`). -/
lemma wExpansion_coeff_unique_raw [NeZero m] {F : ℍ → ℂ} {c : ℕ → ℂ}
    (hFan : AnalyticAt ℂ (cuspFunction (m : ℝ) F) 0)
    (hFper : Function.Periodic (F ∘ ofComplex) (m : ℝ)) (hFholo : MDiff F)
    (hFbdd : IsBoundedAtImInfty F)
    (hF : ∀ τ : ℍ, HasSum (fun n ↦ c n • wParam m τ ^ n) (F τ)) (n : ℕ) :
    c n = (qExpansion (m : ℝ) F).coeff n := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hF' : ∀ τ : ℍ, HasSum (fun n ↦ c n • Function.Periodic.qParam (m : ℝ) (τ:ℂ) ^ n) (F τ) := by
    intro τ; simpa only [wParam_eq_qParam] using hF τ
  have hball1 := hasFPowerSeriesOnBall_cuspFunction hm hFan hF'
  have hsum2 : ∀ τ : ℍ,
      HasSum (fun k ↦ (qExpansion (m : ℝ) F).coeff k • Function.Periodic.qParam (m : ℝ) (τ:ℂ) ^ k)
        (F τ) := hasSum_qExpansion hm hFper hFholo hFbdd
  have hball2 := hasFPowerSeriesOnBall_cuspFunction hm hFan hsum2
  have heq := hball1.hasFPowerSeriesAt.eq_formalMultilinearSeries hball2.hasFPowerSeriesAt
  have hcoeff := congr_arg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) heq
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using hcoeff

/-! ## Width-`m` machinery: algebraic integrality of the `w`-expansion -/

/-- The subring of algebraic integers `ℤbar ⊆ ℂ`. -/
def RI : Subring ℂ := (integralClosure ℤ ℂ).toSubring

lemma mem_RI_iff {x : ℂ} : x ∈ RI ↔ IsIntegral ℤ x := by
  rw [RI, Subalgebra.mem_toSubring]; exact mem_integralClosure_iff ℤ ℂ

lemma intCast_mem_RI (n : ℤ) : (n : ℂ) ∈ RI := intCast_mem RI n

/-- Roots of unity are algebraic integers: `ζ_m ∈ ℤbar`. -/
lemma zetaM_mem_RI [NeZero m] : zetaM m ∈ RI := by
  rw [mem_RI_iff]
  refine ⟨X ^ m - C 1, monic_X_pow_sub_C 1 (NeZero.ne m), ?_⟩
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_one, eval₂_sub, eval₂_X_pow, zetaM_pow_m,
    eval₂_one, sub_self]

lemma zetaM_zpow_mem_RI [NeZero m] (n : ℤ) : zetaM m ^ n ∈ RI := by
  rw [mem_RI_iff]
  refine ⟨X ^ m - C 1, monic_X_pow_sub_C 1 (NeZero.ne m), ?_⟩
  have hpow : (zetaM m ^ n) ^ m = 1 := by
    rw [← zpow_natCast (zetaM m ^ n) m, ← zpow_mul]
    exact (zetaM_zpow_eq_one_iff (n * (m : ℤ))).mpr ⟨n, by ac_rfl⟩
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_one, eval₂_sub, eval₂_X_pow, hpow, eval₂_one,
    sub_self]

/-- General period-`p` version of `periodic_comp_ofComplex_of_vadd`. -/
lemma periodic_comp_ofComplex_of_vadd_gen {f : ℍ → ℂ} {p : ℝ} (_hp : 0 < p)
    (hf : ∀ τ : ℍ, f ((p : ℝ) +ᵥ τ) = f τ) : Function.Periodic (f ∘ ofComplex) p := by
  intro w
  rcases lt_or_ge 0 w.im with hw | hw
  · have himeq : (w + (p:ℂ)).im = w.im := by simp
    have hw1 : 0 < (w + (p:ℂ)).im := by rw [himeq]; exact hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    have h := hf ⟨w, hw⟩
    convert h using 2
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_vadd]; simp [add_comm]
  · have hw1 : (w + (p:ℂ)).im ≤ 0 := by
      simp only [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
    simp only [Function.comp_apply]
    rw [ofComplex_apply_eq_of_im_nonpos hw1 (by simpa using hw)]

lemma wParam_vadd_m [NeZero m] (τ : ℍ) : wParam m ((m : ℝ) +ᵥ τ) = wParam m τ := by
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [wParam, wParam, UpperHalfPlane.coe_vadd,
    show 2*↑π*Complex.I*(((m : ℝ):ℂ)+↑τ)/m = 2*↑π*Complex.I + 2*↑π*Complex.I*↑τ/m by
      field_simp; push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

lemma f_vadd_m [NeZero m] (i : Option (ZMod m)) (τ : ℍ) :
    f m i ((m : ℝ) +ᵥ τ) = f m i τ := by
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  cases i with
  | none =>
    simp only [f_none]
    have hpt : AInf m • ((m : ℝ) +ᵥ τ) = ((m^2 : ℕ) : ℝ) +ᵥ (AInf m • τ) := by
      apply UpperHalfPlane.ext
      simp only [coe_AInf_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
    rw [hpt]
    simpa only [Int.cast_natCast] using j_vadd_int (m ^ 2 : ℕ) (AInf m • τ)
  | some b =>
    simp only [f_some]
    have hpt : Acol m b.val • ((m : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ (Acol m b.val • τ) := by
      apply UpperHalfPlane.ext
      simp only [coe_Acol_smul, UpperHalfPlane.coe_vadd]; push_cast; field_simp; ring
    rw [hpt, j_vadd_one]

lemma isBoundedAtImInfty_wParam [NeZero m] : IsBoundedAtImInfty (fun τ : ℍ ↦ wParam m τ) := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : Filter.Tendsto (fun τ : ℍ ↦ wParam m τ) atImInfty (nhds 0) := by
    simpa only [wParam_eq_qParam] using qParam_tendsto_atImInfty (h := (m : ℝ)) hm
  exact ht.isBigO_one ℝ

/-- Reindexing helper: a function with a `w`-expansion supported on the (injective) image of `e`
with `ℤbar`-coefficients is `GoodQ` at width `m` over `ℤbar`. -/
lemma goodQ_of_wHasSum [NeZero m] {F : ℍ → ℂ} {a : ℕ → ℂ} {e : ℕ → ℕ}
    (hpe : Function.Periodic (F ∘ ofComplex) (m : ℝ)) (hho : MDiff F) (hbd : IsBoundedAtImInfty F)
    (hei : Function.Injective e) (ha : ∀ n, a n ∈ RI)
    (hHS : ∀ τ : ℍ, HasSum (fun n ↦ a n • wParam m τ ^ (e n)) (F τ)) :
    GoodQ (m : ℝ) RI F := by
  classical
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set b : ℕ → ℂ := Function.extend e a (fun _ ↦ 0) with hb
  have hbmem : ∀ t, b t ∈ RI := by
    intro t
    by_cases ht : ∃ n, e n = t
    · obtain ⟨n, rfl⟩ := ht
      rw [hb, hei.extend_apply]; exact ha n
    · rw [hb, Function.extend_apply' _ _ _ (by rintro ⟨n, rfl⟩; exact ht ⟨n, rfl⟩)]
      exact RI.zero_mem
  have hHS' : ∀ τ : ℍ, HasSum (fun t ↦ b t • wParam m τ ^ t) (F τ) := by
    intro τ
    have hz : ∀ t ∉ Set.range e, (fun t ↦ b t • wParam m τ ^ t) t = 0 := by
      intro t ht
      have hbt : b t = 0 := by
        rw [hb, Function.extend_apply' _ _ _ (fun ⟨n, hn⟩ ↦ ht ⟨n, hn⟩)]
      change b t • wParam m τ ^ t = 0
      rw [hbt, zero_smul]
    rw [← hei.hasSum_iff hz]
    refine (hHS τ).congr_fun (fun n ↦ ?_)
    simp only [Function.comp_apply, hb, hei.extend_apply]
  have hFan : AnalyticAt ℂ (cuspFunction (m : ℝ) F) 0 :=
    analyticAt_cuspFunction_zero hm hpe hho hbd
  exact ⟨hpe, hho, hbd, fun n ↦ by
    rw [← wExpansion_coeff_unique_raw hFan hpe hho hbd hHS' n]; exact hbmem n⟩

/-- `G_∞ = f_∞ · w^{m²}` is `GoodQ` at width `m` over `ℤbar` (its `w`-expansion has integer
coefficients). -/
lemma goodQ_G_none [NeZero m] :
    GoodQ (m : ℝ) RI (fun τ : ℍ ↦ f m none τ * wParam m τ ^ (m ^ 2)) := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hval : ∀ τ : ℍ,
      f m none τ * wParam m τ ^ (m ^ 2) = (j (AInf m • τ) * q (AInf m • τ)) ^ 1 := by
    intro τ
    have h := Fi_none_eq (m := m) 1 τ
    rw [mul_one] at h
    rw [show wParam m τ ^ (m ^ 2) = q τ ^ m by
      have := wParam_pow_mk (m := m) 1 τ; rwa [mul_one, mul_one] at this]
    simpa only [f_none, j_def, pow_one, mul_eq_mul_left_iff, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] using h
  have hpe : Function.Periodic ((fun τ : ℍ ↦ f m none τ * wParam m τ ^ (m ^ 2)) ∘ ofComplex)
      (m : ℝ) :=
    periodic_comp_ofComplex_of_vadd_gen hm (fun τ ↦ by rw [f_vadd_m, wParam_vadd_m])
  have hho : MDiff (fun τ : ℍ ↦ f m none τ * wParam m τ ^ (m ^ 2)) :=
    (mdifferentiable_f none).mul (mdifferentiable_wParam.pow (m ^ 2))
  have hbd : IsBoundedAtImInfty (fun τ : ℍ ↦ f m none τ * wParam m τ ^ (m ^ 2)) := by
    rw [funext hval]
    exact isBoundedAtImInfty_jqPow_comp 1 (AInf m) (by simp only [Fin.isValue, val_AInf,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one])
  refine goodQ_of_wHasSum hpe hho hbd (e := fun n ↦ m ^ 2 * n)
    (a := fun n ↦ ((PowerSeries.coeff n jqInt : ℤ) : ℂ))
    (fun a b hab ↦ Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) 2) hab)
    (fun n ↦ intCast_mem_RI _) (fun τ ↦ ?_)
  have h := hasSum_f_none (m := m) τ
  refine h.congr_fun (fun n ↦ ?_)
  rw [smul_eq_mul, ← pow_mul]

/-- `G_b = f_b · w^{m²}` is `GoodQ` at width `m` over `ℤbar` (its `w`-expansion has `ℤ[ζ_m]`
coefficients). -/
lemma goodQ_G_some [NeZero m] (b : ZMod m) :
    GoodQ (m : ℝ) RI (fun τ : ℍ ↦ f m (some b) τ * wParam m τ ^ (m ^ 2)) := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hw2 : ∀ τ : ℍ, wParam m τ ^ (m ^ 2) = q τ ^ m := fun τ ↦ by
    have := wParam_pow_mk (m := m) 1 τ; rwa [mul_one, mul_one] at this
  have heq : (fun τ : ℍ ↦ f m (some b) τ * wParam m τ ^ (m ^ 2))
      = (fun τ : ℍ ↦ (j (Acol m b.val • τ) * q (Acol m b.val • τ)) ^ 1)
        * (fun τ : ℍ ↦ zetaM m ^ (-(↑b.val * ↑(1:ℕ) : ℤ)) * wParam m τ ^ ((m ^ 2 - 1) * 1)) := by
    funext τ
    simp only [Pi.mul_apply]
    rw [hw2 τ, ← Fi_some_eq (m := m) 1 b τ, pow_one, mul_one]
  have hpe : Function.Periodic ((fun τ : ℍ ↦ f m (some b) τ * wParam m τ ^ (m ^ 2)) ∘ ofComplex)
      (m : ℝ) :=
    periodic_comp_ofComplex_of_vadd_gen hm (fun τ ↦ by rw [f_vadd_m, wParam_vadd_m])
  have hho : MDiff (fun τ : ℍ ↦ f m (some b) τ * wParam m τ ^ (m ^ 2)) :=
    (mdifferentiable_f (some b)).mul (mdifferentiable_wParam.pow (m ^ 2))
  have hbd : IsBoundedAtImInfty (fun τ : ℍ ↦ f m (some b) τ * wParam m τ ^ (m ^ 2)) := by
    rw [heq]
    exact Filter.BoundedAtFilter.mul
      (isBoundedAtImInfty_jqPow_comp 1 (Acol m b.val) (by simp [val_Acol]))
      (isBoundedAtImInfty_of_norm_le_one (fun τ ↦ norm_gB_le_one 1 b τ))
  refine goodQ_of_wHasSum hpe hho hbd (e := fun n ↦ (m ^ 2 - 1) + n)
    (a := fun n ↦ ((PowerSeries.coeff n jqInt : ℤ) : ℂ)
      * zetaM m ^ ((↑b.val : ℤ) * ((n : ℤ) - 1)))
    (add_right_injective (m ^ 2 - 1))
    (fun n ↦ RI.mul_mem (intCast_mem_RI _) (zetaM_zpow_mem_RI _)) (fun τ ↦ ?_)
  have hraw := hasSum_coset_some (m := m) 1 b τ
  have hv : (f m (some b) τ) ^ 1 * q τ ^ (m * 1) = f m (some b) τ * wParam m τ ^ (m ^ 2) := by
    rw [pow_one, mul_one, hw2 τ]
  rw [hv] at hraw
  refine hraw.congr_fun (fun n ↦ ?_)
  rw [pow_one, smul_eq_mul, mul_one]
  ring_nf

lemma goodQ_w [NeZero m] (R : Subring ℂ) : GoodQ (m : ℝ) R (fun τ : ℍ ↦ wParam m τ) := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨periodic_comp_ofComplex_of_vadd_gen hm (fun τ ↦ wParam_vadd_m τ),
    mdifferentiable_wParam, isBoundedAtImInfty_wParam, fun n ↦ ?_⟩
  have hHS : ∀ τ : ℍ,
      HasSum (fun k ↦ (if k = 1 then (1:ℂ) else 0) • wParam m τ ^ k) (wParam m τ) := by
    intro τ
    refine (hasSum_ite_eq (1 : ℕ) (wParam m τ)).congr_fun (fun k ↦ ?_)
    by_cases hk : k = 1
    · subst hk; simp
    · simp [hk]
  have := wExpansion_coeff_unique_raw
    (analyticAt_cuspFunction_zero hm (periodic_comp_ofComplex_of_vadd_gen hm wParam_vadd_m)
      mdifferentiable_wParam isBoundedAtImInfty_wParam)
    (periodic_comp_ofComplex_of_vadd_gen hm wParam_vadd_m) mdifferentiable_wParam
    isBoundedAtImInfty_wParam hHS n
  rw [← this]
  by_cases hn : n = 1
  · rw [if_pos hn]; exact R.one_mem
  · rw [if_neg hn]; exact R.zero_mem

lemma goodQ_G [NeZero m] (i : Option (ZMod m)) :
    GoodQ (m : ℝ) RI (fun τ : ℍ ↦ f m i τ * wParam m τ ^ (m ^ 2)) := by
  cases i with
  | none => exact goodQ_G_none
  | some b => exact goodQ_G_some b

lemma coeff_linMul_zero (α β : ℂ) (Q : Polynomial ℂ) :
    ((C α * X - C β) * Q).coeff 0 = -(β * Q.coeff 0) := by
  rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_zero_eq_eval_zero]; simp only [
    eval_mul, eval_X, zero_mul, mul_zero, zero_sub]

lemma coeff_linMul_succ (α β : ℂ) (Q : Polynomial ℂ) (k : ℕ) :
    ((C α * X - C β) * Q).coeff (k + 1) = α * Q.coeff k - β * Q.coeff (k + 1) := by
  rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul]

/-- **The product induction.** Every coefficient of the pole-cleared orbit polynomial
`∏_i (w^{m²}·X − f_i·w^{m²})` is `GoodQ` at width `m` over the algebraic integers `ℤbar`. -/
lemma goodQ_prod_coeff [NeZero m] (s : Finset (Option (ZMod m))) :
    ∀ n : ℕ, GoodQ (m : ℝ) RI (fun τ : ℍ ↦
      (∏ i ∈ s, (C (wParam m τ ^ (m ^ 2)) * X
        - C (f m i τ * wParam m τ ^ (m ^ 2)))).coeff n) := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hwpow : GoodQ (m : ℝ) RI (fun τ : ℍ ↦ wParam m τ ^ (m ^ 2)) :=
    (goodQ_w RI).pow hm (m ^ 2)
  classical
  induction s using Finset.induction with
  | empty =>
    intro n
    by_cases hn : n = 0
    · refine (goodQ_const hm (show (1:ℂ) ∈ RI from RI.one_mem)).of_eq (fun τ ↦ ?_)
      simp only [map_pow, map_mul, prod_empty, hn, coeff_one, ↓reduceIte]
    · refine (goodQ_const hm RI.zero_mem).of_eq (fun τ ↦ ?_)
      simp only [map_pow, map_mul, prod_empty, coeff_one, hn, ↓reduceIte]
  | @insert a s ha ih =>
    intro n
    cases n with
    | zero =>
      refine (((goodQ_G a).mul hm (ih 0)).neg hm).of_eq (fun τ ↦ ?_)
      rw [Finset.prod_insert ha, coeff_linMul_zero]
    | succ k =>
      refine ((hwpow.mul hm (ih k)).sub hm ((goodQ_G a).mul hm (ih (k + 1)))).of_eq (fun τ ↦ ?_)
      rw [Finset.prod_insert ha, coeff_linMul_succ]

/-- **Width-`m` integrality of `(orbitPoly).coeff n · q^N`.** For `m² (m+1) ≤ m·N`, the
function `(orbitPoly m τ).coeff n · q^N` is `GoodQ` at width `m` over the algebraic integers:
its `w`-expansion has algebraic-integer coefficients. -/
lemma goodQ_orbitPoly_coeff_mul_qpow [NeZero m] (n N : ℕ) (hN : m ^ 2 * (m + 1) ≤ m * N) :
    GoodQ (m : ℝ) RI (fun τ : ℍ ↦ (orbitPoly m τ).coeff n * q τ ^ N) := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have key := goodQ_prod_coeff (Finset.univ (α := Option (ZMod m))) n
  have hwe : GoodQ (m : ℝ) RI (fun τ : ℍ ↦ wParam m τ ^ (m * N - m ^ 2 * (m + 1))) :=
    (goodQ_w RI).pow hm _
  refine (key.mul hm hwe).of_eq (fun τ ↦ ?_)
  have hpe : (∏ i : Option (ZMod m), (C (wParam m τ ^ (m ^ 2)) * X
        - C (f m i τ * wParam m τ ^ (m ^ 2)))).coeff n
      = wParam m τ ^ (m ^ 2 * (m + 1)) * (orbitPoly m τ).coeff n := by
    have hfac : ∀ i : Option (ZMod m),
        (C (wParam m τ ^ (m ^ 2)) * X - C (f m i τ * wParam m τ ^ (m ^ 2)))
          = C (wParam m τ ^ (m ^ 2)) * (X - C (f m i τ)) := fun i ↦ by rw [map_mul]; ring
    rw [Finset.prod_congr rfl (fun i _ ↦ hfac i), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_option, ZMod.card, orbitPoly, ← C_pow, ← pow_mul, coeff_C_mul]
  have hcombine : wParam m τ ^ (m ^ 2 * (m + 1)) * wParam m τ ^ (m * N - m ^ 2 * (m + 1))
      = q τ ^ N := by
    rw [← pow_add, Nat.add_sub_cancel' hN, pow_mul, wParam_pow_m]
  change (orbitPoly m τ).coeff n * q τ ^ N
      = (∏ i : Option (ZMod m), (C (wParam m τ ^ (m ^ 2)) * X
          - C (f m i τ * wParam m τ ^ (m ^ 2)))).coeff n * wParam m τ ^ (m * N - m ^ 2 * (m + 1))
  rw [hpe, mul_right_comm, hcombine, mul_comm]

/-- **Matching width-1 and width-`m` coefficients.** For a function `F` that is both `1`-periodic
and `m`-periodic, holomorphic and bounded at the cusp, the `p`-th ordinary `q`-coefficient equals
the `(m·p)`-th `w`-coefficient (`q = w^m`). -/
lemma widthm_coeff_eq [NeZero m] {F : ℍ → ℂ}
    (hp1 : Function.Periodic (F ∘ ofComplex) 1) (hpm : Function.Periodic (F ∘ ofComplex) (m : ℝ))
    (hho : MDiff F) (hbd : IsBoundedAtImInfty F) (p : ℕ) :
    (qExpansion 1 F).coeff p = (qExpansion (m : ℝ) F).coeff (m * p) := by
  classical
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmne : m ≠ 0 := NeZero.ne m
  set a : ℕ → ℂ := fun p ↦ (qExpansion 1 F).coeff p with ha
  set c : ℕ → ℂ := Function.extend (fun p ↦ m * p) a (fun _ ↦ 0) with hc
  have hei : Function.Injective (fun p : ℕ ↦ m * p) :=
    fun x y h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hmne) h
  have hHSw : ∀ τ : ℍ, HasSum (fun t ↦ c t • wParam m τ ^ t) (F τ) := by
    intro τ
    have h1 : HasSum (fun p ↦ a p • q τ ^ p) (F τ) := hasSum_qExpansion one_pos hp1 hho hbd τ
    have h2 : HasSum (fun p ↦ a p • wParam m τ ^ (m * p)) (F τ) := by
      refine h1.congr_fun (fun p ↦ ?_); rw [pow_mul, wParam_pow_m]
    have hz : ∀ t ∉ Set.range (fun p : ℕ ↦ m * p), (fun t ↦ c t • wParam m τ ^ t) t = 0 := by
      intro t ht
      have hct : c t = 0 :=
        Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ ↦ ht ⟨p, hp⟩)
      change c t • wParam m τ ^ t = 0; rw [hct, zero_smul]
    rw [← hei.hasSum_iff hz]
    refine h2.congr_fun (fun p ↦ ?_)
    simp only [Function.comp_apply, hc, hei.extend_apply]
  have hFan : AnalyticAt ℂ (cuspFunction (m : ℝ) F) 0 := analyticAt_cuspFunction_zero hm hpm hho hbd
  have huniq := wExpansion_coeff_unique_raw hFan hpm hho hbd hHSw (m * p)
  have hcval : c (m * p) = a p := hei.extend_apply a (fun _ ↦ 0) p
  rw [hcval] at huniq; exact huniq

/-- **The `⊥`-gate `hZ`, discharged for each `n`.** Each orbit-polynomial coefficient is
cusp-meromorphic of finite order with coefficients in `⊥ ⊆ ℂ` (the integers): rational (averaging)
and an algebraic integer (the `ℤ[ζ_m]` `w`-expansion), hence in `⊥`. -/
theorem orbitPoly_coeff_isCuspMeroR_bot [Fact m.Prime] (n : ℕ) :
    ∃ N : ℕ, IsCuspMeroR (fun τ : ℍ ↦ (orbitPoly m τ).coeff n) N (⊥ : Subring ℂ) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  obtain ⟨P, hP⟩ := mem_polyJ_iff.mp (orbitPoly_coeff_mem_polyJ (m := m) n)
  refine ⟨P.natDegree + (m ^ 2 + m), ?_⟩
  set N := P.natDegree + (m ^ 2 + m) with hNdef
  have hrat : IsCuspMeroR (fun τ : ℍ ↦ (orbitPoly m τ).coeff n) N RQ :=
    orbitPoly_coeff_isCuspMeroR_RQ n P hP N (by omega)
  have hNint : m ^ 2 * (m + 1) ≤ m * N := by
    calc m ^ 2 * (m + 1) = m * (m ^ 2 + m) := by ring
      _ ≤ m * N := Nat.mul_le_mul_left m (Nat.le_add_left _ _)
  have hint : GoodQ (m : ℝ) RI (fun τ : ℍ ↦ (orbitPoly m τ).coeff n * q τ ^ N) :=
    goodQ_orbitPoly_coeff_mul_qpow n N hNint
  refine ⟨hrat.periodic, hrat.holo, hrat.bdd, fun p ↦ ?_⟩
  -- the `p`-th `q`-coefficient of `coeff_n · q^N`
  have hRQ : (qExpansion 1 (fun τ : ℍ ↦ (orbitPoly m τ).coeff n * q τ ^ N)).coeff p ∈ RQ :=
    hrat.coeff_mem p
  have hRI : (qExpansion 1 (fun τ : ℍ ↦ (orbitPoly m τ).coeff n * q τ ^ N)).coeff p ∈ RI := by
    rw [widthm_coeff_eq hrat.periodic hint.per hrat.holo hrat.bdd p]
    exact hint.mem (m * p)
  obtain ⟨r, hr⟩ := RingHom.mem_range.mp hRQ
  exact mem_bot_of_integral_of_rat (mem_RI_iff.mp hRI) ⟨r, hr.symm⟩


/-! ## The unconditional keystone `Φ_m ∈ ℤ[Y][X]` and the unconditional `ℚ`-root bridge -/

/-- **(B6) fully closed.** For a prime `m`, the modular polynomial `Φ_m ∈ ℤ[Y][X]` exists with the
keystone identity `∏_i (X − f_i τ) = Φ_m(X, j τ)` for every `τ`. The `⊥`-coefficient
cusp-meromorphy gate `hZ` of `exists_PhiZ` is discharged by the `w`-expansion integrality machinery
(`orbitPoly_coeff_isCuspMeroR_bot`): rationality from the `ℚ`-averaging, algebraic integrality from
the `ℤ[ζ_m]`-coefficient `w`-expansion, combined pointwise by `mem_bot_of_integral_of_rat`. -/
theorem exists_PhiZ_closed [Fact m.Prime] :
    ∃ PhiZ : Polynomial (Polynomial ℤ),
      ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ :=
  exists_PhiZ orbitPoly_coeff_isCuspMeroR_bot

/-- **The root bridge, unconditional `ℚ`-version.** Instantiating `PhiQ_eval_j_root` with the
parallel agent's `exists_PhiQ_closed`: for a prime `m`, if `j σ = f m i τ` for some coset index
`i` (a CM relation), then there is a modular polynomial `Φ_m ∈ ℚ[Y][X]` with the keystone identity
for which `Φ_m(j σ, j τ) = 0`. This is the shape `Rationality.lean` / `MasserA1.lean` consume. -/
theorem exists_PhiQ_j_root [Fact m.Prime] {τ σ : ℍ} {i : Option (ZMod m)} (h : j σ = f m i τ) :
    ∃ PhiQ : Polynomial (Polynomial ℚ),
      (∀ ρ : ℍ, orbitPoly m ρ = specializeY (j ρ) PhiQ) ∧
        (specializeY (j τ) PhiQ).eval (j σ) = 0 := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  obtain ⟨PhiQ, hPhiQ⟩ := exists_PhiQ_closed (m := m)
  exact ⟨PhiQ, hPhiQ, PhiQ_eval_j_root PhiQ hPhiQ h⟩

end Chudnovsky

end PortFile_6


-- ==================== SingularModuli\Kronecker.lean ====================

section PortFile_7

/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
-/


/-!
# Kronecker's unit-leading-coefficient lemma for the diagonal modular polynomial (Phase C, B7)

This file discharges the gated hypothesis `hlead` of
`ModularPolynomialZ.isIntegral_of_kronecker`: for a prime `m ≥ 2` and **any**
`PhiZ : ℤ[Y][X]` satisfying the keystone identity `orbitPoly m τ = Φ_m(X, j τ)`, the diagonal
`G_m := diagPhiZ PhiZ = Φ_m(X, X)` has

* `natDegree = 2·m`  (`diagPhiZ_natDegree_eq`), and
* `leadingCoeff = -1`  (`diagPhiZ_leadingCoeff_eq_neg_one`), hence `±1`
  (`diagPhiZ_leadingCoeff_eq`).

## The argument — pure limit calculus at the cusp `Im τ → ∞`

All series manipulation is already packaged upstream; here we only take limits along
`UpperHalfPlane.atImInfty`.

The single analytic input is `jq_tendsto_one : j τ · q τ → 1`, proved from the fact that the
`q`-expansion of `j·q` extends analytically across the cusp with value the constant coefficient
`jqInt.coeff 0 = 1` (`UpperHalfPlane.eq_cuspFunction` + continuity of `cuspFunction`). Composing
with the isogenies `Acol`/`AInf` (which push towards the cusp, `tendsto_smul_atImInfty`) and using
`q = wᵐ`, `q(Acol • τ) = ζᵇ·w`, `q(AInf • τ) = w^{m²}` gives, as `Im τ → ∞`:

* each `some b` factor `(j τ − f_b τ)·q → 1`   (`some_factor_tendsto_one`);
* the `∞` factor `(j τ − f_∞ τ)·qᵐ → −1`       (`none_factor_tendsto_neg_one`);

so the orbit product `D(τ)·q^{2m} = G_m(j τ)·q^{2m} → 1^m·(−1) = −1`
(`orbit_prod_tendsto_neg_one`). Matching this against the polynomial expansion
`G_m(j τ)·q^{d} → leadingCoeff` (`eval2_qpow_tendsto`, using `(j·q)ʳ·q^{d−r} → 0` for `d > r`),
uniqueness of limits (`atImInfty.NeBot`) forces `d = 2m` and `leadingCoeff = −1`.

Everything downstream of `±1` is `isIntegral_of_kronecker`; `isIntegral_j_of_cm` composes the two
so that only the CM relation `j τ = f m i τ` and the defining identity `hPhi` are needed.
-/



namespace Chudnovsky

open UpperHalfPlane Complex ModularForm EisensteinSeries Polynomial Finset
open scoped Real ComplexOrder Manifold MatrixGroups

open Filter Topology

variable {m : ℕ}

/-! ### The cusp limit `j·q → 1` -/

/-- `q τ → 0` as `Im τ → ∞`. -/
lemma q_tendsto_zero : Tendsto (fun τ : ℍ ↦ q τ) atImInfty (nhds 0) := by
  simpa only [q] using qParam_tendsto_atImInfty one_pos

/-- `j·q` is bounded at the cusp (it tends to `1`); reconstructed from
`discriminant = q · ∏ (1 − qⁿ)²⁴` and `j·Δ = E₄³`. -/
lemma isBoundedAtImInfty_jq' : IsBoundedAtImInfty (fun τ : ℍ ↦ j τ * q τ) := by
  have hrec : (fun τ : ℍ ↦ j τ * q τ)
      = ⇑E₄ * (⇑E₄ * (⇑E₄ * fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹)) := by
    funext τ
    simp only [Pi.mul_apply]
    have hΔ : discriminant τ = q τ * ∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24 := discriminant_eq_q_prod τ
    have hP0 : (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24) ≠ 0 := fun h0 ↦
      discriminant_ne_zero τ (by rw [hΔ, h0, mul_zero])
    have hjq : j τ * q τ = E₄ τ ^ 3 * (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hP0, mul_assoc, ← hΔ]
      exact j_mul_discriminant τ
    rw [hjq]; ring
  rw [hrec]
  have hE : IsBoundedAtImInfty ⇑E₄ := ModularFormClass.bdd_at_infty E₄
  have hPinv : Tendsto (fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹) atImInfty (nhds 1) := by
    simpa only [inv_one] using tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  have hPb : IsBoundedAtImInfty (fun τ : ℍ ↦ (∏' n : ℕ, (1 - eta_q n ↑τ) ^ 24)⁻¹) :=
    hPinv.isBigO_one ℝ
  exact Filter.BoundedAtFilter.mul hE (Filter.BoundedAtFilter.mul hE
    (Filter.BoundedAtFilter.mul hE hPb))

/-- **The single analytic input.** `j τ · q τ → 1` as `Im τ → ∞`: the `q`-expansion of `j·q`
extends analytically across the cusp with value its constant coefficient `jqInt.coeff 0 = 1`. -/
lemma jq_tendsto_one : Tendsto (fun τ : ℍ ↦ j τ * q τ) atImInfty (nhds 1) := by
  have hper : Function.Periodic ((fun τ : ℍ ↦ j τ * q τ) ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd (fun τ ↦ by rw [j_vadd_one, q_vadd_one])
  have han : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ j τ * q τ)) 0 :=
    analyticAt_cuspFunction_zero one_pos hper mdifferentiable_j_mul_q isBoundedAtImInfty_jq'
  have hcts : ContinuousAt (cuspFunction 1 (fun τ : ℍ ↦ j τ * q τ)) 0 := han.continuousAt
  have hcusp0 : cuspFunction 1 (fun τ : ℍ ↦ j τ * q τ) 0 = 1 := by
    have h := j_mul_q_qExpansion_coeff_zero
    rw [qExpansion_coeff] at h
    simpa only [j_def, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero,
      one_mul] using h
  have hcomp : Tendsto (fun τ : ℍ ↦ cuspFunction 1 (fun ρ : ℍ ↦ j ρ * q ρ) (q τ)) atImInfty
      (nhds (cuspFunction 1 (fun τ : ℍ ↦ j τ * q τ) 0)) := hcts.tendsto.comp q_tendsto_zero
  rw [hcusp0] at hcomp
  refine hcomp.congr (fun τ ↦ ?_)
  exact eq_cuspFunction τ one_ne_zero hper

/-- `j·q` composed with an isogeny `A` of lower-left entry `0` (which pushes towards `i∞`) still
tends to `1`. -/
lemma jq_comp_tendsto_one {A : GL (Fin 2) ℝ} (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) :
    Tendsto (fun τ : ℍ ↦ j (A • τ) * q (A • τ)) atImInfty (nhds 1) :=
  jq_tendsto_one.comp (tendsto_smul_atImInfty hA)

/-- The base variable `w = wParam m τ → 0` at the cusp (it is `q` of the coset point at `b = 0`). -/
lemma wParam_tendsto_zero [NeZero m] :
    Tendsto (fun τ : ℍ ↦ wParam m τ) atImInfty (nhds 0) := by
  have h : Tendsto (fun τ : ℍ ↦ q (Acol m (0 : ℤ) • τ)) atImInfty (nhds 0) :=
    q_tendsto_zero.comp (tendsto_smul_atImInfty (g := Acol m (0 : ℤ)) (by simp only [Fin.isValue,
      val_Acol, Int.cast_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]))
  refine h.congr (fun τ ↦ ?_)
  rw [q_Acol_smul]; simp only [zpow_ofNat, pow_zero, one_mul]

/-! ### Per-factor limits of the orbit product -/

/-- Each `some b` factor of the orbit product, times `q`, tends to `1`. -/
lemma some_factor_tendsto_one [Fact m.Prime] (b : ZMod m) :
    Tendsto (fun τ : ℍ ↦ (j τ - f m (some b) τ) * q τ) atImInfty (nhds 1) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have hm2 : 2 ≤ m := (Fact.out : m.Prime).two_le
  -- `f_b · q → 0`
  have hfac : Tendsto (fun τ : ℍ ↦ f m (some b) τ * q τ) atImInfty (nhds 0) := by
    have hkey : ∀ τ : ℍ, f m (some b) τ * q τ
        = (j (Acol m (b.val : ℤ) • τ) * q (Acol m (b.val : ℤ) • τ))
          * (zetaM m ^ (-(b.val : ℤ)) * wParam m τ ^ (m - 1)) := by
      intro τ
      have hz : zetaM m ≠ 0 := zetaM_ne_zero
      rw [f_some, q_Acol_smul (m := m), ← wParam_pow_m (m := m) τ]
      have hzz : zetaM m ^ (b.val : ℤ) * zetaM m ^ (-(b.val : ℤ)) = 1 := by
        rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
      have hww : wParam m τ * wParam m τ ^ (m - 1) = wParam m τ ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ m by omega)]
      rw [show (j (Acol m (b.val : ℤ) • τ) * (zetaM m ^ (b.val : ℤ) * wParam m τ))
            * (zetaM m ^ (-(b.val : ℤ)) * wParam m τ ^ (m - 1))
          = j (Acol m (b.val : ℤ) • τ) * (zetaM m ^ (b.val : ℤ) * zetaM m ^ (-(b.val : ℤ)))
            * (wParam m τ * wParam m τ ^ (m - 1)) from by ac_rfl, hzz, hww, mul_one]
    have hA : Tendsto (fun τ : ℍ ↦ j (Acol m (b.val : ℤ) • τ) * q (Acol m (b.val : ℤ) • τ))
        atImInfty (nhds 1) :=
      jq_comp_tendsto_one (A := Acol m (b.val : ℤ)) (by simp [val_Acol])
    have hB : Tendsto (fun τ : ℍ ↦ zetaM m ^ (-(b.val : ℤ)) * wParam m τ ^ (m - 1)) atImInfty
        (nhds 0) := by
      have hw : Tendsto (fun τ : ℍ ↦ wParam m τ ^ (m - 1)) atImInfty (nhds 0) := by
        simpa only [zero_pow (show m - 1 ≠ 0 by omega)] using wParam_tendsto_zero.pow (m - 1)
      simpa only [ZMod.natCast_val, zpow_neg, mul_zero] using tendsto_const_nhds.mul hw
    have hmul : Tendsto (fun τ : ℍ ↦ (j (Acol m (b.val : ℤ) • τ) * q (Acol m (b.val : ℤ) • τ))
        * (zetaM m ^ (-(b.val : ℤ)) * wParam m τ ^ (m - 1))) atImInfty (nhds 0) := by
      simpa only [ZMod.natCast_val, j_def, zpow_neg, mul_zero] using hA.mul hB
    exact hmul.congr (fun τ ↦ (hkey τ).symm)
  have hsub : Tendsto (fun τ : ℍ ↦ j τ * q τ - f m (some b) τ * q τ) atImInfty (nhds (1 - 0)) :=
    jq_tendsto_one.sub hfac
  rw [sub_zero] at hsub
  exact hsub.congr (fun τ ↦ (sub_mul (j τ) (f m (some b) τ) (q τ)).symm)

/-- The `∞` factor of the orbit product, times `qᵐ`, tends to `−1`. -/
lemma none_factor_tendsto_neg_one [Fact m.Prime] :
    Tendsto (fun τ : ℍ ↦ (j τ - f m none τ) * q τ ^ m) atImInfty (nhds (-1)) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have hm2 : 2 ≤ m := (Fact.out : m.Prime).two_le
  -- `j · qᵐ → 0`
  have hjqm : Tendsto (fun τ : ℍ ↦ j τ * q τ ^ m) atImInfty (nhds 0) := by
    have h1 : Tendsto (fun τ : ℍ ↦ (j τ * q τ) * q τ ^ (m - 1)) atImInfty (nhds (1 * 0)) :=
      jq_tendsto_one.mul (by
        simpa only [zero_pow (show m - 1 ≠ 0 by omega)] using q_tendsto_zero.pow (m - 1))
    rw [mul_zero] at h1
    refine h1.congr (fun τ ↦ ?_)
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ m by omega)]
  -- `f_∞ · qᵐ = j(m·τ) · q(m·τ) → 1`
  have hfnone : Tendsto (fun τ : ℍ ↦ f m none τ * q τ ^ m) atImInfty (nhds 1) := by
    have hAI : Tendsto (fun τ : ℍ ↦ j (AInf m • τ) * q (AInf m • τ)) atImInfty (nhds 1) :=
      jq_comp_tendsto_one (A := AInf m) (by simp only [Fin.isValue, val_AInf, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one])
    refine hAI.congr (fun τ ↦ ?_)
    rw [f_none, q_AInf_smul (m := m), ← wParam_pow_m (m := m) τ, ← pow_mul, pow_two]
  have hsub : Tendsto (fun τ : ℍ ↦ j τ * q τ ^ m - f m none τ * q τ ^ m) atImInfty (nhds (0 - 1)) :=
    hjqm.sub hfnone
  rw [zero_sub] at hsub
  exact hsub.congr (fun τ ↦ (sub_mul (j τ) (f m none τ) (q τ ^ m)).symm)

/-- **The orbit product limit.** `D(τ)·q^{2m} = (∏_i (j τ − f_i τ))·q^{2m} → −1`. -/
lemma orbit_prod_tendsto_neg_one [Fact m.Prime] :
    Tendsto (fun τ : ℍ ↦ (∏ i : Option (ZMod m), (j τ - f m i τ)) * q τ ^ (2 * m)) atImInfty
      (nhds (-1)) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have hprod : Tendsto (fun τ : ℍ ↦ ∏ b : ZMod m, ((j τ - f m (some b) τ) * q τ)) atImInfty
      (nhds 1) := by
    have h := tendsto_finsetProd (Finset.univ : Finset (ZMod m))
      (f := fun b (τ : ℍ) ↦ (j τ - f m (some b) τ) * q τ) (a := fun _ ↦ (1 : ℂ))
      (fun b _ ↦ some_factor_tendsto_one b)
    simpa only [j_def, f_some, ZMod.natCast_val, prod_const_one] using h
  have hcombined : Tendsto (fun τ : ℍ ↦ ((j τ - f m none τ) * q τ ^ m)
      * ∏ b : ZMod m, ((j τ - f m (some b) τ) * q τ)) atImInfty (nhds (-1)) := by
    simpa only [j_def, f_none, f_some, ZMod.natCast_val,
      mul_one] using none_factor_tendsto_neg_one.mul hprod
  refine hcombined.congr (fun τ ↦ ?_)
  rw [Fintype.prod_option, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card,
    show 2 * m = m + m from two_mul m, pow_add]
  ac_rfl

/-! ### The polynomial side -/

/-- A single monomial term `c·(j τ)ʳ·qᵈ` tends to `c` if `r = d` and to `0` if `r < d`
(with `r ≤ d`), since it equals `c·(j·q)ʳ·q^{d−r}` and `j·q → 1`, `q → 0`. -/
lemma term_tendsto (c : ℂ) (r d : ℕ) (hrd : r ≤ d) :
    Tendsto (fun τ : ℍ ↦ c * (j τ) ^ r * q τ ^ d) atImInfty (nhds (if r = d then c else 0)) := by
  have hfun : ∀ τ : ℍ, c * (j τ) ^ r * q τ ^ d = c * (j τ * q τ) ^ r * q τ ^ (d - r) := by
    intro τ
    have hq : q τ ^ d = q τ ^ r * q τ ^ (d - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrd]
    rw [hq, mul_pow]; ac_rfl
  simp_rw [hfun]
  by_cases h : r = d
  · subst h
    simp only [Nat.sub_self, pow_zero, mul_one, ite_true]
    simpa only [j_def, one_pow, mul_one] using tendsto_const_nhds.mul (jq_tendsto_one.pow r)
  · rw [if_neg h]
    have hqdr : Tendsto (fun τ : ℍ ↦ q τ ^ (d - r)) atImInfty (nhds 0) := by
      simpa only [zero_pow (show d - r ≠ 0 by omega)] using q_tendsto_zero.pow (d - r)
    have h2 : Tendsto (fun τ : ℍ ↦ c * (j τ * q τ) ^ r) atImInfty (nhds c) := by
      simpa only [j_def, one_pow, mul_one] using tendsto_const_nhds.mul (jq_tendsto_one.pow r)
    simpa only [j_def, mul_zero] using h2.mul hqdr

/-- `G(j τ)·q^{natDegree G} → (leadingCoeff G : ℂ)`: matching the polynomial against its top
`q`-power isolates the leading coefficient. -/
lemma eval2_qpow_tendsto (G : Polynomial ℤ) :
    Tendsto (fun τ : ℍ ↦ G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ G.natDegree) atImInfty
      (nhds ((G.leadingCoeff : ℤ) : ℂ)) := by
  have hfun : ∀ τ : ℍ, G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ G.natDegree
      = ∑ r ∈ Finset.range (G.natDegree + 1),
        ((G.coeff r : ℤ) : ℂ) * (j τ) ^ r * q τ ^ G.natDegree := by
    intro τ
    rw [eval₂_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    rw [eq_intCast (Int.castRingHom ℂ) (G.coeff r)]
  simp_rw [hfun]
  have hlim : Tendsto (fun τ : ℍ ↦ ∑ r ∈ Finset.range (G.natDegree + 1),
        ((G.coeff r : ℤ) : ℂ) * (j τ) ^ r * q τ ^ G.natDegree) atImInfty
      (nhds (∑ r ∈ Finset.range (G.natDegree + 1),
        if r = G.natDegree then ((G.coeff r : ℤ) : ℂ) else 0)) :=
    tendsto_finsetSum _ (fun r hr ↦
      term_tendsto _ r G.natDegree (by simp only [Finset.mem_range] at hr; omega))
  have hsum : (∑ r ∈ Finset.range (G.natDegree + 1),
        if r = G.natDegree then ((G.coeff r : ℤ) : ℂ) else 0) = ((G.leadingCoeff : ℤ) : ℂ) := by
    rw [Finset.sum_ite_eq' (Finset.range (G.natDegree + 1)) G.natDegree
      (fun r ↦ ((G.coeff r : ℤ) : ℂ))]
    simp only [Finset.mem_range, Nat.lt_succ_self, ite_true]
    rfl
  rw [hsum] at hlim
  exact hlim

/-! ### Kronecker's lemma -/

/-- **(B7) Kronecker, sharp form.** For prime `m` and any `PhiZ` with the keystone identity, the
diagonal `G_m = diagPhiZ PhiZ` has `natDegree = 2·m` and `leadingCoeff = −1`. -/
theorem diagPhiZ_natDegree_and_leadingCoeff [Fact m.Prime]
    {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) :
    (diagPhiZ PhiZ).natDegree = 2 * m ∧ (diagPhiZ PhiZ).leadingCoeff = -1 := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  set G := diagPhiZ PhiZ with hGdef
  -- `G(j τ) = ∏_i (j τ − f_i τ)`
  have hD : ∀ τ : ℍ, G.eval₂ (Int.castRingHom ℂ) (j τ) = ∏ i : Option (ZMod m), (j τ - f m i τ) :=
    fun τ ↦ diagPhiZ_map_eval hPhi τ
  -- limit A : `G(j τ)·q^{2m} → −1`
  have hA : Tendsto (fun τ : ℍ ↦ G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ (2 * m)) atImInfty
      (nhds (-1)) :=
    orbit_prod_tendsto_neg_one.congr (fun τ ↦ by rw [hD τ])
  -- limit B : `G(j τ)·q^{natDegree} → leadingCoeff`
  have hB := eval2_qpow_tendsto G
  rcases lt_trichotomy G.natDegree (2 * m) with hlt | heq | hgt
  · -- `natDegree < 2m` : the `2m`-limit would be `leadingCoeff·0 = 0 ≠ −1`
    have hshift : Tendsto (fun τ : ℍ ↦ (G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ G.natDegree)
        * q τ ^ (2 * m - G.natDegree)) atImInfty (nhds (((G.leadingCoeff : ℤ) : ℂ) * 0)) :=
      hB.mul (by
        simpa only [zero_pow (show 2 * m - G.natDegree ≠ 0 by omega)]
          using q_tendsto_zero.pow (2 * m - G.natDegree))
    rw [mul_zero] at hshift
    have h0 : Tendsto (fun τ : ℍ ↦ G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ (2 * m)) atImInfty
        (nhds 0) :=
      hshift.congr (fun τ ↦ by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le])
    exact absurd (tendsto_nhds_unique h0 hA) (by norm_num1)
  · -- `natDegree = 2m` : the two limits agree, so `leadingCoeff = −1`
    have hBeq : Tendsto (fun τ : ℍ ↦ G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ (2 * m)) atImInfty
        (nhds ((G.leadingCoeff : ℤ) : ℂ)) := by rw [← heq]; exact hB
    have hlc : ((G.leadingCoeff : ℤ) : ℂ) = -1 := tendsto_nhds_unique hBeq hA
    exact ⟨heq, by exact_mod_cast hlc⟩
  · -- `natDegree > 2m` : the `natDegree`-limit would be `−1·0 = 0 = leadingCoeff`, forcing `G = 0`
    have hshift : Tendsto (fun τ : ℍ ↦ (G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ (2 * m))
        * q τ ^ (G.natDegree - 2 * m)) atImInfty (nhds ((-1 : ℂ) * 0)) :=
      hA.mul (by
        simpa only [zero_pow (show G.natDegree - 2 * m ≠ 0 by omega)]
          using q_tendsto_zero.pow (G.natDegree - 2 * m))
    rw [mul_zero] at hshift
    have h0 : Tendsto (fun τ : ℍ ↦ G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ G.natDegree) atImInfty
        (nhds 0) :=
      hshift.congr (fun τ ↦ by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le])
    have hlc0 : ((G.leadingCoeff : ℤ) : ℂ) = 0 := tendsto_nhds_unique hB h0
    have hlcZ : G.leadingCoeff = 0 := by exact_mod_cast hlc0
    rw [Polynomial.leadingCoeff_eq_zero] at hlcZ
    -- `G = 0` makes the `2m`-limit `0 ≠ −1`
    have hA0 : Tendsto (fun τ : ℍ ↦ G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ (2 * m)) atImInfty
        (nhds 0) := by
      have hz : (fun τ : ℍ ↦ G.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ (2 * m))
          = fun _ ↦ (0 : ℂ) := by funext τ; rw [hlcZ]; simp only [j_def, eval₂_zero, zero_mul]
      rw [hz]; exact tendsto_const_nhds
    exact absurd (tendsto_nhds_unique hA0 hA) (by norm_num1)

/-- **`natDegree (diagPhiZ PhiZ) = 2·m`.** -/
theorem diagPhiZ_natDegree_eq [Fact m.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) :
    (diagPhiZ PhiZ).natDegree = 2 * m :=
  (diagPhiZ_natDegree_and_leadingCoeff hPhi).1

/-- **`leadingCoeff (diagPhiZ PhiZ) = −1`** (the sharp form of Kronecker's lemma). -/
theorem diagPhiZ_leadingCoeff_eq_neg_one [Fact m.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) :
    (diagPhiZ PhiZ).leadingCoeff = -1 :=
  (diagPhiZ_natDegree_and_leadingCoeff hPhi).2

/-- **(B7) Kronecker's unit-leading-coefficient lemma.** The diagonal modular polynomial
`G_m = diagPhiZ PhiZ` has leading coefficient `±1`. This is exactly the `hlead` hypothesis of
`isIntegral_of_kronecker`. -/
theorem diagPhiZ_leadingCoeff_eq [Fact m.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) :
    (diagPhiZ PhiZ).leadingCoeff = 1 ∨ (diagPhiZ PhiZ).leadingCoeff = -1 :=
  Or.inr (diagPhiZ_leadingCoeff_eq_neg_one hPhi)

/-- **The composed integrality corollary.** For a prime `m`, any `PhiZ` with the keystone identity,
and a CM relation `j τ = f m i τ`, the value `j τ` is integral over `ℤ`. Discharges the `hlead`
argument of `isIntegral_of_kronecker`, so downstream only the identity `hPhi` (from `exists_PhiZ`)
and the CM root are needed. -/
theorem isIntegral_j_of_cm [Fact m.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ)
    {τ : ℍ} {i : Option (ZMod m)} (hcm : j τ = f m i τ) : IsIntegral ℤ (j τ) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  exact isIntegral_of_kronecker (diagPhiZ_leadingCoeff_eq hPhi)
    (diagPhiZ_eval_eq_zero hPhi hcm)

end Chudnovsky

end PortFile_7


-- Axiom check on key exported theorems

section KroneckerModP

namespace Chudnovsky

open UpperHalfPlane Complex ModularForm Finset Polynomial
open scoped Real Manifold MatrixGroups

/-! ## Kronecker's congruence modulo a prime `m` -/

/-- Formal `q ↦ q^m` substitution on power series. -/
def psPow {R : Type*} [Semiring R] (m : ℕ) (φ : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if m ∣ n then φ.coeff (n / m) else 0

lemma coeff_psPow {R : Type*} [Semiring R] (m : ℕ) (φ : PowerSeries R) (n : ℕ) :
    (psPow m φ).coeff n = if m ∣ n then φ.coeff (n / m) else 0 := by
  simp [psPow]

lemma map_psPow {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ)
    (φ : PowerSeries R) :
    (psPow m φ).map f = psPow m (φ.map f) := by
  ext n
  simp only [PowerSeries.coeff_map, coeff_psPow]
  split_ifs
  · rfl
  · exact map_zero f

lemma psPow_eq_pow_zmod {m : ℕ} [Fact m.Prime] (φ : PowerSeries (ZMod m)) :
    psPow m φ = φ ^ m := by
  have hm : 0 < m := (Fact.out : m.Prime).pos
  have hm2 : 2 ≤ m := (Fact.out : m.Prime).two_le
  have : CharP (PowerSeries (ZMod m)) m :=
    charP_of_injective_ringHom PowerSeries.C_injective m
  ext N
  let P : PowerSeries (ZMod m) :=
    ∑ i ∈ Finset.range (N + 1), PowerSeries.C (φ.coeff i) * PowerSeries.X ^ i
  let ψ : PowerSeries (ZMod m) := PowerSeries.mk fun k ↦ φ.coeff (N + 1 + k)
  have hdecomp : φ = P + PowerSeries.X ^ (N + 1) * ψ := by
    ext k
    rw [map_add, PowerSeries.coeff_X_pow_mul']
    have hP : P.coeff k = if k < N + 1 then φ.coeff k else 0 := by
      simp only [P, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [hP]
    by_cases hk : k < N + 1
    · rw [if_pos hk, if_neg (by omega), add_zero]
    · have hksub : N + 1 + (k - (N + 1)) = k := by omega
      rw [if_neg hk, if_pos (by omega), zero_add]
      simp only [ψ, PowerSeries.coeff_mk, hksub]
  have hpow : φ ^ m = P ^ m + (PowerSeries.X ^ (N + 1) * ψ) ^ m := by
    rw [hdecomp, add_pow_char]
  rw [hpow, map_add]
  have htail : ((PowerSeries.X ^ (N + 1) * ψ) ^ m).coeff N = 0 := by
    rw [mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul']
    have hlt : ¬ (N + 1) * m ≤ N := by nlinarith
    exact if_neg hlt
  rw [htail, add_zero]
  have hPpow : P ^ m = ∑ i ∈ Finset.range (N + 1),
      PowerSeries.C (φ.coeff i) * PowerSeries.X ^ (i * m) := by
    have hfrob : P ^ m = frobenius (PowerSeries (ZMod m)) m P := rfl
    rw [hfrob, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [frobenius_def, mul_pow, ← map_pow PowerSeries.C, ZMod.pow_card, ← pow_mul]
  rw [hPpow, map_sum, coeff_psPow]
  have hsum : (∑ i ∈ Finset.range (N + 1),
      (PowerSeries.C (φ.coeff i) * PowerSeries.X ^ (i * m)).coeff N) =
      ∑ i ∈ Finset.range (N + 1), if N = i * m then φ.coeff i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [hsum]
  by_cases hd : m ∣ N
  · rw [if_pos hd]
    obtain ⟨k, hk⟩ := hd
    have hk_le : k < N + 1 := by
      have : k ≤ m * k := Nat.le_mul_of_pos_left k hm
      omega
    rw [Finset.sum_eq_single k]
    · rw [if_pos (by rw [hk, mul_comm]), hk, Nat.mul_div_cancel_left k hm]
    · intro i _ hik
      rw [if_neg]
      intro heq
      apply hik
      have : i * m = k * m := by rw [← heq, hk, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hm this
    · intro hk'; exact absurd (Finset.mem_range.mpr hk_le) hk'
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [if_neg]
    intro heq
    exact hd ⟨i, by rw [heq, mul_comm]⟩

/-- `j (m·τ) · q^m` is cusp-analytic at `0` with `q`-expansion `psPow m jqInt`. -/
lemma qExpansion_j_AInf_mul_qpow {m : ℕ} [Fact m.Prime] :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ j (AInf m • τ) * q τ ^ m)) 0 ∧
      qExpansion 1 (fun τ : ℍ ↦ j (AInf m • τ) * q τ ^ m) =
        (psPow m jqInt).map (Int.castRingHom ℂ) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have hmpos : 0 < m := (Fact.out : m.Prime).pos
  have hqAInf : ∀ τ : ℍ, q (AInf m • τ) = q τ ^ m := fun τ ↦ by
    rw [q_AInf_smul (m := m), pow_two, pow_mul, wParam_pow_m]
  have hper : Function.Periodic ((fun τ : ℍ ↦ j (AInf m • τ) * q τ ^ m) ∘ ofComplex) 1 := by
    refine periodic_comp_ofComplex_of_vadd (fun τ ↦ ?_)
    have h1 : j (AInf m • ((1 : ℝ) +ᵥ τ)) = j (AInf m • τ) := by
      have hT := f_T_smul (m := m) none τ
      simpa only [f_none, σT_none] using hT
    rw [h1, q_vadd_one]
  have hholo : MDiff (fun τ : ℍ ↦ j (AInf m • τ) * q τ ^ m) :=
    (mdifferentiable_f none).mul (mdifferentiable_q.pow m)
  have hbdd : IsBoundedAtImInfty (fun τ : ℍ ↦ j (AInf m • τ) * q τ ^ m) := by
    have hlim : Filter.Tendsto (fun τ : ℍ ↦ j (AInf m • τ) * q τ ^ m) atImInfty (nhds 1) := by
      refine (jq_comp_tendsto_one (A := AInf m) (by simp [val_AInf])).congr (fun τ ↦ ?_)
      rw [hqAInf τ]
    exact hlim.isBigO_one ℝ
  have han : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ j (AInf m • τ) * q τ ^ m)) 0 :=
    analyticAt_cuspFunction_zero one_pos hper hholo hbdd
  refine ⟨han, ?_⟩
  have hHS : ∀ τ : ℍ, HasSum (fun n ↦ (((psPow m jqInt).coeff n : ℤ) : ℂ) • q τ ^ n)
      (j (AInf m • τ) * q τ ^ m) := by
    intro τ
    have h0 : HasSum (fun n ↦ (jqInt.coeff n : ℂ) * q (AInf m • τ) ^ n)
        (j (AInf m • τ) * q (AInf m • τ)) := hasSum_j_mul_q (AInf m • τ)
    have h1 : HasSum (fun n ↦ (jqInt.coeff n : ℂ) * q τ ^ (m * n))
        (j (AInf m • τ) * q τ ^ m) := by
      rw [hqAInf τ] at h0
      refine h0.congr_fun fun n ↦ ?_
      rw [pow_mul]
    have hinj : Function.Injective (fun n : ℕ ↦ m * n) :=
      fun x y h ↦ Nat.eq_of_mul_eq_mul_left hmpos h
    have hz : ∀ p ∉ Set.range (fun n : ℕ ↦ m * n),
        (((psPow m jqInt).coeff p : ℤ) : ℂ) • q τ ^ p = 0 := by
      intro p hp
      have hnd : ¬ m ∣ p := fun ⟨k, hk⟩ ↦ hp ⟨k, hk.symm⟩
      simp [coeff_psPow, if_neg hnd]
    rw [← hinj.hasSum_iff hz]
    refine h1.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, coeff_psPow, if_pos (dvd_mul_right m n),
      Nat.mul_div_cancel_left n hmpos, smul_eq_mul]
  ext n
  rw [PowerSeries.coeff_map, eq_intCast]
  exact (qExpansion_coeff_unique_raw han hper hholo hbdd hHS n).symm

/-- `q` is cusp-analytic at `0` with `q`-expansion `PowerSeries.X`. -/
lemma analyticAt_cuspFunction_q' :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ q τ)) 0 := by
  have hper : Function.Periodic ((fun τ : ℍ ↦ q τ) ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd q_vadd_one
  have hbdd : IsBoundedAtImInfty (fun τ : ℍ ↦ q τ) := q_tendsto_zero.isBigO_one ℝ
  exact analyticAt_cuspFunction_zero one_pos hper mdifferentiable_q hbdd

lemma qExpansion_q_eq_X' :
    qExpansion 1 (fun τ : ℍ ↦ q τ) = PowerSeries.X := by
  have hper : Function.Periodic ((fun τ : ℍ ↦ q τ) ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd q_vadd_one
  have hbdd : IsBoundedAtImInfty (fun τ : ℍ ↦ q τ) := q_tendsto_zero.isBigO_one ℝ
  have han : AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ q τ)) 0 := analyticAt_cuspFunction_q'
  have hHS : ∀ τ : ℍ, HasSum (fun n ↦ ((PowerSeries.X : PowerSeries ℂ).coeff n) • q τ ^ n) (q τ) := by
    intro τ
    have h1 : HasSum (fun n : ℕ ↦ if n = 1 then q τ else 0) (q τ) := hasSum_ite_eq 1 (q τ)
    refine h1.congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_X]
    split_ifs with h
    · subst h; simp
    · simp
  ext n
  exact (qExpansion_coeff_unique_raw han hper mdifferentiable_q hbdd hHS n).symm

/-- `j τ · q τ` is cusp-analytic at `0`. -/
lemma analyticAt_cuspFunction_jq' :
    AnalyticAt ℂ (cuspFunction 1 (fun τ : ℍ ↦ j τ * q τ)) 0 := by
  have hper : Function.Periodic ((fun τ : ℍ ↦ j τ * q τ) ∘ ofComplex) 1 :=
    periodic_comp_ofComplex_of_vadd (fun τ ↦ by rw [j_vadd_one, q_vadd_one])
  exact analyticAt_cuspFunction_zero one_pos hper mdifferentiable_j_mul_q isBoundedAtImInfty_jq'

/-- Finite sum preserves cusp-analyticity and `qExpansion`. -/
lemma qExpansion_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction 1 (F i)) 0) :
    AnalyticAt ℂ (cuspFunction 1 (fun τ ↦ ∑ i ∈ s, F i τ)) 0 ∧
      qExpansion 1 (fun τ ↦ ∑ i ∈ s, F i τ) = ∑ i ∈ s, qExpansion 1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · have h0 : (fun _ : ℍ ↦ (0 : ℂ)) = 0 := rfl
      simp only [Finset.sum_empty]
      have hc : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
        ext w
        rcases eq_or_ne w 0 with rfl | hw
        · simpa only [cuspFunction, Function.Periodic.cuspFunction, Pi.zero_comp,
            Function.update_self, Pi.zero_apply] using! tendsto_const_nhds.limUnder_eq
        · simp only [cuspFunction, Pi.zero_comp,
            Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hw, Pi.zero_apply]
      rw [h0, hc]; exact analyticAt_const
    · simp only [Finset.sum_empty]
      exact qExpansion_zero 1
  | insert a s ha ih =>
    have ha_an := hF a (Finset.mem_insert_self a s)
    obtain ⟨hs_an, hs_q⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    have hfun : (fun τ ↦ ∑ i ∈ insert a s, F i τ) = F a + (fun τ ↦ ∑ i ∈ s, F i τ) := by
      funext τ; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · rw [cuspFunction_add ha_an.continuousAt hs_an.continuousAt]
      exact ha_an.add hs_an
    · rw [qExpansion_add ha_an hs_an, hs_q]

/-- If a `ℤ`-polynomial vanishes at `j τ` for all `τ : ℍ`, it is zero. -/
lemma intPoly_eq_zero_of_eval_j_eq_zero {Q : Polynomial ℤ}
    (hQ : ∀ τ : ℍ, Q.eval₂ (Int.castRingHom ℂ) (j τ) = 0) : Q = 0 := by
  have hB := eval2_qpow_tendsto Q
  have h0 : Filter.Tendsto (fun τ : ℍ ↦ Q.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ Q.natDegree)
      atImInfty (nhds 0) := by
    have hz : (fun τ : ℍ ↦ Q.eval₂ (Int.castRingHom ℂ) (j τ) * q τ ^ Q.natDegree) = fun _ ↦ 0 := by
      funext τ; rw [hQ τ, zero_mul]
    rw [hz]; exact tendsto_const_nhds
  have hlc : ((Q.leadingCoeff : ℤ) : ℂ) = 0 := tendsto_nhds_unique hB h0
  have hlcZ : Q.leadingCoeff = 0 := by exact_mod_cast hlc
  exact Polynomial.leadingCoeff_eq_zero.mp hlcZ

/-- Any `PhiZ` satisfying `orbitPoly m τ = specializeZ (j τ) PhiZ` is monic of degree `m + 1`. -/
lemma PhiZ_monic_and_natDegree {m : ℕ} [Fact m.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) :
    PhiZ.Monic ∧ PhiZ.natDegree = m + 1 := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have horb_monic : ∀ τ : ℍ, (orbitPoly m τ).Monic := fun τ ↦
    Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)
  have horb_deg : ∀ τ : ℍ, (orbitPoly m τ).natDegree = m + 1 := fun τ ↦ by
    rw [orbitPoly, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp [Fintype.card_option, ZMod.card]
  have hcoeff_gt : ∀ n > m + 1, PhiZ.coeff n = 0 := by
    intro n hn
    apply intPoly_eq_zero_of_eval_j_eq_zero
    intro τ
    have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) (hPhi τ)
    rw [specializeZ, coe_mapRingHom, coeff_map, coe_eval₂RingHom] at h
    rw [← h]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [horb_deg τ]; exact hn)
  have hcoeff_top : PhiZ.coeff (m + 1) = 1 := by
    rw [← sub_eq_zero]
    apply intPoly_eq_zero_of_eval_j_eq_zero
    intro τ
    have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff (m + 1)) (hPhi τ)
    rw [specializeZ, coe_mapRingHom, coeff_map, coe_eval₂RingHom] at h
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_one, ← h]
    have h1 : (orbitPoly m τ).coeff (m + 1) = 1 := by
      rw [← horb_deg τ]; exact (horb_monic τ).leadingCoeff
    rw [h1, sub_self]
  have hdeg : PhiZ.natDegree = m + 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hcoeff_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero)
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_top]

/-- The two modular relations for `PhiZ`: `(j (mτ), j τ)` and `(j τ, j (mτ))` are both roots. -/
lemma PhiZ_eval_AInf_left {m : ℕ} [Fact m.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) (τ : ℍ) :
    (specializeZ (j τ) PhiZ).eval (j (AInf m • τ)) = 0 := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  rw [← hPhi τ, orbitPoly_eval_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ none) (by simp)

lemma PhiZ_eval_AInf_right {m : ℕ} [Fact m.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) (τ : ℍ) :
    (specializeZ (j (AInf m • τ)) PhiZ).eval (j τ) = 0 := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  have hback : Acol m 0 • (AInf m • τ) = τ := by
    ext1
    rw [coe_Acol_smul, coe_AInf_smul]
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    simp [hm]
  rw [← hPhi (AInf m • τ), orbitPoly_eval_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (some (0 : ZMod m))) ?_
  simp only [f_some, ZMod.val_zero, Nat.cast_zero, hback, sub_self]

/-- Homogenized `PowerSeries ℤ` vanishing from a bivariate vanishing relation on `ℍ`. -/
lemma powerSeries_vanish_of_eval_zero {PhiZ : Polynomial (Polynomial ℤ)}
    {a b : ℕ} {Fa Fb : ℍ → ℂ} {Ja Jb : PowerSeries ℤ}
    (hFa_an : AnalyticAt ℂ (cuspFunction 1 Fa) 0)
    (hFa_q : qExpansion 1 Fa = Ja.map (Int.castRingHom ℂ))
    (hFb_an : AnalyticAt ℂ (cuspFunction 1 Fb) 0)
    (hFb_q : qExpansion 1 Fb = Jb.map (Int.castRingHom ℂ))
    (hrel : ∀ τ : ℍ, (specializeZ (Fb τ / q τ ^ b) PhiZ).eval (Fa τ / q τ ^ a) = 0) :
    let dx := PhiZ.natDegree
    let dy := (Finset.range (dx + 1)).sup (fun i ↦ (PhiZ.coeff i).natDegree)
    let M := a * dx + b * dy
    ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
      PowerSeries.C ((PhiZ.coeff i).coeff k) * Ja ^ i * Jb ^ k *
        PowerSeries.X ^ (M - a * i - b * k) = 0 := by
  intro dx dy M
  let term : ℕ → ℕ → ℍ → ℂ := fun i k τ ↦
    (((PhiZ.coeff i).coeff k : ℤ) : ℂ) * Fa τ ^ i * Fb τ ^ k * q τ ^ (M - a * i - b * k)
  have hterm_q : ∀ i k,
      AnalyticAt ℂ (cuspFunction 1 (term i k)) 0 ∧
      qExpansion 1 (term i k) =
        (PowerSeries.C ((PhiZ.coeff i).coeff k) * Ja ^ i * Jb ^ k *
          PowerSeries.X ^ (M - a * i - b * k)).map (Int.castRingHom ℂ) := by
    intro i k
    obtain ⟨hFa_i_an, hFa_i_q⟩ := qExpansion_pow_of_analytic hFa_an i
    obtain ⟨hFb_k_an, hFb_k_q⟩ := qExpansion_pow_of_analytic hFb_an k
    obtain ⟨hq_an, hq_q⟩ := qExpansion_pow_of_analytic analyticAt_cuspFunction_q' (M - a * i - b * k)
    have h1_an : AnalyticAt ℂ (cuspFunction 1 (Fa ^ i * Fb ^ k)) 0 := by
      rw [cuspFunction_mul hFa_i_an.continuousAt hFb_k_an.continuousAt]
      exact hFa_i_an.mul hFb_k_an
    have h2_an : AnalyticAt ℂ (cuspFunction 1 (Fa ^ i * Fb ^ k * (fun τ ↦ q τ) ^ (M - a * i - b * k))) 0 := by
      rw [cuspFunction_mul h1_an.continuousAt hq_an.continuousAt]
      exact h1_an.mul hq_an
    have hterm_eq : term i k =
        (((PhiZ.coeff i).coeff k : ℤ) : ℂ) •
          (Fa ^ i * Fb ^ k * (fun τ ↦ q τ) ^ (M - a * i - b * k)) := by
      funext τ; simp only [term, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]; ring
    rw [hterm_eq]
    refine ⟨?_, ?_⟩
    · rw [cuspFunction_smul h2_an.continuousAt]
      exact analyticAt_const.mul h2_an
    · rw [qExpansion_smul h2_an, qExpansion_mul h1_an hq_an, qExpansion_mul hFa_i_an hFb_k_an,
        hFa_i_q, hFb_k_q, hq_q, hFa_q, hFb_q, qExpansion_q_eq_X']
      simp only [map_mul, map_pow, PowerSeries.map_X, Algebra.smul_def, PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      rw [PowerSeries.map_C]
      simp only [eq_intCast]
      ring
  have hsum_q : qExpansion 1 (fun τ ↦ ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
      term i k τ) =
      (∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
        PowerSeries.C ((PhiZ.coeff i).coeff k) * Ja ^ i * Jb ^ k *
          PowerSeries.X ^ (M - a * i - b * k)).map (Int.castRingHom ℂ) := by
    have hinner : ∀ i ∈ Finset.range (dx + 1),
        AnalyticAt ℂ (cuspFunction 1 (fun τ ↦ ∑ k ∈ Finset.range (dy + 1), term i k τ)) 0 ∧
        qExpansion 1 (fun τ ↦ ∑ k ∈ Finset.range (dy + 1), term i k τ) =
          ∑ k ∈ Finset.range (dy + 1), qExpansion 1 (term i k) :=
      fun i _ ↦ qExpansion_finset_sum (Finset.range (dy + 1)) (term i) (fun k _ ↦ (hterm_q i k).1)
    obtain ⟨_, houter⟩ := qExpansion_finset_sum (Finset.range (dx + 1))
      (fun i τ ↦ ∑ k ∈ Finset.range (dy + 1), term i k τ) (fun i hi ↦ (hinner i hi).1)
    rw [houter, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hinner i hi).2, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ (hterm_q i k).2
  have hfun0 : (fun τ ↦ ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1), term i k τ) = 0 := by
    funext τ
    have hqne : q τ ≠ 0 := by
      rw [q_eq]; exact Complex.exp_ne_zero _
    have hexpand : ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1), term i k τ =
        (specializeZ (Fb τ / q τ ^ b) PhiZ).eval (Fa τ / q τ ^ a) * q τ ^ M := by
      rw [Polynomial.eval_eq_sum_range' (n := dx + 1)]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [specializeZ, coe_mapRingHom, coeff_map, coe_eval₂RingHom]
        have hdy_i : (PhiZ.coeff i).natDegree < dy + 1 := by
          have : (PhiZ.coeff i).natDegree ≤ dy :=
            Finset.le_sup (f := fun j ↦ (PhiZ.coeff j).natDegree) hi
          omega
        rw [Polynomial.eval₂_eq_sum_range' _ hdy_i _, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ dy := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hM_ge : a * i + b * k ≤ M := Nat.add_le_add (Nat.mul_le_mul_left a hi_le)
          (Nat.mul_le_mul_left b hk_le)
        simp only [term, eq_intCast, div_pow]
        have hqM : q τ ^ M = q τ ^ (a * i) * q τ ^ (b * k) * q τ ^ (M - a * i - b * k) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
        rw [hqM, pow_mul, pow_mul]
        have hqa : (q τ ^ a) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hqne)
        have hqb : (q τ ^ b) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hqne)
        field_simp [hqa, hqb]
      · refine lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self dx)
    rw [hexpand, hrel τ, zero_mul]
    rfl
  rw [hfun0, qExpansion_zero] at hsum_q
  ext n
  have h := congrArg (PowerSeries.coeff n) hsum_q
  rw [PowerSeries.coeff_map, map_zero] at h
  rw [map_zero]
  exact Int.cast_injective (α := ℂ) (by simpa [eq_intCast] using h.symm)

/-- Pole-transcendence in `PowerSeries R`: if `J0.coeff 0 = 1` and the homogenized evaluation of
`f` at `(J0, X)` vanishes, then `f = 0`. -/
lemma poly_eq_zero_of_homog_powerSeries_eq_zero {R : Type*} [CommRing R]
    {J0 : PowerSeries R} (hJ0 : J0.coeff 0 = 1) {f : Polynomial R} {M : ℕ}
    (hfM : f.natDegree ≤ M)
    (hsum : ∑ r ∈ Finset.range (M + 1),
      PowerSeries.C (f.coeff r) * J0 ^ r * PowerSeries.X ^ (M - r) = 0) :
    f = 0 := by
  by_contra hne
  set d := f.natDegree with hd_def
  have hd_le : d ≤ M := hfM
  have h0 := congrArg (PowerSeries.coeff (M - d)) hsum
  rw [map_zero, map_sum] at h0
  have hsingle : (∑ r ∈ Finset.range (M + 1),
      (PowerSeries.C (f.coeff r) * J0 ^ r * PowerSeries.X ^ (M - r)).coeff (M - d)) =
      f.coeff d := by
    rw [Finset.sum_eq_single d]
    · rw [mul_comm (PowerSeries.C (f.coeff d) * J0 ^ d), PowerSeries.coeff_X_pow_mul',
        if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, hJ0, one_pow, mul_one]
    · intro r hr hrd
      by_cases hlt : r < d
      · rw [mul_comm (PowerSeries.C (f.coeff r) * J0 ^ r), PowerSeries.coeff_X_pow_mul',
          if_neg (by omega)]
      · have hgt : d < r := by omega
        have hc0 : f.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        simp [hc0]
    · intro hd'; exact absurd (Finset.mem_range.mpr (by omega)) hd'
  rw [hsingle] at h0
  exact Polynomial.leadingCoeff_ne_zero.mpr hne h0

/-- Algebraic factorization: a monic polynomial `P ∈ (ZMod m)[Y][X]` of degree `m + 1` vanishing on
both Frobenius graphs `(Y^m, Y)` and `(Y, Y^m)` equals `(X - C (Y^m)) * (X^m - C Y)`. -/
lemma frobenius_factorization_zmod {m : ℕ} [Fact m.Prime]
    (P : Polynomial (Polynomial (ZMod m)))
    (hmonic : P.Monic) (hdeg : P.natDegree = m + 1)
    (h1 : P.eval (X ^ m) = 0)
    (h2 : P.eval₂ (Polynomial.eval₂RingHom C (X ^ m)) X = 0) :
    P = (X - C (X ^ m)) * (X ^ m - C X) := by
  have hm : 0 < m := (Fact.out : m.Prime).pos
  have hm2 : 2 ≤ m := (Fact.out : m.Prime).two_le
  have hdvd : (X - C (X ^ m)) ∣ P := Polynomial.dvd_iff_isRoot.mpr h1
  obtain ⟨Q, hPQ⟩ := hdvd
  have hlin_monic : (X - C (X ^ m : Polynomial (ZMod m))).Monic := Polynomial.monic_X_sub_C _
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPQ; exact hmonic.ne_zero hPQ
  have hQ_deg : Q.natDegree = m := by
    have h := congrArg Polynomial.natDegree hPQ
    rw [hdeg, Polynomial.natDegree_mul hlin_monic.ne_zero hQ_ne,
      Polynomial.natDegree_X_sub_C] at h
    omega
  have hQ_monic : Q.Monic := by
    have h := congrArg Polynomial.leadingCoeff hPQ
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hlin_monic.leadingCoeff, one_mul] at h
    exact h.symm
  let ψ : Polynomial (Polynomial (ZMod m)) →+* Polynomial (ZMod m) :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X ^ m)) X
  have hψQ : ψ Q = 0 := by
    have hψP : ψ P = 0 := h2
    rw [hPQ, map_mul] at hψP
    have hψlin : ψ (X - C (X ^ m)) = X - X ^ (m * m) := by
      simp only [ψ, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, ← pow_mul]
    rw [hψlin] at hψP
    have hne : (X - X ^ (m * m) : Polynomial (ZMod m)) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial (ZMod m) ↦ p.coeff 1) h0
      have hm1 : 1 ≠ m * m := by nlinarith
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, hm1] at hc
    exact (mul_eq_zero.mp hψP).resolve_left hne
  let R : Polynomial (Polynomial (ZMod m)) := Q - (X ^ m - C X)
  have hQm : Q.coeff m = 1 := by
    have h := hQ_monic.leadingCoeff
    rw [Polynomial.leadingCoeff, hQ_deg] at h
    exact h
  have hR_coeff_ge : ∀ i ≥ m, R.coeff i = 0 := by
    intro i hi
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [hQm, if_pos rfl, if_neg hm.ne', sub_zero, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), if_neg (by omega),
        if_neg (by omega), sub_zero, sub_zero]
  have hψR : ψ R = 0 := by
    simp only [R, map_sub, hψQ, zero_sub, neg_eq_zero]
    simp only [ψ, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_self]
  have hR0 : R = 0 := by
    ext i k
    by_cases hi : i < m
    · have hcoeff := congrArg (fun p : Polynomial (ZMod m) ↦ p.coeff (m * k + i)) hψR
      rw [Polynomial.coeff_zero] at hcoeff
      have hψR_expand : ψ R = ∑ j ∈ Finset.range m,
          ((R.coeff j).eval₂ C (X ^ m)) * X ^ j := by
        simp only [ψ, Polynomial.coe_eval₂RingHom]
        rw [Polynomial.eval₂_eq_sum_range' (n := m)]
        · rfl
        · by_cases hR0' : R = 0
          · rw [hR0', Polynomial.natDegree_zero]; exact hm
          · by_contra hge
            push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hR0' (hR_coeff_ge R.natDegree hge)
      rw [hψR_expand, Polynomial.finsetSum_coeff] at hcoeff
      have hterm : ∀ j ∈ Finset.range m,
          (((R.coeff j).eval₂ C (X ^ m)) * X ^ j).coeff (m * k + i) =
            if j = i then (R.coeff i).coeff k else 0 := by
        intro j hj
        have hj_lt : j < m := Finset.mem_range.mp hj
        rw [Polynomial.coeff_mul_X_pow']
        by_cases hji : j = i
        · subst hji
          rw [if_pos (by omega), if_pos rfl, Nat.add_sub_cancel]
          rw [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
          by_cases hk : k < (R.coeff j).natDegree + 1
          · rw [Finset.sum_eq_single k]
            · rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow,
                if_pos rfl, mul_one]
            · intro l _ hlk
              rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
              intro heq; exact hlk (Nat.eq_of_mul_eq_mul_left hm heq.symm)
            · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
          · have hc0 : (R.coeff j).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hc0]
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hl_lt : l < (R.coeff j).natDegree + 1 := Finset.mem_range.mp hl
            rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
            intro heq
            have : l = k := Nat.eq_of_mul_eq_mul_left hm heq.symm
            omega
        · rw [if_neg hji]
          split_ifs with hle
          · rw [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
            intro heq
            have hmod : (m * k + i - j) % m = (m * l) % m := congrArg (· % m) heq
            rw [Nat.mul_mod_right] at hmod
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
            have hEq : m * k + i = m * q + j := by omega
            have hmod2 := congrArg (· % m) hEq
            simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj_lt] at hmod2
            exact hji hmod2.symm
          · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hi)] at hcoeff
      simpa using hcoeff
    · rw [hR_coeff_ge i (by omega)]; simp
  have hQeq : Q = X ^ m - C X := sub_eq_zero.mp hR0
  rw [hPQ, hQeq]

/-- **Kronecker's congruence modulo a prime `m`.**
For any `PhiZ : ℤ[Y][X]` satisfying `orbitPoly m τ = specializeZ (j τ) PhiZ`, its reduction
modulo `m` equals `(X - C (Y^m)) * (X^m - C Y)` in `(ZMod m)[Y][X]`. -/
theorem kronecker_congruence {m : ℕ} [Fact m.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, orbitPoly m τ = specializeZ (j τ) PhiZ) :
    PhiZ.map (Polynomial.mapRingHom (Int.castRingHom (ZMod m))) =
      (X - C (X ^ m)) * (X ^ m - C X) := by
  have : NeZero m := ⟨(Fact.out : m.Prime).ne_zero⟩
  obtain ⟨hmonic, hdeg⟩ := PhiZ_monic_and_natDegree hPhi
  set φm : Polynomial ℤ →+* Polynomial (ZMod m) := Polynomial.mapRingHom (Int.castRingHom (ZMod m))
  set PhiP : Polynomial (Polynomial (ZMod m)) := PhiZ.map φm
  have hPhiP_monic : PhiP.Monic := hmonic.map φm
  have hPhiP_deg : PhiP.natDegree = m + 1 := by
    rw [hmonic.natDegree_map, hdeg]
  set dx := PhiZ.natDegree
  set dy := (Finset.range (dx + 1)).sup (fun i ↦ (PhiZ.coeff i).natDegree)
  set J0 : PowerSeries (ZMod m) := jqInt.map (Int.castRingHom (ZMod m))
  have hJ0 : J0.coeff 0 = 1 := by
    simp [J0, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_jqInt]
  obtain ⟨hAInf_an, hAInf_q⟩ := qExpansion_j_AInf_mul_qpow (m := m)
  have hqne : ∀ τ : ℍ, q τ ≠ 0 := fun τ ↦ by rw [q_eq]; exact Complex.exp_ne_zero _
  -- Relation 1: `(j (mτ), j τ)` -> `PhiP.eval (X^m) = 0`
  have h1 : PhiP.eval (X ^ m) = 0 := by
    have hPSZ := powerSeries_vanish_of_eval_zero (PhiZ := PhiZ) (a := m) (b := 1)
      (Fa := fun τ ↦ j (AInf m • τ) * q τ ^ m) (Fb := fun τ ↦ j τ * q τ)
      (Ja := psPow m jqInt) (Jb := jqInt)
      hAInf_an hAInf_q analyticAt_cuspFunction_jq' qExpansion_j_mul_q (fun τ ↦ by
        simp only [pow_one, mul_div_cancel_right₀ _ (hqne τ),
          mul_div_cancel_right₀ _ (pow_ne_zero m (hqne τ))]
        exact PhiZ_eval_AInf_left hPhi τ)
    have hPSm := congrArg (PowerSeries.map (Int.castRingHom (ZMod m))) hPSZ
    simp only [map_zero, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      map_psPow, psPow_eq_pow_zmod] at hPSm
    set M := m * dx + 1 * dy
    set f1 : Polynomial (ZMod m) := PhiP.eval (X ^ m)
    have hf1_deg : f1.natDegree ≤ M := by
      rw [show f1 = PhiP.eval (X ^ m) from rfl,
        Polynomial.eval_eq_sum_range' (n := dx + 1) (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self dx))]
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i hi ↦ ?_)
      have hi_le : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      have hci : ((Polynomial.map φm PhiZ).coeff i).natDegree ≤ dy := by
        rw [Polynomial.coeff_map]
        exact le_trans Polynomial.natDegree_map_le
          (Finset.le_sup (f := fun j ↦ (PhiZ.coeff j).natDegree) hi)
      have hpow : ((X ^ m : Polynomial (ZMod m)) ^ i).natDegree ≤ m * i := by
        rw [← pow_mul]; exact Polynomial.natDegree_X_pow_le _
      have : dy + m * i ≤ M := by simp only [M, one_mul]; nlinarith
      omega
    have hregrp : ∑ r ∈ Finset.range (M + 1),
        PowerSeries.C (f1.coeff r) * J0 ^ r * PowerSeries.X ^ (M - r) = 0 := by
      have hf1_eq : f1 = ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
          C (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) * X ^ (m * i + k) := by
        rw [show f1 = PhiP.eval (X ^ m) from rfl,
          Polynomial.eval_eq_sum_range' (n := dx + 1)
            (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self dx))]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hdy_i : (PhiP.coeff i).natDegree < dy + 1 := by
          have h1 : (PhiP.coeff i).natDegree ≤ (PhiZ.coeff i).natDegree := by
            rw [Polynomial.coeff_map]; exact Polynomial.natDegree_map_le
          have h2 : (PhiZ.coeff i).natDegree ≤ dy :=
            Finset.le_sup (f := fun j ↦ (PhiZ.coeff j).natDegree) hi
          omega
        rw [Polynomial.as_sum_range' (PhiP.coeff i) (dy + 1) hdy_i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [PhiP, φm, Polynomial.coeff_map, Polynomial.coe_mapRingHom, eq_intCast,
          ← pow_mul, mul_assoc, ← pow_add, add_comm k (m * i)]
      have hcoeff_f1 : ∀ r, f1.coeff r = ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
          if m * i + k = r then (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) else 0 := by
        intro r
        rw [hf1_eq, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 <;> simp_all
      calc ∑ r ∈ Finset.range (M + 1),
            PowerSeries.C (f1.coeff r) * J0 ^ r * PowerSeries.X ^ (M - r)
          = ∑ r ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
              if m * i + k = r then
                PowerSeries.C (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) * J0 ^ r *
                  PowerSeries.X ^ (M - r)
              else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hcoeff_f1 r, map_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
              ∑ r ∈ Finset.range (M + 1),
                if m * i + k = r then
                  PowerSeries.C (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) * J0 ^ r *
                    PowerSeries.X ^ (M - r)
                else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
              PowerSeries.C (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) * (J0 ^ m) ^ i * J0 ^ k *
                PowerSeries.X ^ (M - m * i - 1 * k) := by
            refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ ?_
            have hi_le : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hk_le : k ≤ dy := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hlt : m * i + k < M + 1 := by simp only [M, one_mul]; nlinarith
            rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hlt)]
            rw [← pow_mul, one_mul, Nat.sub_sub, pow_add]
            ring
        _ = 0 := hPSm
    exact poly_eq_zero_of_homog_powerSeries_eq_zero hJ0 hf1_deg hregrp
  -- Relation 2: `(j τ, j (mτ))` -> `PhiP.eval₂ (eval₂RingHom C (X^m)) X = 0`
  have h2 : PhiP.eval₂ (Polynomial.eval₂RingHom C (X ^ m)) X = 0 := by
    have hPSZ := powerSeries_vanish_of_eval_zero (PhiZ := PhiZ) (a := 1) (b := m)
      (Fa := fun τ ↦ j τ * q τ) (Fb := fun τ ↦ j (AInf m • τ) * q τ ^ m)
      (Ja := jqInt) (Jb := psPow m jqInt)
      analyticAt_cuspFunction_jq' qExpansion_j_mul_q hAInf_an hAInf_q (fun τ ↦ by
        simp only [pow_one, mul_div_cancel_right₀ _ (hqne τ),
          mul_div_cancel_right₀ _ (pow_ne_zero m (hqne τ))]
        exact PhiZ_eval_AInf_right hPhi τ)
    have hPSm := congrArg (PowerSeries.map (Int.castRingHom (ZMod m))) hPSZ
    simp only [map_zero, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      map_psPow, psPow_eq_pow_zmod] at hPSm
    set M := 1 * dx + m * dy
    set f2 : Polynomial (ZMod m) := PhiP.eval₂ (Polynomial.eval₂RingHom C (X ^ m)) X
    have hf2_eq : f2 = ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
        C (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) * X ^ (i + m * k) := by
      have hdx : PhiP.natDegree < dx + 1 := lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self dx)
      rw [show f2 = PhiP.eval₂ (Polynomial.eval₂RingHom C (X ^ m)) X from rfl,
        Polynomial.eval₂_eq_sum_range' _ hdx _]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hdy_i : (PhiP.coeff i).natDegree < dy + 1 := by
        have h1 : (PhiP.coeff i).natDegree ≤ (PhiZ.coeff i).natDegree := by
          rw [Polynomial.coeff_map]; exact Polynomial.natDegree_map_le
        have h2 : (PhiZ.coeff i).natDegree ≤ dy :=
          Finset.le_sup (f := fun j ↦ (PhiZ.coeff j).natDegree) hi
        omega
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ hdy_i _,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [PhiP, φm, Polynomial.coeff_map, Polynomial.coe_mapRingHom, eq_intCast,
        ← pow_mul, mul_assoc, ← pow_add, add_comm (m * k) i]
    have hf2_deg : f2.natDegree ≤ M := by
      rw [hf2_eq]
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun i hi ↦ ?_)
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k hk ↦ ?_)
      have hi_le : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hk_le : k ≤ dy := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
      simp only [M, one_mul]; nlinarith
    have hcoeff_f2 : ∀ r, f2.coeff r = ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
        if i + m * k = r then (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) else 0 := by
      intro r
      rw [hf2_eq, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 <;> simp_all
    have hregrp : ∑ r ∈ Finset.range (M + 1),
        PowerSeries.C (f2.coeff r) * J0 ^ r * PowerSeries.X ^ (M - r) = 0 := by
      calc ∑ r ∈ Finset.range (M + 1),
            PowerSeries.C (f2.coeff r) * J0 ^ r * PowerSeries.X ^ (M - r)
          = ∑ r ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
              if i + m * k = r then
                PowerSeries.C (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) * J0 ^ r *
                  PowerSeries.X ^ (M - r)
              else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hcoeff_f2 r, map_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
              ∑ r ∈ Finset.range (M + 1),
                if i + m * k = r then
                  PowerSeries.C (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) * J0 ^ r *
                    PowerSeries.X ^ (M - r)
                else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i ∈ Finset.range (dx + 1), ∑ k ∈ Finset.range (dy + 1),
              PowerSeries.C (((PhiZ.coeff i).coeff k : ℤ) : ZMod m) * J0 ^ i * (J0 ^ m) ^ k *
                PowerSeries.X ^ (M - 1 * i - m * k) := by
            refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ ?_
            have hi_le : i ≤ dx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hk_le : k ≤ dy := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hlt : i + m * k < M + 1 := by simp only [M, one_mul]; nlinarith
            rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hlt)]
            rw [← pow_mul, one_mul, Nat.sub_sub, pow_add]
            ring
        _ = 0 := hPSm
    exact poly_eq_zero_of_homog_powerSeries_eq_zero hJ0 hf2_deg hregrp
  exact frobenius_factorization_zmod PhiP hPhiP_monic hPhiP_deg h1 h2

end Chudnovsky

end KroneckerModP


section MO474231Proof

namespace OMA.MO474231

open UpperHalfPlane Complex Polynomial
open scoped Real MatrixGroups

/-! ### Piece 1: Identification of `modularJ` with `Chudnovsky.j` -/

lemma modularJ_eq_j (τ : ℍ) : OMA.S_mo_474231.modularJ (τ : ℂ) = Chudnovsky.j τ := by
  have hq : OMA.S_mo_474231.qParameter (τ : ℂ) = Chudnovsky.q τ := by
    rw [OMA.S_mo_474231.qParameter, Chudnovsky.q_eq]
  have hqnorm : ‖Chudnovsky.q τ‖ < 1 := Chudnovsky.norm_q_lt_one τ
  -- Step 1: Identify denominator with `ModularForm.discriminant τ`
  have hden : Chudnovsky.q τ * ∏' k : ℕ, (1 - Chudnovsky.q τ ^ (k + 1)) ^ 24 =
      ModularForm.discriminant τ := by
    rw [ModularForm.discriminant_eq_q_prod τ]
    refine congrArg (Chudnovsky.q τ * ·) (tprod_congr fun k ↦ ?_)
    have heta : ModularForm.eta_q k (τ : ℂ) = Chudnovsky.q τ ^ (k + 1) := by
      rw [ModularForm.eta_q, Chudnovsky.q_eq, Function.Periodic.qParam]
      simp only [Complex.ofReal_one, div_one, pow_succ', ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [heta]
  -- Step 2: Identify numerator `E` with `ModularForm.E₄ τ` via Lambert series
  have hE4 : (1 : ℂ) + 240 * ∑' k : ℕ,
      ((k + 1 : ℕ) : ℂ) ^ 3 * Chudnovsky.q τ ^ (k + 1) / (1 - Chudnovsky.q τ ^ (k + 1)) =
      ModularForm.E₄ τ := by
    have hE := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) τ
    have hb : _root_.bernoulli 4 = -1 / 30 := Chudnovsky.bernoulli_four_value
    rw [hb] at hE
    have hE4_def : ModularForm.E₄ τ = ModularForm.E (k := 4) (by norm_num) τ := rfl
    rw [hE4_def, hE]
    have hcoeff : -((2 * (4 : ℕ) / ((-1 / 30 : ℚ) : ℂ)) : ℂ) = 240 := by norm_num
    have hsub : (1 : ℂ) - (2 * (4 : ℕ) / ((-1 / 30 : ℚ) : ℂ)) *
        ∑' n : ℕ+, (ArithmeticFunction.sigma (4 - 1) n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℤ) =
        1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * Chudnovsky.q τ ^ (n : ℕ) := by
      rw [sub_eq_add_neg, ← neg_mul, hcoeff]
      congr 2
      refine tsum_congr fun n ↦ ?_
      rw [Chudnovsky.q_eq, zpow_natCast]
    rw [hsub]
    congr 1; congr 1
    -- Lambert series: `∑' k : ℕ, (k+1)^3 q^(k+1) / (1 - q^(k+1)) = ∑' n : ℕ+, σ₃(n) q^n`
    set qz := Chudnovsky.q τ
    let g : ℕ × ℕ → ℂ := fun p ↦ ((p.1 + 1 : ℕ) : ℂ) ^ 3 * qz ^ ((p.1 + 1) * (p.2 + 1))
    have hnorm_row : ∀ k : ℕ,
        HasSum (fun m : ℕ ↦ ‖g (k, m)‖)
          (((k + 1 : ℕ) : ℝ) ^ 3 * ‖qz‖ ^ (k + 1) / (1 - ‖qz‖ ^ (k + 1))) := by
      intro k
      have hqk : ‖qz‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hqnorm (Nat.succ_ne_zero k)
      have h1 := (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg _) _) hqk).mul_left
        (((k + 1 : ℕ) : ℝ) ^ 3 * ‖qz‖ ^ (k + 1))
      rw [← div_eq_mul_inv] at h1
      refine h1.congr_fun fun m ↦ ?_
      simp only [g, norm_mul, norm_pow, Complex.norm_natCast]
      rw [mul_assoc, ← pow_mul, ← pow_add]
      congr 2; ring
    have hsumm_norm : Summable fun p : ℕ × ℕ ↦ ‖g p‖ := by
      refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun k ↦ (hnorm_row k).summable, ?_⟩
      have hbound : Summable fun k : ℕ ↦
          (((k + 1 : ℕ) : ℝ) ^ 3 * ‖qz‖ ^ (k + 1)) / (1 - ‖qz‖) := by
        have h3 := summable_norm_pow_mul_geometric_of_norm_lt_one 3 hqnorm
        have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 3 * ‖qz‖ ^ (k + 1) := by
          have := (summable_nat_add_iff 1).mpr h3
          refine this.congr fun k ↦ ?_
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
        exact hshift.div_const (1 - ‖qz‖)
      refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
      rw [(hnorm_row k).tsum_eq]
      have h1pos : 0 < 1 - ‖qz‖ := sub_pos.mpr hqnorm
      have hle : 1 - ‖qz‖ ≤ 1 - ‖qz‖ ^ (k + 1) := by
        have : ‖qz‖ ^ (k + 1) ≤ ‖qz‖ := by
          calc ‖qz‖ ^ (k + 1) = ‖qz‖ ^ k * ‖qz‖ := pow_succ _ _
            _ ≤ 1 * ‖qz‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hqnorm.le) (norm_nonneg _)
            _ = ‖qz‖ := one_mul _
        linarith
      exact div_le_div_of_nonneg_left (by positivity) h1pos hle
    have hsumm : Summable g := hsumm_norm.of_norm
    have hrow : ∀ k : ℕ,
        ∑' m : ℕ, g (k, m) = ((k + 1 : ℕ) : ℂ) ^ 3 * qz ^ (k + 1) / (1 - qz ^ (k + 1)) := by
      intro k
      have hqk : ‖qz ^ (k + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqnorm (Nat.succ_ne_zero k)
      have h1 := (hasSum_geometric_of_norm_lt_one hqk).mul_left
        (((k + 1 : ℕ) : ℂ) ^ 3 * qz ^ (k + 1))
      rw [← div_eq_mul_inv] at h1
      rw [← h1.tsum_eq]
      refine tsum_congr fun m ↦ ?_
      simp only [g, mul_assoc, ← pow_mul, ← pow_add]
      congr 2; ring
    have hlhs : (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 3 * qz ^ (k + 1) / (1 - qz ^ (k + 1))) =
        ∑' p : ℕ × ℕ, g p := by
      rw [hsumm.tsum_prod' (fun k ↦ (hnorm_row k).summable.of_norm)]
      exact tsum_congr fun k ↦ (hrow k).symm
    rw [hlhs]
    let prod : ℕ × ℕ → ℕ+ := fun p ↦ ⟨(p.1 + 1) * (p.2 + 1), by positivity⟩
    have hfib : (∑' p : ℕ × ℕ, g p) = ∑' n : ℕ+, ∑' p : {p : ℕ × ℕ // prod p = n}, g p.1 := by
      rw [← (Equiv.sigmaFiberEquiv prod).tsum_eq]
      have hsumm' : Summable (g ∘ Equiv.sigmaFiberEquiv prod) :=
        hsumm.comp_injective (Equiv.sigmaFiberEquiv prod).injective
      exact hsumm'.tsum_sigma' fun n ↦ hsumm'.comp_injective sigma_mk_injective
    rw [hfib]
    refine tsum_congr fun n ↦ ?_
    -- Bijection between the fiber `prod ⁻¹' {n}` and `(n : ℕ).divisors`
    let e : {p : ℕ × ℕ // prod p = n} ≃ {d : ℕ // d ∈ (n : ℕ).divisors} :=
      { toFun := fun p ↦ ⟨p.1.1 + 1, Nat.mem_divisors.mpr ⟨⟨p.1.2 + 1, by
          have := congrArg PNat.val p.2; exact this.symm⟩, n.ne_zero⟩⟩
        invFun := fun d ↦
          have hd_dvd : d.1 ∣ (n : ℕ) := (Nat.mem_divisors.mp d.2).1
          have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd_dvd n.pos
          have hq_pos : 0 < (n : ℕ) / d.1 := Nat.div_pos (Nat.le_of_dvd n.pos hd_dvd) hd_pos
          ⟨(d.1 - 1, (n : ℕ) / d.1 - 1), PNat.eq (by
            simp only [prod, Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos]
            exact Nat.mul_div_cancel' hd_dvd)⟩
        left_inv := fun p ↦ by
          ext1
          have hmul : (p.1.1 + 1) * (p.1.2 + 1) = (n : ℕ) := congrArg PNat.val p.2
          have hdiv : (n : ℕ) / (p.1.1 + 1) = p.1.2 + 1 := by
            rw [← hmul, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
          ext <;> simp [hdiv]
        right_inv := fun d ↦ by
          have hd_dvd : d.1 ∣ (n : ℕ) := (Nat.mem_divisors.mp d.2).1
          have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd_dvd n.pos
          ext; exact Nat.sub_add_cancel hd_pos }
    rw [← e.symm.tsum_eq]
    have hfin : (∑' d : {d : ℕ // d ∈ (n : ℕ).divisors}, g (e.symm d).1) =
        ∑ d ∈ (n : ℕ).divisors, (d : ℂ) ^ 3 * qz ^ (n : ℕ) := by
      rw [tsum_fintype, ← Finset.sum_coe_sort (n : ℕ).divisors]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hd_dvd : d.1 ∣ (n : ℕ) := (Nat.mem_divisors.mp d.2).1
      have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd_dvd n.pos
      have hq_pos : 0 < (n : ℕ) / d.1 := Nat.div_pos (Nat.le_of_dvd n.pos hd_dvd) hd_pos
      simp only [g, e, Equiv.coe_fn_symm_mk, Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos,
        Nat.mul_div_cancel' hd_dvd]
    rw [hfin, ← Finset.sum_mul, ArithmeticFunction.sigma_apply]
    push_cast; rfl
  rw [OMA.S_mo_474231.modularJ, hq, hden, hE4, Chudnovsky.j_eq]

lemma modularJ_SL2Z_invariant (γ : SL(2, ℤ)) (τ : ℍ) :
    OMA.S_mo_474231.modularJ ((γ • τ : ℍ) : ℂ) = OMA.S_mo_474231.modularJ (τ : ℂ) := by
  rw [modularJ_eq_j, modularJ_eq_j, Chudnovsky.j_smul]

/-! ### Binary quadratic forms, roots, and `SL₂(ℤ)` action -/

structure QForm where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

lemma QForm.ext {f g : QForm} (ha : f.a = g.a) (hb : f.b = g.b) (hc : f.c = g.c) : f = g := by
  cases f; cases g; simp_all

def QForm.disc (f : QForm) : ℤ := f.b ^ 2 - 4 * f.a * f.c

def QForm.IsPrim (f : QForm) : Prop := Int.gcd f.a (Int.gcd f.b f.c) = 1

def QForm.PosDef (f : QForm) : Prop := 0 < f.a ∧ f.disc < 0

def QForm.root (f : QForm) (hf : f.PosDef) : ℍ :=
  ⟨((-f.b : ℂ) + Complex.I * (Real.sqrt (-(f.disc : ℝ)) : ℂ)) / (2 * (f.a : ℂ)), by
    have ha : (0 : ℝ) < (f.a : ℝ) := Int.cast_pos.mpr hf.1
    have hD : (0 : ℝ) < -(f.disc : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hf.2)
    have hsqrt : 0 < Real.sqrt (-(f.disc : ℝ)) := Real.sqrt_pos.mpr hD
    have h2a : (2 * (f.a : ℝ)) ≠ 0 := by positivity
    have him : (((-f.b : ℂ) + Complex.I * (Real.sqrt (-(f.disc : ℝ)) : ℂ)) / (2 * (f.a : ℂ))).im =
        Real.sqrt (-(f.disc : ℝ)) / (2 * (f.a : ℝ)) := by
      rw [show (2 * (f.a : ℂ)) = ((2 * (f.a : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.div_ofReal_im]
      simp [Complex.add_im, Complex.mul_im]
    rw [him]
    positivity⟩

def QForm.eval (f : QForm) (x y : ℤ) : ℤ :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

def QForm.act (p q r s : ℤ) (f : QForm) : QForm :=
  ⟨f.eval p r, 2 * f.a * p * q + f.b * (p * s + q * r) + 2 * f.c * r * s, f.eval q s⟩

def principalForm (D : ℤ) : QForm :=
  let e : ℤ := if D % 2 = 0 then 0 else 1
  ⟨1, -e, (e ^ 2 - D) / 4⟩

lemma principalForm_props {D : ℤ} (hD : D < 0) (hmod : D % 4 = 0 ∨ D % 4 = 1) :
    (principalForm D).PosDef ∧ (principalForm D).IsPrim ∧ (principalForm D).disc = D := by
  have hdisc : (principalForm D).disc = D := by
    simp only [principalForm, QForm.disc]
    split_ifs with h2 <;> (norm_num; omega)
  refine ⟨⟨by simp [principalForm], by rw [hdisc]; exact hD⟩, ?_, hdisc⟩
  simp [QForm.IsPrim, principalForm]

/-- The set of `j`-values of all primitive positive-definite forms of discriminant `D`. -/
def JSet (D : ℤ) : Set ℂ :=
  { z : ℂ | ∃ (f : QForm) (hf : f.PosDef), f.IsPrim ∧ f.disc = D ∧ z = Chudnovsky.j (f.root hf) }

/-- Two values `α, β ∈ ℂ` are linked by the prime-`p` modular equation `Φ_p(β, α) = 0`. -/
def PrimeLinked (p : ℕ) [Fact p.Prime] (α β : ℂ) : Prop :=
  ∃ PhiZ : Polynomial (Polynomial ℤ),
    (∀ τ : ℍ, Chudnovsky.orbitPoly p τ = Chudnovsky.specializeZ (Chudnovsky.j τ) PhiZ) ∧
      (Chudnovsky.specializeZ α PhiZ).eval β = 0

/-- A chain of `JSet D` values linked by prime modular equations avoiding primes dividing `M`. -/
inductive PrimeChain (D : ℤ) (M : ℕ) : ℂ → ℂ → Prop
  | refl {α : ℂ} (hα : α ∈ JSet D) : PrimeChain D M α α
  | step {α β γ : ℂ} (p : ℕ) [Fact p.Prime] (hpM : ¬ p ∣ M)
      (hβ : β ∈ JSet D) (hlink : PrimeLinked p α β)
      (hrest : PrimeChain D M β γ) : PrimeChain D M α γ

/-! ### Named Leaves -/

/-- Piece 4a: Input point `(a + i√n)/b` is the root of a primitive positive-definite form. -/
lemma input_to_prim_form (a : ℤ) (b n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    ∃ (f : QForm) (hf : f.PosDef),
      f.IsPrim ∧ (f.disc % 4 = 0 ∨ f.disc % 4 = 1) ∧
      ((f.root hf : ℍ) : ℂ) = ((a : ℂ) + Complex.I * (Real.sqrt (n : ℝ) : ℂ)) / (b : ℂ) := by
  set A0 : ℤ := (b : ℤ) ^ 2
  set B0 : ℤ := -2 * a * (b : ℤ)
  set C0 : ℤ := a ^ 2 + (n : ℤ)
  set g : ℕ := Int.gcd A0 (Int.gcd B0 C0)
  have hA0_pos : 0 < A0 := by positivity
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    have hA0_0 : A0 = 0 := by
      have := Int.gcd_eq_zero_iff.mp h0
      exact this.1
    omega
  have hgA : (g : ℤ) ∣ A0 := Int.gcd_dvd_left A0 _
  have hgB : (g : ℤ) ∣ B0 := dvd_trans (Int.gcd_dvd_right A0 _) (Int.gcd_dvd_left B0 C0)
  have hgC : (g : ℤ) ∣ C0 := dvd_trans (Int.gcd_dvd_right A0 _) (Int.gcd_dvd_right B0 C0)
  obtain ⟨A, hA⟩ := hgA
  obtain ⟨B, hB⟩ := hgB
  obtain ⟨C, hC⟩ := hgC
  let f : QForm := ⟨A, B, C⟩
  have hA_pos : 0 < A := by
    have : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
    nlinarith
  have hdisc0 : B0 ^ 2 - 4 * A0 * C0 = -4 * (b : ℤ) ^ 2 * (n : ℤ) := by
    simp only [A0, B0, C0]; ring
  have hdisc_rel : (g : ℤ) ^ 2 * f.disc = -4 * (b : ℤ) ^ 2 * (n : ℤ) := by
    calc (g : ℤ) ^ 2 * f.disc = ((g : ℤ) * B) ^ 2 - 4 * ((g : ℤ) * A) * ((g : ℤ) * C) := by
          simp only [QForm.disc, f]; ring
      _ = B0 ^ 2 - 4 * A0 * C0 := by rw [← hA, ← hB, ← hC]
      _ = -4 * (b : ℤ) ^ 2 * (n : ℤ) := hdisc0
  have hdisc_neg : f.disc < 0 := by
    have hg2 : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
    have hrhs : -4 * (b : ℤ) ^ 2 * (n : ℤ) < 0 := by
      have hb2 : (0 : ℤ) < (b : ℤ) ^ 2 := by positivity
      have hn' : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      nlinarith
    nlinarith
  have hf : f.PosDef := ⟨hA_pos, hdisc_neg⟩
  have hprim : f.IsPrim := by
    simp only [QForm.IsPrim, f]
    have h1 : Int.gcd ((g : ℤ) * A) (Int.gcd ((g : ℤ) * B) ((g : ℤ) * C)) = g := by
      rw [← hA, ← hB, ← hC]
    have h2 : Int.gcd ((g : ℤ) * B) ((g : ℤ) * C) = g * Int.gcd B C := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [h2, Int.natCast_mul, Int.gcd_mul_left, Int.natAbs_natCast] at h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa [mul_one] using h1)
  have hmod : f.disc % 4 = 0 ∨ f.disc % 4 = 1 := by
    simp only [QForm.disc, f]
    have : B % 2 = 0 ∨ B % 2 = 1 := by omega
    rcases this with h2 | h2
    · left; obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k := ⟨B / 2, by omega⟩; ring_nf; omega
    · right; obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k + 1 := ⟨B / 2, by omega⟩; ring_nf; omega
  refine ⟨f, hf, hprim, hmod, ?_⟩
  simp only [QForm.root, UpperHalfPlane.coe_mk]
  have hsqrt : Real.sqrt (-(f.disc : ℝ)) = 2 * (b : ℝ) * Real.sqrt (n : ℝ) / (g : ℝ) := by
    have hpos_g : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hpos_b : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hpos_n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : -(f.disc : ℝ) = (2 * (b : ℝ) * Real.sqrt (n : ℝ) / (g : ℝ)) ^ 2 := by
      have hR : ((g : ℝ) ^ 2) * (-(f.disc : ℝ)) = 4 * (b : ℝ) ^ 2 * (n : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hdisc_rel
        push_cast at this
        linarith
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hpos_n.le]
      field_simp [hpos_g.ne']
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hB_eq : (B : ℂ) = (-2 * (a : ℂ) * (b : ℂ)) / (g : ℂ) := by
    have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hBc : ((g : ℂ) * (B : ℂ)) = -2 * (a : ℂ) * (b : ℂ) := by
      have := congrArg (Int.cast (R := ℂ)) hB
      simpa [B0] using this.symm
    exact eq_div_of_mul_eq hg0 (by rw [mul_comm]; exact hBc)
  have hA_eq : (A : ℂ) = ((b : ℂ) ^ 2) / (g : ℂ) := by
    have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hAc : ((g : ℂ) * (A : ℂ)) = (b : ℂ) ^ 2 := by
      have := congrArg (Int.cast (R := ℂ)) hA
      simpa [A0] using this.symm
    exact eq_div_of_mul_eq hg0 (by rw [mul_comm]; exact hAc)
  have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  simp only [f]
  rw [hA_eq, hB_eq]
  push_cast
  field_simp [hg0, hb0]

/-- Piece 4b: The principal form gives a permitted witness `w` with `(modularJ w).im = 0`. -/
lemma witness_shape_and_real {D : ℤ} (hD : D < 0) (hmod : D % 4 = 0 ∨ D % 4 = 1) :
    let hpf := principalForm_props hD hmod
    let w : ℂ := ((principalForm D).root hpf.1 : ℂ)
    ∃ m : ℕ, 0 < m ∧
      (w = Complex.I * (Real.sqrt (m : ℝ) : ℂ) ∨
        w = (1 + Complex.I * (Real.sqrt (m : ℝ) : ℂ)) / 2) ∧
      (OMA.S_mo_474231.modularJ w).im = 0 := by
  intro hpf w
  have hw_im : 0 < w.im := ((principalForm D).root hpf.1).im_pos
  -- First show `qParameter w` is real
  have hq_real : ∃ r : ℝ, |r| < 1 ∧ OMA.S_mo_474231.qParameter w = (r : ℂ) := by
    have hdisc : (principalForm D).disc = D := hpf.2.2
    have hposD : (0 : ℝ) < -(D : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hD)
    have hsqrt_pos : 0 < Real.sqrt (-(D : ℝ)) := Real.sqrt_pos.mpr hposD
    by_cases h2 : D % 2 = 0
    · refine ⟨Real.exp (-(Real.pi * Real.sqrt (-(D : ℝ)))), ?_, ?_⟩
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        have := Real.pi_pos; nlinarith
      · simp only [OMA.S_mo_474231.qParameter, w, QForm.root, UpperHalfPlane.coe_mk, hdisc]
        simp only [principalForm, if_pos h2]
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring_nf
        rw [Complex.I_sq]; ring
    · refine ⟨-Real.exp (-(Real.pi * Real.sqrt (-(D : ℝ)))), ?_, ?_⟩
      · rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        have := Real.pi_pos; nlinarith
      · simp only [OMA.S_mo_474231.qParameter, w, QForm.root, UpperHalfPlane.coe_mk, hdisc]
        simp only [principalForm, if_neg h2]
        have hexp : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
            ((-(-1 : ℤ) + Complex.I * (Real.sqrt (-(D : ℝ)) : ℂ)) / (2 * (1 : ℤ)))) =
            Complex.exp ((Real.pi : ℂ) * Complex.I) *
              Complex.exp (-(Real.pi : ℂ) * (Real.sqrt (-(D : ℝ)) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring_nf
          rw [Complex.I_sq]; ring
        rw [hexp, Complex.exp_pi_mul_I, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_exp]
        congr 2; push_cast; ring
  have hreal : (OMA.S_mo_474231.modularJ w).im = 0 := by
    obtain ⟨r, hr, hqr⟩ := hq_real
    rw [OMA.S_mo_474231.modularJ, hqr]
    -- Numerator sum is real
    have hE_real : ∃ eR : ℝ,
        (1 : ℂ) + 240 * ∑' k : ℕ,
          ((k + 1 : ℕ) : ℂ) ^ 3 * (r : ℂ) ^ (k + 1) / (1 - (r : ℂ) ^ (k + 1)) = (eR : ℂ) := by
      refine ⟨1 + 240 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ (k + 1) / (1 - r ^ (k + 1)), ?_⟩
      have htsum : (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 3 * (r : ℂ) ^ (k + 1) / (1 - (r : ℂ) ^ (k + 1))) =
          ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 * r ^ (k + 1) / (1 - r ^ (k + 1)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun k ↦ ?_
        push_cast; rfl
      rw [htsum]; push_cast; rfl
    -- Denominator product is real
    have hP_real : ∃ pR : ℝ, (∏' k : ℕ, (1 - (r : ℂ) ^ (k + 1)) ^ 24) = (pR : ℂ) := by
      have hsumm : Summable fun k : ℕ ↦ -(r ^ (k + 1)) := by
        refine Summable.of_norm ?_
        have h1 : Summable fun k : ℕ ↦ |r| * |r| ^ k :=
          (summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left |r|
        refine h1.congr fun k ↦ ?_
        rw [norm_neg, Real.norm_eq_abs, abs_pow, pow_succ']
      have hmult : Multipliable fun k : ℕ ↦ (1 - r ^ (k + 1)) ^ 24 := by
        have h1 : Multipliable fun k : ℕ ↦ 1 + -(r ^ (k + 1)) :=
          Real.multipliable_one_add_of_summable hsumm
        have h2 : Multipliable fun k : ℕ ↦ 1 - r ^ (k + 1) := by
          simpa [sub_eq_add_neg] using h1
        exact h2.pow 24
      refine ⟨∏' k : ℕ, (1 - r ^ (k + 1)) ^ 24, ?_⟩
      have hhp : HasProd (fun k : ℕ ↦ ((1 - r ^ (k + 1)) ^ 24 : ℝ))
          (∏' k : ℕ, (1 - r ^ (k + 1)) ^ 24) := hmult.hasProd
      have hhpC : HasProd (fun k : ℕ ↦ (((1 - r ^ (k + 1)) ^ 24 : ℝ) : ℂ))
          (((∏' k : ℕ, (1 - r ^ (k + 1)) ^ 24 : ℝ) : ℂ)) :=
        hhp.map Complex.ofRealHom Complex.continuous_ofReal
      rw [← hhpC.tprod_eq]
      refine tprod_congr fun k ↦ ?_
      push_cast; rfl
    obtain ⟨eR, heR⟩ := hE_real
    obtain ⟨pR, hpR⟩ := hP_real
    rw [heR, hpR]
    have : ((eR : ℂ) ^ 3 / ((r : ℂ) * (pR : ℂ))) = ((eR ^ 3 / (r * pR) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_im]
  -- Now exhibit `m > 0` and the shape of `w`
  by_cases h2 : D % 2 = 0
  · have h4 : D % 4 = 0 := by omega
    refine ⟨(-D / 4).toNat, by omega, Or.inl ?_, hreal⟩
    simp only [w, QForm.root, UpperHalfPlane.coe_mk, hpf.2.2]
    simp only [principalForm, if_pos h2]
    have hm_eq : ((-D / 4).toNat : ℝ) = -(D : ℝ) / 4 := by
      have : (((-D / 4).toNat : ℤ) : ℝ) = ((-D / 4 : ℤ) : ℝ) := by
        congr 1; omega
      rw [← Int.cast_natCast, this]
      have hD4 : (4 : ℤ) * (-D / 4) = -D := by omega
      have hR : (4 : ℝ) * ((-D / 4 : ℤ) : ℝ) = -(D : ℝ) := by exact_mod_cast hD4
      linarith
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      have h0 : (0 : ℝ) ≤ 2 := by norm_num
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq h0]
    have hD_neg : (D : ℝ) < 0 := Int.cast_lt_zero.mpr hD
    rw [hm_eq, Real.sqrt_div (by linarith), hsqrt4]
    push_cast; ring
  · refine ⟨(-D).toNat, by omega, Or.inr ?_, hreal⟩
    simp only [w, QForm.root, UpperHalfPlane.coe_mk, hpf.2.2]
    simp only [principalForm, if_neg h2]
    have hm_eq : ((-D).toNat : ℝ) = -(D : ℝ) := by
      have : (((-D).toNat : ℤ) : ℝ) = (-D : ℤ) := by congr 1; omega
      rw [← Int.cast_natCast, this]; push_cast; ring
    rw [hm_eq]; push_cast; ring

/-- Unique root of `a z² + b z + c = 0` in the upper half-plane. -/
lemma eq_root_of_quad_eq_zero {f : QForm} (hf : f.PosDef) {z : ℍ}
    (hz : (f.a : ℂ) * (z : ℂ) ^ 2 + (f.b : ℂ) * (z : ℂ) + (f.c : ℂ) = 0) :
    z = f.root hf := by
  ext1
  simp only [QForm.root, UpperHalfPlane.coe_mk]
  have hsq : (2 * (f.a : ℂ) * (z : ℂ) + (f.b : ℂ)) ^ 2 =
      (Complex.I * (Real.sqrt (-(f.disc : ℝ)) : ℂ)) ^ 2 := by
    have hD : (0 : ℝ) ≤ -(f.disc : ℝ) := le_of_lt (neg_pos.mpr (Int.cast_lt_zero.mpr hf.2))
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hD]
    have hdisc : ((f.disc : ℤ) : ℂ) = (f.b : ℂ) ^ 2 - 4 * (f.a : ℂ) * (f.c : ℂ) := by
      simp only [QForm.disc]; push_cast; ring
    push_cast
    linear_combination 4 * (f.a : ℂ) * hz - hdisc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have ha : (2 * (f.a : ℂ)) ≠ 0 := by
      have : (f.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hf.1.ne'
      exact mul_ne_zero two_ne_zero this
    apply eq_div_of_mul_eq ha
    linear_combination hpos
  · exfalso
    have him := congrArg Complex.im hneg
    have hfa : (0 : ℝ) < (f.a : ℝ) := Int.cast_pos.mpr hf.1
    have hsqrt : 0 < Real.sqrt (-(f.disc : ℝ)) :=
      Real.sqrt_pos.mpr (neg_pos.mpr (Int.cast_lt_zero.mpr hf.2))
    have h1 : (2 * (f.a : ℂ) * (z : ℂ) + (f.b : ℂ)).im = 2 * (f.a : ℝ) * z.im := by
      rw [show (2 * (f.a : ℂ) * (z : ℂ)) = ((2 * (f.a : ℝ) : ℝ) : ℂ) * (z : ℂ) by push_cast; ring]
      simp [Complex.add_im, Complex.mul_im]
    have h2 : (-(Complex.I * (Real.sqrt (-(f.disc : ℝ)) : ℂ))).im = -Real.sqrt (-(f.disc : ℝ)) := by
      simp [Complex.neg_im, Complex.mul_im]
    rw [h1, h2] at him
    have hz_im : 0 < z.im := z.im_pos
    nlinarith

lemma root_quad_eq_zero {f : QForm} (hf : f.PosDef) :
    (f.a : ℂ) * ((f.root hf : ℍ) : ℂ) ^ 2 + (f.b : ℂ) * ((f.root hf : ℍ) : ℂ) + (f.c : ℂ) = 0 := by
  simp only [QForm.root, UpperHalfPlane.coe_mk]
  have ha : (f.a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hf.1.ne'
  have hD : (0 : ℝ) ≤ -(f.disc : ℝ) := le_of_lt (neg_pos.mpr (Int.cast_lt_zero.mpr hf.2))
  have hsq : ((Real.sqrt (-(f.disc : ℝ)) : ℂ)) ^ 2 = -(f.disc : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hD]; push_cast; ring
  have hdisc : (f.disc : ℂ) = (f.b : ℂ) ^ 2 - 4 * (f.a : ℂ) * (f.c : ℂ) := by
    simp only [QForm.disc]; push_cast; ring
  field_simp [ha]
  ring_nf
  rw [Complex.I_sq, hsq, hdisc]
  ring

/-- `SL₂(ℤ)` action on forms preserves `PosDef`, `IsPrim`, `disc`, and `j (root f)`. -/
lemma form_act_props {f : QForm} (hf : f.PosDef) (hprim : f.IsPrim)
    {p q r s : ℤ} (hdet : p * s - q * r = 1) :
    ∃ hf' : (f.act p q r s).PosDef,
      (f.act p q r s).IsPrim ∧
      (f.act p q r s).disc = f.disc ∧
      Chudnovsky.j ((f.act p q r s).root hf') = Chudnovsky.j (f.root hf) := by
  set f' := f.act p q r s
  have hdisc : f'.disc = f.disc := by
    have h : f'.disc = (p * s - q * r) ^ 2 * f.disc := by
      simp only [f', QForm.act, QForm.disc, QForm.eval]; ring
    rw [h, hdet, one_pow, one_mul]
  have ha' : 0 < f'.a := by
    have hid : 4 * f.a * f'.a = (2 * f.a * p + f.b * r) ^ 2 - f.disc * r ^ 2 := by
      simp only [f', QForm.act, QForm.eval, QForm.disc]; ring
    have hpos : 0 < 4 * f.a * f'.a := by
      rw [hid]
      by_cases hr : r = 0
      · subst hr
        have hp : p ≠ 0 := fun h0 ↦ by simp [h0] at hdet
        have h1 : 0 < (2 * f.a * p) ^ 2 := sq_pos_of_ne_zero (by
          have := hf.1.ne'; positivity)
        nlinarith
      · have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
        have h1 : 0 ≤ (2 * f.a * p + f.b * r) ^ 2 := sq_nonneg _
        have h2 : 0 < -f.disc * r ^ 2 := mul_pos (neg_pos.mpr hf.2) hr2
        linarith
    have hfa : 0 < f.a := hf.1
    nlinarith
  have hf' : f'.PosDef := ⟨ha', by rw [hdisc]; exact hf.2⟩
  have hprim' : f'.IsPrim := by
    have hinv : f'.act s (-q) (-r) p = f := by
      cases f with | mk a b c =>
      simp only [f', QForm.act, QForm.eval, QForm.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · have h1 : (a * p ^ 2 + b * p * r + c * r ^ 2) * s ^ 2 +
            (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) * s * -r +
            (a * q ^ 2 + b * q * s + c * s ^ 2) * (-r) ^ 2 = (p * s - q * r) ^ 2 * a := by ring
        rw [h1, hdet, one_pow, one_mul]
      · have h2 : 2 * (a * p ^ 2 + b * p * r + c * r ^ 2) * s * -q +
            (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) * (s * p + -q * -r) +
            2 * (a * q ^ 2 + b * q * s + c * s ^ 2) * -r * p = (p * s - q * r) ^ 2 * b := by ring
        rw [h2, hdet, one_pow, one_mul]
      · have h3 : (a * p ^ 2 + b * p * r + c * r ^ 2) * (-q) ^ 2 +
            (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) * -q * p +
            (a * q ^ 2 + b * q * s + c * s ^ 2) * p ^ 2 = (p * s - q * r) ^ 2 * c := by ring
        rw [h3, hdet, one_pow, one_mul]
    set g := Int.gcd f'.a (Int.gcd f'.b f'.c)
    have hga : (g : ℤ) ∣ f'.a := Int.gcd_dvd_left f'.a _
    have hgb : (g : ℤ) ∣ f'.b := dvd_trans (Int.gcd_dvd_right f'.a _) (Int.gcd_dvd_left f'.b f'.c)
    have hgc : (g : ℤ) ∣ f'.c := dvd_trans (Int.gcd_dvd_right f'.a _) (Int.gcd_dvd_right f'.b f'.c)
    have hdvd_fa : (g : ℤ) ∣ f.a := by
      rw [← hinv]; simp only [QForm.act, QForm.eval]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hgb _) _))
        (dvd_mul_of_dvd_left hgc _)
    have hdvd_fb : (g : ℤ) ∣ f.b := by
      rw [← hinv]; simp only [QForm.act]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hga _) _) _)
        (dvd_mul_of_dvd_left hgb _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgc _) _) _)
    have hdvd_fc : (g : ℤ) ∣ f.c := by
      rw [← hinv]; simp only [QForm.act, QForm.eval]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hgb _) _))
        (dvd_mul_of_dvd_left hgc _)
    have h1 : g ∣ Int.gcd f.a (Int.gcd f.b f.c) :=
      Int.dvd_gcd hdvd_fa (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hdvd_fb hdvd_fc))
    rw [hprim] at h1
    exact Nat.eq_one_of_dvd_one h1
  refine ⟨hf', hprim', hdisc, ?_⟩
  let γ : SL(2, ℤ) := ⟨!![p, q; r, s], by simp [Matrix.det_fin_two_of, hdet]⟩
  have hγ_root : γ • (f'.root hf') = f.root hf := by
    apply eq_root_of_quad_eq_zero hf
    set z' : ℍ := f'.root hf'
    have hcoe : ((γ • z' : ℍ) : ℂ) =
        ((p : ℂ) * (z' : ℂ) + (q : ℂ)) / ((r : ℂ) * (z' : ℂ) + (s : ℂ)) := by
      rw [UpperHalfPlane.specialLinearGroup_apply]
      simp [γ]
    have hden : (r : ℂ) * (z' : ℂ) + (s : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      have h1 : ((r : ℂ) * (z' : ℂ) + (s : ℂ)).im = (r : ℝ) * z'.im := by
        rw [show (r : ℂ) = ((r : ℝ) : ℂ) by push_cast; rfl,
          show (s : ℂ) = ((s : ℝ) : ℂ) by push_cast; rfl]
        simp [Complex.add_im, Complex.mul_im]
      rw [h1, Complex.zero_im] at him
      have hr0 : r = 0 := by
        rcases mul_eq_zero.mp him with hr | hz
        · exact Int.cast_eq_zero.mp hr
        · exact absurd hz z'.im_pos.ne'
      subst hr0
      simp only [Int.cast_zero, zero_mul, zero_add] at h0
      have hs0 : s = 0 := Int.cast_eq_zero.mp h0
      subst hs0
      norm_num at hdet
    have hden' : (z' : ℂ) * (r : ℂ) + (s : ℂ) ≠ 0 := by rwa [mul_comm]
    rw [hcoe]
    have hz' := root_quad_eq_zero hf'
    have hpoly : (f.a : ℂ) * ((p : ℂ) * (z' : ℂ) + (q : ℂ)) ^ 2 +
        (f.b : ℂ) * ((p : ℂ) * (z' : ℂ) + (q : ℂ)) * ((r : ℂ) * (z' : ℂ) + (s : ℂ)) +
        (f.c : ℂ) * ((r : ℂ) * (z' : ℂ) + (s : ℂ)) ^ 2 =
        (f'.a : ℂ) * (z' : ℂ) ^ 2 + (f'.b : ℂ) * (z' : ℂ) + (f'.c : ℂ) := by
      simp only [f', QForm.act, QForm.eval]; push_cast; ring
    have hnum0 : (f.a : ℂ) * ((p : ℂ) * (z' : ℂ) + (q : ℂ)) ^ 2 +
        (f.b : ℂ) * ((p : ℂ) * (z' : ℂ) + (q : ℂ)) * ((r : ℂ) * (z' : ℂ) + (s : ℂ)) +
        (f.c : ℂ) * ((r : ℂ) * (z' : ℂ) + (s : ℂ)) ^ 2 = 0 := by
      rw [hpoly, hz']
    field_simp [hden, hden']
    linear_combination hnum0
  rw [← hγ_root, Chudnovsky.j_smul]

/-- §2a: There are finitely many `j`-values of primitive forms of discriminant `D`. -/
lemma finite_reduced_forms (D : ℤ) (hD : D < 0) : (JSet D).Finite := by
  classical
  -- Every positive-definite primitive form is equivalent to a reduced form `-a ≤ b ≤ a ≤ c`
  have hred : ∀ (n : ℕ) (f : QForm) (hf : f.PosDef),
      f.IsPrim → f.disc = D → f.a.toNat = n →
      ∃ (g : QForm) (hg : g.PosDef),
        -g.a ≤ g.b ∧ g.b ≤ g.a ∧ g.a ≤ g.c ∧ g.disc = D ∧
        Chudnovsky.j (g.root hg) = Chudnovsky.j (f.root hf) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf hprim hdisc ha_eq
      set k : ℤ := -((f.b + f.a) / (2 * f.a))
      obtain ⟨hf1, hprim1, hdisc1, hj1⟩ := form_act_props hf hprim (p := 1) (q := k) (r := 0) (s := 1) (by ring)
      set f1 := f.act 1 k 0 1
      have ha1 : f1.a = f.a := by simp [f1, QForm.act, QForm.eval]
      have hb1 : f1.b = f.b + 2 * f.a * k := by simp [f1, QForm.act]; ring
      have h2a_pos : 0 < 2 * f.a := by linarith [hf.1]
      have hmod_ge : 0 ≤ (f.b + f.a) % (2 * f.a) := Int.emod_nonneg _ h2a_pos.ne'
      have hmod_lt : (f.b + f.a) % (2 * f.a) < 2 * f.a := Int.emod_lt_of_pos _ h2a_pos
      have hdiv_mod : 2 * f.a * ((f.b + f.a) / (2 * f.a)) + (f.b + f.a) % (2 * f.a) = f.b + f.a :=
        Int.mul_ediv_add_emod _ _
      have hb1_lo : -f1.a ≤ f1.b := by rw [ha1, hb1]; simp only [k]; linarith
      have hb1_hi : f1.b ≤ f1.a := by rw [ha1, hb1]; simp only [k]; linarith
      by_cases hac : f1.a ≤ f1.c
      · exact ⟨f1, hf1, hb1_lo, hb1_hi, hac, by rw [hdisc1, hdisc], hj1⟩
      · obtain ⟨hf2, hprim2, hdisc2, hj2⟩ := form_act_props hf1 hprim1 (p := 0) (q := -1) (r := 1) (s := 0) (by ring)
        set f2 := f1.act 0 (-1) 1 0
        have ha2 : f2.a = f1.c := by simp [f2, QForm.act, QForm.eval]
        have hlt : f2.a.toNat < n := by
          have ha2_pos : 0 < f2.a := hf2.1
          omega
        obtain ⟨g, hg, hlo, hhi, hle, hgd, hgj⟩ := ih f2.a.toNat hlt f2 hf2 hprim2 (by rw [hdisc2, hdisc1, hdisc]) rfl
        exact ⟨g, hg, hlo, hhi, hle, hgd, by rw [hgj, hj2, hj1]⟩
  -- Every reduced form of discriminant `D` has `1 ≤ a ≤ -D`, `D ≤ b ≤ -D`, and `c = (b^2 - D)/(4a)`
  let box : Finset (ℤ × ℤ) := Finset.Icc 1 (-D) ×ˢ Finset.Icc D (-D)
  let mkVal : ℤ × ℤ → ℂ := fun ab ↦
    let f : QForm := ⟨ab.1, ab.2, (ab.2 ^ 2 - D) / (4 * ab.1)⟩
    if h : f.PosDef then Chudnovsky.j (f.root h) else 0
  refine (box.image mkVal).finite_toSet.subset ?_
  intro z hz
  obtain ⟨f, hf, hprim, hdisc, rfl⟩ := hz
  obtain ⟨g, hg, hlo, hhi, hle, hgd, hgj⟩ := hred f.a.toNat f hf hprim hdisc rfl
  rw [Finset.mem_coe, Finset.mem_image]
  have hb2_le : g.b ^ 2 ≤ g.a ^ 2 := by nlinarith
  have h3a2 : 3 * g.a ^ 2 ≤ -D := by
    have : g.b ^ 2 - 4 * g.a * g.c = D := hgd
    nlinarith [hg.1]
  have hga_ge : 1 ≤ g.a := by linarith [hg.1]
  have hga_le : g.a ≤ -D := by nlinarith [hg.1]
  have hgb_lo : D ≤ g.b := by linarith [hg.1]
  have hgb_hi : g.b ≤ -D := by linarith [hg.1]
  refine ⟨(g.a, g.b), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hga_ge, hga_le⟩,
    Finset.mem_Icc.mpr ⟨hgb_lo, hgb_hi⟩⟩, ?_⟩
  have hgc : (g.b ^ 2 - D) / (4 * g.a) = g.c := by
    have h4 : g.b ^ 2 - D = 4 * g.a * g.c := by
      have : g.b ^ 2 - 4 * g.a * g.c = D := hgd; linarith
    rw [h4, Int.mul_ediv_cancel_left _ (by linarith [hg.1])]
  have hgeq : (⟨g.a, g.b, (g.b ^ 2 - D) / (4 * g.a)⟩ : QForm) = g := QForm.ext rfl rfl hgc
  simp only [mkVal, hgeq, dif_pos hg, hgj]

/-- §3a (CRT): Any primitive positive-definite form is `SL₂(ℤ)`-equivalent to one with `gcd(a, M) = 1`. -/
lemma coprime_rep {f : QForm} (hf : f.PosDef) (hprim : f.IsPrim) {M : ℕ} (hM : 0 < M) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ Nat.Coprime (f.act p q r s).a.toNat M := by
  -- Step 1: For any finite set `S` of primes, find `(u, v)` with `p ∤ f.eval u v` for all `p ∈ S`
  have hex : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∃ u v : ℤ, ∀ p ∈ S, ¬ ((p : ℤ) ∣ f.eval u v) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨1, 0, by simp⟩
    | insert p S hpS ih =>
      intro hprimS
      have hp : p.Prime := hprimS p (Finset.mem_insert_self p S)
      obtain ⟨u0, v0, huv0⟩ := ih (fun q hq ↦ hprimS q (Finset.mem_insert_of_mem hq))
      -- Find `(x1, y1)` with `p ∤ f.eval x1 y1` among `(1,0), (0,1), (1,1)`
      have hloc : ∃ x1 y1 : ℤ, ¬ ((p : ℤ) ∣ f.eval x1 y1) := by
        by_contra hall
        push Not at hall
        have ha : (p : ℤ) ∣ f.a := by simpa [QForm.eval] using hall 1 0
        have hc : (p : ℤ) ∣ f.c := by simpa [QForm.eval] using hall 0 1
        have habc : (p : ℤ) ∣ f.a + f.b + f.c := by simpa [QForm.eval] using hall 1 1
        have hb : (p : ℤ) ∣ f.b := by
          have : f.b = (f.a + f.b + f.c) - f.a - f.c := by ring
          rw [this]; exact dvd_sub (dvd_sub habc ha) hc
        have hg : p ∣ Int.gcd f.a (Int.gcd f.b f.c) :=
          Int.dvd_gcd ha (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hb hc))
        rw [hprim] at hg
        exact hp.not_dvd_one hg
      obtain ⟨x1, y1, hxy1⟩ := hloc
      set P : ℤ := ∏ q ∈ S, (q : ℤ)
      have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hqp : q.Prime := hprimS q (Finset.mem_insert_of_mem hq)
        exact (Nat.coprime_primes hp hqp).mpr (fun heq ↦ hpS (heq ▸ hq))
      have hgcd : Int.gcd (p : ℤ) P = 1 := by
        have hP : P = ((∏ q ∈ S, q : ℕ) : ℤ) := by simp [P]
        rw [hP, Int.gcd_natCast_natCast]
        exact hcop
      have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) P + P * Int.gcdB (p : ℤ) P := by
        have := Int.gcd_eq_gcd_ab (p : ℤ) P
        rw [hgcd] at this; exact this
      set A := Int.gcdA (p : ℤ) P
      set B := Int.gcdB (p : ℤ) P
      let u : ℤ := (p : ℤ) * A * u0 + P * B * x1
      let v : ℤ := (p : ℤ) * A * v0 + P * B * y1
      refine ⟨u, v, fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · -- mod `q` (which is `p`): `u ≡ x1`, `v ≡ y1`
        have hu_mod : (q : ℤ) ∣ u - x1 := by
          have : u - x1 = (q : ℤ) * (A * (u0 - x1)) := by
            simp only [u]; linear_combination -x1 * hbez
          rw [this]; exact dvd_mul_right _ _
        have hv_mod : (q : ℤ) ∣ v - y1 := by
          have : v - y1 = (q : ℤ) * (A * (v0 - y1)) := by
            simp only [v]; linear_combination -y1 * hbez
          rw [this]; exact dvd_mul_right _ _
        intro hdvd
        apply hxy1
        have hdiff : (q : ℤ) ∣ f.eval u v - f.eval x1 y1 := by
          have : f.eval u v - f.eval x1 y1 =
              (u - x1) * (f.a * (u + x1) + f.b * v) + (v - y1) * (f.b * x1 + f.c * (v + y1)) := by
            simp only [QForm.eval]; ring
          rw [this]
          exact dvd_add (dvd_mul_of_dvd_left hu_mod _) (dvd_mul_of_dvd_left hv_mod _)
        have : f.eval x1 y1 = f.eval u v - (f.eval u v - f.eval x1 y1) := by ring
        rw [this]; exact dvd_sub hdvd hdiff
      · -- mod `q ∈ S`: `q ∣ P`, so `u ≡ u0`, `v ≡ v0`
        have hqP : (q : ℤ) ∣ P := Finset.dvd_prod_of_mem (fun r : ℕ ↦ (r : ℤ)) hqS
        have hu_mod : (q : ℤ) ∣ u - u0 := by
          have : u - u0 = P * (B * (x1 - u0)) := by
            simp only [u]; linear_combination -u0 * hbez
          rw [this]; exact dvd_trans hqP (dvd_mul_right _ _)
        have hv_mod : (q : ℤ) ∣ v - v0 := by
          have : v - v0 = P * (B * (y1 - v0)) := by
            simp only [v]; linear_combination -v0 * hbez
          rw [this]; exact dvd_trans hqP (dvd_mul_right _ _)
        intro hdvd
        apply huv0 q hqS
        have hdiff : (q : ℤ) ∣ f.eval u v - f.eval u0 v0 := by
          have : f.eval u v - f.eval u0 v0 =
              (u - u0) * (f.a * (u + u0) + f.b * v) + (v - v0) * (f.b * u0 + f.c * (v + v0)) := by
            simp only [QForm.eval]; ring
          rw [this]
          exact dvd_add (dvd_mul_of_dvd_left hu_mod _) (dvd_mul_of_dvd_left hv_mod _)
        have : f.eval u0 v0 = f.eval u v - (f.eval u v - f.eval u0 v0) := by ring
        rw [this]; exact dvd_sub hdvd hdiff
  obtain ⟨u, v, huv⟩ := hex M.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  -- Divide `(u, v)` by `g = Int.gcd u v`
  by_cases huv0 : u = 0 ∧ v = 0
  · -- Only possible if `M = 1`
    have hM1 : M = 1 := by
      by_contra hne
      have hp : M.minFac.Prime := Nat.minFac_prime hne
      have hmem : M.minFac ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd M, hM.ne'⟩
      have h0 : f.eval u v = 0 := by simp [huv0.1, huv0.2, QForm.eval]
      exact huv M.minFac hmem (by rw [h0]; exact dvd_zero _)
    exact ⟨1, 0, 0, 1, by ring, by rw [hM1]; exact Nat.coprime_one_right _⟩
  · set g : ℕ := Int.gcd u v
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦
      huv0 (Int.gcd_eq_zero_iff.mp h0)
    obtain ⟨p0, hp0⟩ := Int.gcd_dvd_left u v
    obtain ⟨r0, hr0⟩ := Int.gcd_dvd_right u v
    have hgcd1 : Int.gcd p0 r0 = 1 := by
      have h1 : Int.gcd ((g : ℤ) * p0) ((g : ℤ) * r0) = g := by rw [← hp0, ← hr0]
      rw [Int.gcd_mul_left, Int.natAbs_natCast] at h1
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa [mul_one] using h1)
    set s0 : ℤ := Int.gcdA p0 r0
    set q0 : ℤ := -Int.gcdB p0 r0
    have hdet : p0 * s0 - q0 * r0 = 1 := by
      have hbez := Int.gcd_eq_gcd_ab p0 r0
      rw [hgcd1, Nat.cast_one] at hbez
      simp only [s0, q0]; linarith
    refine ⟨p0, q0, r0, s0, hdet, ?_⟩
    obtain ⟨hf', _, _, _⟩ := form_act_props hf hprim hdet
    have ha_pos : 0 < f.eval p0 r0 := hf'.1
    have hp0' : u = (g : ℤ) * p0 := hp0
    have hr0' : v = (g : ℤ) * r0 := hr0
    have hscale : f.eval u v = (g : ℤ) ^ 2 * f.eval p0 r0 := by
      rw [hp0', hr0']; simp only [QForm.eval]; ring
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set q := (Nat.gcd (f.act p0 q0 r0 s0).a.toNat M).minFac
    have hqp : q.Prime := Nat.minFac_prime hne
    have hqd : q ∣ Nat.gcd (f.act p0 q0 r0 s0).a.toNat M := Nat.minFac_dvd _
    have hqM : q ∣ M := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqa : q ∣ (f.eval p0 r0).toNat := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqaZ : (q : ℤ) ∣ f.eval p0 r0 := by
      have h1 : ((q : ℤ) ∣ ((f.eval p0 r0).toNat : ℤ)) := Int.natCast_dvd_natCast.mpr hqa
      rwa [Int.toNat_of_nonneg ha_pos.le] at h1
    have hq_mem : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqM, hM.ne'⟩
    exact huv q hq_mem (by rw [hscale]; exact dvd_mul_of_dvd_right hqaZ _)

lemma PrimeChain.trans {D : ℤ} {M : ℕ} {α β γ : ℂ}
    (h1 : PrimeChain D M α β) (h2 : PrimeChain D M β γ) : PrimeChain D M α γ := by
  induction h1 with
  | refl _ => exact h2
  | step p hpM hβ hlink _ ih => exact PrimeChain.step p hpM hβ hlink (ih h2)

/-- §3b: Any `z ∈ JSet D` is connected to the principal `j`-value by a `PrimeChain D M`. -/
lemma prime_chain_exists {D : ℤ} (hD : D < 0) (hmod : D % 4 = 0 ∨ D % 4 = 1)
    {M : ℕ} (hM : 0 < M) (hDM : D.natAbs ∣ M) {z : ℂ} (hz : z ∈ JSet D) :
    PrimeChain D M (Chudnovsky.j ((principalForm D).root (principalForm_props hD hmod).1)) z := by
  have hpf := principalForm_props hD hmod
  set jw : ℂ := Chudnovsky.j ((principalForm D).root hpf.1)
  have hjw_mem : jw ∈ JSet D := ⟨principalForm D, hpf.1, hpf.2.1, hpf.2.2, rfl⟩
  obtain ⟨f0, hf0, hprim0, hdisc0, rfl⟩ := hz
  obtain ⟨p, q, r, s, hdet, hcopM⟩ := coprime_rep hf0 hprim0 hM
  obtain ⟨hf, hprim, hdisc, hjeq⟩ := form_act_props hf0 hprim0 hdet
  set f := f0.act p q r s
  rw [← hjeq]
  rw [hdisc0] at hdisc
  -- Strong induction on divisors `d` of `f.a.toNat`
  have hstep : ∀ (d : ℕ), 0 < d → d ∣ f.a.toNat →
      ∃ (fd : QForm) (hfd : fd.PosDef),
        fd.a = (d : ℤ) ∧ fd.b = f.b ∧ fd.disc = D ∧ fd.IsPrim ∧
        PrimeChain D M jw (Chudnovsky.j (fd.root hfd)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd_pos hd_dvd
      have hfa_pos : 0 < f.a := hf.1
      have hfa_eq : (f.a.toNat : ℤ) = f.a := Int.toNat_of_nonneg hfa_pos.le
      have hd_dvd_a : (d : ℤ) ∣ f.a := by
        rw [← hfa_eq]; exact Int.natCast_dvd_natCast.mpr hd_dvd
      set c_d : ℤ := (f.a * f.c) / (d : ℤ)
      have hc_d_mul : (d : ℤ) * c_d = f.a * f.c := by
        obtain ⟨k, hk⟩ := hd_dvd_a
        have : f.a * f.c = (d : ℤ) * (k * f.c) := by rw [hk]; ring
        simp only [c_d, this, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hd_pos.ne')]
      let fd : QForm := ⟨(d : ℤ), f.b, c_d⟩
      have hfd_disc : fd.disc = D := by
        simp only [fd, QForm.disc]
        have : 4 * (d : ℤ) * c_d = 4 * f.a * f.c := by linarith [hc_d_mul]
        rw [this]; exact hdisc
      have hfd_pos : fd.PosDef := ⟨Int.natCast_pos.mpr hd_pos, by rw [hfd_disc]; exact hD⟩
      have hfd_prim : fd.IsPrim := by
        simp only [QForm.IsPrim, fd]
        by_contra hne
        set g := Int.gcd (d : ℤ) (Int.gcd f.b c_d)
        set q := g.minFac
        have hqp : q.Prime := Nat.minFac_prime hne
        have hqg : q ∣ g := Nat.minFac_dvd g
        have hqd : (q : ℤ) ∣ (d : ℤ) := dvd_trans (Int.natCast_dvd_natCast.mpr hqg) (Int.gcd_dvd_left _ _)
        have hqb : (q : ℤ) ∣ f.b := dvd_trans (Int.natCast_dvd_natCast.mpr hqg)
          (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
        have hqa : (q : ℤ) ∣ f.a := dvd_trans hqd hd_dvd_a
        have hqD : (q : ℤ) ∣ D := by
          rw [← hdisc, QForm.disc]
          exact dvd_sub (dvd_pow hqb two_ne_zero) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqa 4) f.c)
        have hqD_nat : q ∣ D.natAbs := Int.natCast_dvd.mp hqD
        have hqM : q ∣ M := dvd_trans hqD_nat hDM
        have hqa_nat : q ∣ f.a.toNat := by
          have : (q : ℤ) ∣ (f.a.toNat : ℤ) := by rwa [hfa_eq]
          exact Int.natCast_dvd_natCast.mp this
        have hq1 : q ∣ 1 := by
          rw [← hcopM.gcd_eq_one]; exact Nat.dvd_gcd hqa_nat hqM
        exact hqp.not_dvd_one hq1
      refine ⟨fd, hfd_pos, rfl, rfl, hfd_disc, hfd_prim, ?_⟩
      by_cases hd1 : d = 1
      · -- Base case `d = 1`: `fd` is `T`-equivalent to `principalForm D`
        set e : ℤ := if D % 2 = 0 then 0 else 1
        have hbe_even : (f.b + e) % 2 = 0 := by
          have hfb2 : f.b ^ 2 % 2 = D % 2 := by
            have h4 : (4 * f.a * f.c) % 2 = 0 := by
              rw [show 4 * f.a * f.c = 2 * (2 * f.a * f.c) by ring]
              exact Int.mul_emod_right 2 _
            have : D = f.b ^ 2 - 4 * f.a * f.c := hdisc.symm
            rw [this, Int.sub_emod, h4, sub_zero, Int.emod_emod]
          have : f.b % 2 = 0 ∨ f.b % 2 = 1 := by omega
          simp only [e]
          rcases this with h0 | h1
          · have hD0 : D % 2 = 0 := by
              have : f.b ^ 2 = (f.b) * (f.b) := sq f.b
              have : (f.b ^ 2) % 2 = 0 := by rw [this, Int.mul_emod, h0]; norm_num
              omega
            rw [if_pos hD0]; omega
          · have hD1 : D % 2 = 1 := by
              have : f.b ^ 2 = (f.b) * (f.b) := sq f.b
              have : (f.b ^ 2) % 2 = 1 := by rw [this, Int.mul_emod, h1]; norm_num
              omega
            rw [if_neg (by omega)]; omega
        set k : ℤ := (f.b + e) / 2
        obtain ⟨hpf_act, _, hpf_disc, hpf_j⟩ :=
          form_act_props hpf.1 hpf.2.1 (p := 1) (q := k) (r := 0) (s := 1) (by ring)
        have hact_eq : (principalForm D).act 1 k 0 1 = fd := by
          have ha_eq : ((principalForm D).act 1 k 0 1).a = fd.a := by
            simp [principalForm, QForm.act, QForm.eval, fd, hd1]
          have hb_eq : ((principalForm D).act 1 k 0 1).b = fd.b := by
            simp only [principalForm, QForm.act, fd]
            change 2 * 1 * 1 * k + (-e) * (1 * 1 + k * 0) + 2 * ((e ^ 2 - D) / 4) * 0 * 1 = f.b
            simp only [k]; omega
          have hc_eq : ((principalForm D).act 1 k 0 1).c = fd.c := by
            have h1 : ((principalForm D).act 1 k 0 1).disc = fd.disc := by
              rw [hpf_disc, hpf.2.2, hfd_disc]
            simp only [QForm.disc, ha_eq, hb_eq] at h1
            have hda : fd.a = 1 := by simp [fd, hd1]
            rw [hda] at h1; linarith
          cases h1 : (principalForm D).act 1 k 0 1
          cases h2 : fd
          simp only [h1, h2] at ha_eq hb_eq hc_eq
          simp [ha_eq, hb_eq, hc_eq]
        have hjeq_fd : Chudnovsky.j (fd.root hfd_pos) = jw := by
          have hroot_eq : fd.root hfd_pos = ((principalForm D).act 1 k 0 1).root hpf_act := by
            ext1; simp only [QForm.root, UpperHalfPlane.coe_mk, hact_eq]
          rw [hroot_eq, hpf_j]
        rw [hjeq_fd]
        exact PrimeChain.refl hjw_mem
      · -- Inductive step `d > 1`: factor out `p = d.minFac`
        set p := d.minFac
        have hp : Fact p.Prime := ⟨Nat.minFac_prime hd1⟩
        have hp_dvd : p ∣ d := Nat.minFac_dvd d
        set d' := d / p
        have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos hp_dvd) hp.out.pos
        have hd'_lt : d' < d := Nat.div_lt_self hd_pos hp.out.one_lt
        have hd'_dvd : d' ∣ f.a.toNat := dvd_trans (Nat.div_dvd_of_dvd hp_dvd) hd_dvd
        obtain ⟨fd', hfd'_pos, hfd'_a, hfd'_b, hfd'_disc, hfd'_prim, hchain'⟩ :=
          ih d' hd'_lt hd'_pos hd'_dvd
        have hpM : ¬ p ∣ M := by
          intro hpm
          have hpa : p ∣ f.a.toNat := dvd_trans hp_dvd hd_dvd
          have hp1 : p ∣ 1 := by rw [← hcopM.gcd_eq_one]; exact Nat.dvd_gcd hpa hpm
          exact hp.out.not_dvd_one hp1
        have hfd_mem : Chudnovsky.j (fd.root hfd_pos) ∈ JSet D :=
          ⟨fd, hfd_pos, hfd_prim, hfd_disc, rfl⟩
        have hlink : PrimeLinked p (Chudnovsky.j (fd'.root hfd'_pos)) (Chudnovsky.j (fd.root hfd_pos)) := by
          have : NeZero p := ⟨hp.out.ne_zero⟩
          obtain ⟨PhiZ, hPhi⟩ := Chudnovsky.exists_PhiZ_closed (m := p)
          refine ⟨PhiZ, hPhi, ?_⟩
          have hroot_rel : fd.root hfd_pos = Chudnovsky.Acol p 0 • (fd'.root hfd'_pos) := by
            ext1
            rw [Chudnovsky.coe_Acol_smul]
            simp only [QForm.root, UpperHalfPlane.coe_mk, fd, hfd_disc, hfd'_disc, hfd'_a, hfd'_b,
              Int.cast_zero, add_zero]
            have hmul : (d : ℂ) = (p : ℂ) * (d' : ℂ) := by
              have : d = p * d' := (Nat.mul_div_cancel' hp_dvd).symm
              exact_mod_cast this
            push_cast
            rw [hmul]
            have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            have hd'0 : (d' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd'_pos.ne'
            field_simp [hp0, hd'0]
          rw [← hPhi (fd'.root hfd'_pos), Chudnovsky.orbitPoly_eval_eq_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ (some (0 : ZMod p))) ?_
          simp only [Chudnovsky.f_some, ZMod.val_zero, Nat.cast_zero, ← hroot_rel, sub_self]
        exact hchain'.trans (PrimeChain.step p hpM hfd_mem hlink (PrimeChain.refl hfd_mem))
  -- Apply `hstep` at `d = f.a.toNat`
  have hfa_pos : 0 < f.a.toNat := Int.lt_toNat.mpr hf.1
  obtain ⟨fd, hfd_pos, hfd_a, hfd_b, hfd_disc, _, hchain⟩ := hstep f.a.toNat hfa_pos dvd_rfl
  have hfd_eq : fd = f := by
    have ha_eq : fd.a = f.a := by rw [hfd_a, Int.toNat_of_nonneg hf.1.le]
    have hc_eq : fd.c = f.c := by
      have h1 : fd.disc = f.disc := by rw [hfd_disc, hdisc]
      simp only [QForm.disc, ha_eq, hfd_b] at h1
      have hfa : f.a ≠ 0 := hf.1.ne'
      nlinarith
    exact QForm.ext ha_eq hfd_b hc_eq
  have hroot_eq : fd.root hfd_pos = f.root hf := by
    ext1; simp only [QForm.root, UpperHalfPlane.coe_mk, hfd_eq]
  rwa [hroot_eq] at hchain

/-- `X^p - C X` is irreducible in `(ZMod p)[T][X]` by Eisenstein's criterion at `(T)`. -/
lemma irreducible_X_pow_sub_C_X {p : ℕ} [hp : Fact p.Prime] :
    Irreducible ((X ^ p - C X : Polynomial (Polynomial (ZMod p)))) := by
  set P : Ideal (Polynomial (ZMod p)) := Ideal.span {(X : Polynomial (ZMod p))}
  have hP : P.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  set f : Polynomial (Polynomial (ZMod p)) := X ^ p - C X
  have hp_pos : 0 < p := hp.out.pos
  have hf_monic : f.Monic := by
    have hdeg_lt : (C (X : Polynomial (ZMod p))).degree < (X ^ p : Polynomial (Polynomial (ZMod p))).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      exact_mod_cast hp_pos
    exact (Polynomial.monic_X_pow p).sub_of_left hdeg_lt
  have hf_deg : f.natDegree = p := by
    have hdeg_lt : (C (X : Polynomial (ZMod p))).natDegree < (X ^ p : Polynomial (Polynomial (ZMod p))).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hp_pos
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hf_degree : f.degree = (p : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hf_monic.isPrimitive
  · rw [hf_monic.leadingCoeff]
    exact fun h ↦ hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
  · intro n hn
    rw [hf_degree] at hn
    have hn_lt : n < p := WithBot.coe_lt_coe.mp hn
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      if_neg hn_lt.ne, zero_sub]
    split_ifs with hn0
    · exact neg_mem (Ideal.subset_span (Set.mem_singleton _))
    · simp
  · rw [hf_degree]; exact_mod_cast hp_pos
  · simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      if_neg hp_pos.ne, zero_sub]
    intro hmem
    have hmem' : (X : Polynomial (ZMod p)) ∈ P ^ 2 := by simpa using neg_mem hmem
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem'
    have hle := Polynomial.natDegree_le_of_dvd hmem' Polynomial.X_ne_zero
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hle
    omega

/-- No linear factor `X - C g` divides `PhiZ` in `ℤ[T][X]`. -/
lemma not_linear_factor_PhiZ {p : ℕ} [hp : Fact p.Prime] {PhiZ : Polynomial (Polynomial ℤ)}
    (hPhi : ∀ τ : ℍ, Chudnovsky.orbitPoly p τ = Chudnovsky.specializeZ (Chudnovsky.j τ) PhiZ)
    (g : Polynomial ℤ) : ¬ ((X - C g) ∣ PhiZ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  rintro ⟨B, hPB⟩
  -- For every `τ : ℍ`, `g(j τ)` equals some orbit value `f p i τ`
  have hprod0 : ∀ τ : ℍ,
      ∏ i : Option (ZMod p), (g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ) - Chudnovsky.f p i τ) = 0 := by
    intro τ
    rw [← Chudnovsky.orbitPoly_eval_eq_prod, hPhi τ, hPB, map_mul, Polynomial.eval_mul]
    have hlin : (Chudnovsky.specializeZ (Chudnovsky.j τ) (X - C g)).eval
        (g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ)) = 0 := by
      rw [Chudnovsky.specializeZ, Polynomial.coe_mapRingHom, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.coe_eval₂RingHom, sub_self]
    rw [hlin, zero_mul]
  -- Helper: `f p (some b) τ * q τ ^ k → 0` for any `k ≥ 1`
  have hf_some_qpow : ∀ (b : ZMod p) (k : ℕ), 1 ≤ k →
      Filter.Tendsto (fun τ : ℍ ↦ Chudnovsky.f p (some b) τ * Chudnovsky.q τ ^ k)
        UpperHalfPlane.atImInfty (nhds 0) := by
    intro b k hk
    have hkey : ∀ τ : ℍ, Chudnovsky.f p (some b) τ * Chudnovsky.q τ ^ k =
        (Chudnovsky.j (Chudnovsky.Acol p (b.val : ℤ) • τ) *
          Chudnovsky.q (Chudnovsky.Acol p (b.val : ℤ) • τ)) *
        (Chudnovsky.zetaM p ^ (-(b.val : ℤ)) * Chudnovsky.wParam p τ ^ (p * k - 1)) := by
      intro τ
      have hz : Chudnovsky.zetaM p ≠ 0 := Chudnovsky.zetaM_ne_zero
      rw [Chudnovsky.f_some, Chudnovsky.q_Acol_smul (m := p), ← Chudnovsky.wParam_pow_m (m := p) τ,
        ← pow_mul]
      have hzz : Chudnovsky.zetaM p ^ (b.val : ℤ) * Chudnovsky.zetaM p ^ (-(b.val : ℤ)) = 1 := by
        rw [← zpow_add₀ hz, add_neg_cancel, zpow_zero]
      have hww : Chudnovsky.wParam p τ * Chudnovsky.wParam p τ ^ (p * k - 1) =
          Chudnovsky.wParam p τ ^ (p * k) := by
        have h1 : 1 ≤ p * k := by nlinarith
        rw [← pow_succ', Nat.sub_add_cancel h1]
      calc Chudnovsky.j (Chudnovsky.Acol p (b.val : ℤ) • τ) * Chudnovsky.wParam p τ ^ (p * k)
          = Chudnovsky.j (Chudnovsky.Acol p (b.val : ℤ) • τ) *
              (Chudnovsky.zetaM p ^ (b.val : ℤ) * Chudnovsky.zetaM p ^ (-(b.val : ℤ))) *
              (Chudnovsky.wParam p τ * Chudnovsky.wParam p τ ^ (p * k - 1)) := by
            rw [hzz, mul_one, hww]
        _ = _ := by ring
    have hA : Filter.Tendsto (fun τ : ℍ ↦ Chudnovsky.j (Chudnovsky.Acol p (b.val : ℤ) • τ) *
        Chudnovsky.q (Chudnovsky.Acol p (b.val : ℤ) • τ)) UpperHalfPlane.atImInfty (nhds 1) :=
      Chudnovsky.jq_comp_tendsto_one (A := Chudnovsky.Acol p (b.val : ℤ)) (by simp [Chudnovsky.val_Acol])
    have hB : Filter.Tendsto (fun τ : ℍ ↦ Chudnovsky.zetaM p ^ (-(b.val : ℤ)) *
        Chudnovsky.wParam p τ ^ (p * k - 1)) UpperHalfPlane.atImInfty (nhds 0) := by
      have hne : p * k - 1 ≠ 0 := by
        have : 2 ≤ p * k := by nlinarith
        omega
      simpa only [zero_pow hne, mul_zero] using
        tendsto_const_nhds.mul (Chudnovsky.wParam_tendsto_zero (m := p) |>.pow (p * k - 1))
    simpa only [mul_zero] using (hA.mul hB).congr (fun τ ↦ (hkey τ).symm)
  -- For each `b : ZMod p`, eventually `g(j τ) ≠ f p (some b) τ`
  have hne_some : ∀ b : ZMod p,
      ∀ᶠ τ in UpperHalfPlane.atImInfty,
        g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ) ≠ Chudnovsky.f p (some b) τ := by
    intro b
    by_cases hg0 : g.natDegree = 0
    · -- `g` is constant, while `f p (some b) τ * q(Acol b • τ) → 1` and `q(Acol b • τ) → 0`
      have hg_const : ∀ τ : ℍ, g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ) = (g.coeff 0 : ℂ) := by
        intro τ; rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, Polynomial.eval₂_C]; simp
      have hlim_g : Filter.Tendsto (fun τ : ℍ ↦ g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ) *
          Chudnovsky.q (Chudnovsky.Acol p (b.val : ℤ) • τ)) UpperHalfPlane.atImInfty (nhds 0) := by
        have hq0 : Filter.Tendsto (fun τ : ℍ ↦ Chudnovsky.q (Chudnovsky.Acol p (b.val : ℤ) • τ))
            UpperHalfPlane.atImInfty (nhds 0) := by
          have : Filter.Tendsto (fun τ : ℍ ↦ Chudnovsky.zetaM p ^ (b.val : ℤ) * Chudnovsky.wParam p τ)
              UpperHalfPlane.atImInfty (nhds 0) := by
            simpa only [mul_zero] using tendsto_const_nhds.mul (Chudnovsky.wParam_tendsto_zero (m := p))
          exact this.congr (fun τ ↦ (Chudnovsky.q_Acol_smul (m := p) (b.val : ℤ) τ).symm)
        simpa only [mul_zero] using (tendsto_const_nhds.mul hq0).congr (fun τ ↦ by rw [hg_const τ])
      have hlim_f : Filter.Tendsto (fun τ : ℍ ↦ Chudnovsky.f p (some b) τ *
          Chudnovsky.q (Chudnovsky.Acol p (b.val : ℤ) • τ)) UpperHalfPlane.atImInfty (nhds 1) :=
        Chudnovsky.jq_comp_tendsto_one (A := Chudnovsky.Acol p (b.val : ℤ)) (by simp [Chudnovsky.val_Acol])
      have hdiff : Filter.Tendsto (fun τ : ℍ ↦
          (g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ) - Chudnovsky.f p (some b) τ) *
            Chudnovsky.q (Chudnovsky.Acol p (b.val : ℤ) • τ))
          UpperHalfPlane.atImInfty (nhds (-1)) := by
        simpa only [zero_sub] using (hlim_g.sub hlim_f).congr (fun τ ↦ by ring)
      filter_upwards [hdiff.eventually_ne (by norm_num : (-1 : ℂ) ≠ 0)] with τ hτ heq
      rw [heq, sub_self, zero_mul] at hτ
      exact hτ rfl
    · -- `g.natDegree ≥ 1`: `g(j τ) * q^d → leadingCoeff ≠ 0`, `f_b τ * q^d → 0`
      have hg_pos : 1 ≤ g.natDegree := Nat.one_le_iff_ne_zero.mpr hg0
      have hg_ne : g ≠ 0 := fun h0 ↦ hg0 (by rw [h0, Polynomial.natDegree_zero])
      have hlc_ne : ((g.leadingCoeff : ℤ) : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)
      have hlim_g := Chudnovsky.eval2_qpow_tendsto g
      have hlim_f := hf_some_qpow b g.natDegree hg_pos
      have hdiff : Filter.Tendsto (fun τ : ℍ ↦
          (g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ) - Chudnovsky.f p (some b) τ) *
            Chudnovsky.q τ ^ g.natDegree)
          UpperHalfPlane.atImInfty (nhds ((g.leadingCoeff : ℤ) : ℂ)) := by
        simpa only [sub_zero] using (hlim_g.sub hlim_f).congr (fun τ ↦ by ring)
      filter_upwards [hdiff.eventually_ne hlc_ne] with τ hτ heq
      rw [heq, sub_self, zero_mul] at hτ
      exact hτ rfl
  -- Hence eventually `g(j τ) = j (AInf p • τ)`
  have hev_eq : ∀ᶠ τ in UpperHalfPlane.atImInfty,
      g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ) = Chudnovsky.j (Chudnovsky.AInf p • τ) := by
    filter_upwards [Filter.eventually_all.mpr hne_some] with τ hall
    have h0 := hprod0 τ
    rw [Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    cases i with
    | none => exact sub_eq_zero.mp hi
    | some b => exact absurd (sub_eq_zero.mp hi) (hall b)
  -- Identity theorem on the open convex upper half-plane `U = {z : ℂ | 0 < z.im}`
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hx' : 0 < x.im := hx
      have hy' : 0 < y.im := hy
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    exact hconv.isPreconnected
  let F1 : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j ⟨z, hz⟩) else 0
  let F2 : ℂ → ℂ := fun z ↦ if hz : 0 < z.im then Chudnovsky.j (Chudnovsky.AInf p • ⟨z, hz⟩) else 0
  have hF1_an : AnalyticOnNhd ℂ F1 U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hj_diff : DifferentiableAt ℂ (fun w : ℂ ↦ if hw : 0 < w.im then Chudnovsky.j ⟨w, hw⟩ else 0) z := by
      have hmd := UpperHalfPlane.mdifferentiableAt_iff.mp (Chudnovsky.mdifferentiable_j ⟨z, hz⟩)
      have hev : (fun w : ℂ ↦ if hw : 0 < w.im then Chudnovsky.j ⟨w, hw⟩ else 0) =ᶠ[nhds z]
          (Chudnovsky.j ∘ UpperHalfPlane.ofComplex) := by
        filter_upwards [hU_open.mem_nhds hz] with w hw
        have hw' : 0 < w.im := hw
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw', dif_pos hw']
      exact hmd.congr_of_eventuallyEq hev
    have hpoly_diff : DifferentiableAt ℂ (fun w : ℂ ↦ g.eval₂ (Int.castRingHom ℂ)
        (if hw : 0 < w.im then Chudnovsky.j ⟨w, hw⟩ else 0)) z := by
      rw [show (fun w : ℂ ↦ g.eval₂ (Int.castRingHom ℂ)
          (if hw : 0 < w.im then Chudnovsky.j ⟨w, hw⟩ else 0)) =
          (fun x : ℂ ↦ (g.map (Int.castRingHom ℂ)).eval x) ∘
            (fun w : ℂ ↦ if hw : 0 < w.im then Chudnovsky.j ⟨w, hw⟩ else 0) from
        funext fun w ↦ by simp [Polynomial.eval_map]]
      exact (Polynomial.differentiableAt _).comp z hj_diff
    have hev2 : F1 =ᶠ[nhds z] (fun w : ℂ ↦ g.eval₂ (Int.castRingHom ℂ)
        (if hw : 0 < w.im then Chudnovsky.j ⟨w, hw⟩ else 0)) := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      have hw' : 0 < w.im := hw
      simp only [F1, dif_pos hw']
    exact (hpoly_diff.congr_of_eventuallyEq hev2).differentiableWithinAt
  have hF2_an : AnalyticOnNhd ℂ F2 U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hmd := UpperHalfPlane.mdifferentiableAt_iff.mp (Chudnovsky.mdifferentiable_f (m := p) none ⟨z, hz⟩)
    have hev : F2 =ᶠ[nhds z] (Chudnovsky.f p none ∘ UpperHalfPlane.ofComplex) := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      have hw' : 0 < w.im := hw
      simp only [F2, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw', dif_pos hw',
        Chudnovsky.f_none]
    exact (hmd.congr_of_eventuallyEq hev).differentiableWithinAt
  -- Extract `R` from `hev_eq`
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev_eq
  obtain ⟨R, hR⟩ := hev_eq
  set R0 : ℝ := max R 0 + 1
  set z0 : ℂ := Complex.I * (R0 : ℂ)
  have hz0_im : z0.im = R0 := by simp [z0]
  have hz0_U : z0 ∈ U := by change 0 < z0.im; rw [hz0_im]; positivity
  have hF_ev : F1 =ᶠ[nhds z0] F2 := by
    have hopen : IsOpen {z : ℂ | max R 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : z0 ∈ {z : ℂ | max R 0 < z.im} := by
      change max R 0 < z0.im; rw [hz0_im]; linarith
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hw_pos : 0 < w.im := lt_of_le_of_lt (le_max_right R 0) hw
    have hw_R : R ≤ w.im := le_of_lt (lt_of_le_of_lt (le_max_left R 0) hw)
    simp only [F1, F2, dif_pos hw_pos]
    exact hR w.im hw_R ⟨w, hw_pos⟩ rfl
  have hall_eq : ∀ τ : ℍ, g.eval₂ (Int.castRingHom ℂ) (Chudnovsky.j τ) =
      Chudnovsky.j (Chudnovsky.AInf p • τ) := by
    intro τ
    have h := hF1_an.eqOn_of_preconnected_of_eventuallyEq hF2_an hU_conn hz0_U hF_ev τ.im_pos
    have hτ : 0 < (τ : ℂ).im := τ.im_pos
    simp only [F1, F2, dif_pos hτ] at h
    simpa only [Subtype.coe_eta] using h
  -- Apply `ModularGroup.S` to get `f p (some 0) τ = f p none τ` for all `τ`
  have hS_eq : ∀ τ : ℍ, Chudnovsky.f p (some 0) τ = Chudnovsky.f p none τ := by
    intro τ
    have h1 := hall_eq (ModularGroup.S • τ)
    rw [Chudnovsky.j_S_smul, hall_eq τ] at h1
    have hAS : Chudnovsky.AInf p • (ModularGroup.S • τ) =
        ModularGroup.S • (Chudnovsky.Acol p 0 • τ) := by
      ext1
      rw [Chudnovsky.coe_AInf_smul, UpperHalfPlane.modular_S_smul,
        UpperHalfPlane.modular_S_smul]
      simp only [Chudnovsky.coe_Acol_smul, Int.cast_zero, add_zero]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
      field_simp [hp0, hτ0]
    rw [hAS, Chudnovsky.j_S_smul] at h1
    simpa [Chudnovsky.f_some, Chudnovsky.f_none] using h1.symm
  -- Compare limits of `· * q τ ^ p` as `Im τ → ∞`: LHS → 0, RHS → 1
  have hlim0 := hf_some_qpow 0 p (by omega)
  have hlim1 : Filter.Tendsto (fun τ : ℍ ↦ Chudnovsky.f p none τ * Chudnovsky.q τ ^ p)
      UpperHalfPlane.atImInfty (nhds 1) := by
    have hqAInf : ∀ τ : ℍ, Chudnovsky.q (Chudnovsky.AInf p • τ) = Chudnovsky.q τ ^ p := fun τ ↦ by
      rw [Chudnovsky.q_AInf_smul (m := p), pow_two, pow_mul, Chudnovsky.wParam_pow_m]
    exact (Chudnovsky.jq_comp_tendsto_one (A := Chudnovsky.AInf p)
      (by simp [Chudnovsky.val_AInf])).congr (fun τ ↦ by rw [hqAInf τ]; rfl)
  have hlim0' : Filter.Tendsto (fun τ : ℍ ↦ Chudnovsky.f p none τ * Chudnovsky.q τ ^ p)
      UpperHalfPlane.atImInfty (nhds 0) :=
    hlim0.congr (fun τ ↦ by rw [hS_eq τ])
  exact absurd (tendsto_nhds_unique hlim0' hlim1) (by norm_num)

/-- §1a (prime-only): The principal `j`-value is algebraic over `ℚ`. -/
lemma isAlgebraic_principal {D : ℤ} (hD : D < 0) (hmod : D % 4 = 0 ∨ D % 4 = 1) :
    IsAlgebraic ℚ (Chudnovsky.j ((principalForm D).root (principalForm_props hD hmod).1)) := by
  classical
  have hpf := principalForm_props hD hmod
  set wH : ℍ := (principalForm D).root hpf.1
  set jw : ℂ := Chudnovsky.j wH
  by_contra hnt
  -- Since `jw` is transcendental over `ℚ`, `φZ : ℤ[T] →+* ℂ` is injective
  let φZ : Polynomial ℤ →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) jw
  have hφZ_inj : Function.Injective φZ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have hQ : Polynomial.aeval jw (P.map (Int.castRingHom ℚ)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
        ext; simp
      rw [hcomp]
      exact hP
    have hP0 : P.map (Int.castRingHom ℚ) = 0 := by
      by_contra hne
      exact hnt ⟨P.map (Int.castRingHom ℚ), hne, hQ⟩
    ext n
    have := congrArg (fun q : Polynomial ℚ ↦ q.coeff n) hP0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
    exact Int.cast_injective (α := ℚ) (by simpa using this)
  -- Embed `K = FractionRing (Polynomial ℤ)` into `ℂ`
  let K := FractionRing (Polynomial ℤ)
  let ι : K →+* ℂ := IsFractionRing.lift hφZ_inj
  let _ : Algebra (Polynomial ℤ) ℂ := φZ.toAlgebra
  let _ : Algebra K ℂ := ι.toAlgebra
  have _ : IsScalarTower (Polynomial ℤ) K ℂ := IsScalarTower.of_algebraMap_eq fun P ↦ by
    change φZ P = ι (algebraMap (Polynomial ℤ) K P)
    exact (IsFractionRing.lift_algebraMap hφZ_inj P).symm
  -- Every `y ∈ JSet D` is integral over `K` via `prime_chain_exists`
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD.ne
  have hy_int_of_chain : ∀ {α γ : ℂ}, IsIntegral K α →
      PrimeChain D D.natAbs α γ → IsIntegral K γ := by
    intro α γ hα hc
    induction hc with
    | refl _ => exact hα
    | @step α β γ q _ _ _ hlink _ ih =>
      apply ih
      obtain ⟨PhiZ, hPhi, heval⟩ := hlink
      obtain ⟨hmonic, _⟩ := Chudnovsky.PhiZ_monic_and_natDegree hPhi
      let L := IntermediateField.adjoin K ({α} : Set ℂ)
      have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hα
      let αL : L := ⟨α, IntermediateField.subset_adjoin K {α} (Set.mem_singleton α)⟩
      let ψL : Polynomial ℤ →+* L := Polynomial.eval₂RingHom (Int.castRingHom L) αL
      have hβ_L : IsIntegral L β := by
        refine ⟨PhiZ.map ψL, hmonic.map ψL, ?_⟩
        have hmap : (PhiZ.map ψL).map (algebraMap L ℂ) = Chudnovsky.specializeZ α PhiZ := by
          rw [Chudnovsky.specializeZ, Polynomial.coe_mapRingHom, Polynomial.map_map]
          congr 1; ext <;> simp [ψL, αL]
        rw [← Polynomial.eval_map, hmap]
        exact heval
      exact isIntegral_trans (R := K) (A := L) (B := ℂ) (x := β) hβ_L
  have hjw_K : IsIntegral K jw := by
    have : algebraMap (Polynomial ℤ) ℂ Polynomial.X = jw := by
      change φZ Polynomial.X = jw; simp [φZ]
    rw [← this]
    exact isIntegral_algebraMap.tower_top
  have hJ_K : ∀ y ∈ JSet D, IsIntegral K y := fun y hy ↦
    hy_int_of_chain hjw_K (prime_chain_exists hD hmod hD_pos dvd_rfl hy)
  -- `AS = Algebra.adjoin K S` is finite-dimensional over `K`
  set S : Finset ℂ := (finite_reduced_forms D hD).toFinset
  let AS : Subalgebra K ℂ := Algebra.adjoin K (S : Set ℂ)
  have hAS_fin : FiniteDimensional K AS :=
    Module.Finite.iff_fg.mpr (fg_adjoin_of_finite S.finite_toSet fun y hy ↦
      hJ_K y ((finite_reduced_forms D hD).mem_toFinset.mp hy))
  -- Choose a prime `p > max (finrank K AS) D.natAbs` that splits in `𝒪_D`
  set d : ℕ := Module.finrank K AS
  set N : ℕ := max d D.natAbs + 1
  set e : ℤ := if D % 2 = 0 then 0 else 1
  set c : ℤ := (e ^ 2 - D) / 4
  have hc_pos : 0 < c := by
    simp only [c, e]; split_ifs with h2 <;> (norm_num; omega)
  have h4c : 4 * c = e ^ 2 - D := by
    simp only [c, e]; split_ifs with h2 <;> (norm_num; omega)
  set fac : ℤ := (N.factorial : ℤ)
  have hfac_pos : 0 < fac := Int.natCast_pos.mpr (Nat.factorial_pos N)
  set QZ : ℤ := c * fac ^ 2 + e * fac + 1
  have hQZ_gt1 : 1 < QZ := by
    have he0 : 0 ≤ e := by simp only [e]; split_ifs <;> norm_num
    have h1 : 1 ≤ fac := by omega
    have h2 : 1 ≤ c * fac ^ 2 := by nlinarith
    have h3 : 0 ≤ e * fac := by nlinarith
    linarith
  set Q : ℕ := QZ.toNat
  have hQ_eq : (Q : ℤ) = QZ := Int.toNat_of_nonneg (by omega)
  have hQ_gt1 : 1 < Q := by omega
  set p : ℕ := Q.minFac
  have hp : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hpQ : p ∣ Q := Nat.minFac_dvd Q
  have hp_gt : max d D.natAbs < p := by
    by_contra hle
    push Not at hle
    have hp_le_N : p ≤ N := by omega
    have hp_fac : p ∣ N.factorial := Nat.dvd_factorial hp.out.pos hp_le_N
    have hp_facZ : (p : ℤ) ∣ fac := Int.natCast_dvd_natCast.mpr hp_fac
    have hp_QZ : (p : ℤ) ∣ QZ := by rw [← hQ_eq]; exact Int.natCast_dvd_natCast.mpr hpQ
    have hp_1 : (p : ℤ) ∣ 1 := by
      have : (1 : ℤ) = QZ - (c * fac + e) * fac := by simp only [QZ]; ring
      rw [this]
      exact dvd_sub hp_QZ (dvd_mul_of_dvd_right hp_facZ _)
    exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp hp_1)
  have hp_gt_d : d < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_gt_D : D.natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  -- Build the primitive form `fp = [p, 2*c*fac + e, c * (Q / p)]` of discriminant `D`
  set k : ℤ := c * fac
  set B : ℤ := 2 * k + e
  set Cf : ℤ := c * ((Q / p : ℕ) : ℤ)
  let fp : QForm := ⟨(p : ℤ), B, Cf⟩
  have hfp_disc : fp.disc = D := by
    have hpC : (p : ℤ) * Cf = c * QZ := by
      have hQp : (p : ℤ) * ((Q / p : ℕ) : ℤ) = (Q : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hpQ
      calc (p : ℤ) * Cf = c * ((p : ℤ) * ((Q / p : ℕ) : ℤ)) := by simp only [Cf]; ring
        _ = c * QZ := by rw [hQp, hQ_eq]
    simp only [fp, QForm.disc, B, k]
    have : 4 * (p : ℤ) * Cf = 4 * c * QZ := by linarith [hpC]
    rw [this]
    simp only [QZ]
    linear_combination -h4c
  have hfp_pos : fp.PosDef := ⟨Int.natCast_pos.mpr hp.out.pos, by rw [hfp_disc]; exact hD⟩
  have hfp_prim : fp.IsPrim := by
    simp only [QForm.IsPrim, fp]
    set g := Int.gcd (p : ℤ) (Int.gcd B Cf)
    have hgp : g ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (p : ℤ) _)
    rcases hp.out.eq_one_or_self_of_dvd g hgp with h1 | hpeq
    · exact h1
    · exfalso
      have hgB : (g : ℤ) ∣ B := dvd_trans (Int.gcd_dvd_right (p : ℤ) _) (Int.gcd_dvd_left B Cf)
      have hpB : (p : ℤ) ∣ B := by rwa [hpeq] at hgB
      have hpD : (p : ℤ) ∣ D := by
        rw [← hfp_disc, QForm.disc]
        exact dvd_sub (dvd_pow hpB two_ne_zero)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl 4) Cf)
      have hpD_nat : p ∣ D.natAbs := Int.natCast_dvd.mp hpD
      have hle := Nat.le_of_dvd hD_pos hpD_nat
      omega
  set y : ℂ := Chudnovsky.j (fp.root hfp_pos)
  have hy_J : y ∈ JSet D := ⟨fp, hfp_pos, hfp_prim, hfp_disc, rfl⟩
  have hy_AS : y ∈ AS :=
    Algebra.subset_adjoin ((finite_reduced_forms D hD).mem_toFinset.mpr hy_J)
  -- `y` is a root of `specializeZ jw PhiZ`
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨PhiZ, hPhi⟩ := Chudnovsky.exists_PhiZ_closed (m := p)
  have hPhi_y : (Chudnovsky.specializeZ jw PhiZ).eval y = 0 := by
    let f1 : QForm := ⟨1, B, (p : ℤ) * Cf⟩
    have hf1_disc : f1.disc = D := by
      simp only [f1, QForm.disc]; have : fp.disc = D := hfp_disc; simp only [fp, QForm.disc] at this; linarith
    have hf1_pos : f1.PosDef := ⟨by norm_num, by rw [hf1_disc]; exact hD⟩
    obtain ⟨hpf_act, _, hpf_disc, hpf_j⟩ :=
      form_act_props hpf.1 hpf.2.1 (p := 1) (q := k + e) (r := 0) (s := 1) (by ring)
    have hact_eq : (principalForm D).act 1 (k + e) 0 1 = f1 := by
      have ha : ((principalForm D).act 1 (k + e) 0 1).a = 1 := by simp [principalForm, QForm.act, QForm.eval]
      have hb : ((principalForm D).act 1 (k + e) 0 1).b = B := by
        simp only [principalForm, QForm.act, B]
        change 2 * 1 * 1 * (k + e) + (-e) * (1 * 1 + (k + e) * 0) + 2 * ((e ^ 2 - D) / 4) * 0 * 1 = 2 * k + e
        ring
      have hc : ((principalForm D).act 1 (k + e) 0 1).c = (p : ℤ) * Cf := by
        have h1 : ((principalForm D).act 1 (k + e) 0 1).disc = f1.disc := by
          rw [hpf_disc, hpf.2.2, hf1_disc]
        simp only [QForm.disc, ha, hb, f1] at h1; linarith
      exact QForm.ext ha hb hc
    have hj_f1 : Chudnovsky.j (f1.root hf1_pos) = jw := by
      have hroot_eq : f1.root hf1_pos = ((principalForm D).act 1 (k + e) 0 1).root hpf_act := by
        ext1; simp only [QForm.root, UpperHalfPlane.coe_mk, hact_eq]
      rw [hroot_eq, hpf_j]
    have hroot_rel : fp.root hfp_pos = Chudnovsky.Acol p 0 • (f1.root hf1_pos) := by
      ext1
      rw [Chudnovsky.coe_Acol_smul]
      simp only [QForm.root, UpperHalfPlane.coe_mk, fp, f1, hfp_disc, hf1_disc, Int.cast_zero, add_zero]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      push_cast; field_simp [hp0]
    rw [← hj_f1, ← hPhi (f1.root hf1_pos), Chudnovsky.orbitPoly_eval_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (some (0 : ZMod p))) ?_
    simp only [Chudnovsky.f_some, ZMod.val_zero, Nat.cast_zero, ← hroot_rel, y, sub_self]
  -- Apply `minpoly.isIntegrallyClosed_eq_field_fractions'` to `A = minpoly (Polynomial ℤ) y`
  have hPhi_monic : PhiZ.Monic := (Chudnovsky.PhiZ_monic_and_natDegree hPhi).1
  have hPhi_aeval : Polynomial.aeval y PhiZ = 0 := by
    have hmap : PhiZ.map (algebraMap (Polynomial ℤ) ℂ) = Chudnovsky.specializeZ jw PhiZ := rfl
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
    exact hPhi_y
  have hy_int : IsIntegral (Polynomial ℤ) y := ⟨PhiZ, hPhi_monic, hPhi_aeval⟩
  set A : Polynomial (Polynomial ℤ) := minpoly (Polynomial ℤ) y
  have hA_monic : A.Monic := minpoly.monic hy_int
  have hA_irred : Irreducible A := minpoly.irreducible hy_int
  have htf : Module.IsTorsionFree (Polynomial ℤ) ℂ :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r x} h ↦ by
      rw [Algebra.smul_def] at h
      rcases mul_eq_zero.mp h with hr | hx
      · have h0 : φZ r = 0 := hr
        exact Or.inl (hφZ_inj (by simpa using h0))
      · exact Or.inr hx
  have hA_dvd : A ∣ PhiZ := minpoly.isIntegrallyClosed_dvd hy_int hPhi_aeval
  have hA_deg_eq : A.natDegree = (minpoly K y).natDegree := by
    have hmk := minpoly.isIntegrallyClosed_eq_field_fractions' (R := Polynomial ℤ) (K := K) hy_int
    rw [hmk, hA_monic.natDegree_map]
  have hA_deg_le : A.natDegree ≤ d := by
    rw [hA_deg_eq]
    have hy_K : IsIntegral K y := hy_int.tower_top
    set hpb := Algebra.adjoin.powerBasis' hy_K
    have hle1 : (minpoly K y).natDegree = Module.finrank K (Algebra.adjoin K ({y} : Set ℂ)) := by
      rw [hpb.finrank]; exact (Algebra.adjoin.powerBasis'_dim hy_K).symm
    have hsub : (Algebra.adjoin K ({y} : Set ℂ)).toSubmodule ≤ AS.toSubmodule :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy_AS)
    rw [hle1]
    exact Submodule.finrank_mono hsub
  have hA_deg_lt : A.natDegree < p := lt_of_le_of_lt hA_deg_le hp_gt_d
  have hA_deg_pos : 1 ≤ A.natDegree := by
    by_contra h0
    have hdeg0 : A.natDegree = 0 := by omega
    have hA1 : A = 1 := Polynomial.eq_one_of_monic_natDegree_zero hA_monic hdeg0
    exact hA_irred.not_isUnit (by rw [hA1]; exact isUnit_one)
  -- Reduce `PhiZ = A * B` modulo `p` and apply `kronecker_congruence`
  obtain ⟨B, hAB⟩ := hA_dvd
  set φm : Polynomial ℤ →+* Polynomial (ZMod p) := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have hmod_eq : (X - C (X ^ p)) * (X ^ p - C X) = A.map φm * B.map φm := by
    rw [← Chudnovsky.kronecker_congruence hPhi, hAB, Polynomial.map_mul]
  have hA_m_deg : (A.map φm).natDegree = A.natDegree := hA_monic.natDegree_map φm
  have hirr : Irreducible (X ^ p - C X : Polynomial (Polynomial (ZMod p))) :=
    irreducible_X_pow_sub_C_X
  have hprime : Prime (X ^ p - C X : Polynomial (Polynomial (ZMod p))) := hirr.prime
  have hdvd_prod : (X ^ p - C X : Polynomial (Polynomial (ZMod p))) ∣ A.map φm * B.map φm :=
    ⟨X - C (X ^ p), by rw [← hmod_eq, mul_comm]⟩
  rcases hprime.dvd_or_dvd hdvd_prod with hdvdA | hdvdB
  · have hle := Polynomial.natDegree_le_of_dvd hdvdA (hA_monic.map φm).ne_zero
    have hdeg_p : (X ^ p - C X : Polynomial (Polynomial (ZMod p))).natDegree = p := by
      have hlt : (C (X : Polynomial (ZMod p))).natDegree <
          (X ^ p : Polynomial (Polynomial (ZMod p))).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hp.out.pos
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [hdeg_p, hA_m_deg] at hle
    omega
  · obtain ⟨C', hBC'⟩ := hdvdB
    have hlin : X - C (X ^ p) = A.map φm * C' := by
      have h1 : (X - C (X ^ p)) * (X ^ p - C X) = (A.map φm * C') * (X ^ p - C X) := by
        rw [hmod_eq, hBC']; ring
      exact mul_right_cancel₀ hirr.ne_zero h1
    have hA_deg_le1 : A.natDegree ≤ 1 := by
      have hle := Polynomial.natDegree_le_of_dvd ⟨C', hlin⟩ (Polynomial.monic_X_sub_C _).ne_zero
      rw [Polynomial.natDegree_X_sub_C, hA_m_deg] at hle
      exact hle
    have hA_deg1 : A.natDegree = 1 := by omega
    have hA_lin : A = X - C (-A.coeff 0) := by
      apply Polynomial.ext
      intro n
      rcases n with _ | _ | n
      · simp
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero]
        have h1 : A.coeff 1 = 1 := by
          have := hA_monic.leadingCoeff
          rwa [Polynomial.leadingCoeff, hA_deg1] at this
        change A.coeff 1 = Polynomial.X.coeff 1
        rw [Polynomial.coeff_X_one, h1]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < n + 2)]
        simp [Polynomial.coeff_X]
    exact not_linear_factor_PhiZ hPhi (-A.coeff 0) ⟨B, by rw [← hA_lin]; exact hAB⟩

/-- §1b: Algebraicity propagates along any `PrimeChain`. -/
lemma isAlgebraic_of_primeChain {D : ℤ} {M : ℕ} {α γ : ℂ}
    (hα : IsAlgebraic ℚ α) (hc : PrimeChain D M α γ) : IsAlgebraic ℚ γ := by
  induction hc with
  | refl _ => exact hα
  | @step α β γ p _ _ _ hlink _ ih =>
    apply ih
    obtain ⟨PhiZ, hPhi, heval⟩ := hlink
    obtain ⟨hmonic, _⟩ := Chudnovsky.PhiZ_monic_and_natDegree hPhi
    let K := IntermediateField.adjoin ℚ ({α} : Set ℂ)
    have : FiniteDimensional ℚ K :=
      IntermediateField.adjoin.finiteDimensional hα.isIntegral
    let αK : K := ⟨α, IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)⟩
    let φK : Polynomial ℤ →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) αK
    let PK : Polynomial K := PhiZ.map φK
    have hPK_monic : PK.Monic := hmonic.map φK
    have hPK_eval : Polynomial.aeval β PK = 0 := by
      have hmap : PK.map (algebraMap K ℂ) = Chudnovsky.specializeZ α PhiZ := by
        rw [Chudnovsky.specializeZ, Polynomial.coe_mapRingHom, Polynomial.map_map]
        congr 1
        ext
        · simp [φK]
        · simp [φK, αK]
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap]
      exact heval
    have hβ_int : IsIntegral K β := ⟨PK, hPK_monic, hPK_eval⟩
    exact (isIntegral_trans (R := ℚ) (A := K) (B := ℂ) (x := β) hβ_int).isAlgebraic

/-- Helper: every element of `Subring.closure {(M : ℂ)⁻¹}` has the form `(a : ℂ) / (M : ℂ)^k`. -/
lemma mem_closure_inv_nat {M : ℕ} (hM : 0 < M) {x : ℂ}
    (hx : x ∈ Subring.closure ({((M : ℂ)⁻¹)} : Set ℂ)) :
    ∃ (a : ℤ) (k : ℕ), x = (a : ℂ) / (M : ℂ) ^ k := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine Subring.closure_induction (p := fun y _ ↦ ∃ (a : ℤ) (k : ℕ), y = (a : ℂ) / (M : ℂ) ^ k)
    ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ rfl
    exact ⟨1, 1, by simp⟩
  · exact ⟨0, 0, by simp⟩
  · exact ⟨1, 0, by simp⟩
  · rintro _ _ _ _ ⟨a1, k1, rfl⟩ ⟨a2, k2, rfl⟩
    refine ⟨a1 * (M : ℤ) ^ k2 + a2 * (M : ℤ) ^ k1, k1 + k2, ?_⟩
    push_cast
    rw [pow_add]
    field_simp [pow_ne_zero k1 hM0, pow_ne_zero k2 hM0]
  · rintro _ _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by push_cast; ring⟩
  · rintro _ _ _ _ ⟨a1, k1, rfl⟩ ⟨a2, k2, rfl⟩
    refine ⟨a1 * a2, k1 + k2, ?_⟩
    push_cast; rw [pow_add]; ring

/-- Denominator of a rational polynomial: a positive `d : ℕ` such that every coefficient times `d` is an integer. -/
lemma exists_poly_den (P : Polynomial ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, ∃ a : ℤ, (P.coeff i : ℂ) = (a : ℂ) / (d : ℂ) := by
  set d : ℕ := ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ (P.coeff i).pos
  refine ⟨d, hd_pos, fun i ↦ ?_⟩
  by_cases hi : i < P.natDegree + 1
  · have hdvd : (P.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(P.coeff i).num * (m : ℤ), ?_⟩
    have hrat : (P.coeff i : ℂ) = ((P.coeff i).num : ℂ) / ((P.coeff i).den : ℂ) := by
      conv_lhs => rw [← Rat.num_div_den (P.coeff i)]
      push_cast; rfl
    rw [hrat, hm]
    have hden0 : ((P.coeff i).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff i).pos.ne'
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 ↦ by rw [h0, mul_zero] at hm; exact hd_pos.ne' hm)
    push_cast
    field_simp [hden0, hm0]
  · refine ⟨0, ?_⟩
    have h0 : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]

/-- §2b: There exists `M > 0` (divisible by `|D|`) such that `PrimeLinked p α β` with `p ∤ M`
preserves vanishing of `f = minpoly ℚ (j w)` on `JSet D`. -/
lemma minpoly_transport_prime {D : ℤ} (hD : D < 0) (hmod : D % 4 = 0 ∨ D % 4 = 1) :
    let hpf := principalForm_props hD hmod
    let jw := Chudnovsky.j ((principalForm D).root hpf.1)
    let f := minpoly ℚ jw
    ∃ M : ℕ, 0 < M ∧ D.natAbs ∣ M ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ M →
        ∀ α ∈ JSet D, ∀ β ∈ JSet D, PrimeLinked p α β →
          Polynomial.aeval α f = 0 → Polynomial.aeval β f = 0 := by
  classical
  intro hpf jw f
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD.ne
  have halg_w : IsAlgebraic ℚ jw := isAlgebraic_principal hD hmod
  -- Every `y ∈ JSet D` is algebraic over `ℚ`
  have halg_J : ∀ y ∈ JSet D, IsAlgebraic ℚ y := fun y hy ↦
    isAlgebraic_of_primeChain halg_w (prime_chain_exists hD hmod hD_pos dvd_rfl hy)
  -- Build the finite generator set `T = S ∪ { (aeval y f)⁻¹ | y ∈ S, aeval y f ≠ 0 }`
  set S : Finset ℂ := (finite_reduced_forms D hD).toFinset
  let invVal : ℂ → ℂ := fun y ↦ if Polynomial.aeval y f = 0 then 0 else (Polynomial.aeval y f)⁻¹
  set T : Finset ℂ := S ∪ S.image invVal
  have halg_T : ∀ x ∈ T, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxI
    · exact halg_J x ((finite_reduced_forms D hD).mem_toFinset.mp hxS)
    · obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hxI
      simp only [invVal]
      split_ifs with h0
      · exact isAlgebraic_zero
      · have hy_alg : IsAlgebraic ℚ y := halg_J y ((finite_reduced_forms D hD).mem_toFinset.mp hyS)
        let Ky := IntermediateField.adjoin ℚ ({y} : Set ℂ)
        have : FiniteDimensional ℚ Ky := IntermediateField.adjoin.finiteDimensional hy_alg.isIntegral
        have hmem_eval : Polynomial.aeval y f ∈ Ky := by
          have hyK : y ∈ Ky := IntermediateField.subset_adjoin ℚ {y} (Set.mem_singleton y)
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          refine sum_mem fun i _ ↦ ?_
          exact mul_mem (Ky.algebraMap_mem _) (pow_mem hyK i)
        have hmem_inv : (Polynomial.aeval y f)⁻¹ ∈ Ky := inv_mem hmem_eval
        exact (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨(Polynomial.aeval y f)⁻¹, hmem_inv⟩ : Ky)).algebraMap.isAlgebraic
  -- Choose `M0 > 0` divisible by `|D|`, the denominator of `f`, and the denominator of `minpoly ℚ x` for all `x ∈ T`
  obtain ⟨df, hdf_pos, hdf⟩ := exists_poly_den f
  have hden_T : ∀ x : ℂ, ∃ d : ℕ, 0 < d ∧
      ∀ i : ℕ, ∃ a : ℤ, ((minpoly ℚ x).coeff i : ℂ) = (a : ℂ) / (d : ℂ) :=
    fun x ↦ exists_poly_den (minpoly ℚ x)
  choose dT hdT_pos hdT using hden_T
  set M0 : ℕ := D.natAbs * df * ∏ x ∈ T, dT x
  have hM0_pos : 0 < M0 := mul_pos (mul_pos hD_pos hdf_pos) (Finset.prod_pos fun x _ ↦ hdT_pos x)
  have hDM0 : D.natAbs ∣ M0 := by
    simp only [M0, mul_assoc]; exact dvd_mul_right _ _
  have hdf_M0 : df ∣ M0 := by
    simp only [M0]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hdT_M0 : ∀ x ∈ T, dT x ∣ M0 := fun x hx ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem dT hx) _
  -- Build `A0 = ℤ[1/M0] ⊆ ℂ` and `R = A0[T] ⊆ ℂ`
  let A0 : Subring ℂ := Subring.closure ({((M0 : ℂ)⁻¹)} : Set ℂ)
  have hdiv_mem_A0 : ∀ {d : ℕ}, 0 < d → d ∣ M0 → ∀ (a : ℤ), ((a : ℂ) / (d : ℂ)) ∈ A0 := by
    intro d hd hdvd a
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 ↦ by rw [h0, mul_zero] at hm; exact hM0_pos.ne' hm)
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have heq : (a : ℂ) / (d : ℂ) = ((a * (m : ℤ) : ℤ) : ℂ) * ((M0 : ℂ)⁻¹) := by
      rw [hm]; push_cast; field_simp [hd0, hm0]
    rw [heq]
    exact mul_mem (intCast_mem A0 _) (Subring.subset_closure (Set.mem_singleton _))
  let R : Subring ℂ := Subring.closure ((A0 : Set ℂ) ∪ (T : Set ℂ))
  have hA0_le_R : A0 ≤ R := Subring.closure_le.mpr fun x hx ↦
    Subring.subset_closure (Or.inl (Subring.subset_closure hx))
  -- Every element of `R` is integral over `A0`
  have hR_int : ∀ x ∈ R, IsIntegral A0 x := by
    have hT_int : ∀ x ∈ T, IsIntegral A0 x := by
      intro x hx
      have hx_int : IsIntegral ℚ x := (halg_T x hx).isIntegral
      set g := minpoly ℚ x
      have hg_monic : g.Monic := minpoly.monic hx_int
      have hg_coeff : ∀ i, ((g.coeff i : ℚ) : ℂ) ∈ A0 := fun i ↦ by
        obtain ⟨a, ha⟩ := hdT x i
        rw [ha]; exact hdiv_mem_A0 (hdT_pos x) (hdT_M0 x hx) a
      -- Lift `g` to a monic polynomial `gA : Polynomial A0`
      let gA : Polynomial A0 := ∑ i ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (⟨((g.coeff i : ℚ) : ℂ), hg_coeff i⟩ : A0) * Polynomial.X ^ i
      have hgA_map : gA.map (algebraMap A0 ℂ) = g.map (algebraMap ℚ ℂ) := by
        ext i
        simp only [gA, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Polynomial.coeff_map]
        split_ifs with hi
        · rfl
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      refine ⟨gA, ?_, ?_⟩
      · have hmon : (gA.map (algebraMap A0 ℂ)).Monic := by
          rw [hgA_map]; exact hg_monic.map _
        exact Polynomial.monic_of_injective Subtype.val_injective hmon
      · rw [← Polynomial.eval_map, hgA_map, Polynomial.eval_map]
        exact minpoly.aeval ℚ x
    have hle : R ≤ (integralClosure A0 ℂ).toSubring := by
      refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
      · intro x hx
        exact isIntegral_algebraMap (x := (⟨x, hx⟩ : A0))
      · intro x hx
        exact hT_int x hx
    intro x hx
    exact hle hx
  refine ⟨M0, hM0_pos, hDM0, ?_⟩
  intro p hp hpM α hα β hβ hlink hα0
  -- `(p : R)` is not a unit in `R`
  have hp_not_unit : ¬ IsUnit ((p : ℕ) : R) := by
    rintro ⟨u, hu⟩
    have hinv_mem : ((p : ℂ)⁻¹) ∈ R := by
      have hu_val : ((p : ℂ) * ((↑u⁻¹ : R) : ℂ)) = 1 := by
        have h1 : ((u : R) * (↑u⁻¹ : R)) = 1 := u.mul_inv
        have h2 := congrArg Subtype.val h1
        rw [hu] at h2
        simpa using h2
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have heq : (p : ℂ)⁻¹ = ((↑u⁻¹ : R) : ℂ) := by
        apply mul_left_cancel₀ hp0; rw [mul_inv_cancel₀ hp0, hu_val]
      rw [heq]; exact (↑u⁻¹ : R).2
    obtain ⟨P, hP_monic, hP_eval⟩ := hR_int _ hinv_mem
    -- Clear denominators of `P` in `A0 = ℤ[1/M0]`
    have hcoeff : ∀ i : ℕ, ∃ (a : ℤ) (k : ℕ), ((P.coeff i : A0) : ℂ) = (a : ℂ) / (M0 : ℂ) ^ k :=
      fun i ↦ mem_closure_inv_nat hM0_pos (P.coeff i).2
    choose ac kc hkc using hcoeff
    set n := P.natDegree
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hn0
      rw [hP1, Polynomial.eval₂_one] at hP_eval
      exact one_ne_zero hP_eval
    set K : ℕ := (Finset.range n).sup kc
    have hM0C : (M0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0_pos.ne'
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    -- Multiply `P((p : ℂ)⁻¹) = 0` by `M0^K * p^n`
    have hsum_eq : ((M0 : ℤ) ^ K : ℂ) +
        ∑ i ∈ Finset.range n, ((ac i * (M0 : ℤ) ^ (K - kc i) * (p : ℤ) ^ (n - i) : ℤ) : ℂ) = 0 := by
      have h0 : Polynomial.eval₂ (algebraMap A0 ℂ) ((p : ℂ)⁻¹) P * ((M0 : ℂ) ^ K * (p : ℂ) ^ n) = 0 := by
        rw [hP_eval, zero_mul]
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        add_mul, Finset.sum_mul] at h0
      have hlead : (algebraMap A0 ℂ) (P.coeff n) * ((p : ℂ)⁻¹) ^ n * ((M0 : ℂ) ^ K * (p : ℂ) ^ n) =
          ((M0 : ℤ) ^ K : ℂ) := by
        have hPn : P.coeff n = 1 := hP_monic.leadingCoeff
        rw [hPn, map_one, one_mul, inv_pow]
        push_cast; field_simp [pow_ne_zero n hpC]
      rw [hlead, add_comm] at h0
      rw [← h0]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hkc_le : kc i ≤ K := Finset.le_sup hi
      symm
      change ((P.coeff i : A0) : ℂ) * ((p : ℂ)⁻¹) ^ i * ((M0 : ℂ) ^ K * (p : ℂ) ^ n) = _
      rw [hkc i, inv_pow]
      have hMK : (M0 : ℂ) ^ K = (M0 : ℂ) ^ (kc i) * (M0 : ℂ) ^ (K - kc i) := by
        rw [← pow_add, Nat.add_sub_cancel' hkc_le]
      have hpn : (p : ℂ) ^ n = (p : ℂ) ^ i * (p : ℂ) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_lt.le]
      rw [hMK, hpn]
      push_cast
      field_simp [pow_ne_zero (kc i) hM0C, pow_ne_zero i hpC]
    have hZ : (M0 : ℤ) ^ K +
        ∑ i ∈ Finset.range n, ac i * (M0 : ℤ) ^ (K - kc i) * (p : ℤ) ^ (n - i) = 0 := by
      exact Int.cast_injective (α := ℂ) (by simpa [Int.cast_sum] using hsum_eq)
    have hp_dvd_sum : (p : ℤ) ∣ ∑ i ∈ Finset.range n, ac i * (M0 : ℤ) ^ (K - kc i) * (p : ℤ) ^ (n - i) := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
    have hp_dvd_MK : (p : ℤ) ∣ (M0 : ℤ) ^ K := by
      have : (M0 : ℤ) ^ K = -(∑ i ∈ Finset.range n, ac i * (M0 : ℤ) ^ (K - kc i) * (p : ℤ) ^ (n - i)) := by
        linarith
      rw [this]; exact dvd_neg.mpr hp_dvd_sum
    have hp_dvd_MK_nat : p ∣ M0 ^ K := by
      have : ((p : ℤ) ∣ ((M0 ^ K : ℕ) : ℤ)) := by simpa using hp_dvd_MK
      exact Int.natCast_dvd_natCast.mp this
    exact hpM (hp.out.dvd_of_dvd_pow hp_dvd_MK_nat)
  -- Take a maximal ideal `𝔪` of `R` containing `(p : R)`
  have hne_top : Ideal.span ({((p : ℕ) : R)} : Set R) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨u, hu⟩
    exact hp_not_unit (isUnit_iff_exists_inv.mpr ⟨u, hu.symm⟩)
  obtain ⟨𝔪, h𝔪_max, h𝔪_le⟩ := Ideal.exists_le_maximal _ hne_top
  have : 𝔪.IsMaximal := h𝔪_max
  let k := R ⧸ 𝔪
  let qm : R →+* k := Ideal.Quotient.mk 𝔪
  have hp_zero : ((p : ℕ) : k) = 0 := by
    have hp_mem : ((p : ℕ) : R) ∈ 𝔪 := h𝔪_le (Ideal.subset_span (Set.mem_singleton _))
    rw [show ((p : ℕ) : k) = qm ((p : ℕ) : R) from map_natCast qm p]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp_mem
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp_zero
  -- Lift `α, β` to `R`
  have hα_R : α ∈ R := Subring.subset_closure (Or.inr (Finset.mem_union_left _ ((finite_reduced_forms D hD).mem_toFinset.mpr hα)))
  have hβ_R : β ∈ R := Subring.subset_closure (Or.inr (Finset.mem_union_left _ ((finite_reduced_forms D hD).mem_toFinset.mpr hβ)))
  let αR : R := ⟨α, hα_R⟩
  let βR : R := ⟨β, hβ_R⟩
  -- Use `hlink` + `kronecker_congruence` to get `qm βR = (qm αR)^p ∨ (qm βR)^p = qm αR`
  obtain ⟨PhiZ, hPhi, hPhi_eval⟩ := hlink
  have hFrob_rel : qm βR = (qm αR) ^ p ∨ (qm βR) ^ p = qm αR := by
    let evR : Polynomial (Polynomial ℤ) →+* R :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom R) αR) βR
    have hevR0 : evR PhiZ = 0 := by
      apply Subtype.ext
      change ((evR PhiZ : R) : ℂ) = 0
      have hcomm : (R.subtype.comp evR) PhiZ = (Chudnovsky.specializeZ α PhiZ).eval β := by
        rw [Chudnovsky.specializeZ, Polynomial.coe_mapRingHom, Polynomial.eval_map]
        have : R.subtype.comp evR =
            Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom ℂ) α) β := by
          apply Polynomial.ringHom_ext'
          · apply Polynomial.ringHom_ext'
            · ext; simp [evR]
            · simp [evR, αR]
          · simp [evR, βR]
        rw [this]; rfl
      simpa [RingHom.comp_apply] using hcomm.trans hPhi_eval
    let evk : Polynomial (Polynomial (ZMod p)) →+* k :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (ZMod.castHom dvd_rfl k) (qm αR)) (qm βR)
    have hfact : qm.comp evR = evk.comp (Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))) := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext; simp [evR, evk]
        · simp [evR, evk]
      · simp [evR, evk]
    have h0k : evk (PhiZ.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))) = 0 := by
      have := congrArg qm hevR0
      rw [map_zero] at this
      have h1 := RingHom.congr_fun hfact PhiZ
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at h1
      rw [← h1, this]
    rw [Chudnovsky.kronecker_congruence hPhi] at h0k
    simp only [evk, map_mul, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h0k
    rcases mul_eq_zero.mp h0k with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  -- Lift `f` to `fR : Polynomial R` with coefficients in `A0 ⊆ R`
  have hf_coeff_A0 : ∀ i, ((f.coeff i : ℚ) : ℂ) ∈ A0 := fun i ↦ by
    obtain ⟨a, ha⟩ := hdf i
    rw [ha]; exact hdiv_mem_A0 hdf_pos hdf_M0 a
  let fR : Polynomial R := ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (⟨((f.coeff i : ℚ) : ℂ), hA0_le_R (hf_coeff_A0 i)⟩ : R) * Polynomial.X ^ i
  have hfR_val : ∀ (x : R), ((fR.eval x : R) : ℂ) = Polynomial.aeval (x : ℂ) f := by
    intro x
    simp only [fR, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, AddSubmonoidClass.coe_finsetSum,
      Subring.coe_mul, SubmonoidClass.coe_pow]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rfl
  -- Every `a ∈ A0` maps under `qm` to an element fixed by Frobenius `y ↦ y^p`
  have hA0_frob : ∀ (a : R), (a : ℂ) ∈ A0 → (qm a) ^ p = qm a := by
    intro a ha
    obtain ⟨z, m, hz⟩ := mem_closure_inv_nat hM0_pos ha
    have hM0_pow : (qm a) * ((M0 : k) ^ m) = (z : k) := by
      have h1 : (a : ℂ) * ((M0 : ℂ) ^ m) = (z : ℂ) := by
        rw [hz, div_mul_cancel₀ _ (pow_ne_zero m (Nat.cast_ne_zero.mpr hM0_pos.ne'))]
      have h2 : a * ((M0 : R) ^ m) = (z : R) := Subtype.ext (by simpa using h1)
      have h3 := congrArg qm h2
      simpa [map_mul, map_pow, map_natCast, map_intCast] using h3
    have hM0_ne : (M0 : k) ≠ 0 := by
      intro h0
      have hdvd : p ∣ M0 := (CharP.cast_eq_zero_iff k p M0).mp h0
      exact hpM hdvd
    have hM0_frob : (M0 : k) ^ p = (M0 : k) := by
      have h0 : ((M0 : ZMod p) ^ p) = (M0 : ZMod p) := ZMod.pow_card _
      have h1 := congrArg (ZMod.castHom dvd_rfl k) h0
      simp only [map_pow, map_natCast] at h1
      exact h1
    have hz_frob : (z : k) ^ p = (z : k) := by
      have h0 : ((z : ZMod p) ^ p) = (z : ZMod p) := ZMod.pow_card _
      have h1 := congrArg (ZMod.castHom dvd_rfl k) h0
      simp only [map_pow, map_intCast] at h1
      exact h1
    apply mul_right_cancel₀ (pow_ne_zero m hM0_ne)
    calc (qm a) ^ p * (M0 : k) ^ m
        = (qm a) ^ p * ((M0 : k) ^ p) ^ m := by rw [hM0_frob]
      _ = (qm a * (M0 : k) ^ m) ^ p := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p m]
      _ = (z : k) ^ p := by rw [hM0_pow]
      _ = (z : k) := hz_frob
      _ = qm a * (M0 : k) ^ m := hM0_pow.symm
  -- Hence `(fR.map qm).eval (x^p) = ((fR.map qm).eval x)^p` for all `x : k`
  set fk : Polynomial k := fR.map qm
  have hfk_frob : ∀ x : k, fk.eval (x ^ p) = (fk.eval x) ^ p := by
    intro x
    have hpow_sum : (fk.eval x) ^ p = ∑ i ∈ Finset.range (f.natDegree + 1),
        (qm (⟨((f.coeff i : ℚ) : ℂ), hA0_le_R (hf_coeff_A0 i)⟩ : R) * x ^ i) ^ p := by
      have hev : fk.eval x = ∑ i ∈ Finset.range (f.natDegree + 1),
          qm (⟨((f.coeff i : ℚ) : ℂ), hA0_le_R (hf_coeff_A0 i)⟩ : R) * x ^ i := by
        simp [fk, fR, Polynomial.map_sum, Polynomial.eval_finsetSum]
      rw [hev]
      have hfrob : ∀ s : k, s ^ p = frobenius k p s := fun _ ↦ rfl
      rw [hfrob, map_sum]; rfl
    rw [hpow_sum]
    have hev2 : fk.eval (x ^ p) = ∑ i ∈ Finset.range (f.natDegree + 1),
        qm (⟨((f.coeff i : ℚ) : ℂ), hA0_le_R (hf_coeff_A0 i)⟩ : R) * (x ^ p) ^ i := by
      simp [fk, fR, Polynomial.map_sum, Polynomial.eval_finsetSum]
    rw [hev2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, hA0_frob _ (hf_coeff_A0 i), ← pow_mul, ← pow_mul, mul_comm p i]
  -- Since `aeval α f = 0`, `fk.eval (qm αR) = 0`, hence `fk.eval (qm βR) = 0`
  have hfk_α : fk.eval (qm αR) = 0 := by
    have h1 : fR.eval αR = 0 := Subtype.ext (by rw [hfR_val αR]; exact hα0)
    have h2 := congrArg qm h1
    simpa [fk, Polynomial.eval_map, Polynomial.hom_eval₂] using h2
  have hfk_β : fk.eval (qm βR) = 0 := by
    rcases hFrob_rel with h1 | h2
    · rw [h1, hfk_frob, hfk_α, zero_pow hp.out.ne_zero]
    · have : (fk.eval (qm βR)) ^ p = 0 := by rw [← hfk_frob, h2, hfk_α]
      exact eq_zero_of_pow_eq_zero this
  -- If `aeval β f ≠ 0`, its inverse lies in `R`, contradicting `fk.eval (qm βR) = 0`
  by_contra hβ_ne
  have hinv_R : (Polynomial.aeval β f)⁻¹ ∈ R := by
    refine Subring.subset_closure (Or.inr (Finset.mem_union_right _ ?_))
    rw [Finset.mem_image]
    refine ⟨β, (finite_reduced_forms D hD).mem_toFinset.mpr hβ, ?_⟩
    simp [invVal, hβ_ne]
  have hprod1 : (fR.eval βR) * (⟨(Polynomial.aeval β f)⁻¹, hinv_R⟩ : R) = 1 := by
    apply Subtype.ext
    change ((fR.eval βR : R) : ℂ) * (Polynomial.aeval β f)⁻¹ = 1
    rw [hfR_val βR]
    exact mul_inv_cancel₀ hβ_ne
  have h1k := congrArg qm hprod1
  rw [map_mul, map_one] at h1k
  have hfk_β' : qm (fR.eval βR) = 0 := by
    simpa [fk, Polynomial.eval_map, Polynomial.hom_eval₂] using hfk_β
  rw [hfk_β', zero_mul] at h1k
  exact zero_ne_one h1k

/-! ### Final Assembly -/

lemma minpoly_transport_chain {D : ℤ} {M : ℕ} {f : Polynomial ℚ}
    (htrans : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ M →
      ∀ α ∈ JSet D, ∀ β ∈ JSet D, PrimeLinked p α β →
        Polynomial.aeval α f = 0 → Polynomial.aeval β f = 0)
    {α γ : ℂ} (hα : α ∈ JSet D) (hc : PrimeChain D M α γ)
    (h0 : Polynomial.aeval α f = 0) : Polynomial.aeval γ f = 0 := by
  induction hc with
  | refl _ => exact h0
  | @step α β γ p _ hpM hβ hlink _ ih =>
    exact ih hβ (htrans p hpM α hα β hβ hlink h0)

theorem main_proof :
    ∀ (a : ℤ) (b n : ℕ), 0 < b → 0 < n →
      let z := ((a : ℂ) + Complex.I * (Real.sqrt (n : ℝ) : ℂ)) / (b : ℂ)
      IsAlgebraic ℚ (OMA.S_mo_474231.modularJ z) ∧
      ∃ (m : ℕ) (w : ℂ), 0 < m ∧
        (w = Complex.I * (Real.sqrt (m : ℝ) : ℂ) ∨
          w = (1 + Complex.I * (Real.sqrt (m : ℝ) : ℂ)) / 2) ∧
        (OMA.S_mo_474231.modularJ w).im = 0 ∧
        Polynomial.aeval (OMA.S_mo_474231.modularJ w)
          (minpoly ℚ (OMA.S_mo_474231.modularJ z)) = 0 := by
  intro a b n hb hn
  dsimp only
  obtain ⟨form, hpos, hprim, hmod, hroot⟩ := input_to_prim_form a b n hb hn
  set D := form.disc with hD_def
  have hD : D < 0 := hpos.2
  have hpf := principalForm_props hD hmod
  set wH : ℍ := (principalForm D).root hpf.1
  set jw : ℂ := Chudnovsky.j wH
  set jz : ℂ := Chudnovsky.j (form.root hpos)
  have hmod_z : OMA.S_mo_474231.modularJ (((a : ℂ) + Complex.I * (Real.sqrt (n : ℝ) : ℂ)) / (b : ℂ)) = jz := by
    rw [← hroot, modularJ_eq_j]
  have hmod_w : OMA.S_mo_474231.modularJ (wH : ℂ) = jw := modularJ_eq_j wH
  have hjw_mem : jw ∈ JSet D := ⟨principalForm D, hpf.1, hpf.2.1, hpf.2.2, rfl⟩
  have hjz_mem : jz ∈ JSet D := ⟨form, hpos, hprim, rfl, rfl⟩
  obtain ⟨M, hMpos, hDM, htrans⟩ := minpoly_transport_prime hD hmod
  have hchain : PrimeChain D M jw jz := prime_chain_exists hD hmod hMpos hDM hjz_mem
  have halg_w : IsAlgebraic ℚ jw := isAlgebraic_principal hD hmod
  have halg_z : IsAlgebraic ℚ jz := isAlgebraic_of_primeChain halg_w hchain
  have hf_z : Polynomial.aeval jz (minpoly ℚ jw) = 0 :=
    minpoly_transport_chain htrans hjw_mem hchain (minpoly.aeval ℚ jw)
  have hmin_eq : minpoly ℚ jz = minpoly ℚ jw := by
    have hint_w : IsIntegral ℚ jw := halg_w.isIntegral
    exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint_w) hf_z
      (minpoly.monic hint_w)).symm
  obtain ⟨m, hmpos, hshape, hreal⟩ := witness_shape_and_real hD hmod
  refine ⟨by rw [hmod_z]; exact halg_z, m, (wH : ℂ), hmpos, hshape, hreal, ?_⟩
  rw [hmod_w, hmod_z, hmin_eq]
  exact minpoly.aeval ℚ jw

end OMA.MO474231

end MO474231Proof


theorem OMA.solution : type_of% @OMA.S_mo_474231.main :=
  OMA.MO474231.main_proof
