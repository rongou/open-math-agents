/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 0f8c047a5bb2e36ccb8978bcf31949b4e7e9733b).
Proof from @shubhamphal (PR #184488, commit cfc38ede8f9c64a7470a23f53a86d738d7a8d867).
Source: https://github.com/lefttosolve2/open-math-agents/blob/cfc38ede8f9c64a7470a23f53a86d738d7a8d867/proofs/mo-263092.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_263092

/-!
# Reciprocals of Polynomials and Tempered Distributions (MathOverflow 263092)

Let `P` be a complex polynomial in `n` variables, and define `H : ℝⁿ → ℂ` by `H(x) = P(x)⁻¹`
when `P(x) ≠ 0` and `H(x) = 0` on the real zero locus `{x ∈ ℝⁿ : P(x) = 0}`. MathOverflow
question 263092 (also posted as Mathematics Stack Exchange question 2106303) asks whether local
integrability of `H` on `ℝⁿ` implies that the distribution `φ ↦ ∫ H(x) φ(x) dx` extends from
compactly supported smooth test functions to a continuous linear functional on the Schwartz
space `𝓢(ℝⁿ, ℂ)`.

We answer this question unconditionally in the affirmative for every dimension `n : ℕ` and every
complex polynomial `P : MvPolynomial (Fin n) ℂ`. In fact, we prove the sharp weighted-`L¹`
theorem for arbitrary real exponents `β > 0`: whenever `x ↦ ‖P(x)‖ ^ (-β)` (set to `0` on the
zero locus) is locally integrable on `ℝⁿ`, there exists `M : ℕ` such that
`x ↦ ‖P(x)‖ ^ (-β) * (1 + ‖x‖ ^ 2) ^ (-(M : ℝ))` is globally Lebesgue integrable on `ℝⁿ`.
In particular, `L(φ) = ∫ H(x) φ(x) dx` converges absolutely for every Schwartz function
`φ ∈ 𝓢(ℝⁿ, ℂ)` and defines a continuous `ℂ`-linear functional on `𝓢(ℝⁿ, ℂ)`.

## Proof outline

1. **Self-contained Bernstein-Sato functional equation**: For any nonzero real polynomial
   `F ∈ ℝ[x₁, ..., xₙ]`, we construct the Weyl algebra action on the localized module
   `M = K[x₁, ..., xₙ, F⁻¹] · Fˢ` over the rational function field `K = Frac(ℝ[s])`. Using the
   Bernstein filtration and Joseph's commutator-induction injectivity lemma on filtered
   subquotients, we bound the length of descending `Aₙ(K)`-submodule chains in `M`, stabilize
   `Aₙ(K) · (Fʲ Fˢ)`, clear denominators in `ℝ[s]`, and shift `s ↦ s - j` to obtain a nonzero
   polynomial `b ∈ ℝ[s]` and a polynomial differential operator `D(s, x, ∂ₓ)` satisfying
   `D(s, x, ∂ₓ)(F(x)^{s+1}) = b(s) F(x)ˢ`.
2. **Holomorphic continuation, pole cancellation, and uniform `dslope` estimate**: Apply the
   functional equation to `F = (Re P)² + (Im P)²` with compactly supported `C^{D+1}` cutoffs
   `ψ_R(x) = (1 + ‖x‖²)^{-M} max(0, 1 - ‖x‖²/R²)^{D+2}` (`R ≥ 1`). For `Re(s) > D`, iterated
   one-dimensional integration by parts via Fubini gives `b(s) I_R(s) = J_R(s)`. Parametric
   differentiation under the integral extends `I_R` holomorphically to `{Re(s) > -α}` (with
   right-hand continuity at `s = -α`) and `J_R` holomorphically across `s = -α`. Factoring out
   the multiplicity `k` of `-α` in `b(s)`, iterated `dslope` division and the maximum modulus
   principle on a small disk centered at `-α` yield an `R`-independent bound on `I_R(-α)`.
3. **Monotone convergence and Schwartz continuity**: Letting `R → ∞` gives global integrability
   of `F(x)^{-α} (1 + ‖x‖²)^{-M}` (inducting on `⌊α⌋₊` for arbitrary `α > 0`, with `α = 1/2`
   covering `1/P` in a single step). Continuity of `φ ↦ ∫ H(x) φ(x) dx` on `𝓢(ℝⁿ, ℂ)` then
   follows directly from the Schwartz seminorms of order `(0, 0)` and `(2M, 0)`.
-/

namespace Mathoverflow263092

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

/-! ### Part 1: Self-contained Bernstein-Sato functional equation -/

section BernsteinSato

/-- Coordinate partial derivatives on `MvPolynomial` commute. -/
private lemma pderiv_comm {R : Type*} [CommSemiring R] {n : ℕ}
    (i j : Fin n) (g : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j g) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i g) := by
  classical
  ext d
  simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply, add_assoc]
  rw [add_comm (Finsupp.single j 1) (Finsupp.single i 1)]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hji, add_zero]
    ring

/-- The total degree of a partial derivative is at most the total degree of the polynomial. -/
private lemma totalDegree_pderiv_le {R : Type*} [CommSemiring R] {n : ℕ}
    (i : Fin n) (g : MvPolynomial (Fin n) R) :
    (MvPolynomial.pderiv i g).totalDegree ≤ g.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hd' : d + Finsupp.single i 1 ∈ g.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; apply hd; rw [h0, zero_mul]
  have hsum : d.sum (fun _ e => e) ≤ (d + Finsupp.single i 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _
  exact hsum.trans (MvPolynomial.le_totalDegree hd')

/-- Partial derivative of a power `f ^ r` in `MvPolynomial`. -/
private lemma pderiv_pow {R : Type*} [CommSemiring R] {n : ℕ}
    (i : Fin n) (f : MvPolynomial (Fin n) R) :
    ∀ r : ℕ, MvPolynomial.pderiv i (f ^ r) * f =
      (r : MvPolynomial (Fin n) R) * (f ^ r * MvPolynomial.pderiv i f)
  | 0 => by simp only [pow_zero, MvPolynomial.pderiv_one, zero_mul, Nat.cast_zero]
  | r + 1 => by
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul]
    have ih := pderiv_pow i f r
    have h1 : f ^ r * MvPolynomial.pderiv i f * f = f ^ (r + 1) * MvPolynomial.pderiv i f := by
      rw [pow_succ]; ring
    have h2 : f * MvPolynomial.pderiv i (f ^ r) * f =
        (r : MvPolynomial (Fin n) R) * (f ^ (r + 1) * MvPolynomial.pderiv i f) := by
      calc f * MvPolynomial.pderiv i (f ^ r) * f
          = (MvPolynomial.pderiv i (f ^ r) * f) * f := by ring
        _ = (r : MvPolynomial (Fin n) R) * (f ^ r * MvPolynomial.pderiv i f) * f := by rw [ih]
        _ = (r : MvPolynomial (Fin n) R) * (f ^ (r + 1) * MvPolynomial.pderiv i f) := by
            rw [pow_succ]; ring
    rw [h1, h2, Nat.cast_succ]
    ring

private abbrev Ps := Polynomial ℝ
private abbrev Ks := FractionRing Ps
private abbrev Rx (n : ℕ) := MvPolynomial (Fin n) Ks
private abbrev Rxp (n : ℕ) := MvPolynomial (Fin n) Ps

private noncomputable def realToKs : ℝ →+* Ks :=
  (algebraMap Ps Ks).comp Polynomial.C

private lemma realToKs_injective : Function.Injective realToKs :=
  (IsFractionRing.injective Ps Ks).comp Polynomial.C_injective

private noncomputable def sKs : Ks :=
  algebraMap Ps Ks Polynomial.X

private noncomputable def liftRealPoly {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : Rx n :=
  MvPolynomial.map realToKs F

private noncomputable def liftRealPolyPs {n : ℕ} (F : MvPolynomial (Fin n) ℝ) : Rxp n :=
  MvPolynomial.map Polynomial.C F

private lemma liftRealPoly_ne_zero {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    liftRealPoly F ≠ 0 := by
  intro h0
  apply hF
  ext d
  rw [MvPolynomial.coeff_zero]
  have hc := congr_arg (MvPolynomial.coeff d) h0
  rw [liftRealPoly, MvPolynomial.coeff_map, MvPolynomial.coeff_zero, ← map_zero realToKs] at hc
  exact realToKs_injective hc

private lemma liftRealPolyPs_ne_zero {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    liftRealPolyPs F ≠ 0 := by
  intro h0
  apply hF
  ext d
  rw [MvPolynomial.coeff_zero]
  have hc := congr_arg (MvPolynomial.coeff d) h0
  rw [liftRealPolyPs, MvPolynomial.coeff_map, MvPolynomial.coeff_zero,
    ← map_zero Polynomial.C] at hc
  exact Polynomial.C_injective hc

private lemma natCast_Ks_ne_zero {m : ℕ} (hm : m ≠ 0) : (m : Ks) ≠ 0 := by
  intro h0
  have h1 : algebraMap Ps Ks (m : Ps) = algebraMap Ps Ks 0 := by
    simp only [map_natCast, map_zero, h0]
  have h2 : (m : Ps) = 0 := IsFractionRing.injective Ps Ks h1
  have h3 : (m : ℝ) = 0 := by simpa only [← Polynomial.C_eq_natCast, Polynomial.C_eq_zero] using h2
  exact hm (Nat.cast_eq_zero.mp h3)

private lemma totalDegree_liftRealPoly_le {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    (liftRealPoly F).totalDegree ≤ F.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd => ?_
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset realToKs F hd)

/-- Localized module `K[x₁, ..., xₙ][F⁻¹]` representing `K[x, F⁻¹] · Fˢ`. -/
private abbrev LocMod {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :=
  Localization.Away (liftRealPoly F)

/-- Shorthand for the fraction `g / F^r` in `LocMod F`. -/
private noncomputable def mkF {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (g : Rx n) (r : ℕ) :
    LocMod F :=
  IsLocalization.mk' (LocMod F) g
    ⟨liftRealPoly F ^ r, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r⟩

private lemma mkF_eq_iff {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (g₁ g₂ : Rx n) (r₁ r₂ : ℕ) :
    mkF F g₁ r₁ = mkF F g₂ r₂ ↔
      g₁ * liftRealPoly F ^ r₂ = g₂ * liftRealPoly F ^ r₁ := by
  have hFK : liftRealPoly F ≠ 0 := liftRealPoly_ne_zero hF
  simp only [mkF]
  rw [IsLocalization.mk'_eq_iff_eq,
    IsLocalization.eq_iff_exists (Submonoid.powers (liftRealPoly F))]
  constructor
  · rintro ⟨⟨c, k, rfl⟩, hc⟩
    exact mul_left_cancel₀ (pow_ne_zero k hFK) (by linear_combination hc)
  · intro h
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; linear_combination h⟩

private lemma mkF_add {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (g₁ g₂ : Rx n) (r₁ r₂ : ℕ) :
    mkF F g₁ r₁ + mkF F g₂ r₂ =
      mkF F (g₁ * liftRealPoly F ^ r₂ + g₂ * liftRealPoly F ^ r₁) (r₁ + r₂) := by
  simp only [mkF]
  have _ := hF
  refine (IsLocalization.mk'_add (M := Submonoid.powers (liftRealPoly F)) (S := LocMod F) g₁ g₂
    ⟨liftRealPoly F ^ r₁, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r₁⟩
    ⟨liftRealPoly F ^ r₂, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r₂⟩).symm.trans ?_
  congr 1
  exact Subtype.ext (pow_add (liftRealPoly F) r₁ r₂).symm

private lemma mkF_smul {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (c : Ks) (g : Rx n) (r : ℕ) :
    c • mkF F g r = mkF F (c • g) r := by
  have h1 : mkF F g r =
      algebraMap (Rx n) (LocMod F) g *
        IsLocalization.mk' (LocMod F) 1
          ⟨liftRealPoly F ^ r, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r⟩ := by
    rw [mkF, IsLocalization.mk'_eq_mul_mk'_one]
  have h2 : mkF F (c • g) r =
      algebraMap (Rx n) (LocMod F) (c • g) *
        IsLocalization.mk' (LocMod F) 1
          ⟨liftRealPoly F ^ r, pow_mem (Submonoid.mem_powers (liftRealPoly F)) r⟩ := by
    rw [mkF, IsLocalization.mk'_eq_mul_mk'_one]
  rw [h1, h2, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  rfl

private lemma exists_mkF {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (x : LocMod F) :
    ∃ (g : Rx n) (r : ℕ), mkF F g r = x := by
  obtain ⟨g, ⟨_, r, rfl⟩, h⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (liftRealPoly F)) x
  exact ⟨g, r, h⟩

/-- Raw twisted partial derivative `∂ᵢ(g F^{-r} Fˢ) = ((∂ᵢg) F + (s - r) g (∂ᵢF)) F^{-(r+1)} Fˢ`. -/
private noncomputable def rawDeriv {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (g : Rx n) (r : ℕ) : LocMod F :=
  mkF F (MvPolynomial.pderiv i g * liftRealPoly F +
    (sKs - (r : Ks)) • (g * MvPolynomial.pderiv i (liftRealPoly F))) (r + 1)

private lemma rawDeriv_congr {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) {g₁ g₂ : Rx n} {r₁ r₂ : ℕ}
    (h : g₁ * liftRealPoly F ^ r₂ = g₂ * liftRealPoly F ^ r₁) :
    rawDeriv F i g₁ r₁ = rawDeriv F i g₂ r₂ := by
  set f := liftRealPoly F
  rw [rawDeriv, rawDeriv, mkF_eq_iff hF]
  have hd := congr_arg (fun p => MvPolynomial.pderiv i p * f) h
  simp only [Derivation.leibniz, smul_eq_mul, add_mul] at hd
  have hp1 : g₁ * MvPolynomial.pderiv i (f ^ r₂) * f =
      g₁ * (MvPolynomial.pderiv i (f ^ r₂) * f) := by ring
  have hp2 : g₂ * MvPolynomial.pderiv i (f ^ r₁) * f =
      g₂ * (MvPolynomial.pderiv i (f ^ r₁) * f) := by ring
  rw [hp1, hp2, pderiv_pow, pderiv_pow] at hd
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_natCast]
  calc (MvPolynomial.pderiv i g₁ * f +
          (MvPolynomial.C sKs - (r₁ : Rx n)) * (g₁ * MvPolynomial.pderiv i f)) * f ^ (r₂ + 1)
      = (g₁ * ((r₂ : Rx n) * (f ^ r₂ * MvPolynomial.pderiv i f)) +
          f ^ r₂ * MvPolynomial.pderiv i g₁ * f) * f +
        (MvPolynomial.C sKs - (r₁ : Rx n) - (r₂ : Rx n)) *
          (g₁ * f ^ r₂) * (f * MvPolynomial.pderiv i f) := by
        simp only [pow_succ]; ring
    _ = (g₂ * ((r₁ : Rx n) * (f ^ r₁ * MvPolynomial.pderiv i f)) +
          f ^ r₁ * MvPolynomial.pderiv i g₂ * f) * f +
        (MvPolynomial.C sKs - (r₁ : Rx n) - (r₂ : Rx n)) *
          (g₂ * f ^ r₁) * (f * MvPolynomial.pderiv i f) := by
        rw [hd, h]
    _ = (MvPolynomial.pderiv i g₂ * f +
          (MvPolynomial.C sKs - (r₂ : Rx n)) * (g₂ * MvPolynomial.pderiv i f)) * f ^ (r₁ + 1) := by
        simp only [pow_succ]; ring

/-- The twisted derivation `∂ᵢ` as a `Ks`-linear endomorphism of `LocMod F`. -/
private noncomputable def derivOp {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) : Module.End Ks (LocMod F) where
  toFun x :=
    let g := (exists_mkF F x).choose
    let r := (exists_mkF F x).choose_spec.choose
    rawDeriv F i g r
  map_add' x y := by
    have hx : mkF F (exists_mkF F x).choose (exists_mkF F x).choose_spec.choose = x :=
      (exists_mkF F x).choose_spec.choose_spec
    have hy : mkF F (exists_mkF F y).choose (exists_mkF F y).choose_spec.choose = y :=
      (exists_mkF F y).choose_spec.choose_spec
    have hxy : mkF F (exists_mkF F (x + y)).choose
        (exists_mkF F (x + y)).choose_spec.choose = x + y :=
      (exists_mkF F (x + y)).choose_spec.choose_spec
    set gx := (exists_mkF F x).choose
    set rx := (exists_mkF F x).choose_spec.choose
    set gy := (exists_mkF F y).choose
    set ry := (exists_mkF F y).choose_spec.choose
    set f := liftRealPoly F
    have hsum : mkF F (exists_mkF F (x + y)).choose
        (exists_mkF F (x + y)).choose_spec.choose =
        mkF F (gx * f ^ ry + gy * f ^ rx) (rx + ry) := by
      rw [hxy, ← hx, ← hy, mkF_add hF]
    dsimp only
    rw [rawDeriv_congr hF i ((mkF_eq_iff hF _ _ _ _).mp hsum)]
    rw [rawDeriv, rawDeriv, rawDeriv, mkF_add hF, mkF_eq_iff hF]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, add_mul]
    have hp1 : gx * MvPolynomial.pderiv i (f ^ ry) * f =
        gx * (MvPolynomial.pderiv i (f ^ ry) * f) := by ring
    have hp2 : gy * MvPolynomial.pderiv i (f ^ rx) * f =
        gy * (MvPolynomial.pderiv i (f ^ rx) * f) := by ring
    rw [hp1, hp2, pderiv_pow, pderiv_pow]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_add, map_natCast,
      Nat.cast_add, pow_add, pow_one, f]
    ring
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    have hx : mkF F (exists_mkF F x).choose (exists_mkF F x).choose_spec.choose = x :=
      (exists_mkF F x).choose_spec.choose_spec
    have hcx : mkF F (exists_mkF F (c • x)).choose
        (exists_mkF F (c • x)).choose_spec.choose = c • x :=
      (exists_mkF F (c • x)).choose_spec.choose_spec
    set gx := (exists_mkF F x).choose
    set rx := (exists_mkF F x).choose_spec.choose
    have heq : mkF F (exists_mkF F (c • x)).choose
        (exists_mkF F (c • x)).choose_spec.choose = mkF F (c • gx) rx := by
      rw [hcx, ← hx, mkF_smul]
    rw [rawDeriv_congr hF i ((mkF_eq_iff hF _ _ _ _).mp heq), rawDeriv, rawDeriv, mkF_smul,
      mkF_eq_iff hF]
    have hpd : MvPolynomial.pderiv i (c • gx) = c • MvPolynomial.pderiv i gx := by
      rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, Derivation.leibniz,
        MvPolynomial.pderiv_C]
      change MvPolynomial.C c * MvPolynomial.pderiv i gx + gx * 0 =
        MvPolynomial.C c * MvPolynomial.pderiv i gx
      ring
    rw [hpd]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring

private lemma derivOp_mkF {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) (g : Rx n) (r : ℕ) :
    derivOp hF i (mkF F g r) =
      mkF F (MvPolynomial.pderiv i g * liftRealPoly F +
        (sKs - (r : Ks)) • (g * MvPolynomial.pderiv i (liftRealPoly F))) (r + 1) := by
  change rawDeriv F i _ _ = rawDeriv F i g r
  apply rawDeriv_congr hF i
  rw [← mkF_eq_iff hF]
  exact (exists_mkF F (mkF F g r)).choose_spec.choose_spec

/-- Coordinate multiplication `xᵢ` as a `Ks`-linear endomorphism of `LocMod F`. -/
private noncomputable def mulOp {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    Module.End Ks (LocMod F) where
  toFun x := algebraMap (Rx n) (LocMod F) (MvPolynomial.X i) * x
  map_add' _ _ := mul_add _ _ _
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    ring

private lemma mulOp_mkF {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (g : Rx n) (r : ℕ) :
    mulOp F i (mkF F g r) = mkF F (MvPolynomial.X i * g) r := by
  simp only [mulOp, LinearMap.coe_mk, AddHom.coe_mk, mkF]
  rw [IsLocalization.mk'_eq_mul_mk'_one (MvPolynomial.X i * g), map_mul, mul_assoc,
    ← IsLocalization.mk'_eq_mul_mk'_one]

private lemma mulOp_comm {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (i j : Fin n) :
    mulOp F i * mulOp F j = mulOp F j * mulOp F i := by
  ext x
  simp only [Module.End.mul_apply, mulOp, LinearMap.coe_mk, AddHom.coe_mk]
  ring

private lemma derivOp_twice_num {n : ℕ} (f : Rx n) (a b : Fin n) (g : Rx n) (r : ℕ) :
    let c : Rx n := MvPolynomial.C sKs - (r : Rx n)
    MvPolynomial.pderiv a (MvPolynomial.pderiv b g * f +
        (sKs - (r : Ks)) • (g * MvPolynomial.pderiv b f)) * f +
      (sKs - ((r + 1 : ℕ) : Ks)) • ((MvPolynomial.pderiv b g * f +
        (sKs - (r : Ks)) • (g * MvPolynomial.pderiv b f)) * MvPolynomial.pderiv a f) =
      (MvPolynomial.pderiv a (MvPolynomial.pderiv b g)) * (f * f) +
      c * ((MvPolynomial.pderiv a g * MvPolynomial.pderiv b f +
        MvPolynomial.pderiv b g * MvPolynomial.pderiv a f +
        g * MvPolynomial.pderiv a (MvPolynomial.pderiv b f)) * f) +
      c * (c - 1) * (g * MvPolynomial.pderiv a f * MvPolynomial.pderiv b f) := by
  have hca : MvPolynomial.pderiv a (MvPolynomial.C sKs - (r : Rx n)) = 0 := by
    rw [map_sub, MvPolynomial.pderiv_C, ← map_natCast MvPolynomial.C r,
      MvPolynomial.pderiv_C, sub_self]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_succ,
    map_sub, map_add, map_natCast, map_one]
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, hca]
  ring

private lemma derivOp_comm {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (i j : Fin n) :
    derivOp hF i * derivOp hF j = derivOp hF j * derivOp hF i := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨g, r, rfl⟩ := exists_mkF F x
  rw [Module.End.mul_apply, Module.End.mul_apply,
    derivOp_mkF hF, derivOp_mkF hF, derivOp_mkF hF, derivOp_mkF hF]
  refine congrArg (fun u => mkF F u (r + 1 + 1)) ?_
  let f := liftRealPoly F
  rw [derivOp_twice_num f i j g r, derivOp_twice_num f j i g r,
    pderiv_comm j i g, pderiv_comm j i f,
    add_comm (MvPolynomial.pderiv j g * MvPolynomial.pderiv i f)
      (MvPolynomial.pderiv i g * MvPolynomial.pderiv j f),
    mul_assoc g (MvPolynomial.pderiv i f), mul_assoc g (MvPolynomial.pderiv j f),
    mul_comm (MvPolynomial.pderiv j f) (MvPolynomial.pderiv i f)]

private lemma derivOp_mulOp_comm {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i j : Fin n) :
    derivOp hF i * mulOp F j - mulOp F j * derivOp hF i =
      if i = j then 1 else 0 := by
  ext x
  obtain ⟨g, r, rfl⟩ := exists_mkF F x
  set f := liftRealPoly F
  simp only [LinearMap.sub_apply, Module.End.mul_apply, mulOp_mkF, derivOp_mkF hF]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Module.End.one_apply, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_same, smul_eq_mul]
    rw [sub_eq_iff_eq_add, mkF_add hF, mkF_eq_iff hF]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, pow_succ, mul_one]
    ring
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, ↓reduceIte, LinearMap.zero_apply, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne hji, smul_eq_mul]
    rw [sub_eq_zero, mkF_eq_iff hF]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring

private lemma derivOp_pow_mulOp_sub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i j : Fin n) :
    ∀ a : ℕ, derivOp hF j ^ a * mulOp F i - mulOp F i * derivOp hF j ^ a =
      if i = j then (a : Ks) • derivOp hF j ^ (a - 1) else 0
  | 0 => by simp only [pow_zero, one_mul, mul_one, sub_self, Nat.cast_zero, zero_smul, ite_self]
  | a + 1 => by
    have hstep : derivOp hF j ^ (a + 1) * mulOp F i - mulOp F i * derivOp hF j ^ (a + 1) =
        (derivOp hF j ^ a * mulOp F i - mulOp F i * derivOp hF j ^ a) * derivOp hF j +
          derivOp hF j ^ a * (derivOp hF j * mulOp F i - mulOp F i * derivOp hF j) := by
      rw [pow_succ]
      simp only [sub_mul, mul_sub, mul_assoc]; abel
    rw [hstep, derivOp_pow_mulOp_sub hF i j a, derivOp_mulOp_comm hF j i]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Nat.add_sub_cancel, mul_one, smul_mul_assoc, Nat.cast_succ, add_smul,
        one_smul]
      cases a with
      | zero => simp only [Nat.cast_zero, zero_smul, zero_add]
      | succ b => simp only [Nat.add_sub_cancel, ← pow_succ]
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [hij, hji, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma derivOp_mulOp_pow_sub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i j : Fin n) :
    ∀ b : ℕ, derivOp hF i * mulOp F j ^ b - mulOp F j ^ b * derivOp hF i =
      if i = j then (b : Ks) • mulOp F j ^ (b - 1) else 0
  | 0 => by simp only [pow_zero, mul_one, one_mul, sub_self, Nat.cast_zero, zero_smul, ite_self]
  | b + 1 => by
    have hstep : derivOp hF i * mulOp F j ^ (b + 1) - mulOp F j ^ (b + 1) * derivOp hF i =
        (derivOp hF i * mulOp F j ^ b - mulOp F j ^ b * derivOp hF i) * mulOp F j +
          mulOp F j ^ b * (derivOp hF i * mulOp F j - mulOp F j * derivOp hF i) := by
      rw [pow_succ]
      simp only [sub_mul, mul_sub, mul_assoc]; abel
    rw [hstep, derivOp_mulOp_pow_sub hF i j b, derivOp_mulOp_comm hF i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Nat.add_sub_cancel, mul_one, smul_mul_assoc, Nat.cast_succ, add_smul,
        one_smul]
      cases b with
      | zero => simp only [Nat.cast_zero, zero_smul, zero_add]
      | succ c => simp only [Nat.add_sub_cancel, ← pow_succ]
    · simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero]

/-- Ordered product of commuting endomorphisms over a `Finset`. -/
private noncomputable def finsetOpProd {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} (s : Finset ι) (f : ι → Module.End Ks M)
    (hf : ∀ i j, f i * f j = f j * f i) : Module.End Ks M :=
  s.noncommProd f (fun i _ j _ _ => hf i j)

private lemma finsetOpProd_empty {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} (f : ι → Module.End Ks M) (hf : ∀ a b, f a * f b = f b * f a) :
    finsetOpProd (∅ : Finset ι) f hf = 1 := rfl

private lemma finsetOpProd_insert {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {a : ι} (ha : a ∉ s)
    (f : ι → Module.End Ks M) (hf : ∀ u v, f u * f v = f v * f u) :
    finsetOpProd (insert a s) f hf = f a * finsetOpProd s f hf :=
  Finset.noncommProd_insert_of_notMem s a f (fun u _ v _ _ => hf u v) ha

private lemma finsetOpProd_erase_mul {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {i : ι} (hi : i ∈ s)
    (f : ι → Module.End Ks M) (hf : ∀ a b, f a * f b = f b * f a) :
    finsetOpProd s f hf = finsetOpProd (s.erase i) f hf * f i := by
  have h := Finset.noncommProd_insert_of_notMem' (s.erase i) i f
    (fun u _ v _ _ => hf u v) (Finset.notMem_erase i s)
  change finsetOpProd (insert i (s.erase i)) f hf = finsetOpProd (s.erase i) f hf * f i at h
  rwa [Finset.insert_erase hi] at h

private lemma finsetOpProd_mul_erase {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {i : ι} (hi : i ∈ s)
    (f : ι → Module.End Ks M) (hf : ∀ a b, f a * f b = f b * f a) :
    finsetOpProd s f hf = f i * finsetOpProd (s.erase i) f hf := by
  have h := finsetOpProd_insert (s.erase i) (Finset.notMem_erase i s) f hf
  rwa [Finset.insert_erase hi] at h

private lemma finsetOpProd_comm_of_forall {M : Type*} [AddCommGroup M] [Module Ks M]
    {ι : Type*} (s : Finset ι) (f : ι → Module.End Ks M)
    (hf : ∀ a b, f a * f b = f b * f a) (g : Module.End Ks M)
    (hg : ∀ j ∈ s, f j * g = g * f j) :
    finsetOpProd s f hf * g = g * finsetOpProd s f hf := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [finsetOpProd_empty, one_mul, mul_one]
  | insert a s ha ih =>
    have h1 : finsetOpProd (insert a s) f hf = f a * finsetOpProd s f hf :=
      finsetOpProd_insert s ha f hf
    rw [h1, mul_assoc, ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)), ← mul_assoc,
      hg a (Finset.mem_insert_self a s), mul_assoc]

private lemma op_pow_comm {M : Type*} [AddCommGroup M] [Module Ks M]
    {A B : Module.End Ks M} (h : A * B = B * A) (a b : ℕ) :
    A ^ a * B ^ b = B ^ b * A ^ a :=
  (Commute.pow_pow h a b).eq

/-- Normally ordered Weyl monomial `x^β ∂^α` acting on `LocMod F`. -/
private noncomputable def weylMon {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) : Module.End Ks (LocMod F) :=
  finsetOpProd Finset.univ (fun j => mulOp F j ^ β j)
    (fun a b => op_pow_comm (mulOp_comm F a b) _ _) *
  finsetOpProd Finset.univ (fun j => derivOp hF j ^ α j)
    (fun a b => op_pow_comm (derivOp_comm hF a b) _ _)

private lemma weylMon_zero_zero {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    weylMon hF 0 0 = 1 := by
  unfold weylMon finsetOpProd
  simp only [Pi.zero_apply, pow_zero, Finset.noncommProd_eq_pow_card, one_pow, mul_one]

private lemma weylMon_comm_mulOp {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) (i : Fin n) :
    weylMon hF β α * mulOp F i - mulOp F i * weylMon hF β α =
      (α i : Ks) • weylMon hF β (Function.update α i (α i - 1)) := by
  have hm_comm : ∀ a b, mulOp F a ^ β a * mulOp F b ^ β b =
      mulOp F b ^ β b * mulOp F a ^ β a :=
    fun a b => op_pow_comm (mulOp_comm F a b) _ _
  have hd_comm : ∀ a b, derivOp hF a ^ α a * derivOp hF b ^ α b =
      derivOp hF b ^ α b * derivOp hF a ^ α a :=
    fun a b => op_pow_comm (derivOp_comm hF a b) _ _
  set P := finsetOpProd Finset.univ (fun j => mulOp F j ^ β j) hm_comm
  set Qrest := finsetOpProd (Finset.univ.erase i) (fun j => derivOp hF j ^ α j) hd_comm
  have hP : P * mulOp F i = mulOp F i * P :=
    finsetOpProd_comm_of_forall _ _ hm_comm _ fun j _ =>
      (Commute.pow_left (mulOp_comm F j i) (β j)).eq
  have hQrest : Qrest * mulOp F i = mulOp F i * Qrest := by
    refine finsetOpProd_comm_of_forall _ _ hd_comm _ fun j hj => ?_
    have hji : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
    have hc := derivOp_pow_mulOp_sub hF i j (α j)
    rw [if_neg hji, sub_eq_zero] at hc
    exact hc
  have hQ : finsetOpProd Finset.univ (fun j => derivOp hF j ^ α j) hd_comm =
      Qrest * derivOp hF i ^ α i :=
    finsetOpProd_erase_mul Finset.univ (Finset.mem_univ i) _ hd_comm
  let α' := Function.update α i (α i - 1)
  have hd'_comm : ∀ a b, derivOp hF a ^ α' a * derivOp hF b ^ α' b =
      derivOp hF b ^ α' b * derivOp hF a ^ α' a :=
    fun a b => op_pow_comm (derivOp_comm hF a b) _ _
  have hQ' : finsetOpProd Finset.univ (fun j => derivOp hF j ^ α' j) hd'_comm =
      Qrest * derivOp hF i ^ (α i - 1) := by
    rw [finsetOpProd_erase_mul Finset.univ (Finset.mem_univ i) _ hd'_comm]
    simp only [α', Function.update_self]
    congr 1
    exact Finset.noncommProd_congr rfl
      (fun j hj => by simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]) _
  change P * _ * mulOp F i - mulOp F i * (P * _) = (α i : Ks) • (P * _)
  rw [hQ, hQ']
  have hsub : P * (Qrest * derivOp hF i ^ α i) * mulOp F i -
        mulOp F i * (P * (Qrest * derivOp hF i ^ α i)) =
      P * Qrest * (derivOp hF i ^ α i * mulOp F i - mulOp F i * derivOp hF i ^ α i) := by
    calc P * (Qrest * derivOp hF i ^ α i) * mulOp F i -
            mulOp F i * (P * (Qrest * derivOp hF i ^ α i))
        = P * Qrest * (derivOp hF i ^ α i * mulOp F i) -
            (mulOp F i * P) * Qrest * derivOp hF i ^ α i := by noncomm_ring
      _ = P * Qrest * (derivOp hF i ^ α i * mulOp F i) -
            P * (mulOp F i * Qrest) * derivOp hF i ^ α i := by rw [← hP]; noncomm_ring
      _ = P * Qrest * (derivOp hF i ^ α i * mulOp F i - mulOp F i * derivOp hF i ^ α i) := by
            rw [← hQrest, mul_sub]; simp only [mul_assoc]
  rw [hsub, derivOp_pow_mulOp_sub hF i i (α i), if_pos rfl, mul_smul_comm, mul_assoc]

private lemma weylMon_comm_derivOp {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) (i : Fin n) :
    derivOp hF i * weylMon hF β α - weylMon hF β α * derivOp hF i =
      (β i : Ks) • weylMon hF (Function.update β i (β i - 1)) α := by
  have hm_comm : ∀ a b, mulOp F a ^ β a * mulOp F b ^ β b =
      mulOp F b ^ β b * mulOp F a ^ β a :=
    fun a b => op_pow_comm (mulOp_comm F a b) _ _
  have hd_comm : ∀ a b, derivOp hF a ^ α a * derivOp hF b ^ α b =
      derivOp hF b ^ α b * derivOp hF a ^ α a :=
    fun a b => op_pow_comm (derivOp_comm hF a b) _ _
  set Q := finsetOpProd Finset.univ (fun j => derivOp hF j ^ α j) hd_comm
  set Prest := finsetOpProd (Finset.univ.erase i) (fun j => mulOp F j ^ β j) hm_comm
  have hQ : Q * derivOp hF i = derivOp hF i * Q :=
    finsetOpProd_comm_of_forall _ _ hd_comm _ fun j _ =>
      (Commute.pow_left (derivOp_comm hF j i) (α j)).eq
  have hPrest : Prest * derivOp hF i = derivOp hF i * Prest := by
    refine finsetOpProd_comm_of_forall _ _ hm_comm _ fun j hj => ?_
    have hij : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
    have hc := derivOp_mulOp_pow_sub hF i j (β j)
    rw [if_neg hij, sub_eq_zero] at hc
    exact hc.symm
  have hP : finsetOpProd Finset.univ (fun j => mulOp F j ^ β j) hm_comm =
      mulOp F i ^ β i * Prest :=
    finsetOpProd_mul_erase Finset.univ (Finset.mem_univ i) _ hm_comm
  let β' := Function.update β i (β i - 1)
  have hm'_comm : ∀ a b, mulOp F a ^ β' a * mulOp F b ^ β' b =
      mulOp F b ^ β' b * mulOp F a ^ β' a :=
    fun a b => op_pow_comm (mulOp_comm F a b) _ _
  have hP' : finsetOpProd Finset.univ (fun j => mulOp F j ^ β' j) hm'_comm =
      mulOp F i ^ (β i - 1) * Prest := by
    rw [finsetOpProd_mul_erase Finset.univ (Finset.mem_univ i) _ hm'_comm]
    simp only [β', Function.update_self]
    congr 1
    exact Finset.noncommProd_congr rfl
      (fun j hj => by simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]) _
  change derivOp hF i * (_ * Q) - (_ * Q) * derivOp hF i = (β i : Ks) • (_ * Q)
  rw [hP, hP']
  have hsub : derivOp hF i * (mulOp F i ^ β i * Prest * Q) -
        mulOp F i ^ β i * Prest * Q * derivOp hF i =
      (derivOp hF i * mulOp F i ^ β i - mulOp F i ^ β i * derivOp hF i) * (Prest * Q) := by
    calc derivOp hF i * (mulOp F i ^ β i * Prest * Q) -
            mulOp F i ^ β i * Prest * Q * derivOp hF i
        = (derivOp hF i * mulOp F i ^ β i) * (Prest * Q) -
            mulOp F i ^ β i * Prest * (Q * derivOp hF i) := by noncomm_ring
      _ = (derivOp hF i * mulOp F i ^ β i) * (Prest * Q) -
            mulOp F i ^ β i * (Prest * derivOp hF i) * Q := by rw [hQ]; noncomm_ring
      _ = (derivOp hF i * mulOp F i ^ β i - mulOp F i ^ β i * derivOp hF i) * (Prest * Q) := by
            rw [hPrest, sub_mul]; simp only [mul_assoc]
  rw [hsub, derivOp_mulOp_pow_sub hF i i (β i), if_pos rfl, smul_mul_assoc, mul_assoc]

private lemma mulOp_weylMon {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) (i : Fin n) :
    mulOp F i * weylMon hF β α = weylMon hF (Function.update β i (β i + 1)) α := by
  unfold weylMon
  rw [← mul_assoc]
  congr 1
  rw [finsetOpProd_mul_erase Finset.univ (Finset.mem_univ i),
    finsetOpProd_mul_erase Finset.univ (Finset.mem_univ i)]
  simp only [Function.update_self, pow_succ', ← mul_assoc]
  congr 1
  exact Finset.noncommProd_congr rfl
    (fun j hj => by simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]) _

private lemma weylMon_derivOp {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (β α : Fin n → ℕ) (i : Fin n) :
    weylMon hF β α * derivOp hF i = weylMon hF β (Function.update α i (α i + 1)) := by
  unfold weylMon
  rw [mul_assoc]
  congr 1
  rw [finsetOpProd_erase_mul Finset.univ (Finset.mem_univ i),
    finsetOpProd_erase_mul Finset.univ (Finset.mem_univ i)]
  simp only [Function.update_self, pow_succ, mul_assoc]
  congr 1
  exact Finset.noncommProd_congr rfl
    (fun j hj => by simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]) _

/-- Total Bernstein order `|β| + |α|` of a Weyl multi-index pair. -/
private def weylDeg {n : ℕ} (p : (Fin n → ℕ) × (Fin n → ℕ)) : ℕ :=
  (∑ i, p.1 i) + ∑ i, p.2 i

/-- Finite index set of Weyl monomials of Bernstein order at most `k`. -/
private def weylIdx (n k : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1))).filter (fun p => weylDeg p ≤ k)

private lemma mem_weylIdx {n k : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)} :
    p ∈ weylIdx n k ↔ weylDeg p ≤ k := by
  simp only [weylIdx, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro h
  refine ⟨fun i => Nat.lt_succ_of_le ?_, fun i => Nat.lt_succ_of_le ?_⟩
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((Nat.le_add_right _ _).trans h)
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      ((Nat.le_add_left _ _).trans h)

private lemma card_weylIdx_ge (n q : ℕ) :
    q ^ (2 * n) ≤ (weylIdx n (2 * n * q)).card := by
  let box : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range q) ×ˢ
      (Fintype.piFinset fun _ : Fin n => Finset.range q)
  have hsub : box ⊆ weylIdx n (2 * n * q) := by
    intro p hp
    rw [mem_weylIdx, weylDeg]
    simp only [box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hp
    have h1 : ∑ i, p.1 i ≤ n * q := by
      calc ∑ i : Fin n, p.1 i ≤ ∑ _ : Fin n, q :=
            Finset.sum_le_sum fun i _ => Nat.le_of_lt (hp.1 i)
        _ = n * q := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : ∑ i, p.2 i ≤ n * q := by
      calc ∑ i : Fin n, p.2 i ≤ ∑ _ : Fin n, q :=
            Finset.sum_le_sum fun i _ => Nat.le_of_lt (hp.2 i)
        _ = n * q := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    linarith
  have hcard : box.card = q ^ (2 * n) := by
    simp only [box, Finset.card_product, Fintype.card_piFinset, Finset.card_range,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [two_mul, pow_add]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Module filtration `Γ_k = {g / F^k : deg g ≤ (deg F + 1) k}` on `LocMod F`. -/
private noncomputable def gammaSub {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Submodule Ks (LocMod F) :=
  let B := (F.totalDegree + 1) * k
  let idx : Finset (Fin n →₀ ℕ) :=
    ((Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).map
      ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩)
  Submodule.span Ks ((fun d => mkF F (MvPolynomial.monomial d 1) k) ''
    (idx.filter (fun d => (d.sum fun _ e => e) ≤ B) : Set (Fin n →₀ ℕ)))

private lemma mkF_mem_gammaSub {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : ℕ) (g : Rx n)
    (hg : g.totalDegree ≤ (F.totalDegree + 1) * k) :
    mkF F g k ∈ gammaSub F k := by
  classical
  have hdecomp : g = ∑ d ∈ g.support, g.coeff d • MvPolynomial.monomial d (1 : Ks) := by
    conv_lhs => rw [g.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hmk : mkF F g k = ∑ d ∈ g.support, g.coeff d • mkF F (MvPolynomial.monomial d 1) k := by
    have h1 : ∀ p : Rx n, mkF F p k =
        algebraMap (Rx n) (LocMod F) p *
          IsLocalization.mk' (LocMod F) 1
            ⟨liftRealPoly F ^ k, pow_mem (Submonoid.mem_powers (liftRealPoly F)) k⟩ := fun p => by
      rw [mkF, IsLocalization.mk'_eq_mul_mk'_one]
    conv_lhs => rw [h1 g, hdecomp]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← h1, ← mkF_smul]
  rw [hmk]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨d, ?_, rfl⟩
  have hsum : (d.sum fun _ e => e) ≤ (F.totalDegree + 1) * k :=
    (MvPolynomial.le_totalDegree hd).trans hg
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_map, Fintype.mem_piFinset,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  refine ⟨⟨fun i => d i, fun i => Nat.lt_succ_of_le ?_, ?_⟩, hsum⟩
  · have hle : d i ≤ d.sum (fun _ e => e) := by
      by_cases hi : i ∈ d.support
      · exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi
      · simp only [Finsupp.mem_support_iff, not_not] at hi
        rw [hi]; exact Nat.zero_le _
    exact hle.trans hsum
  · ext i; rfl

private lemma gammaSub_finite {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Module.Finite Ks (gammaSub F k) :=
  Module.Finite.span_of_finite Ks (Set.Finite.image _ (Finset.finite_toSet _))

private lemma finrank_gammaSub_le {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Module.finrank Ks (gammaSub F k) ≤ ((F.totalDegree + 1) * k + 1) ^ n := by
  classical
  let B := (F.totalDegree + 1) * k
  let box := Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)
  let idx : Finset (Fin n →₀ ℕ) :=
    box.map ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩
  let S : Finset (LocMod F) :=
    (idx.filter (fun d => (d.sum fun _ e => e) ≤ B)).image
      (fun d => mkF F (MvPolynomial.monomial d 1) k)
  have hEq : gammaSub F k = Submodule.span Ks (S : Set (LocMod F)) := by
    simp only [gammaSub, B, box, idx, S, Finset.coe_image]
  rw [hEq]
  calc Module.finrank Ks (Submodule.span Ks (S : Set (LocMod F)))
      ≤ S.card := finrank_span_finset_le_card S
    _ ≤ (idx.filter (fun d => (d.sum fun _ e => e) ≤ B)).card := Finset.card_image_le
    _ ≤ idx.card := Finset.card_filter_le _ _
    _ = box.card := Finset.card_map _
    _ = (B + 1) ^ n := by
      simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]

private lemma gammaSub_step {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (k : ℕ) :
    gammaSub F k ≤ gammaSub F (k + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, hd, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_filter] at hd
  dsimp only
  have heq : mkF F (MvPolynomial.monomial d 1) k =
      mkF F (MvPolynomial.monomial d 1 * liftRealPoly F) (k + 1) := by
    rw [mkF_eq_iff hF, pow_succ]; ring
  rw [heq]
  apply mkF_mem_gammaSub
  calc (MvPolynomial.monomial d (1 : Ks) * liftRealPoly F).totalDegree
      ≤ (MvPolynomial.monomial d (1 : Ks)).totalDegree + (liftRealPoly F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ (d.sum fun _ e => e) + F.totalDegree :=
        Nat.add_le_add (MvPolynomial.totalDegree_monomial_le d (1 : Ks))
          (totalDegree_liftRealPoly_le F)
    _ ≤ (F.totalDegree + 1) * k + F.totalDegree := Nat.add_le_add_right hd.2 _
    _ ≤ (F.totalDegree + 1) * (k + 1) := by linarith

private lemma gammaSub_mono {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : gammaSub F k₁ ≤ gammaSub F k₂ := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (gammaSub_step hF _)

private lemma mulOp_mem_gammaSub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) {k : ℕ} {x : LocMod F} (hx : x ∈ gammaSub F k) :
    mulOp F i x ∈ gammaSub F (k + 1) := by
  refine Submodule.span_induction (p := fun y _ => mulOp F i y ∈ gammaSub F (k + 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨d, hd, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter] at hd
    rw [mulOp_mkF]
    have heq : mkF F (MvPolynomial.X i * MvPolynomial.monomial d 1) k =
        mkF F (MvPolynomial.X i * MvPolynomial.monomial d 1 * liftRealPoly F) (k + 1) := by
      rw [mkF_eq_iff hF, pow_succ]; ring
    rw [heq]
    apply mkF_mem_gammaSub
    have hdeg1 : (MvPolynomial.X i * MvPolynomial.monomial d (1 : Ks)).totalDegree ≤
        1 + (d.sum fun _ e => e) :=
      (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (by rw [MvPolynomial.totalDegree_X])
          (MvPolynomial.totalDegree_monomial_le d (1 : Ks)))
    calc (MvPolynomial.X i * MvPolynomial.monomial d (1 : Ks) * liftRealPoly F).totalDegree
        ≤ (1 + (d.sum fun _ e => e)) + F.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans
            (Nat.add_le_add hdeg1 (totalDegree_liftRealPoly_le F))
      _ ≤ (1 + (F.totalDegree + 1) * k) + F.totalDegree :=
          Nat.add_le_add_right (Nat.add_le_add_left hd.2 1) _
      _ = (F.totalDegree + 1) * (k + 1) := by ring
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma derivOp_mem_gammaSub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (i : Fin n) {k : ℕ} {x : LocMod F} (hx : x ∈ gammaSub F k) :
    derivOp hF i x ∈ gammaSub F (k + 1) := by
  refine Submodule.span_induction
    (p := fun y _ => derivOp hF i y ∈ gammaSub F (k + 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨d, hd, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter] at hd
    rw [derivOp_mkF hF]
    apply mkF_mem_gammaSub
    set g : Rx n := MvPolynomial.monomial d 1
    have hg : g.totalDegree ≤ (F.totalDegree + 1) * k :=
      (MvPolynomial.totalDegree_monomial_le d (1 : Ks)).trans hd.2
    have hFdeg : (liftRealPoly F).totalDegree ≤ F.totalDegree := totalDegree_liftRealPoly_le F
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (MvPolynomial.pderiv i g * liftRealPoly F).totalDegree
          ≤ g.totalDegree + F.totalDegree :=
            (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add (totalDegree_pderiv_le i g) hFdeg)
        _ ≤ (F.totalDegree + 1) * (k + 1) := by linarith
    · calc ((sKs - (k : Ks)) • (g * MvPolynomial.pderiv i (liftRealPoly F))).totalDegree
          ≤ (g * MvPolynomial.pderiv i (liftRealPoly F)).totalDegree :=
            MvPolynomial.totalDegree_smul_le _ _
        _ ≤ g.totalDegree + F.totalDegree :=
            (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add le_rfl ((totalDegree_pderiv_le i _).trans hFdeg))
        _ ≤ (F.totalDegree + 1) * (k + 1) := by linarith
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma weylMon_mem_gammaSub {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    ∀ (d : ℕ) {β α : Fin n → ℕ}, weylDeg (β, α) = d →
      ∀ {k : ℕ} {x : LocMod F}, x ∈ gammaSub F k → weylMon hF β α x ∈ gammaSub F (k + d)
  | 0, β, α, hd, k, x, hx => by
    have hβ : β = 0 := by
      ext i
      have h1 : ∑ j, β j = 0 := (Nat.add_eq_zero_iff.mp hd).1
      exact Finset.sum_eq_zero_iff.mp h1 i (Finset.mem_univ i)
    have hα : α = 0 := by
      ext i
      have h2 : ∑ j, α j = 0 := (Nat.add_eq_zero_iff.mp hd).2
      exact Finset.sum_eq_zero_iff.mp h2 i (Finset.mem_univ i)
    subst hβ; subst hα
    rw [weylMon_zero_zero, Module.End.one_apply, add_zero]
    exact hx
  | d + 1, β, α, hd, k, x, hx => by
    by_cases hβ0 : ∃ i, 0 < β i
    · obtain ⟨i, hi⟩ := hβ0
      let β' := Function.update β i (β i - 1)
      have hupd : Function.update β' i (β' i + 1) = β := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [β', Function.update_self]; omega
        · simp only [β', Function.update_of_ne hji]
      have hdeg' : weylDeg (β', α) = d := by
        unfold weylDeg at hd ⊢
        have hs : ∑ j, β j = ∑ j, β' j + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ β' (Finset.mem_univ i)]
          have her : ∑ j ∈ Finset.univ.erase i, β j = ∑ j ∈ Finset.univ.erase i, β' j :=
            Finset.sum_congr rfl fun j hj =>
              (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
          rw [her]; simp only [β', Function.update_self]; omega
        linarith
      have heq : weylMon hF β α = mulOp F i * weylMon hF β' α := by
        rw [mulOp_weylMon, hupd]
      rw [heq, Module.End.mul_apply, ← add_assoc]
      exact mulOp_mem_gammaSub hF i (weylMon_mem_gammaSub hF d hdeg' hx)
    · have hα0 : ∃ i, 0 < α i := by
        by_contra hno
        have hs1 : ∑ j, β j = 0 := Finset.sum_eq_zero fun j _ => by
          by_contra hj; exact hβ0 ⟨j, Nat.pos_of_ne_zero hj⟩
        have hs2 : ∑ j, α j = 0 := Finset.sum_eq_zero fun j _ => by
          by_contra hj; exact hno ⟨j, Nat.pos_of_ne_zero hj⟩
        unfold weylDeg at hd; linarith
      obtain ⟨i, hi⟩ := hα0
      let α' := Function.update α i (α i - 1)
      have hupd : Function.update α' i (α' i + 1) = α := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [α', Function.update_self]; omega
        · simp only [α', Function.update_of_ne hji]
      have hdeg' : weylDeg (β, α') = d := by
        unfold weylDeg at hd ⊢
        have hs : ∑ j, α j = ∑ j, α' j + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ α' (Finset.mem_univ i)]
          have her : ∑ j ∈ Finset.univ.erase i, α j = ∑ j ∈ Finset.univ.erase i, α' j :=
            Finset.sum_congr rfl fun j hj =>
              (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
          rw [her]; simp only [α', Function.update_self]; omega
        linarith
      have heq : weylMon hF β α = weylMon hF β α' * derivOp hF i := by
        rw [weylMon_derivOp, hupd]
      rw [heq, Module.End.mul_apply, show k + (d + 1) = (k + 1) + d by omega]
      exact weylMon_mem_gammaSub hF d hdeg' (derivOp_mem_gammaSub hF i hx)

private lemma weylMon_mem_gammaSub_le {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {d k : ℕ} {β α : Fin n → ℕ} (hd : weylDeg (β, α) ≤ d) {x : LocMod F}
    (hx : x ∈ gammaSub F k) :
    weylMon hF β α x ∈ gammaSub F (k + d) :=
  gammaSub_mono hF (Nat.add_le_add_left hd k) (weylMon_mem_gammaSub hF _ rfl hx)

private lemma gammaSub_exhaust {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (x : LocMod F) : ∃ k : ℕ, x ∈ gammaSub F k := by
  obtain ⟨g, r, rfl⟩ := exists_mkF F x
  let k := max r g.totalDegree
  refine ⟨k, ?_⟩
  have hrk : r ≤ k := le_max_left _ _
  have hgk : g.totalDegree ≤ k := le_max_right _ _
  have heq : mkF F g r = mkF F (g * liftRealPoly F ^ (k - r)) k := by
    rw [mkF_eq_iff hF, mul_assoc, ← pow_add, Nat.sub_add_cancel hrk]
  rw [heq]
  apply mkF_mem_gammaSub
  calc (g * liftRealPoly F ^ (k - r)).totalDegree
      ≤ g.totalDegree + (liftRealPoly F ^ (k - r)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ k + (k - r) * F.totalDegree :=
        Nat.add_le_add hgk ((MvPolynomial.totalDegree_pow _ _).trans
          (Nat.mul_le_mul_left _ (totalDegree_liftRealPoly_le F)))
    _ ≤ k + k * F.totalDegree :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le k r)) k
    _ = (F.totalDegree + 1) * k := by ring

/-- A `Ks`-submodule of `LocMod F` is Weyl-invariant if closed under all `xᵢ` and `∂ᵢ`. -/
private def IsWeylInv {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (A : Submodule Ks (LocMod F)) : Prop :=
  ∀ i : Fin n, (∀ x ∈ A, mulOp F i x ∈ A) ∧ (∀ x ∈ A, derivOp hF i x ∈ A)

private lemma IsWeylInv.weylMon_mem {n : ℕ} {F : MvPolynomial (Fin n) ℝ} {hF : F ≠ 0}
    {A : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) :
    ∀ (d : ℕ) {β α : Fin n → ℕ}, weylDeg (β, α) = d →
      ∀ {x : LocMod F}, x ∈ A → weylMon hF β α x ∈ A
  | 0, β, α, hd, x, hx => by
    have hβ : β = 0 := by
      ext i
      have h1 : ∑ j, β j = 0 := (Nat.add_eq_zero_iff.mp hd).1
      exact Finset.sum_eq_zero_iff.mp h1 i (Finset.mem_univ i)
    have hα : α = 0 := by
      ext i
      have h2 : ∑ j, α j = 0 := (Nat.add_eq_zero_iff.mp hd).2
      exact Finset.sum_eq_zero_iff.mp h2 i (Finset.mem_univ i)
    subst hβ; subst hα
    rw [weylMon_zero_zero, Module.End.one_apply]
    exact hx
  | d + 1, β, α, hd, x, hx => by
    by_cases hβ0 : ∃ i, 0 < β i
    · obtain ⟨i, hi⟩ := hβ0
      let β' := Function.update β i (β i - 1)
      have hupd : Function.update β' i (β' i + 1) = β := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [β', Function.update_self]; omega
        · simp only [β', Function.update_of_ne hji]
      have hdeg' : weylDeg (β', α) = d := by
        unfold weylDeg at hd ⊢
        have hs : ∑ j, β j = ∑ j, β' j + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ β' (Finset.mem_univ i)]
          have her : ∑ j ∈ Finset.univ.erase i, β j = ∑ j ∈ Finset.univ.erase i, β' j :=
            Finset.sum_congr rfl fun j hj =>
              (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
          rw [her]; simp only [β', Function.update_self]; omega
        linarith
      have heq : weylMon hF β α = mulOp F i * weylMon hF β' α := by rw [mulOp_weylMon, hupd]
      rw [heq, Module.End.mul_apply]
      exact (hA i).1 _ (hA.weylMon_mem d hdeg' hx)
    · have hα0 : ∃ i, 0 < α i := by
        by_contra hno
        have hs1 : ∑ j, β j = 0 := Finset.sum_eq_zero fun j _ => by
          by_contra hj; exact hβ0 ⟨j, Nat.pos_of_ne_zero hj⟩
        have hs2 : ∑ j, α j = 0 := Finset.sum_eq_zero fun j _ => by
          by_contra hj; exact hno ⟨j, Nat.pos_of_ne_zero hj⟩
        unfold weylDeg at hd; linarith
      obtain ⟨i, hi⟩ := hα0
      let α' := Function.update α i (α i - 1)
      have hupd : Function.update α' i (α' i + 1) = α := by
        ext j
        by_cases hji : j = i
        · subst hji; simp only [α', Function.update_self]; omega
        · simp only [α', Function.update_of_ne hji]
      have hdeg' : weylDeg (β, α') = d := by
        unfold weylDeg at hd ⊢
        have hs : ∑ j, α j = ∑ j, α' j + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ α' (Finset.mem_univ i)]
          have her : ∑ j ∈ Finset.univ.erase i, α j = ∑ j ∈ Finset.univ.erase i, α' j :=
            Finset.sum_congr rfl fun j hj =>
              (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
          rw [her]; simp only [α', Function.update_self]; omega
        linarith
      have heq : weylMon hF β α = weylMon hF β α' * derivOp hF i := by rw [weylMon_derivOp, hupd]
      rw [heq, Module.End.mul_apply]
      exact hA.weylMon_mem d hdeg' ((hA i).2 _ hx)

/-- Joseph's commutator-induction lemma on filtered Weyl-module subquotients. -/
private lemma joseph_vanishing {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {A B : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) (hB : IsWeylInv hF B)
    {v₀ : LocMod F} (hvA : v₀ ∈ A) (hvB : v₀ ∉ B) {k₀ : ℕ} (hvk : v₀ ∈ gammaSub F k₀) :
    ∀ (k : ℕ) (c : (Fin n → ℕ) × (Fin n → ℕ) → Ks),
      (∀ x ∈ A ⊓ gammaSub F (k + k₀),
        (∑ p ∈ weylIdx n k, c p • weylMon hF p.1 p.2) x ∈ B) →
      ∀ p ∈ weylIdx n k, c p = 0
  | 0, c, hkill, p, hp => by
    rw [mem_weylIdx, Nat.le_zero] at hp
    have hp0 : p = (0, 0) := by
      rcases p with ⟨β, α⟩
      have h1 : β = 0 := funext fun i =>
        Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hp).1
          i (Finset.mem_univ i)
      have h2 : α = 0 := funext fun i =>
        Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hp).2
          i (Finset.mem_univ i)
      rw [h1, h2]
    have hidx : weylIdx n 0 = {(0, 0)} := by
      ext q
      simp only [mem_weylIdx, Nat.le_zero, Finset.mem_singleton]
      constructor
      · intro hq
        rcases q with ⟨β, α⟩
        have h1 : β = 0 := funext fun i =>
          Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hq).1 i (Finset.mem_univ i)
        have h2 : α = 0 := funext fun i =>
          Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hq).2 i (Finset.mem_univ i)
        rw [h1, h2]
      · rintro rfl
        simp only [weylDeg, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    have hv := hkill v₀ ⟨hvA, by rwa [zero_add]⟩
    rw [hidx, Finset.sum_singleton, weylMon_zero_zero, LinearMap.smul_apply,
      Module.End.one_apply] at hv
    subst hp0
    by_contra hc0
    exact hvB ((Submodule.smul_mem_iff B hc0).mp hv)
  | k + 1, c, hkill, p, hp => by
    let T : Module.End Ks (LocMod F) := ∑ q ∈ weylIdx n (k + 1), c q • weylMon hF q.1 q.2
    have htop_α : ∀ (i : Fin n) (q : (Fin n → ℕ) × (Fin n → ℕ)),
        q ∈ weylIdx n k →
          ((q.2 i + 1 : ℕ) : Ks) * c (q.1, Function.update q.2 i (q.2 i + 1)) = 0 := by
      intro i q hq
      let c' : (Fin n → ℕ) × (Fin n → ℕ) → Ks := fun r =>
        ((r.2 i + 1 : ℕ) : Ks) * c (r.1, Function.update r.2 i (r.2 i + 1))
      have hcomm : T * mulOp F i - mulOp F i * T =
          ∑ r ∈ weylIdx n k, c' r • weylMon hF r.1 r.2 := by
        simp only [T, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, weylMon_comm_mulOp,
          smul_smul]
        let Spos := (weylIdx n (k + 1)).filter (fun u => 0 < u.2 i)
        have hdrop : ∑ u ∈ weylIdx n (k + 1),
              (c u * (u.2 i : Ks)) • weylMon hF u.1 (Function.update u.2 i (u.2 i - 1)) =
            ∑ u ∈ Spos,
              (c u * (u.2 i : Ks)) • weylMon hF u.1 (Function.update u.2 i (u.2 i - 1)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu => ?_
          simp only [Spos, Finset.mem_filter, hu, true_and, not_lt, Nat.le_zero] at hnu
          simp only [hnu, Nat.cast_zero, mul_zero, zero_smul]
        rw [hdrop]
        refine Finset.sum_bij (fun u _ => (u.1, Function.update u.2 i (u.2 i - 1))) ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Spos, Finset.mem_filter, mem_weylIdx] at hu
          rw [mem_weylIdx, weylDeg]
          have hsum : ∑ j, u.2 j = ∑ j, Function.update u.2 i (u.2 i - 1) j + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ (Function.update u.2 i (u.2 i - 1)) (Finset.mem_univ i)]
            have her : ∑ j ∈ Finset.univ.erase i, u.2 j =
                ∑ j ∈ Finset.univ.erase i, Function.update u.2 i (u.2 i - 1) j :=
              Finset.sum_congr rfl fun j hj =>
                (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
            rw [her, Function.update_self]; have := hu.2; omega
          have h0 := hu.1; unfold weylDeg at h0; linarith
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [Spos, Finset.mem_filter] at hu₁ hu₂
          simp only [Prod.mk.injEq] at heq
          ext j
          · exact congr_fun heq.1 j
          · by_cases hji : j = i
            · subst hji
              have h0 := congr_fun heq.2 j
              simp only [Function.update_self] at h0
              have := hu₁.2; have := hu₂.2; omega
            · have h0 := congr_fun heq.2 j
              simpa only [Function.update_of_ne hji] using h0
        · intro r hr
          refine ⟨(r.1, Function.update r.2 i (r.2 i + 1)), ?_, ?_⟩
          · simp only [Spos, Finset.mem_filter, mem_weylIdx, Function.update_self,
              Nat.succ_pos', and_true]
            rw [mem_weylIdx] at hr
            unfold weylDeg at hr ⊢
            have hsum : ∑ j, Function.update r.2 i (r.2 i + 1) j = ∑ j, r.2 j + 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ r.2 (Finset.mem_univ i), Function.update_self]
              have her : ∑ j ∈ Finset.univ.erase i, Function.update r.2 i (r.2 i + 1) j =
                  ∑ j ∈ Finset.univ.erase i, r.2 j :=
                Finset.sum_congr rfl fun j hj =>
                  Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
              rw [her]; omega
            linarith
          · ext j
            · rfl
            · by_cases hji : j = i
              · subst hji; simp only [Function.update_self, Nat.add_sub_cancel]
              · simp only [Function.update_of_ne hji]
        · intro u hu
          simp only [Spos, Finset.mem_filter] at hu
          have hpos : 0 < u.2 i := hu.2
          have hupd : Function.update (Function.update u.2 i (u.2 i - 1)) i
              (Function.update u.2 i (u.2 i - 1) i + 1) = u.2 := by
            ext j
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; omega
            · simp only [Function.update_of_ne hji]
          congr 1; dsimp only [c']
          rw [hupd, Function.update_self, Nat.sub_add_cancel hpos, mul_comm]
      have hkill' : ∀ x ∈ A ⊓ gammaSub F (k + k₀),
          (∑ r ∈ weylIdx n k, c' r • weylMon hF r.1 r.2) x ∈ B := by
        intro x ⟨hxA, hxk⟩
        rw [← hcomm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
        have h1 : T (mulOp F i x) ∈ B := hkill _ ⟨(hA i).1 x hxA, by
          rw [show k + 1 + k₀ = k + k₀ + 1 by omega]; exact mulOp_mem_gammaSub hF i hxk⟩
        have h2 : mulOp F i (T x) ∈ B := (hB i).1 _ (hkill x ⟨hxA,
          gammaSub_mono hF (by omega) hxk⟩)
        exact Submodule.sub_mem B h1 h2
      exact joseph_vanishing hF hA hB hvA hvB hvk k c' hkill' q hq
    have htop_β : ∀ (i : Fin n) (q : (Fin n → ℕ) × (Fin n → ℕ)),
        q ∈ weylIdx n k →
          ((q.1 i + 1 : ℕ) : Ks) * c (Function.update q.1 i (q.1 i + 1), q.2) = 0 := by
      intro i q hq
      let c' : (Fin n → ℕ) × (Fin n → ℕ) → Ks := fun r =>
        ((r.1 i + 1 : ℕ) : Ks) * c (Function.update r.1 i (r.1 i + 1), r.2)
      have hcomm : derivOp hF i * T - T * derivOp hF i =
          ∑ r ∈ weylIdx n k, c' r • weylMon hF r.1 r.2 := by
        simp only [T, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, weylMon_comm_derivOp,
          smul_smul]
        let Spos := (weylIdx n (k + 1)).filter (fun u => 0 < u.1 i)
        have hdrop : ∑ u ∈ weylIdx n (k + 1),
              (c u * (u.1 i : Ks)) • weylMon hF (Function.update u.1 i (u.1 i - 1)) u.2 =
            ∑ u ∈ Spos,
              (c u * (u.1 i : Ks)) • weylMon hF (Function.update u.1 i (u.1 i - 1)) u.2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnu => ?_
          simp only [Spos, Finset.mem_filter, hu, true_and, not_lt, Nat.le_zero] at hnu
          simp only [hnu, Nat.cast_zero, mul_zero, zero_smul]
        rw [hdrop]
        refine Finset.sum_bij (fun u _ => (Function.update u.1 i (u.1 i - 1), u.2)) ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Spos, Finset.mem_filter, mem_weylIdx] at hu
          rw [mem_weylIdx, weylDeg]
          have hsum : ∑ j, u.1 j = ∑ j, Function.update u.1 i (u.1 i - 1) j + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ (Function.update u.1 i (u.1 i - 1)) (Finset.mem_univ i)]
            have her : ∑ j ∈ Finset.univ.erase i, u.1 j =
                ∑ j ∈ Finset.univ.erase i, Function.update u.1 i (u.1 i - 1) j :=
              Finset.sum_congr rfl fun j hj =>
                (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
            rw [her, Function.update_self]; have := hu.2; omega
          have h0 := hu.1; unfold weylDeg at h0; linarith
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [Spos, Finset.mem_filter] at hu₁ hu₂
          simp only [Prod.mk.injEq] at heq
          ext j
          · by_cases hji : j = i
            · subst hji
              have h0 := congr_fun heq.1 j
              simp only [Function.update_self] at h0
              have := hu₁.2; have := hu₂.2; omega
            · have h0 := congr_fun heq.1 j
              simpa only [Function.update_of_ne hji] using h0
          · exact congr_fun heq.2 j
        · intro r hr
          refine ⟨(Function.update r.1 i (r.1 i + 1), r.2), ?_, ?_⟩
          · simp only [Spos, Finset.mem_filter, mem_weylIdx, Function.update_self,
              Nat.succ_pos', and_true]
            rw [mem_weylIdx] at hr
            unfold weylDeg at hr ⊢
            have hsum : ∑ j, Function.update r.1 i (r.1 i + 1) j = ∑ j, r.1 j + 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ r.1 (Finset.mem_univ i), Function.update_self]
              have her : ∑ j ∈ Finset.univ.erase i, Function.update r.1 i (r.1 i + 1) j =
                  ∑ j ∈ Finset.univ.erase i, r.1 j :=
                Finset.sum_congr rfl fun j hj =>
                  Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
              rw [her]; omega
            linarith
          · ext j
            · by_cases hji : j = i
              · subst hji; simp only [Function.update_self, Nat.add_sub_cancel]
              · simp only [Function.update_of_ne hji]
            · rfl
        · intro u hu
          simp only [Spos, Finset.mem_filter] at hu
          have hpos : 0 < u.1 i := hu.2
          have hupd : Function.update (Function.update u.1 i (u.1 i - 1)) i
              (Function.update u.1 i (u.1 i - 1) i + 1) = u.1 := by
            ext j
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; omega
            · simp only [Function.update_of_ne hji]
          congr 1; dsimp only [c']
          rw [hupd, Function.update_self, Nat.sub_add_cancel hpos, mul_comm]
      have hkill' : ∀ x ∈ A ⊓ gammaSub F (k + k₀),
          (∑ r ∈ weylIdx n k, c' r • weylMon hF r.1 r.2) x ∈ B := by
        intro x ⟨hxA, hxk⟩
        rw [← hcomm, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
        have h1 : derivOp hF i (T x) ∈ B := (hB i).2 _ (hkill x ⟨hxA,
          gammaSub_mono hF (by omega) hxk⟩)
        have h2 : T (derivOp hF i x) ∈ B := hkill _ ⟨(hA i).2 x hxA, by
          rw [show k + 1 + k₀ = k + k₀ + 1 by omega]; exact derivOp_mem_gammaSub hF i hxk⟩
        exact Submodule.sub_mem B h1 h2
      exact joseph_vanishing hF hA hB hvA hvB hvk k c' hkill' q hq
    have hzero_top : ∀ u : (Fin n → ℕ) × (Fin n → ℕ), weylDeg u = k + 1 → c u = 0 := by
      intro u hu
      by_cases h1 : ∃ i, 0 < u.1 i
      · obtain ⟨i, hi⟩ := h1
        let q : (Fin n → ℕ) × (Fin n → ℕ) := (Function.update u.1 i (u.1 i - 1), u.2)
        have hqk : q ∈ weylIdx n k := by
          rw [mem_weylIdx, weylDeg]
          have hs : ∑ j, u.1 j = ∑ j, q.1 j + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ q.1 (Finset.mem_univ i)]
            have her : ∑ j ∈ Finset.univ.erase i, u.1 j = ∑ j ∈ Finset.univ.erase i, q.1 j :=
              Finset.sum_congr rfl fun j hj =>
                (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
            rw [her]; simp only [q, Function.update_self]; omega
          unfold weylDeg at hu; linarith
        have hz := htop_β i q hqk
        have hupd : (Function.update q.1 i (q.1 i + 1), q.2) = u := by
          ext j
          · by_cases hji : j = i
            · subst hji; simp only [q, Function.update_self]; omega
            · simp only [q, Function.update_of_ne hji]
          · rfl
        have hne : ((q.1 i + 1 : ℕ) : Ks) ≠ 0 := natCast_Ks_ne_zero (Nat.succ_ne_zero _)
        rw [hupd] at hz
        exact (mul_eq_zero.mp hz).resolve_left hne
      · have h2 : ∃ i, 0 < u.2 i := by
          by_contra hno
          have hs1 : ∑ j, u.1 j = 0 := Finset.sum_eq_zero fun j _ => by
            by_contra hj; exact h1 ⟨j, Nat.pos_of_ne_zero hj⟩
          have hs2 : ∑ j, u.2 j = 0 := Finset.sum_eq_zero fun j _ => by
            by_contra hj; exact hno ⟨j, Nat.pos_of_ne_zero hj⟩
          unfold weylDeg at hu; linarith
        obtain ⟨i, hi⟩ := h2
        let q : (Fin n → ℕ) × (Fin n → ℕ) := (u.1, Function.update u.2 i (u.2 i - 1))
        have hqk : q ∈ weylIdx n k := by
          rw [mem_weylIdx, weylDeg]
          have hs : ∑ j, u.2 j = ∑ j, q.2 j + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ q.2 (Finset.mem_univ i)]
            have her : ∑ j ∈ Finset.univ.erase i, u.2 j = ∑ j ∈ Finset.univ.erase i, q.2 j :=
              Finset.sum_congr rfl fun j hj =>
                (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
            rw [her]; simp only [q, Function.update_self]; omega
          unfold weylDeg at hu; linarith
        have hz := htop_α i q hqk
        have hupd : (q.1, Function.update q.2 i (q.2 i + 1)) = u := by
          ext j
          · rfl
          · by_cases hji : j = i
            · subst hji; simp only [q, Function.update_self]; omega
            · simp only [q, Function.update_of_ne hji]
        have hne : ((q.2 i + 1 : ℕ) : Ks) ≠ 0 := natCast_Ks_ne_zero (Nat.succ_ne_zero _)
        rw [hupd] at hz
        exact (mul_eq_zero.mp hz).resolve_left hne
    have hTeq : T = ∑ r ∈ weylIdx n k, c r • weylMon hF r.1 r.2 := by
      symm
      refine Finset.sum_subset (fun r hr => mem_weylIdx.mpr ((mem_weylIdx.mp hr).trans
        (Nat.le_succ k))) fun r hr hnr => ?_
      rw [mem_weylIdx] at hr hnr
      rw [hzero_top r (by omega), zero_smul]
    rw [mem_weylIdx] at hp
    by_cases hpk : weylDeg p ≤ k
    · refine joseph_vanishing hF hA hB hvA hvB hvk k c (fun x ⟨hxA, hxk⟩ => ?_)
        p (mem_weylIdx.mpr hpk)
      rw [← hTeq]
      exact hkill x ⟨hxA, gammaSub_mono hF (by omega) hxk⟩
    · exact hzero_top p (by omega)

/-- Bernstein dimension lower bound on any proper Weyl-invariant subquotient `A / B`. -/
private lemma finrank_linearMap_fin {V W : Type*} [AddCommGroup V] [Module Ks V]
    [AddCommGroup W] [Module Ks W] [Module.Finite Ks V] [Module.Finite Ks W] :
    Module.finrank Ks (V →ₗ[Ks] W) = Module.finrank Ks V * Module.finrank Ks W := by
  have heq := LinearEquiv.finrank_eq ((Module.finBasis Ks V).constr Ks (M' := W))
  rw [← heq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private noncomputable def weylSubqStep {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {A : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) {k₀ k N : ℕ} (hk : 2 * k + k₀ ≤ N)
    (c : weylIdx n k → Ks) :
    ↥(A ⊓ gammaSub F (k + k₀)) →ₗ[Ks] ↥(A ⊓ gammaSub F N) where
  toFun x :=
    ⟨∑ p : weylIdx n k, c p • weylMon hF p.1.1 p.1.2 x.1,
      ⟨Submodule.sum_mem A fun p _ => Submodule.smul_mem A _ (hA.weylMon_mem _ rfl x.2.1),
       Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
         (gammaSub_mono hF (show k + k₀ + k ≤ N by omega)
           (weylMon_mem_gammaSub_le hF (mem_weylIdx.mp p.2) x.2.2))⟩⟩
  map_add' x y := Subtype.ext (by
    simp only [Submodule.coe_add, map_add, smul_add, Finset.sum_add_distrib])
  map_smul' r x := Subtype.ext (by
    simp only [SetLike.val_smul, map_smul, smul_comm _ r, ← Finset.smul_sum, RingHom.id_apply])

private lemma exists_injective_weylSubq {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {A B : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) (hB : IsWeylInv hF B)
    {v₀ : LocMod F} (hvA : v₀ ∈ A) (hvB : v₀ ∉ B) {k₀ : ℕ} (hvk : v₀ ∈ gammaSub F k₀)
    (k N : ℕ) (hk : 2 * k + k₀ ≤ N) :
    ∃ J : (weylIdx n k → Ks) →ₗ[Ks]
        ((↥(A ⊓ gammaSub F (k + k₀)) ⧸ B.comap (A ⊓ gammaSub F (k + k₀)).subtype) →ₗ[Ks]
         (↥(A ⊓ gammaSub F N) ⧸ B.comap (A ⊓ gammaSub F N).subtype)),
      Function.Injective J := by
  have hmapB : ∀ (c : weylIdx n k → Ks),
      B.comap (A ⊓ gammaSub F (k + k₀)).subtype ≤
        (B.comap (A ⊓ gammaSub F N).subtype).comap (weylSubqStep hF hA hk c) := by
    intro c x hx
    exact Submodule.sum_mem B fun p _ => Submodule.smul_mem B _ (hB.weylMon_mem _ rfl hx)
  refine ⟨
    { toFun := fun c => Submodule.mapQ _ _ (weylSubqStep hF hA hk c) (hmapB c)
      map_add' := fun c₁ c₂ => by
        refine LinearMap.ext fun q0 => Submodule.Quotient.induction_on _ q0 fun x => ?_
        rw [LinearMap.add_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
          Submodule.mapQ_apply, ← Submodule.Quotient.mk_add]
        refine congr_arg Submodule.Quotient.mk (Subtype.ext ?_)
        simp only [weylSubqStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_smul,
          Finset.sum_add_distrib, Submodule.coe_add]
      map_smul' := fun r c => by
        refine LinearMap.ext fun q0 => Submodule.Quotient.induction_on _ q0 fun x => ?_
        rw [RingHom.id_apply, LinearMap.smul_apply, Submodule.mapQ_apply,
          Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul]
        refine congr_arg Submodule.Quotient.mk (Subtype.ext ?_)
        simp only [weylSubqStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_assoc,
          ← Finset.smul_sum, SetLike.val_smul] }, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  classical
  let cExt : (Fin n → ℕ) × (Fin n → ℕ) → Ks := fun p =>
    if hp : p ∈ weylIdx n k then c ⟨p, hp⟩ else 0
  have hsum_eq : (∑ p ∈ weylIdx n k, cExt p • weylMon hF p.1 p.2) =
      ∑ p : weylIdx n k, c p • weylMon hF p.1.1 p.1.2 := by
    rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun p _ => by simp only [cExt, p.2, ↓reduceDIte]
  have hkill : ∀ x ∈ A ⊓ gammaSub F (k + k₀),
      (∑ p ∈ weylIdx n k, cExt p • weylMon hF p.1 p.2) x ∈ B := by
    intro x hx
    rw [hsum_eq, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    have h0 := LinearMap.congr_fun hc (Submodule.Quotient.mk ⟨x, hx⟩)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.mapQ_apply, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  ext p
  rw [Pi.zero_apply]
  have hz : cExt p.1 = 0 := joseph_vanishing hF hA hB hvA hvB hvk k cExt hkill p.1 p.2
  simpa only [cExt, p.2, ↓reduceDIte] using hz

private lemma finrank_comap_inf {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A B : Submodule R M} (hBA : B ≤ A) (G : Submodule R M) :
    Module.finrank R ↥(B.comap (A ⊓ G).subtype) = Module.finrank R ↥(B ⊓ G) :=
  LinearEquiv.finrank_eq
    { toFun := fun x => ⟨x.1.1, ⟨x.2, x.1.2.2⟩⟩
      invFun := fun y => ⟨⟨y.1, ⟨hBA y.2.1, y.2.2⟩⟩, y.2.1⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }

private lemma injective_mapQ_inclusion {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {U₁ U₂ : Submodule R M} (B : Submodule R M) (h : U₁ ≤ U₂) :
    Function.Injective
      (Submodule.mapQ (B.comap U₁.subtype) (B.comap U₂.subtype)
        (Submodule.inclusion h) (fun _ hx => hx)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q0
  refine Submodule.Quotient.induction_on _ q0 (fun x hq => ?_)
  have hx : Submodule.Quotient.mk (p := B.comap U₂.subtype) (Submodule.inclusion h x) = 0 :=
    LinearMap.mem_ker.mp hq
  rw [Submodule.Quotient.mk_eq_zero] at hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

private lemma card_le_finrank_quot_sq {M ι : Type*} [AddCommGroup M] [Module Ks M]
    [Fintype ι] {U₁ U₂ : Submodule Ks M} (B : Submodule Ks M) (h : U₁ ≤ U₂)
    [Module.Finite Ks U₁] [Module.Finite Ks U₂]
    (J : (ι → Ks) →ₗ[Ks]
      ((↥U₁ ⧸ B.comap U₁.subtype) →ₗ[Ks] (↥U₂ ⧸ B.comap U₂.subtype)))
    (hJ : Function.Injective J) :
    Fintype.card ι ≤ (Module.finrank Ks (↥U₂ ⧸ B.comap U₂.subtype)) ^ 2 := by
  have hd1 : Module.finrank Ks (↥U₁ ⧸ B.comap U₁.subtype) ≤
      Module.finrank Ks (↥U₂ ⧸ B.comap U₂.subtype) :=
    LinearMap.finrank_le_finrank_of_injective (injective_mapQ_inclusion B h)
  have h1 : Fintype.card ι = Module.finrank Ks (ι → Ks) := (Module.finrank_pi (R := Ks)).symm
  have h2 : Module.finrank Ks (ι → Ks) ≤
      Module.finrank Ks ((↥U₁ ⧸ B.comap U₁.subtype) →ₗ[Ks] (↥U₂ ⧸ B.comap U₂.subtype)) :=
    LinearMap.finrank_le_finrank_of_injective hJ
  have h3 : Module.finrank Ks ((↥U₁ ⧸ B.comap U₁.subtype) →ₗ[Ks] (↥U₂ ⧸ B.comap U₂.subtype)) =
      Module.finrank Ks (↥U₁ ⧸ B.comap U₁.subtype) *
        Module.finrank Ks (↥U₂ ⧸ B.comap U₂.subtype) := finrank_linearMap_fin
  rw [sq]
  exact (h1.trans_le (h2.trans_eq h3)).trans (Nat.mul_le_mul_right _ hd1)

private lemma finrank_add_le_of_sq_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {A B G : Submodule K M} (hBA : B ≤ A) [Module.Finite K ↥(A ⊓ G)] {m : ℕ}
    (hm : m ^ 2 ≤ (Module.finrank K (↥(A ⊓ G) ⧸ B.comap (A ⊓ G).subtype)) ^ 2) :
    m + Module.finrank K ↥(B ⊓ G) ≤ Module.finrank K ↥(A ⊓ G) := by
  have hle : m ≤ Module.finrank K (↥(A ⊓ G) ⧸ B.comap (A ⊓ G).subtype) := by
    by_contra hlt
    have := Nat.pow_lt_pow_left (not_le.mp hlt) (by norm_num : 2 ≠ 0)
    omega
  have hVN := finrank_comap_inf hBA G
  have hadd := Submodule.finrank_quotient_add_finrank (B.comap (A ⊓ G).subtype)
  omega

private lemma subquotient_finrank_lower {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    {A B : Submodule Ks (LocMod F)} (hBA : B ≤ A) (hA : IsWeylInv hF A) (hB : IsWeylInv hF B)
    (hproper : ¬ A ≤ B) :
    ∃ k₀ : ℕ, ∀ q : ℕ, max 1 k₀ ≤ q →
      q ^ n + Module.finrank Ks ↥(B ⊓ gammaSub F ((4 * n + 1) * q)) ≤
        Module.finrank Ks ↥(A ⊓ gammaSub F ((4 * n + 1) * q)) := by
  have hex : ∃ v₀ ∈ A, v₀ ∉ B := by
    by_contra hno
    exact hproper fun x hx => by
      by_contra hxB; exact hno ⟨x, hx, hxB⟩
  obtain ⟨v₀, hvA, hvB⟩ := hex
  obtain ⟨k₀, hvk⟩ := gammaSub_exhaust hF v₀
  refine ⟨k₀, fun q hq => ?_⟩
  have hq1 : 1 ≤ q := (le_max_left 1 k₀).trans hq
  have hqk : k₀ ≤ q := (le_max_right 1 k₀).trans hq
  have hstep : ∀ k N : ℕ, k = 2 * n * q → k + k₀ ≤ N → 2 * k + k₀ ≤ N →
      q ^ n + Module.finrank Ks ↥(B ⊓ gammaSub F N) ≤
        Module.finrank Ks ↥(A ⊓ gammaSub F N) := by
    intro k N hk_eq hk1 hk2
    have : Module.Finite Ks (gammaSub F (k + k₀)) := gammaSub_finite F (k + k₀)
    have : Module.Finite Ks (gammaSub F N) := gammaSub_finite F N
    have : Module.Finite Ks ↥(A ⊓ gammaSub F (k + k₀)) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective _)
    have : Module.Finite Ks ↥(A ⊓ gammaSub F N) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective _)
    obtain ⟨J, hJ⟩ := exists_injective_weylSubq hF hA hB hvA hvB hvk k N hk2
    have hcard : Fintype.card ↥(weylIdx n k) ≤
        (Module.finrank Ks (↥(A ⊓ gammaSub F N) ⧸ B.comap (A ⊓ gammaSub F N).subtype)) ^ 2 :=
      card_le_finrank_quot_sq B (inf_le_inf_left A (gammaSub_mono hF hk1)) J hJ
    rw [Fintype.card_coe] at hcard
    have hqn2 : (q ^ n) ^ 2 ≤ (weylIdx n k).card := by
      rw [← pow_mul, mul_comm n 2, hk_eq]
      exact card_weylIdx_ge n q
    exact finrank_add_le_of_sq_le hBA (hqn2.trans hcard)
  exact hstep (2 * n * q) ((4 * n + 1) * q) rfl (by nlinarith) (by nlinarith)

/-- The cyclic Weyl submodule `Aₙ(K) · (F^j Fˢ)` of `LocMod F`. -/
private noncomputable def cyclicWeyl {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (j : ℕ) : Submodule Ks (LocMod F) :=
  Submodule.span Ks
    {weylMon hF p.1 p.2 (mkF F (liftRealPoly F ^ j) 0) | p : (Fin n → ℕ) × (Fin n → ℕ)}

private lemma isWeylInv_cyclicWeyl {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (j : ℕ) :
    IsWeylInv hF (cyclicWeyl hF j) := by
  intro i
  constructor
  · intro x hx
    refine Submodule.span_induction
      (p := fun y _ => mulOp F i y ∈ cyclicWeyl hF j) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨β, α⟩, rfl⟩
      rw [← Module.End.mul_apply, mulOp_weylMon]
      exact Submodule.subset_span ⟨(Function.update β i (β i + 1), α), rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  · intro x hx
    refine Submodule.span_induction
      (p := fun y _ => derivOp hF i y ∈ cyclicWeyl hF j) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨β, α⟩, rfl⟩
      have hrel : derivOp hF i * weylMon hF β α =
          weylMon hF β (Function.update α i (α i + 1)) +
            (β i : Ks) • weylMon hF (Function.update β i (β i - 1)) α := by
        rw [← weylMon_derivOp, ← weylMon_comm_derivOp]
        abel
      rw [← Module.End.mul_apply, hrel, LinearMap.add_apply, LinearMap.smul_apply]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨(β, Function.update α i (α i + 1)), rfl⟩
      · exact Submodule.subset_span ⟨(Function.update β i (β i - 1), α), rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

private lemma poly_mul_mem_of_isWeylInv {n : ℕ} {F : MvPolynomial (Fin n) ℝ} {hF : F ≠ 0}
    {A : Submodule Ks (LocMod F)} (hA : IsWeylInv hF A) (g : Rx n)
    {x : LocMod F} (hx : x ∈ A) :
    algebraMap (Rx n) (LocMod F) g * x ∈ A := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have hsm : algebraMap (Rx n) (LocMod F) (MvPolynomial.C c) * x = c • x := by
      rw [Algebra.smul_def]; rfl
    rw [hsm]; exact Submodule.smul_mem A c hx
  | add p q hp hq =>
    rw [map_add, add_mul]; exact Submodule.add_mem A hp hq
  | mul_X p i hp =>
    rw [map_mul, mul_comm (algebraMap _ _ p), mul_assoc]
    exact (hA i).1 _ hp

private lemma cyclicWeyl_antitone {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (j : ℕ) :
    cyclicWeyl hF (j + 1) ≤ cyclicWeyl hF j := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨β, α⟩, rfl⟩
  refine (isWeylInv_cyclicWeyl hF j).weylMon_mem _ rfl ?_
  have hgen : mkF F (liftRealPoly F ^ j) 0 ∈ cyclicWeyl hF j := by
    refine Submodule.subset_span ⟨((0, 0) : (Fin n → ℕ) × (Fin n → ℕ)), ?_⟩
    simp only [weylMon_zero_zero, Module.End.one_apply]
  have hmul : mkF F (liftRealPoly F ^ (j + 1)) 0 =
      algebraMap (Rx n) (LocMod F) (liftRealPoly F) * mkF F (liftRealPoly F ^ j) 0 := by
    rw [mkF, mkF, IsLocalization.mk'_eq_mul_mk'_one,
      IsLocalization.mk'_eq_mul_mk'_one (liftRealPoly F ^ j), ← mul_assoc, ← map_mul, pow_succ']
  rw [hmul]
  exact poly_mul_mem_of_isWeylInv (isWeylInv_cyclicWeyl hF j) (liftRealPoly F) hgen

/-- Stabilization of the descending chain `Aₙ(K) · (F^j Fˢ)`. -/
private lemma exists_cyclicWeyl_stabilize {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) :
    ∃ j : ℕ, mkF F (liftRealPoly F ^ j) 0 ∈ cyclicWeyl hF (j + 1) := by
  let L := ((F.totalDegree + 1) * (4 * n + 1) + 1) ^ n
  by_contra hno
  have hproper : ∀ j : ℕ, ¬ cyclicWeyl hF j ≤ cyclicWeyl hF (j + 1) := by
    intro j hle
    apply hno
    refine ⟨j, hle ?_⟩
    refine Submodule.subset_span ⟨((0, 0) : (Fin n → ℕ) × (Fin n → ℕ)), ?_⟩
    simp only [weylMon_zero_zero, Module.End.one_apply]
  have hstep : ∀ j : ℕ, ∃ k₀ : ℕ, ∀ q : ℕ, max 1 k₀ ≤ q →
      q ^ n + Module.finrank Ks ↥(cyclicWeyl hF (j + 1) ⊓ gammaSub F ((4 * n + 1) * q)) ≤
        Module.finrank Ks ↥(cyclicWeyl hF j ⊓ gammaSub F ((4 * n + 1) * q)) := fun j =>
    subquotient_finrank_lower hF (cyclicWeyl_antitone hF j)
      (isWeylInv_cyclicWeyl hF j) (isWeylInv_cyclicWeyl hF (j + 1)) (hproper j)
  choose kfn hkfn using hstep
  let q : ℕ := 1 + (Finset.range (L + 1)).sup kfn
  have hq1 : 1 ≤ q := Nat.le_add_right 1 _
  let N := (4 * n + 1) * q
  have htel : ∀ m : ℕ, m ≤ L + 1 →
      m * q ^ n + Module.finrank Ks ↥(cyclicWeyl hF m ⊓ gammaSub F N) ≤
        Module.finrank Ks ↥(cyclicWeyl hF 0 ⊓ gammaSub F N) := by
    intro m hm
    induction m with
    | zero => simp only [zero_mul, zero_add, le_rfl]
    | succ m ih =>
      have hmq : max 1 (kfn m) ≤ q := by
        refine max_le hq1 ?_
        have : kfn m ≤ (Finset.range (L + 1)).sup kfn :=
          Finset.le_sup (f := kfn) (Finset.mem_range.mpr (by omega))
        omega
      have h1 := hkfn m q hmq
      have h2 := ih (by omega)
      rw [Nat.succ_mul]
      linarith
  have : Module.Finite Ks (gammaSub F N) := gammaSub_finite F N
  have htop : Module.finrank Ks ↥(cyclicWeyl hF 0 ⊓ gammaSub F N) ≤ L * q ^ n := by
    calc Module.finrank Ks ↥(cyclicWeyl hF 0 ⊓ gammaSub F N)
        ≤ Module.finrank Ks (gammaSub F N) :=
          LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective inf_le_right)
      _ ≤ ((F.totalDegree + 1) * N + 1) ^ n := finrank_gammaSub_le F N
      _ ≤ (((F.totalDegree + 1) * (4 * n + 1) + 1) * q) ^ n := by
          refine Nat.pow_le_pow_left ?_ n
          dsimp only [N]
          nlinarith
      _ = L * q ^ n := Nat.mul_pow _ _ _
  have hbot : (L + 1) * q ^ n ≤ L * q ^ n :=
    (Nat.le_add_right _ _).trans ((htel (L + 1) le_rfl).trans htop)
  have hqpos : 0 < q ^ n := Nat.pow_pos (by omega)
  rw [Nat.succ_mul] at hbot
  omega

/-- Flatten a multi-index `α : Fin n → ℕ` into a list of coordinate differentiation steps. -/
private def multiIdxToList {n : ℕ} (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (α i) i

private lemma multiIdxToList_length {n : ℕ} (α : Fin n → ℕ) :
    (multiIdxToList α).length = ∑ i, α i := by
  unfold multiIdxToList
  rw [List.length_flatMap]
  simp only [List.length_replicate, ← Fin.sum_univ_def]

/-- Polynomial numerator for iterated differentiation of `F^{sp}` along a list of variables:
`∂_L(F^{sp}) = numPoly F sp L · F^{sp - |L|}`. -/
private noncomputable def numPoly {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (sp : Ps) :
    List (Fin n) → Rxp n
  | [] => 1
  | i :: rest =>
    MvPolynomial.pderiv i (numPoly F sp rest) * liftRealPolyPs F +
      MvPolynomial.C (sp - (rest.length : Ps)) *
        (numPoly F sp rest * MvPolynomial.pderiv i (liftRealPolyPs F))

private lemma map_pderiv_eq {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (φ : R →+* S) (i : Fin n) (g : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (MvPolynomial.pderiv i g) =
      MvPolynomial.pderiv i (MvPolynomial.map φ g) := by
  classical
  ext d
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv, map_mul, map_add, map_natCast,
    map_one]

private lemma map_liftRealPolyPs {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.map (algebraMap Ps Ks) (liftRealPolyPs F) = liftRealPoly F := by
  rw [liftRealPolyPs, MvPolynomial.map_map, liftRealPoly]; rfl

private lemma derivList_mkF_pow {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0) (m : ℕ) :
    ∀ L : List (Fin n),
      (L.foldr (fun i acc => derivOp hF i acc) (mkF F (liftRealPoly F ^ m) 0)) =
        mkF F (MvPolynomial.map (algebraMap Ps Ks)
            (numPoly F (Polynomial.X + Polynomial.C (m : ℝ)) L) * liftRealPoly F ^ m)
          L.length
  | [] => by simp only [List.foldr_nil, numPoly, map_one, one_mul, List.length_nil]
  | i :: rest => by
    simp only [List.foldr_cons, List.length_cons]
    rw [derivList_mkF_pow hF m rest, derivOp_mkF hF, mkF_eq_iff hF]
    congr 1
    set g := MvPolynomial.map (algebraMap Ps Ks)
      (numPoly F (Polynomial.X + Polynomial.C (m : ℝ)) rest)
    set f := liftRealPoly F
    simp only [numPoly, map_add, map_mul, MvPolynomial.map_C, map_sub, map_natCast,
      map_liftRealPolyPs, map_pderiv_eq]
    have hleib : MvPolynomial.pderiv i (g * f ^ m) * f =
        MvPolynomial.pderiv i g * f * f ^ m +
          (m : Rx n) * (g * MvPolynomial.pderiv i f) * f ^ m := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul]
      have hassoc : g * MvPolynomial.pderiv i (f ^ m) * f =
          g * (MvPolynomial.pderiv i (f ^ m) * f) := by ring
      rw [hassoc, pderiv_pow]
      ring
    rw [hleib]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_natCast, sKs, g, f]
    ring

private lemma weylMon_apply_mkF_pow {n : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F ≠ 0)
    (m : ℕ) (β α : Fin n → ℕ) :
    weylMon hF β α (mkF F (liftRealPoly F ^ m) 0) =
      mkF F ((∏ i, MvPolynomial.X i ^ β i) *
          MvPolynomial.map (algebraMap Ps Ks)
            (numPoly F (Polynomial.X + Polynomial.C (m : ℝ)) (multiIdxToList α)) *
          liftRealPoly F ^ m)
        (multiIdxToList α).length := by
  have hd_eq : (finsetOpProd Finset.univ (fun j => derivOp hF j ^ α j)
        (fun a b => op_pow_comm (derivOp_comm hF a b) _ _)) =
      (multiIdxToList α).foldr (fun i op => derivOp hF i * op) 1 := by
    have hrep : ∀ (i : Fin n) (k : ℕ) (acc : Module.End Ks (LocMod F)),
        (List.replicate k i).foldr (fun j op => derivOp hF j * op) acc =
          derivOp hF i ^ k * acc := by
      intro i k acc
      induction k with
      | zero => simp only [List.replicate_zero, List.foldr_nil, pow_zero, one_mul]
      | succ k ih =>
        simp only [List.replicate_succ, List.foldr_cons, ih, pow_succ', mul_assoc]
    have hflat : ∀ L : List (Fin n),
        (L.flatMap fun i => List.replicate (α i) i).foldr
            (fun j op => derivOp hF j * op) 1 =
          (L.map fun i => derivOp hF i ^ α i).prod := by
      intro L
      induction L with
      | nil => simp only [List.flatMap_nil, List.foldr_nil, List.map_nil, List.prod_nil]
      | cons a rest ih =>
        simp only [List.flatMap_cons, List.foldr_append, List.map_cons, List.prod_cons, ih, hrep]
    rw [multiIdxToList, hflat]
    have hlist : ∀ (L : List (Fin n)) (hnd : L.Nodup),
        finsetOpProd L.toFinset (fun j => derivOp hF j ^ α j)
            (fun a b => op_pow_comm (derivOp_comm hF a b) _ _) =
          (L.map fun i => derivOp hF i ^ α i).prod := by
      intro L hnd
      induction L with
      | nil => simp only [List.toFinset_nil, finsetOpProd_empty, List.map_nil, List.prod_nil]
      | cons a rest ih =>
        obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
        rw [List.toFinset_cons, finsetOpProd_insert _ (by simpa only [List.mem_toFinset] using ha),
          ih hrest, List.map_cons, List.prod_cons]
    have huniv : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
      ext i; simp only [Finset.mem_univ, List.mem_toFinset, List.mem_finRange]
    rw [huniv, hlist _ (List.nodup_finRange n)]
  have hfold_app : ∀ (L : List (Fin n)) (v : LocMod F),
      (L.foldr (fun i op => derivOp hF i * op) (1 : Module.End Ks (LocMod F))) v =
        L.foldr (fun i acc => derivOp hF i acc) v := by
    intro L v
    induction L with
    | nil => simp only [List.foldr_nil, Module.End.one_apply]
    | cons a rest ih => simp only [List.foldr_cons, Module.End.mul_apply, ih]
  have hm_app : ∀ (s : Finset (Fin n)) (g : Rx n) (r : ℕ),
      finsetOpProd s (fun j => mulOp F j ^ β j)
          (fun a b => op_pow_comm (mulOp_comm F a b) _ _) (mkF F g r) =
        mkF F ((∏ j ∈ s, MvPolynomial.X j ^ β j) * g) r := by
    intro s g r
    induction s using Finset.induction_on with
    | empty =>
      rw [finsetOpProd_empty, Module.End.one_apply, Finset.prod_empty, one_mul]
    | insert a s ha ih =>
      have h1 := finsetOpProd_insert s ha (fun j => mulOp F j ^ β j)
        (fun u v => op_pow_comm (mulOp_comm F u v) _ _)
      have hpow : ∀ (k : ℕ) (h : Rx n),
          (mulOp F a ^ k) (mkF F h r) = mkF F (MvPolynomial.X a ^ k * h) r := by
        intro k h
        induction k with
        | zero => simp only [pow_zero, Module.End.one_apply, one_mul]
        | succ k ihk =>
          rw [pow_succ', Module.End.mul_apply, ihk, mulOp_mkF, pow_succ', mul_assoc]
      rw [h1, Module.End.mul_apply, ih, hpow, Finset.prod_insert ha, mul_assoc]
  unfold weylMon
  rw [Module.End.mul_apply, hd_eq, hfold_app, derivList_mkF_pow hF m, hm_app, ← mul_assoc]

private lemma numPoly_shift {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (sp : Ps) (sh : ℝ) :
    ∀ L : List (Fin n),
      MvPolynomial.map (Polynomial.compRingHom (Polynomial.X - Polynomial.C sh))
          (numPoly F sp L) =
        numPoly F (sp.comp (Polynomial.X - Polynomial.C sh)) L
  | [] => by simp only [numPoly, map_one]
  | i :: rest => by
    have hfix : MvPolynomial.map (Polynomial.compRingHom (Polynomial.X - Polynomial.C sh))
        (liftRealPolyPs F) = liftRealPolyPs F := by
      rw [liftRealPolyPs, MvPolynomial.map_map]
      have hrh : (Polynomial.compRingHom (Polynomial.X - Polynomial.C sh)).comp Polynomial.C =
          (Polynomial.C : ℝ →+* Ps) := RingHom.ext fun _ => Polynomial.C_comp
      rw [hrh]
    simp only [numPoly, map_add, map_mul, map_pderiv_eq, numPoly_shift F sp sh rest, hfix,
      MvPolynomial.map_C, map_sub, map_natCast, Polynomial.coe_compRingHom]

/-- Clear denominators of a finite family in `Ks = FractionRing Ps`. -/
private lemma clear_denoms {ι : Type*} (S : Finset ι) (c : ι → Ks) :
    ∃ (d : Ps) (q : ι → Ps), d ≠ 0 ∧
      ∀ i ∈ S, algebraMap Ps Ks d * c i = algebraMap Ps Ks (q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, one_ne_zero, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | insert a S ha ih =>
    obtain ⟨d₁, q₁, hd₁, h₁⟩ := ih
    obtain ⟨num, ⟨den, hden⟩, hca⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors Ps) (c a)
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
    have hmul : algebraMap Ps Ks den * c a = algebraMap Ps Ks num := by
      rw [← hca, mul_comm, IsLocalization.mk'_spec]
    refine ⟨d₁ * den, fun i => if i = a then d₁ * num else den * q₁ i,
      mul_ne_zero hd₁ hden0, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · simp only [↓reduceIte, map_mul, mul_assoc, hmul]
    · have hne : i ≠ a := fun h => ha (h ▸ hiS)
      simp only [hne, ↓reduceIte, map_mul]
      calc algebraMap Ps Ks d₁ * algebraMap Ps Ks den * c i
          = algebraMap Ps Ks den * (algebraMap Ps Ks d₁ * c i) := by ring
        _ = algebraMap Ps Ks den * algebraMap Ps Ks (q₁ i) := by rw [h₁ i hiS]

/-- **Algebraic Bernstein-Sato Functional Equation** (Bernstein 1972): for every nonzero real
polynomial `F ∈ ℝ[x₁, ..., xₙ]`, there exist a nonzero polynomial `b ∈ ℝ[s]`, a finite family
of multi-index pairs `S`, polynomial coefficients `q_p ∈ ℝ[s]`, and an order bound `D : ℕ`
(with `|p.2| ≤ D` for all `p ∈ S`) such that
`∑_{p ∈ S} q_p(s) x^{p.1} numPoly F (s + 1) (toList p.2) F^{D - |p.2|} = b(s) F^{D - 1}`
after multiplying by `F`, i.e. `D(s, x, ∂ₓ)(F^{s+1}) = b(s) F^s`. -/
private theorem bernstein_sato_algebraic {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0) :
    ∃ (b : Ps) (D : ℕ) (S : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (q : (Fin n → ℕ) × (Fin n → ℕ) → Ps),
      b ≠ 0 ∧
      (∀ p ∈ S, (multiIdxToList p.2).length ≤ D) ∧
      (∑ p ∈ S, MvPolynomial.C (q p) * (∏ i, MvPolynomial.X i ^ p.1 i) *
          numPoly F (Polynomial.X + 1) (multiIdxToList p.2) *
          liftRealPolyPs F ^ (D + 1 - (multiIdxToList p.2).length)) =
        MvPolynomial.C b * liftRealPolyPs F ^ D := by
  classical
  obtain ⟨j, hj⟩ := exists_cyclicWeyl_stabilize hF
  rw [cyclicWeyl, Submodule.mem_span_iff_exists_finset_subset] at hj
  obtain ⟨fT, T, hTsub, hfTsupp, hfTsum⟩ := hj
  have hchoose : ∀ t : T, ∃ p : (Fin n → ℕ) × (Fin n → ℕ),
      weylMon hF p.1 p.2 (mkF F (liftRealPoly F ^ (j + 1)) 0) = t.1 :=
    fun t => hTsub t.2
  choose pfn hpfn using hchoose
  let S : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := Finset.univ.image pfn
  let c : (Fin n → ℕ) × (Fin n → ℕ) → Ks := fun p =>
    ∑ t : T, if pfn t = p then fT t.1 else 0
  have hsum : ∑ p ∈ S, c p • weylMon hF p.1 p.2 (mkF F (liftRealPoly F ^ (j + 1)) 0) =
      mkF F (liftRealPoly F ^ j) 0 := by
    rw [← hfTsum]
    have h1 : ∑ a ∈ T, fT a • a =
        ∑ t : T, fT t.1 • weylMon hF (pfn t).1 (pfn t).2
          (mkF F (liftRealPoly F ^ (j + 1)) 0) := by
      rw [← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun t _ => by rw [hpfn t]
    rw [h1]
    simp only [c, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite_eq S (pfn t), if_pos (Finset.mem_image_of_mem pfn (Finset.mem_univ t))]
  obtain ⟨d, q₀, hd0, hclear⟩ := clear_denoms S c
  let D : ℕ := S.sup fun p => (multiIdxToList p.2).length
  have hD : ∀ p ∈ S, (multiIdxToList p.2).length ≤ D :=
    fun p hp => Finset.le_sup (f := fun r => (multiIdxToList r.2).length) hp
  have hscaled := congr_arg (fun z : LocMod F => algebraMap Ps Ks d • z) hsum
  rw [Finset.smul_sum, mkF_smul] at hscaled
  have hterm : ∀ p ∈ S,
      algebraMap Ps Ks d • (c p • weylMon hF p.1 p.2 (mkF F (liftRealPoly F ^ (j + 1)) 0)) =
        mkF F (MvPolynomial.map (algebraMap Ps Ks)
          (MvPolynomial.C (q₀ p) * (∏ i, MvPolynomial.X i ^ p.1 i) *
            numPoly F (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ)) (multiIdxToList p.2) *
            liftRealPolyPs F ^ (D + 1 - (multiIdxToList p.2).length)) *
          liftRealPoly F ^ j) D := by
    intro p hp
    have hlen := hD p hp
    rw [smul_smul, hclear p hp, weylMon_apply_mkF_pow hF (j + 1), mkF_smul, mkF_eq_iff hF]
    simp only [map_mul, map_prod, map_pow, MvPolynomial.map_X, MvPolynomial.map_C,
      map_liftRealPolyPs, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hexp : j + 1 + D = (D + 1 - (multiIdxToList p.2).length) + j +
        (multiIdxToList p.2).length := by omega
    calc MvPolynomial.C (algebraMap Ps Ks (q₀ p)) *
          ((∏ i, MvPolynomial.X i ^ p.1 i) *
            MvPolynomial.map (algebraMap Ps Ks)
              (numPoly F (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))
                (multiIdxToList p.2)) *
            liftRealPoly F ^ (j + 1)) * liftRealPoly F ^ D
        = MvPolynomial.C (algebraMap Ps Ks (q₀ p)) *
          (∏ i, MvPolynomial.X i ^ p.1 i) *
          MvPolynomial.map (algebraMap Ps Ks)
            (numPoly F (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))
              (multiIdxToList p.2)) *
          liftRealPoly F ^ (j + 1 + D) := by rw [pow_add]; ring
      _ = MvPolynomial.C (algebraMap Ps Ks (q₀ p)) *
          (∏ i, MvPolynomial.X i ^ p.1 i) *
          MvPolynomial.map (algebraMap Ps Ks)
            (numPoly F (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))
              (multiIdxToList p.2)) *
          liftRealPoly F ^ (D + 1 - (multiIdxToList p.2).length) *
          liftRealPoly F ^ j * liftRealPoly F ^ (multiIdxToList p.2).length := by
          rw [hexp, pow_add, pow_add]; ring
  have hsum_mkF : ∀ (U : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (G : (Fin n → ℕ) × (Fin n → ℕ) → Rx n),
      ∑ p ∈ U, mkF F (G p) D = mkF F (∑ p ∈ U, G p) D := by
    intro U G
    induction U using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      symm; rw [mkF, IsLocalization.mk'_zero]
    | insert a U ha ih =>
      rw [Finset.sum_insert ha, ih, mkF_add hF, Finset.sum_insert ha, mkF_eq_iff hF]
      rw [pow_add]; ring
  rw [Finset.sum_congr rfl hterm, hsum_mkF, ← Finset.sum_mul, ← map_sum, mkF_eq_iff hF] at hscaled
  have hrhs : (algebraMap Ps Ks d • liftRealPoly F ^ j) * liftRealPoly F ^ D =
      MvPolynomial.map (algebraMap Ps Ks) (MvPolynomial.C d * liftRealPolyPs F ^ D) *
        liftRealPoly F ^ j := by
    simp only [map_mul, MvPolynomial.map_C, map_pow, map_liftRealPolyPs, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
    ring
  rw [pow_zero, mul_one, hrhs] at hscaled
  have hcancel : MvPolynomial.map (algebraMap Ps Ks)
      (∑ p ∈ S, MvPolynomial.C (q₀ p) * (∏ i, MvPolynomial.X i ^ p.1 i) *
        numPoly F (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ)) (multiIdxToList p.2) *
        liftRealPolyPs F ^ (D + 1 - (multiIdxToList p.2).length)) =
      MvPolynomial.map (algebraMap Ps Ks) (MvPolynomial.C d * liftRealPolyPs F ^ D) :=
    mul_right_cancel₀ (pow_ne_zero j (liftRealPoly_ne_zero hF)) hscaled
  have hPs_eq : (∑ p ∈ S, MvPolynomial.C (q₀ p) * (∏ i, MvPolynomial.X i ^ p.1 i) *
        numPoly F (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ)) (multiIdxToList p.2) *
        liftRealPolyPs F ^ (D + 1 - (multiIdxToList p.2).length)) =
      MvPolynomial.C d * liftRealPolyPs F ^ D :=
    MvPolynomial.map_injective _ (IsFractionRing.injective Ps Ks) hcancel
  let sh : Ps := Polynomial.X - Polynomial.C (j : ℝ)
  let shHom : Ps →+* Ps := Polynomial.compRingHom sh
  have hshifted := congr_arg (MvPolynomial.map shHom) hPs_eq
  have hfix : MvPolynomial.map shHom (liftRealPolyPs F) = liftRealPolyPs F := by
    rw [liftRealPolyPs, MvPolynomial.map_map]
    have hrh : shHom.comp Polynomial.C = (Polynomial.C : ℝ →+* Ps) :=
      RingHom.ext fun _ => Polynomial.C_comp
    rw [hrh]
  have hsp : (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ)).comp sh = Polynomial.X + 1 := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    simp only [sh, Nat.cast_succ, map_add, map_one]
    ring
  simp only [map_sum, map_mul, map_prod, map_pow, MvPolynomial.map_X, MvPolynomial.map_C,
    hfix] at hshifted
  have hnum_eq : ∀ p : (Fin n → ℕ) × (Fin n → ℕ),
      MvPolynomial.map shHom
          (numPoly F (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ)) (multiIdxToList p.2)) =
        numPoly F (Polynomial.X + 1) (multiIdxToList p.2) := by
    intro p
    rw [numPoly_shift, hsp]
  simp only [hnum_eq, shHom, Polynomial.coe_compRingHom] at hshifted
  have hb0 : d.comp sh ≠ 0 := by
    intro h0
    apply hd0
    have hinv : (d.comp sh).comp (Polynomial.X + Polynomial.C (j : ℝ)) = d := by
      rw [Polynomial.comp_assoc]
      have : sh.comp (Polynomial.X + Polynomial.C (j : ℝ)) = Polynomial.X := by
        simp only [sh, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
      rw [this, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hinv
    exact hinv.symm
  exact ⟨d.comp sh, D, S, fun p => (q₀ p).comp sh, hb0, hD, hshifted⟩

end BernsteinSato

/-! ### Part 2: Smooth truncated complex powers and pointwise Bernstein-Sato identity -/

section PointwiseBernsteinSato

/-- Ambient Euclidean space `ℝⁿ`. -/
abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Pointwise monotonicity for finite real products with nonnegative factors. -/
private lemma finset_prod_mono_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hfs hfgs)
      (Finset.prod_nonneg hfs) hga

/-- Truncated complex power `t ↦ t^z` for `t > 0` and `0` for `t ≤ 0`. -/
private noncomputable def posCpow (z : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then (t : ℂ) ^ z else 0

private lemma norm_posCpow (z : ℂ) (t : ℝ) :
    ‖posCpow z t‖ = if 0 < t then t ^ z.re else 0 := by
  unfold posCpow
  split_ifs with ht
  · exact Complex.norm_cpow_eq_rpow_re_of_pos ht z
  · exact norm_zero

private lemma continuous_posCpow {z : ℂ} (hz : 0 < z.re) : Continuous (posCpow z) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posCpow z =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      filter_upwards [gt_mem_nhds ht] with u hu
      exact if_neg (not_lt.mpr hu.le)
    exact continuousAt_const.congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨(ε / 2) ^ (1 / z.re), Real.rpow_pos_of_pos (half_pos hε) _, fun u hu => ?_⟩
    rw [Real.dist_eq, sub_zero] at hu
    have h0 : posCpow z 0 = 0 := if_neg (lt_irrefl 0)
    rw [h0, dist_zero_right, norm_posCpow]
    split_ifs with hu0
    · have hle : u ≤ (ε / 2) ^ (1 / z.re) := (le_abs_self u).trans hu.le
      calc u ^ z.re ≤ ((ε / 2) ^ (1 / z.re)) ^ z.re :=
            Real.rpow_le_rpow hu0.le hle hz.le
        _ = ε / 2 := by
            rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hz.ne', Real.rpow_one]
        _ < ε := half_lt_self hε
    · exact hε
  · have hev : posCpow z =ᶠ[𝓝 t] fun u : ℝ => (u : ℂ) ^ z := by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact if_pos hu
    have hca : ContinuousAt (fun u : ℝ => (u : ℂ) ^ z) t :=
      Complex.continuousAt_ofReal_cpow_const t z (Or.inr ht.ne')
    exact hca.congr hev.symm

private lemma hasDerivAt_posCpow {z : ℂ} (hz : 1 < z.re) (t : ℝ) :
    HasDerivAt (posCpow z) (z * posCpow (z - 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : posCpow z =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      filter_upwards [gt_mem_nhds ht] with u hu
      exact if_neg (not_lt.mpr hu.le)
    have h0 : z * posCpow (z - 1) t = 0 := by
      rw [posCpow, if_neg (not_lt.mpr ht.le), mul_zero]
    rw [h0]
    exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  · have h0 : posCpow z 0 = 0 := if_neg (lt_irrefl 0)
    have h0' : z * posCpow (z - 1) 0 = 0 := by rw [posCpow, if_neg (lt_irrefl 0), mul_zero]
    rw [h0', hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hre1 : 0 < z.re - 1 := sub_pos.mpr hz
    refine eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
      ⟨(ε / 2) ^ (1 / (z.re - 1)), Real.rpow_pos_of_pos (half_pos hε) _, fun u hu hu0 => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hu0
    rw [Real.dist_eq, sub_zero] at hu
    simp only [h0, zero_add, sub_zero, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      norm_posCpow]
    split_ifs with hup
    · rw [abs_of_pos hup, ← Real.rpow_neg_one u, ← Real.rpow_add hup,
        show (-1 : ℝ) + z.re = z.re - 1 by ring]
      calc u ^ (z.re - 1)
          ≤ ((ε / 2) ^ (1 / (z.re - 1))) ^ (z.re - 1) :=
            Real.rpow_le_rpow hup.le ((le_abs_self u).trans hu.le) hre1.le
        _ = ε / 2 := by
            rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hre1.ne', Real.rpow_one]
        _ < ε := half_lt_self hε
    · rw [mul_zero]; exact hε
  · have hev : posCpow z =ᶠ[𝓝 t] fun u : ℝ => (u : ℂ) ^ z := by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact if_pos hu
    have hd : HasDerivAt (fun u : ℝ => (u : ℂ) ^ z) (z * (t : ℂ) ^ (z - 1)) t := by
      have h1 : HasDerivAt (fun w : ℂ => w ^ z) (z * (t : ℂ) ^ (z - 1)) (t : ℂ) := by
        simpa only [id_eq, one_mul, mul_one] using
          (hasDerivAt_id (t : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)
      simpa only [mul_one] using h1.comp_ofReal
    rw [posCpow, if_pos ht]
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_posCpow :
    ∀ (N : ℕ) {z : ℂ}, (N : ℝ) < z.re → ContDiff ℝ N (posCpow z)
  | 0, z, hz => by
    rw [Nat.cast_zero] at hz
    exact contDiff_zero.mpr (continuous_posCpow hz)
  | N + 1, z, hz => by
    have hz1 : 1 < z.re := by push_cast at hz; linarith
    have hzN : (N : ℝ) < (z - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]; push_cast at hz; linarith
    rw [show ((N + 1 : ℕ) : WithTop ℕ∞) = (N : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_posCpow hz1 t).differentiableAt, by simp, ?_⟩
    have hdeq : deriv (posCpow z) = fun t => z * posCpow (z - 1) t :=
      funext fun t => (hasDerivAt_posCpow hz1 t).deriv
    rw [hdeq]
    exact contDiff_const.mul (contDiff_posCpow N hzN)

/-- Real polynomial evaluation on `ESpace n`. -/
private noncomputable def evalReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (x : ESpace n) : ℝ :=
  MvPolynomial.eval (fun i => x i) F

private lemma contDiff_evalReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (evalReal F) := by
  unfold evalReal
  induction F using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℝ k (fun x : ESpace n => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

/-- Complex evaluation of `G : MvPolynomial (Fin n) (Polynomial ℝ)` at `(x, s) ∈ ℝⁿ × ℂ`. -/
private noncomputable def evalPolyS {n : ℕ} (G : Rxp n) (s : ℂ) (x : ESpace n) : ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.aeval s).toRingHom (fun i => (x i : ℂ)) G

private lemma evalPolyS_liftReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (s : ℂ) (x : ESpace n) :
    evalPolyS (liftRealPolyPs F) s x = (evalReal F x : ℂ) := by
  unfold evalPolyS liftRealPolyPs evalReal
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Polynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq => simp only [map_add, Complex.ofReal_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
      Complex.ofReal_mul, hp]

/-- One-dimensional coordinate partial derivative on `ESpace n`. -/
private noncomputable def coordDeriv {n : ℕ} (i : Fin n) (u : ESpace n → ℂ) (x : ESpace n) : ℂ :=
  deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1)) 0

/-- Iterated coordinate partial derivative along a list of indices. -/
private noncomputable def listDeriv {n : ℕ} : List (Fin n) → (ESpace n → ℂ) → ESpace n → ℂ
  | [], u => u
  | i :: rest, u => coordDeriv i (listDeriv rest u)

private lemma hasDerivAt_coord_line {n : ℕ} (i : Fin n) (x : ESpace n) (j : Fin n) :
    HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) j)
      (if j = i then 1 else 0) 0 := by
  have heq : (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) j) =
      fun t : ℝ => x j + t * (if j = i then (1 : ℝ) else 0) := by
    ext t
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  rw [heq]
  have h0 := ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (x j)
  simpa only [id_eq, one_mul, zero_add] using h0

private lemma hasDerivAt_evalReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (i : Fin n)
    (x : ESpace n) :
    HasDerivAt (fun t : ℝ => evalReal F (x + t • EuclideanSpace.single i 1))
      (evalReal (MvPolynomial.pderiv i F) x) 0 := by
  unfold evalReal
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero]
    exact hasDerivAt_const 0 a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval_X, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul]
    have hmul := hp.mul (hasDerivAt_coord_line i x j)
    simp only [zero_smul, add_zero] at hmul
    refine hmul.congr_deriv ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, mul_one, map_add, map_mul, MvPolynomial.eval_X]
      ring
    · simp only [hji, ↓reduceIte, mul_zero, zero_add, map_mul, MvPolynomial.eval_X]
      ring

private lemma hasDerivAt_evalPolyS {n : ℕ} (G : Rxp n) (s : ℂ) (i : Fin n) (x : ESpace n) :
    HasDerivAt (fun t : ℝ => evalPolyS G s (x + t • EuclideanSpace.single i 1))
      (evalPolyS (MvPolynomial.pderiv i G) s x) 0 := by
  unfold evalPolyS
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.pderiv_C, map_zero]
    exact hasDerivAt_const 0 _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul, map_add]
    have hj : HasDerivAt
        (fun t : ℝ => (((x + t • EuclideanSpace.single i (1 : ℝ)) j : ℝ) : ℂ))
        (if j = i then (1 : ℂ) else 0) 0 := by
      have h0 := (hasDerivAt_coord_line i x j).ofReal_comp
      split_ifs at h0 ⊢ <;> simpa only [Complex.ofReal_one, Complex.ofReal_zero] using h0
    have hmul := hp.mul hj
    simp only [zero_smul, add_zero] at hmul
    refine hmul.congr_deriv ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, map_one, mul_one]
      ring
    · simp only [hji, ↓reduceIte, map_zero, mul_zero, zero_add]
      ring

private lemma coordDeriv_of_contDiff {n : ℕ} (i : Fin n) {k : ℕ} {u : ESpace n → ℂ}
    (hu : ContDiff ℝ (k + 1) u) :
    (coordDeriv i u = fun x => fderiv ℝ u x (EuclideanSpace.single i 1)) ∧
      ContDiff ℝ k (coordDeriv i u) := by
  have heq : coordDeriv i u = fun x => fderiv ℝ u x (EuclideanSpace.single i 1) := by
    ext x
    unfold coordDeriv
    have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      have h0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
      simpa only [id_eq, one_smul, zero_add] using h0
    have hdu : DifferentiableAt ℝ u x :=
      (hu.differentiable (by exact_mod_cast Nat.succ_ne_zero k)).differentiableAt
    have hcomp : HasDerivAt (fun t : ℝ => u (x + t • EuclideanSpace.single i 1))
        (fderiv ℝ u x (EuclideanSpace.single i 1)) 0 := by
      have hdu' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
        simpa only [zero_smul, add_zero] using hdu.hasFDerivAt
      exact hdu'.comp_hasDerivAt 0 hline
    exact hcomp.deriv
  refine ⟨heq, ?_⟩
  rw [heq]
  have hf : ContDiff ℝ k (fderiv ℝ u) :=
    hu.fderiv_right (m := k) (by exact_mod_cast le_rfl)
  exact hf.clm_apply contDiff_const

private lemma contDiff_listDeriv {n : ℕ} :
    ∀ (L : List (Fin n)) {M : ℕ} {u : ESpace n → ℂ},
      L.length ≤ M → ContDiff ℝ M u → ContDiff ℝ ((M - L.length : ℕ)) (listDeriv L u)
  | [], _, _, _, hu => by
    simp only [List.length_nil, Nat.sub_zero, listDeriv]; exact hu
  | i :: rest, M, u, hlen, hu => by
    simp only [List.length_cons] at hlen ⊢
    have hrest : ContDiff ℝ ((M - rest.length : ℕ)) (listDeriv rest u) :=
      contDiff_listDeriv rest (by omega) hu
    have hsplit : (M - rest.length : ℕ) = (M - (rest.length + 1)) + 1 := by omega
    rw [hsplit] at hrest
    exact (coordDeriv_of_contDiff i hrest).2

/-- Exact formula for `listDeriv L (posCpow (s + 1) ∘ evalReal F)` on all of `ℝⁿ`. -/
private lemma listDeriv_posCpow_evalReal {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (s : ℂ) :
    ∀ (L : List (Fin n)), (L.length : ℝ) < (s + 1).re →
      ∀ x : ESpace n,
        listDeriv L (fun y => posCpow (s + 1) (evalReal F y)) x =
          evalPolyS (numPoly F (Polynomial.X + 1) L) s x *
            posCpow (s + 1 - (L.length : ℂ)) (evalReal F x)
  | [], _, x => by
    simp only [listDeriv, numPoly, evalPolyS, List.length_nil, Nat.cast_zero, sub_zero,
      map_one, one_mul]
  | i :: rest, hs, x => by
    simp only [List.length_cons, Nat.cast_succ] at hs
    have hrest : (rest.length : ℝ) < (s + 1).re := by linarith
    have ih := listDeriv_posCpow_evalReal F s rest hrest
    simp only [listDeriv, coordDeriv]
    rw [show (fun t : ℝ => listDeriv rest (fun y => posCpow (s + 1) (evalReal F y))
          (x + t • EuclideanSpace.single i 1)) =
        (fun t : ℝ => evalPolyS (numPoly F (Polynomial.X + 1) rest) s
            (x + t • EuclideanSpace.single i 1) *
          posCpow (s + 1 - (rest.length : ℂ))
            (evalReal F (x + t • EuclideanSpace.single i 1))) from funext fun t => ih _]
    have hz1 : 1 < (s + 1 - (rest.length : ℂ)).re := by
      simp only [Complex.sub_re, Complex.natCast_re]; linarith
    have hd1 := hasDerivAt_evalPolyS (numPoly F (Polynomial.X + 1) rest) s i x
    have hdF := hasDerivAt_evalReal F i x
    have hd2 : HasDerivAt
        (fun t : ℝ => posCpow (s + 1 - (rest.length : ℂ))
          (evalReal F (x + t • EuclideanSpace.single i 1)))
        ((s + 1 - (rest.length : ℂ)) *
          posCpow (s + 1 - (rest.length : ℂ) - 1) (evalReal F x) *
          (evalReal (MvPolynomial.pderiv i F) x : ℂ)) 0 := by
      have hpc : HasDerivAt (posCpow (s + 1 - (rest.length : ℂ)))
          ((s + 1 - (rest.length : ℂ)) *
            posCpow (s + 1 - (rest.length : ℂ) - 1) (evalReal F x))
          (evalReal F (x + (0 : ℝ) • EuclideanSpace.single i 1)) := by
        simpa only [zero_smul, add_zero] using hasDerivAt_posCpow hz1 (evalReal F x)
      have hc := hpc.scomp (0 : ℝ) hdF
      have hval : evalReal (MvPolynomial.pderiv i F) x •
          ((s + 1 - (rest.length : ℂ)) *
            posCpow (s + 1 - (rest.length : ℂ) - 1) (evalReal F x)) =
          (s + 1 - (rest.length : ℂ)) *
            posCpow (s + 1 - (rest.length : ℂ) - 1) (evalReal F x) *
            (evalReal (MvPolynomial.pderiv i F) x : ℂ) := by
        rw [Complex.real_smul]; ring
      rwa [hval] at hc
    have hmul := hd1.mul hd2
    simp only [zero_smul, add_zero] at hmul
    change deriv ((fun t : ℝ => evalPolyS (numPoly F (Polynomial.X + 1) rest) s
          (x + t • EuclideanSpace.single i 1)) *
        (fun t : ℝ => posCpow (s + 1 - (rest.length : ℂ))
          (evalReal F (x + t • EuclideanSpace.single i 1)))) 0 = _
    rw [hmul.deriv]
    simp only [numPoly, evalPolyS, List.length_cons, Nat.cast_succ, map_add, map_mul]
    change _ = (evalPolyS _ s x * evalPolyS (liftRealPolyPs F) s x +
        evalPolyS (MvPolynomial.C (Polynomial.X + 1 - (rest.length : Ps))) s x *
          (evalPolyS _ s x * evalPolyS _ s x)) * _
    rw [evalPolyS_liftReal]
    have hC : evalPolyS (MvPolynomial.C (Polynomial.X + 1 - (rest.length : Ps)) : Rxp n) s x =
        s + 1 - (rest.length : ℂ) := by
      simp only [evalPolyS, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_add, map_one, map_natCast, Polynomial.aeval_X]
    have hsub : s + 1 - (rest.length : ℂ) - 1 = s + 1 - ((rest.length : ℂ) + 1) := by ring
    have hsplit : posCpow (s + 1 - (rest.length : ℂ)) (evalReal F x) =
        (evalReal F x : ℂ) * posCpow (s + 1 - ((rest.length : ℂ) + 1)) (evalReal F x) := by
      rw [← hsub]
      unfold posCpow
      split_ifs with hFx
      · have hne : (evalReal F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFx.ne'
        have heq_e : s + 1 - (rest.length : ℂ) - 1 = (s + 1 - (rest.length : ℂ)) + (-1) := rfl
        rw [heq_e, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
        field_simp [hne]
      · rw [mul_zero]
    rw [hC, hsub, hsplit]
    have hpd : (evalReal (MvPolynomial.pderiv i F) x : ℂ) =
        evalPolyS (MvPolynomial.pderiv i (liftRealPolyPs F)) s x := by
      rw [liftRealPolyPs, ← map_pderiv_eq Polynomial.C i F]
      exact (evalPolyS_liftReal (MvPolynomial.pderiv i F) s x).symm
    rw [hpd]
    dsimp only [evalPolyS]
    ring

/-- **Pointwise Bernstein-Sato Identity** on all of `ℝⁿ`: for `Re(s) > D`,
`∑_{p ∈ S} q_p(s) x^{p.1} ∂_{p.2}(posCpow (s+1) (F x)) = b(s) posCpow s (F x)`. -/
private theorem bernstein_sato_pointwise {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0) :
    ∃ (b : Ps) (D : ℕ) (S : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (q : (Fin n → ℕ) × (Fin n → ℕ) → Ps),
      b ≠ 0 ∧
      (∀ p ∈ S, (multiIdxToList p.2).length ≤ D) ∧
      ∀ (s : ℂ), (D : ℝ) < s.re → ∀ (x : ESpace n),
        (∑ p ∈ S, Polynomial.aeval s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
            listDeriv (multiIdxToList p.2) (fun y => posCpow (s + 1) (evalReal F y)) x) =
          Polynomial.aeval s b * posCpow s (evalReal F x) := by
  obtain ⟨b, D, S, q, hb0, hD, halg⟩ := bernstein_sato_algebraic F hF
  refine ⟨b, D, S, q, hb0, hD, fun s hs x => ?_⟩
  have hev := congr_arg (fun G => evalPolyS G s x) halg
  simp only [evalPolyS, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hev
  change (∑ p ∈ S, Polynomial.aeval s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
      evalPolyS (numPoly F (Polynomial.X + 1) (multiIdxToList p.2)) s x *
      evalPolyS (liftRealPolyPs F) s x ^ (D + 1 - (multiIdxToList p.2).length)) =
    Polynomial.aeval s b * evalPolyS (liftRealPolyPs F) s x ^ D at hev
  simp only [evalPolyS_liftReal] at hev
  have hterm : ∀ p ∈ S,
      Polynomial.aeval s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
        listDeriv (multiIdxToList p.2) (fun y => posCpow (s + 1) (evalReal F y)) x =
      Polynomial.aeval s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
        evalPolyS (numPoly F (Polynomial.X + 1) (multiIdxToList p.2)) s x *
        (evalReal F x : ℂ) ^ (D + 1 - (multiIdxToList p.2).length) *
        posCpow (s - (D : ℂ)) (evalReal F x) := by
    intro p hp
    have hlen : (multiIdxToList p.2).length ≤ D := hD p hp
    have hs1 : ((multiIdxToList p.2).length : ℝ) < (s + 1).re := by
      have : ((multiIdxToList p.2).length : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hlen
      simp only [Complex.add_re, Complex.one_re]; linarith
    rw [listDeriv_posCpow_evalReal F s _ hs1]
    have hcp : posCpow (s + 1 - ((multiIdxToList p.2).length : ℂ)) (evalReal F x) =
        (evalReal F x : ℂ) ^ (D + 1 - (multiIdxToList p.2).length) *
          posCpow (s - (D : ℂ)) (evalReal F x) := by
      unfold posCpow
      split_ifs with hFx
      · have hne : (evalReal F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFx.ne'
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hne]
        congr 1
        rw [Nat.cast_sub (by omega : (multiIdxToList p.2).length ≤ D + 1), Nat.cast_add,
          Nat.cast_one]
        ring
      · rw [mul_zero]
    rw [hcp]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hev]
  have hrhs : (evalReal F x : ℂ) ^ D * posCpow (s - (D : ℂ)) (evalReal F x) =
      posCpow s (evalReal F x) := by
    unfold posCpow
    split_ifs with hFx
    · have hne : (evalReal F x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFx.ne'
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hne, add_sub_cancel]
    · rw [mul_zero]
  rw [mul_assoc, hrhs]

end PointwiseBernsteinSato

/-! ### Part 3: Integration by parts, cutoffs, and uniform analytic continuation -/

section AnalyticContinuation

/-- One-step integration by parts on `ESpace n` for `u ∈ C¹` and `v ∈ C¹_c`. -/
private lemma integral_coordDeriv_mul {n : ℕ} (i : Fin n) {u v : ESpace n → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hsupp : HasCompactSupport v) :
    ∫ x : ESpace n, coordDeriv i u x * v x = - ∫ x : ESpace n, u x * coordDeriv i v x := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hdu : Continuous (coordDeriv i u) :=
      (coordDeriv_of_contDiff (k := 0) i
        (by simpa only [Nat.cast_zero, zero_add] using hu)).2.continuous
    have hdv : Continuous (coordDeriv i v) :=
      (coordDeriv_of_contDiff (k := 0) i
        (by simpa only [Nat.cast_zero, zero_add] using hv)).2.continuous
    have hsupp_dv : HasCompactSupport (coordDeriv i v) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hnx
      have hev : (fun t : ℝ => v (x + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 0] fun _ => 0 := by
        have hopen : IsOpen (tsupport v)ᶜ := isClosed_tsupport v |>.isOpen_compl
        have hcont : Continuous (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [hcont.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (by
            rw [zero_smul, add_zero]; exact Set.mem_compl hnx))] with t ht
        exact image_eq_zero_of_notMem_tsupport ht
      exact hx ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev).deriv
    have hint1 : Integrable (fun x => coordDeriv i u x * v x) :=
      (hdu.mul hv.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    have hint2 : Integrable (fun x => u x * coordDeriv i v x) :=
      (hu.continuous.mul hdv).integrable_of_hasCompactSupport hsupp_dv.mul_left
    have hint0 : Integrable (fun x => u x * v x) :=
      (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    let eLp : (Fin (m + 1) → ℝ) ≃ᵐ ESpace (m + 1) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
    have hmpLp : MeasurePreserving eLp volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
    let eSplit : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    have hmpSplit : MeasurePreserving eSplit volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    let e : ℝ × (Fin m → ℝ) ≃ᵐ ESpace (m + 1) := eSplit.trans eLp
    have hmp : MeasurePreserving e volume volume := hmpLp.comp hmpSplit
    have hshift : ∀ (t s : ℝ) (y : Fin m → ℝ),
        e (t, y) + s • EuclideanSpace.single i 1 = e (t + s, y) := by
      intro t s y
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, e, eSplit,
        eLp, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
      change i.insertNth (α := fun _ => ℝ) t y j + s * (if j = i then (1 : ℝ) else 0) =
        i.insertNth (α := fun _ => ℝ) (t + s) y j
      by_cases hji : j = i
      · subst hji; simp only [Fin.insertNth_apply_same, ↓reduceIte, mul_one]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp only [Fin.insertNth_apply_succAbove, hji, ↓reduceIte, mul_zero, add_zero]
    have hcd : ∀ (w : ESpace (m + 1) → ℂ) (hw : ContDiff ℝ 1 w) (t : ℝ) (y : Fin m → ℝ),
        HasDerivAt (fun r : ℝ => w (e (r, y))) (coordDeriv i w (e (t, y))) t := by
      intro w hw t y
      have h1 : DifferentiableAt ℝ w (e (t, y)) :=
        (hw.differentiable one_ne_zero).differentiableAt
      have hline : HasDerivAt (fun s : ℝ => e (t, y) + s • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add (e (t, y))
        simpa only [id_eq, one_smul, zero_add] using h0
      have hc : HasDerivAt (fun s : ℝ => w (e (t + s, y)))
          (fderiv ℝ w (e (t, y)) (EuclideanSpace.single i 1)) 0 := by
        have h1' : HasFDerivAt w (fderiv ℝ w (e (t, y)))
            (e (t, y) + (0 : ℝ) • EuclideanSpace.single i 1) := by
          simpa only [zero_smul, add_zero] using h1.hasFDerivAt
        have h2 := h1'.comp_hasDerivAt 0 hline
        exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
          simp only [Function.comp_apply, hshift])
      rw [(coordDeriv_of_contDiff (k := 0) i
        (by simpa only [Nat.cast_zero, zero_add] using hw)).1]
      have htr : HasDerivAt (fun r : ℝ => r - t) 1 t := by
        have h0 := (hasDerivAt_id t).sub_const t
        simpa only [id_eq, sub_zero] using h0
      have hc' : HasDerivAt (fun s : ℝ => w (e (t + s, y)))
          (fderiv ℝ w (e (t, y)) (EuclideanSpace.single i 1)) (t - t) := by
        simpa only [sub_self] using hc
      have hcomp := HasDerivAt.scomp (h := fun r : ℝ => r - t) t hc' htr
      simpa only [Function.comp_def, add_sub_cancel, one_smul] using hcomp
    have hint1' : Integrable (fun p : ℝ × (Fin m → ℝ) => coordDeriv i u (e p) * v (e p)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint1
    have hint2' : Integrable (fun p : ℝ × (Fin m → ℝ) => u (e p) * coordDeriv i v (e p)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint2
    have hint0' : Integrable (fun p : ℝ × (Fin m → ℝ) => u (e p) * v (e p)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint0
    rw [← hmp.integral_comp' (fun x => coordDeriv i u x * v x),
      ← hmp.integral_comp' (fun x => u x * coordDeriv i v x)]
    change ∫ p : ℝ × (Fin m → ℝ), coordDeriv i u (e p) * v (e p) ∂(volume.prod volume) =
      - ∫ p : ℝ × (Fin m → ℝ), u (e p) * coordDeriv i v (e p) ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod_symm _ hint1',
      MeasureTheory.integral_prod_symm _ hint2',
      ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hint1'.swap.prod_right_ae, hint2'.swap.prod_right_ae,
      hint0'.swap.prod_right_ae]
      with y hy1 hy2 hy0
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun t => u (e (t, y))) (u' := fun t => coordDeriv i u (e (t, y)))
      (v := fun t => v (e (t, y))) (v' := fun t => coordDeriv i v (e (t, y)))
      (fun t _ => hcd u hu t y) (fun t _ => hcd v hv t y) hy2 hy1 hy0
    exact (neg_eq_iff_eq_neg.mpr hibp).symm

/-- Iterated integration by parts for `listDeriv L u` against compactly supported `v`. -/
private lemma integral_listDeriv_mul {n : ℕ} :
    ∀ (L : List (Fin n)) {u v : ESpace n → ℂ},
      ContDiff ℝ L.length u → ContDiff ℝ L.length v → HasCompactSupport v →
      ∫ x : ESpace n, listDeriv L u x * v x =
        (-1 : ℂ) ^ L.length * ∫ x : ESpace n, u x * listDeriv L.reverse v x
  | [], u, v, _, _, _ => by
    simp only [listDeriv, List.length_nil, pow_zero, one_mul, List.reverse_nil]
  | i :: rest, u, v, hu, hv, hsupp => by
    simp only [List.length_cons, listDeriv, List.reverse_cons]
    have hu_rest : ContDiff ℝ 1 (listDeriv rest u) := by
      have h := contDiff_listDeriv rest (M := rest.length + 1) (Nat.le_succ _) hu
      rw [show (rest.length + 1 - rest.length : ℕ) = 1 by omega] at h
      exact h
    have hv1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast Nat.succ_pos rest.length)
    rw [integral_coordDeriv_mul i hu_rest hv1 hsupp]
    have hdv_cd : ContDiff ℝ rest.length (coordDeriv i v) := (coordDeriv_of_contDiff i hv).2
    have hsupp_dv : HasCompactSupport (coordDeriv i v) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hnx
      have hev : (fun t : ℝ => v (x + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 0] fun _ => 0 := by
        have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
        have hcont : Continuous (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        filter_upwards [hcont.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (by
            rw [zero_smul, add_zero]; exact Set.mem_compl hnx))] with t ht
        exact image_eq_zero_of_notMem_tsupport ht
      exact hx ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev).deriv
    have hrev : ∀ (A : List (Fin n)) (w : ESpace n → ℂ),
        listDeriv (A ++ [i]) w = listDeriv A (coordDeriv i w) := by
      intro A w
      induction A with
      | nil => rfl
      | cons a A ih => simp only [List.cons_append, listDeriv, ih]
    rw [integral_listDeriv_mul rest (hu.of_le (by exact_mod_cast Nat.le_succ _)) hdv_cd hsupp_dv,
      hrev, pow_succ]
    ring

/-- Explicit `C^m` one-dimensional spline `t ↦ (max 0 (1 - t))^(m + 2)` on `ℝ`. -/
private noncomputable def posPartPow (k : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then t ^ k else 0

private lemma contDiff_posPartPow :
    ∀ (m k : ℕ), m < k → ContDiff ℝ m (posPartPow k)
  | 0, k, hk => by
    refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => ?_)
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds ht] with u hu
      exact (if_neg (not_lt.mpr hu.le)).symm
    · have hk0 : k ≠ 0 := by omega
      have h0 : posPartPow k 0 = 0 := if_neg (lt_irrefl 0)
      rw [Metric.continuousAt_iff]
      intro ε hε
      let δ := min 1 (ε / 2)
      have hδ : 0 < δ := lt_min one_pos (half_pos hε)
      refine ⟨δ, hδ, fun u hu => ?_⟩
      rw [Real.dist_eq, sub_zero] at hu
      rw [h0, Real.dist_eq, sub_zero, posPartPow]
      split_ifs with hup
      · rw [abs_of_pos (pow_pos hup k)]
        have huδ : u < δ := (le_abs_self u).trans_lt hu
        have hu1 : u ≤ 1 := huδ.le.trans (min_le_left _ _)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        calc u ^ (k' + 1) = u ^ k' * u := pow_succ u k'
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right (pow_le_one₀ hup.le hu1) hup.le
          _ < ε := by
              rw [one_mul]
              exact (huδ.trans_le (min_le_right _ _)).trans (half_lt_self hε)
      · rw [abs_zero]; exact hε
    · refine ((continuous_pow k).continuousAt).congr ?_
      filter_upwards [lt_mem_nhds ht] with u hu
      exact (if_pos hu).symm
  | m + 1, k, hk => by
    have hk2 : 2 ≤ k := by omega
    have hderiv : ∀ t : ℝ, HasDerivAt (posPartPow k) ((k : ℝ) * posPartPow (k - 1) t) t := by
      intro t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have h0 : (k : ℝ) * posPartPow (k - 1) t = 0 := by
          rw [posPartPow, if_neg (not_lt.mpr ht.le), mul_zero]
        rw [h0]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds ht] with u hu
        exact if_neg (not_lt.mpr hu.le)
      · have h0 : posPartPow k 0 = 0 := if_neg (lt_irrefl 0)
        have h0' : (k : ℝ) * posPartPow (k - 1) 0 = 0 := by
          rw [posPartPow, if_neg (lt_irrefl 0), mul_zero]
        rw [h0', hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
        intro ε hε
        let δ := min 1 (ε / 2)
        refine eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
          ⟨δ, lt_min one_pos (half_pos hε), fun u hu hu0 => ?_⟩
        rw [Real.dist_eq, sub_zero] at hu
        simp only [zero_add, sub_zero, smul_eq_mul, Real.dist_eq, posPartPow, lt_irrefl,
          ↓reduceIte]
        by_cases hup : 0 < u
        · rw [if_pos hup]
          have hsub : u⁻¹ * u ^ k = u ^ (k - 2) * u := by
            obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
            have hu_ne : u ≠ 0 := ne_of_gt hup
            simp only [Nat.add_sub_cancel, pow_succ]
            field_simp [hu_ne]
          rw [hsub, abs_of_pos (mul_pos (pow_pos hup _) hup)]
          have huδ : u < δ := (le_abs_self u).trans_lt hu
          calc u ^ (k - 2) * u ≤ 1 * u :=
                mul_le_mul_of_nonneg_right
                  (pow_le_one₀ hup.le (huδ.le.trans (min_le_left _ _))) hup.le
            _ < ε := by
                rw [one_mul]; exact (huδ.trans_le (min_le_right _ _)).trans (half_lt_self hε)
        · rw [if_neg hup, mul_zero, abs_zero]; exact hε
      · rw [posPartPow, if_pos ht]
        refine (hasDerivAt_pow k t).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds ht] with u hu
        exact if_pos hu
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, by simp, ?_⟩
    rw [show deriv (posPartPow k) = fun t => (k : ℝ) * posPartPow (k - 1) t from
      funext fun t => (hderiv t).deriv]
    exact contDiff_const.mul (contDiff_posPartPow m (k - 1) (by omega))

private lemma hasDerivAt_posPartPow {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasDerivAt (posPartPow k) ((k : ℝ) * posPartPow (k - 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [posPartPow, if_neg (not_lt.mpr ht.le), mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with u hu
    exact if_neg (not_lt.mpr hu.le)
  · have h0 : posPartPow k 0 = 0 := if_neg (lt_irrefl 0)
    rw [posPartPow, if_neg (lt_irrefl 0), mul_zero, hasDerivAt_iff_tendsto_slope_zero,
      Metric.tendsto_nhds]
    intro ε hε
    let δ := min 1 (ε / 2)
    refine eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
      ⟨δ, lt_min one_pos (half_pos hε), fun u hu _ => ?_⟩
    rw [Real.dist_eq, sub_zero] at hu
    simp only [zero_add, sub_zero, smul_eq_mul, Real.dist_eq, posPartPow, lt_irrefl,
      ↓reduceIte]
    by_cases hup : 0 < u
    · rw [if_pos hup]
      have hsub : u⁻¹ * u ^ k = u ^ (k - 2) * u := by
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
        have hu_ne : u ≠ 0 := ne_of_gt hup
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [hu_ne]
      rw [hsub, abs_of_pos (mul_pos (pow_pos hup _) hup)]
      have huδ : u < δ := (le_abs_self u).trans_lt hu
      calc u ^ (k - 2) * u ≤ 1 * u :=
            mul_le_mul_of_nonneg_right
              (pow_le_one₀ hup.le (huδ.le.trans (min_le_left _ _))) hup.le
        _ < ε := by
            rw [one_mul]; exact (huδ.trans_le (min_le_right _ _)).trans (half_lt_self hε)
    · rw [if_neg hup, mul_zero, abs_zero]; exact hε
  · rw [posPartPow, if_pos ht]
    refine (hasDerivAt_pow k t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    exact if_pos hu

/-- Weighted radial cutoff `ψ_R(x) = (1 + ‖x‖²)^{-M} · posPartPow k (1 - ‖x‖² / R²)`. -/
private noncomputable def cutoffTerm {n : ℕ} (M k : ℕ) (R : ℝ) (x : ESpace n) : ℝ :=
  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)) * posPartPow k (1 - ‖x‖ ^ 2 / R ^ 2)

private lemma norm_sq_eq_sum {n : ℕ} (x : ESpace n) :
    ‖x‖ ^ 2 = ∑ j : Fin n, x j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)]
  refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

private lemma contDiff_norm_sq {n : ℕ} (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : ESpace n => ‖x‖ ^ 2) := by
  have heq : (fun x : ESpace n => ‖x‖ ^ 2) = fun x => ∑ j : Fin n, x j ^ 2 :=
    funext norm_sq_eq_sum
  rw [heq]
  exact ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2

private lemma hasDerivAt_norm_sq_coord {n : ℕ} (i : Fin n) (x : ESpace n) :
    HasDerivAt (fun t : ℝ => ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) (2 * x i) 0 := by
  have heq : (fun t : ℝ => ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) =
      fun t : ℝ => ∑ j : Fin n, (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2 :=
    funext fun t => norm_sq_eq_sum _
  rw [heq]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ j : Fin n, (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2)
      (∑ j : Fin n, 2 * x j * (if j = i then 1 else 0)) 0 := by
    have hfn : ∀ s : Finset (Fin n),
        HasDerivAt (fun t : ℝ => ∑ j ∈ s, (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2)
          (∑ j ∈ s, 2 * x j * (if j = i then 1 else 0)) 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | insert a s ha ih =>
        have hc : HasDerivAt
            (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)) a ^ 2)
            (2 * x a * (if a = i then 1 else 0)) 0 := by
          have h0 := (hasDerivAt_coord_line i x a).pow 2
          dsimp only at h0
          rw [zero_smul, add_zero, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] at h0
          exact h0
        have hadd := hc.add ih
        rw [Finset.sum_insert ha]
        exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun t =>
          Finset.sum_insert (f := fun j => (x + t • EuclideanSpace.single i (1 : ℝ)) j ^ 2) ha)
    exact hfn Finset.univ
  convert hsum using 1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma contDiff_cutoffTerm {n : ℕ} (M m k : ℕ) (hmk : m < k) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ m (cutoffTerm (n := n) M k R) := by
  unfold cutoffTerm
  have hw : ContDiff ℝ m (fun x : ESpace n => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) :=
    (contDiff_const.add (contDiff_norm_sq m)).rpow_const_of_ne fun x => by positivity
  have hcut : ContDiff ℝ m (fun x : ESpace n => posPartPow k (1 - ‖x‖ ^ 2 / R ^ 2)) :=
    (contDiff_posPartPow m k hmk).comp
      (contDiff_const.sub ((contDiff_norm_sq m).div_const (R ^ 2)))
  have _ := hR
  exact hw.mul hcut

private lemma hasCompactSupport_cutoffTerm {n : ℕ} (M k : ℕ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoffTerm (n := n) M k R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ESpace n) R) ?_
  intro x hx
  rw [Function.mem_support, cutoffTerm] at hx
  rw [mem_closedBall, dist_zero_right]
  by_contra hgt
  replace hgt := not_le.mp hgt
  have hsq : R ^ 2 < ‖x‖ ^ 2 := sq_lt_sq' (by linarith) hgt
  have h1 : 1 < ‖x‖ ^ 2 / R ^ 2 := (one_lt_div (sq_pos_of_pos hR)).mpr hsq
  apply hx
  rw [posPartPow, if_neg (by linarith), mul_zero]

private lemma cutoffTerm_eq_zero_of_lt {n : ℕ} (M k : ℕ) {R : ℝ} (hR : 0 < R)
    {x : ESpace n} (hx : R < ‖x‖) :
    cutoffTerm M k R x = 0 := by
  unfold cutoffTerm posPartPow
  have h1 : 1 < ‖x‖ ^ 2 / R ^ 2 := (one_lt_div (sq_pos_of_pos hR)).mpr (sq_lt_sq' (by linarith) hx)
  rw [if_neg (by linarith), mul_zero]

private lemma abs_cutoffTerm_le {n : ℕ} (M k : ℕ) {R : ℝ} (hR : 0 < R) (x : ESpace n) :
    |cutoffTerm M k R x| ≤ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)) := by
  unfold cutoffTerm posPartPow
  have hw : 0 < ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  split_ifs with h
  · have hle1 : 1 - ‖x‖ ^ 2 / R ^ 2 ≤ 1 := sub_le_self _ (by positivity)
    rw [abs_of_pos (mul_pos hw (pow_pos h k))]
    exact mul_le_of_le_one_right hw.le (pow_le_one₀ h.le hle1)
  · rw [mul_zero, abs_zero]; exact hw.le

/-- Uniform-in-`R` derivative bound for `listDeriv L (x^β · cutoffTerm M (D + 2) R x)`:
for all `R ≥ 1` and `x ∈ ℝⁿ`, its norm is bounded by `C * (1 + ‖x‖²)^(-M + |β|)`. -/
private lemma listDeriv_monomial_cutoff_bound {n : ℕ} (M : ℕ) (β : Fin n → ℕ) :
    ∀ (L : List (Fin n)) (k : ℕ), L.length + 1 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : ESpace n,
        ‖listDeriv L (fun y => (∏ j, (y j : ℂ) ^ β j) *
            (cutoffTerm M k R y : ℂ)) x‖ ≤
          C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + ((∑ j, β j : ℕ) : ℝ)) := by
  -- Prove more generally for any `P : MvPolynomial (Fin n) ℝ`, `M' k a : ℕ` with `a ≤ b`
  suffices hgen : ∀ (L : List (Fin n)) (P : MvPolynomial (Fin n) ℝ) (M' k b : ℕ),
      L.length + 1 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : ESpace n,
        ‖listDeriv L (fun y => (evalReal P y : ℂ) * ((R ^ b)⁻¹ : ℂ) *
            (cutoffTerm M' k R y : ℂ)) x‖ ≤
          C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) by
    intro L k hk
    let P : MvPolynomial (Fin n) ℝ := ∏ j : Fin n, MvPolynomial.X j ^ β j
    obtain ⟨C, hC0, hC⟩ := hgen L P M k 0 hk
    have hPdeg : P.totalDegree ≤ ∑ j, β j := by
      refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, mul_one]
    refine ⟨C, hC0, fun R hR x => ?_⟩
    have heq : (fun y : ESpace n => (∏ j, (y j : ℂ) ^ β j) * (cutoffTerm M k R y : ℂ)) =
        (fun y : ESpace n => (evalReal P y : ℂ) * ((R ^ 0)⁻¹ : ℂ) * (cutoffTerm M k R y : ℂ)) := by
      ext y
      simp only [P, evalReal, map_prod, map_pow, MvPolynomial.eval_X, Complex.ofReal_prod,
        Complex.ofReal_pow, pow_zero, inv_one, mul_one]
    rw [heq]
    refine (hC R hR x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) ?_
    have hcast : (P.totalDegree : ℝ) ≤ ((∑ j, β j : ℕ) : ℝ) := Nat.cast_le.mpr hPdeg
    simp only [Nat.cast_zero, zero_div, sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) P.totalDegree]
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro P M' k b _
    -- Bound `|evalReal P x| ≤ CP * (1 + ‖x‖²)^(deg P / 2)` and `R^{-b} ≤ (1 + ‖x‖²)^(-b/2)`
    -- (for `b = 0` or `‖x‖ ≤ R` and `R ≥ 1`, `(1 + ‖x‖²)^(1/2) ≤ √2 * R`!).
    classical
    let CP : ℝ := ∑ d ∈ P.support, |P.coeff d|
    have hCP : ∀ x : ESpace n,
        |evalReal P x| ≤ CP * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((P.totalDegree : ℝ) / 2) := by
      intro x
      unfold evalReal
      rw [MvPolynomial.eval_eq']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [Finset.abs_prod]
      have hcoord : ∀ i : Fin n, |x i| ≤ ((1 : ℝ) + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) := fun i => by
        have h1 : |x i| ≤ ‖x‖ := by
          rw [EuclideanSpace.norm_eq]
          refine Real.abs_le_sqrt ?_
          have hle := Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          rwa [Real.norm_eq_abs, sq_abs] at hle
        have h2 : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
          Real.le_sqrt_of_sq_le (by linarith)
        rw [Real.sqrt_eq_rpow] at h2
        exact h1.trans h2
      have hprod : ∏ i : Fin n, |x i| ^ d i ≤
          ∏ i : Fin n, ((1 : ℝ) + ‖x‖ ^ 2) ^ ((d i : ℝ) / 2) := by
        refine finset_prod_mono_nonneg Finset.univ _ _ (fun _ _ => by positivity) fun i _ => ?_
        calc |x i| ^ d i ≤ (((1 : ℝ) + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ d i :=
              pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
          _ = ((1 : ℝ) + ‖x‖ ^ 2) ^ ((d i : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
      simp_rw [abs_pow]
      refine hprod.trans ?_
      have hsum_rpow : ∀ s : Finset (Fin n),
          ∏ i ∈ s, ((1 : ℝ) + ‖x‖ ^ 2) ^ ((d i : ℝ) / 2) =
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (∑ i ∈ s, (d i : ℝ) / 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty, Finset.sum_empty, Real.rpow_zero]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha,
            Real.rpow_add (by positivity)]
      rw [hsum_rpow]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) ?_
      rw [← Finset.sum_div]
      have hle_deg : (∑ i : Fin n, d i) ≤ P.totalDegree := by
        have hds : (d.sum fun _ e => e) = ∑ i : Fin n, d i :=
          Finsupp.sum_fintype d _ (fun _ => rfl)
        rw [← hds]
        exact MvPolynomial.le_totalDegree hd
      have : (∑ i : Fin n, (d i : ℝ)) ≤ (P.totalDegree : ℝ) := by exact_mod_cast hle_deg
      linarith
    let C : ℝ := CP * (2 : ℝ) ^ ((b : ℝ) / 2)
    have hC0 : 0 ≤ C := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    refine ⟨C, hC0, fun R hR x => ?_⟩
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    simp only [listDeriv, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hxR : R < ‖x‖
    · rw [cutoffTerm_eq_zero_of_lt M' k hR0 hxR, abs_zero, mul_zero]
      exact mul_nonneg hC0 (by positivity)
    · replace hxR := not_lt.mp hxR
      have hRb : (|R| ^ b)⁻¹ ≤
          (2 : ℝ) ^ ((b : ℝ) / 2) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(b : ℝ) / 2) := by
        rw [abs_of_pos hR0]
        have h1x : 1 + ‖x‖ ^ 2 ≤ 2 * R ^ 2 := by
          have : ‖x‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hxR
          nlinarith
        have hpow : ((1 : ℝ) + ‖x‖ ^ 2) ^ ((b : ℝ) / 2) ≤
            (2 : ℝ) ^ ((b : ℝ) / 2) * R ^ b := by
          calc ((1 : ℝ) + ‖x‖ ^ 2) ^ ((b : ℝ) / 2)
              ≤ (2 * R ^ 2) ^ ((b : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) h1x (by positivity)
            _ = (2 : ℝ) ^ ((b : ℝ) / 2) * (R ^ 2) ^ ((b : ℝ) / 2) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (2 : ℝ) ^ ((b : ℝ) / 2) * R ^ b := by
                congr 1
                rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast R b]
                congr 1; push_cast; ring
        rw [neg_div, Real.rpow_neg (by positivity), inv_le_iff_one_le_mul₀ (pow_pos hR0 b)]
        rw [show (2 : ℝ) ^ ((b : ℝ) / 2) * (((1 : ℝ) + ‖x‖ ^ 2) ^ ((b : ℝ) / 2))⁻¹ * R ^ b =
            ((2 : ℝ) ^ ((b : ℝ) / 2) * R ^ b) * (((1 : ℝ) + ‖x‖ ^ 2) ^ ((b : ℝ) / 2))⁻¹ by ring]
        rwa [le_mul_inv_iff₀ (by positivity), one_mul]
      calc |evalReal P x| * (|R| ^ b)⁻¹ * |cutoffTerm M' k R x|
          ≤ (CP * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((P.totalDegree : ℝ) / 2)) *
              ((2 : ℝ) ^ ((b : ℝ) / 2) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(b : ℝ) / 2)) *
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) := by
            refine mul_le_mul (mul_le_mul (hCP x) hRb (by positivity) (by positivity))
              (abs_cutoffTerm_le M' k hR0 x) (abs_nonneg _) (by positivity)
        _ = C * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) := by
            have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
            dsimp only [C]
            have hrp : ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) =
                ((1 : ℝ) + ‖x‖ ^ 2) ^ ((P.totalDegree : ℝ) / 2) *
                  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(b : ℝ) / 2) *
                  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) := by
              rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
              congr 1; ring
            rw [hrp]; ring
  | append_singleton rest i ih =>
    intro P M' k b hk
    rw [List.length_append, List.length_singleton] at hk
    have hk2 : 2 ≤ k := by omega
    have hrev : ∀ w : ESpace n → ℂ,
        listDeriv (rest ++ [i]) w = listDeriv rest (coordDeriv i w) := by
      intro w
      have haux : ∀ (B : List (Fin n)) (g : ESpace n → ℂ),
          listDeriv (B ++ [i]) g = listDeriv B (coordDeriv i g) := by
        intro B g; induction B with
        | nil => rfl
        | cons a A ihA => simp only [List.cons_append, listDeriv, ihA]
      exact haux rest w
    -- Compute `coordDeriv i` as a sum of 3 terms of the exact same shape!
    let P1 := MvPolynomial.pderiv i P
    let P2 := -(2 * (M' : ℝ)) • (MvPolynomial.X i * P)
    let P3 := -(2 * (k : ℝ)) • (MvPolynomial.X i * P)
    have hcd_eq : ∀ (R : ℝ), 0 < R →
        coordDeriv i (fun y => (evalReal P y : ℂ) * ((R ^ b)⁻¹ : ℂ) *
            (cutoffTerm M' k R y : ℂ)) =
          (fun y => (evalReal P1 y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm M' k R y : ℂ)) +
          (fun y => (evalReal P2 y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm (M' + 1) k R y : ℂ)) +
          (fun y => (evalReal P3 y : ℂ) * ((R ^ (b + 2))⁻¹ : ℂ) *
            (cutoffTerm M' (k - 1) R y : ℂ)) := by
      intro R hR
      ext x
      have hdP := hasDerivAt_evalReal P i x
      have hdN := hasDerivAt_norm_sq_coord i x
      have hdw : HasDerivAt
          (fun t : ℝ => ((1 : ℝ) + ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) ^ (-(M' : ℝ)))
          ((-(M' : ℝ)) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) - 1) * (2 * x i)) 0 := by
        have h0ne : (1 : ℝ) + ‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 ≠ 0 := by
          rw [zero_smul, add_zero]; positivity
        have h1 := (hdN.const_add (1 : ℝ)).rpow_const (p := -(M' : ℝ)) (Or.inl h0ne)
        dsimp only at h1
        rw [zero_smul, add_zero] at h1
        convert h1 using 1; ring
      have hdc : HasDerivAt
          (fun t : ℝ => posPartPow k
            (1 - ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2))
          ((k : ℝ) * posPartPow (k - 1) (1 - ‖x‖ ^ 2 / R ^ 2) * (-(2 * x i / R ^ 2))) 0 := by
        have harg : HasDerivAt
            (fun t : ℝ => 1 - ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2)
            (-(2 * x i / R ^ 2)) 0 := by
          exact (hdN.div_const (R ^ 2)).const_sub (1 : ℝ)
        have hpp : HasDerivAt (posPartPow k)
            ((k : ℝ) * posPartPow (k - 1) (1 - ‖x‖ ^ 2 / R ^ 2))
            (1 - ‖x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / R ^ 2) := by
          simpa only [zero_smul, add_zero] using
            hasDerivAt_posPartPow hk2 (1 - ‖x‖ ^ 2 / R ^ 2)
        exact hpp.comp (0 : ℝ) harg
      have hdcut : HasDerivAt
          (fun t : ℝ => cutoffTerm M' k R (x + t • EuclideanSpace.single i 1))
          ((-(2 * (M' : ℝ)) * x i) * cutoffTerm (M' + 1) k R x +
            (-(2 * (k : ℝ)) * x i) * (R ^ 2)⁻¹ * cutoffTerm M' (k - 1) R x) 0 := by
        have hm := hdw.mul hdc
        simp only [zero_smul, add_zero] at hm
        have hval : (-(2 * (M' : ℝ)) * x i) * cutoffTerm (M' + 1) k R x +
            (-(2 * (k : ℝ)) * x i) * (R ^ 2)⁻¹ * cutoffTerm M' (k - 1) R x =
            (-(M' : ℝ)) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) - 1) * (2 * x i) *
              posPartPow k (1 - ‖x‖ ^ 2 / R ^ 2) +
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) *
              ((k : ℝ) * posPartPow (k - 1) (1 - ‖x‖ ^ 2 / R ^ 2) *
                (-(2 * x i / R ^ 2))) := by
          unfold cutoffTerm
          have hexp : -(((M' + 1 : ℕ) : ℝ)) = -(M' : ℝ) - 1 := by push_cast; ring
          rw [hexp, div_eq_mul_inv]; ring
        rw [hval]; exact hm
      have htot : HasDerivAt
          (fun t : ℝ => evalReal P (x + t • EuclideanSpace.single i 1) * (R ^ b)⁻¹ *
            cutoffTerm M' k R (x + t • EuclideanSpace.single i 1))
          (evalReal P1 x * (R ^ b)⁻¹ * cutoffTerm M' k R x +
            evalReal P2 x * (R ^ b)⁻¹ * cutoffTerm (M' + 1) k R x +
            evalReal P3 x * (R ^ (b + 2))⁻¹ * cutoffTerm M' (k - 1) R x) 0 := by
        have hm := (hdP.mul_const (R ^ b)⁻¹).mul hdcut
        simp only [zero_smul, add_zero] at hm
        have hval : evalReal P1 x * (R ^ b)⁻¹ * cutoffTerm M' k R x +
            evalReal P2 x * (R ^ b)⁻¹ * cutoffTerm (M' + 1) k R x +
            evalReal P3 x * (R ^ (b + 2))⁻¹ * cutoffTerm M' (k - 1) R x =
            evalReal (MvPolynomial.pderiv i P) x * (R ^ b)⁻¹ * cutoffTerm M' k R x +
            evalReal P x * (R ^ b)⁻¹ *
              ((-(2 * (M' : ℝ)) * x i) * cutoffTerm (M' + 1) k R x +
                (-(2 * (k : ℝ)) * x i) * (R ^ 2)⁻¹ * cutoffTerm M' (k - 1) R x) := by
          simp only [P1, P2, P3, evalReal, map_neg, Algebra.smul_def,
            MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            pow_add, mul_inv]
          ring
        rw [hval]; exact hm
      have htotC := htot.ofReal_comp
      simp only [coordDeriv, Pi.add_apply]
      have hfn : (fun t : ℝ => (evalReal P (x + t • EuclideanSpace.single i 1) : ℂ) *
            ((R ^ b)⁻¹ : ℂ) * (cutoffTerm M' k R (x + t • EuclideanSpace.single i 1) : ℂ)) =
          (fun t : ℝ => ((evalReal P (x + t • EuclideanSpace.single i 1) * (R ^ b)⁻¹ *
            cutoffTerm M' k R (x + t • EuclideanSpace.single i 1) : ℝ) : ℂ)) := by
        ext t; push_cast; rfl
      rw [hfn, htotC.deriv]
      push_cast; rfl
    have hadd_ld : ∀ (A : List (Fin n)) (f₁ f₂ : ESpace n → ℂ),
        ContDiff ℝ A.length f₁ → ContDiff ℝ A.length f₂ →
        listDeriv A (f₁ + f₂) = listDeriv A f₁ + listDeriv A f₂ := by
      intro A
      induction A with
      | nil => intro _ _ _ _; rfl
      | cons a A ihA =>
        intro f₁ f₂ h1 h2
        simp only [List.length_cons] at h1 h2
        have hA1 := contDiff_listDeriv A (Nat.le_succ _) h1
        have hA2 := contDiff_listDeriv A (Nat.le_succ _) h2
        rw [show (A.length + 1 - A.length : ℕ) = 1 by omega] at hA1 hA2
        have hA1' : ContDiff ℝ ((0 : ℕ) + 1) (listDeriv A f₁) := hA1
        have hA2' : ContDiff ℝ ((0 : ℕ) + 1) (listDeriv A f₂) := hA2
        simp only [listDeriv, ihA f₁ f₂ (h1.of_le (by exact_mod_cast Nat.le_succ _))
          (h2.of_le (by exact_mod_cast Nat.le_succ _))]
        have hA12' : ContDiff ℝ ((0 : ℕ) + 1) (listDeriv A f₁ + listDeriv A f₂) := hA1'.add hA2'
        rw [(coordDeriv_of_contDiff (k := 0) a hA12').1,
          (coordDeriv_of_contDiff (k := 0) a hA1').1,
          (coordDeriv_of_contDiff (k := 0) a hA2').1]
        ext x
        rw [fderiv_add (hA1.differentiable one_ne_zero).differentiableAt
          (hA2.differentiable one_ne_zero).differentiableAt,
          add_apply, Pi.add_apply]
    obtain ⟨C1, hC10, hC1⟩ := ih P1 M' k b (by omega)
    obtain ⟨C2, hC20, hC2⟩ := ih P2 (M' + 1) k b (by omega)
    obtain ⟨C3, hC30, hC3⟩ := ih P3 M' (k - 1) (b + 2) (by omega)
    have hcd_term : ∀ (Q : MvPolynomial (Fin n) ℝ) (Ma ka ba : ℕ) (R : ℝ),
        rest.length < ka → 0 < R →
        ContDiff ℝ rest.length (fun y : ESpace n =>
          (evalReal Q y : ℂ) * ((R ^ ba)⁻¹ : ℂ) * (cutoffTerm Ma ka R y : ℂ)) := by
      intro Q Ma ka ba R hka hR
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_evalReal Q _)).mul contDiff_const).mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffTerm Ma rest.length ka hka hR))
    have hdeg1 : P1.totalDegree ≤ P.totalDegree := totalDegree_pderiv_le i P
    have hdeg2 : P2.totalDegree ≤ P.totalDegree + 1 := by
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, add_comm]
    have hdeg3 : P3.totalDegree ≤ P.totalDegree + 1 := by
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, add_comm]
    refine ⟨C1 + C2 + C3, by positivity, fun R hR x => ?_⟩
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    let g1 : ESpace n → ℂ := fun y =>
      (evalReal P1 y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm M' k R y : ℂ)
    let g2 : ESpace n → ℂ := fun y =>
      (evalReal P2 y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm (M' + 1) k R y : ℂ)
    let g3 : ESpace n → ℂ := fun y =>
      (evalReal P3 y : ℂ) * ((R ^ (b + 2))⁻¹ : ℂ) * (cutoffTerm M' (k - 1) R y : ℂ)
    have hcd' : coordDeriv i (fun y =>
        (evalReal P y : ℂ) * ((R ^ b)⁻¹ : ℂ) * (cutoffTerm M' k R y : ℂ)) = g1 + g2 + g3 :=
      hcd_eq R hR0
    rw [hrev, hcd',
      hadd_ld rest (g1 + g2) g3 ((hcd_term P1 M' k b R (by omega) hR0).add
        (hcd_term P2 (M' + 1) k b R (by omega) hR0))
        (hcd_term P3 M' (k - 1) (b + 2) R (by omega) hR0),
      hadd_ld rest g1 g2 (hcd_term P1 M' k b R (by omega) hR0)
        (hcd_term P2 (M' + 1) k b R (by omega) hR0)]
    simp only [Pi.add_apply]
    have hbase : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have he1 : -(M' : ℝ) + (P1.totalDegree : ℝ) / 2 - (b : ℝ) / 2 ≤
        -(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2 := by
      have : (P1.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) := Nat.cast_le.mpr hdeg1
      linarith
    have he2 : -((M' + 1 : ℕ) : ℝ) + (P2.totalDegree : ℝ) / 2 - (b : ℝ) / 2 ≤
        -(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2 := by
      have : (P2.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) + 1 := by exact_mod_cast hdeg2
      push_cast; linarith
    have he3 : -(M' : ℝ) + (P3.totalDegree : ℝ) / 2 - ((b + 2 : ℕ) : ℝ) / 2 ≤
        -(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2 := by
      have : (P3.totalDegree : ℝ) ≤ (P.totalDegree : ℝ) + 1 := by exact_mod_cast hdeg3
      push_cast; linarith
    calc ‖listDeriv rest _ x + listDeriv rest _ x + listDeriv rest _ x‖
        ≤ ‖listDeriv rest _ x‖ + ‖listDeriv rest _ x‖ + ‖listDeriv rest _ x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ C1 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) +
          C2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) +
          C3 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact (hC1 R hR x).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase he1) hC10)
          · exact (hC2 R hR x).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase he2) hC20)
          · exact (hC3 R hR x).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase he3) hC30)
      _ = (C1 + C2 + C3) *
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ) + (P.totalDegree : ℝ) / 2 - (b : ℝ) / 2) := by
          ring

/-- Parametric holomorphicity of `s ↦ ∫ posCpow s (f x) * φ x` on `{Re(s) > -γ}` when
`f ≥ 0` is continuous, `φ` is continuous with compact support, and `posCpow (-γ) ∘ f` is
locally integrable. -/
private lemma differentiableOn_integral_posCpow {n : ℕ} {f : ESpace n → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) {φ : ESpace n → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) {γ : ℝ}
    (hloc : LocallyIntegrable (fun x => if f x = 0 then (0 : ℝ) else (f x) ^ (-γ))) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x : ESpace n, posCpow s (f x) * φ x)
      {s : ℂ | -γ < s.re} := by
  let K : Set (ESpace n) := tsupport φ
  have hK : IsCompact K := hφ_supp
  obtain ⟨A, hA1, hAf⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ K, f x ≤ A := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hf_cont.continuousOn
      exact ⟨max 1 (f x₀), le_max_left _ _, fun x hx => (hx₀ hx).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, le_rfl, fun _ hx => False.elim (Set.notMem_empty _ (hKne ▸ hx))⟩
  obtain ⟨B, hB0, hBφ⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖φ x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hK.image (continuous_norm.comp hφ_cont)).bddAbove
    refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_left _ _
  let gγ : ESpace n → ℝ := fun x => if f x = 0 then 0 else (f x) ^ (-γ)
  have hgγ_int : Integrable (fun x => gγ x * ‖φ x‖) := by
    have h1 : IntegrableOn gγ K := hloc.integrableOn_isCompact hK
    have h2 : Integrable (K.indicator gγ) :=
      (integrable_indicator_iff hK.isClosed.measurableSet).mpr h1
    refine (h2.mul_const B).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hm : AEStronglyMeasurable (fun x => K.indicator gγ x * ‖φ x‖) volume :=
        h2.aestronglyMeasurable.mul (continuous_norm.comp hφ_cont).aestronglyMeasurable
      refine hm.congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero,
          mul_zero]
    · by_cases hx : x ∈ K
      · have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]
          split_ifs with h0
          · exact le_rfl
          · exact Real.rpow_nonneg (hf_nn x) _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 (norm_nonneg _)),
          Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_left (hBφ x) hg0
      · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero,
          Set.indicator_of_notMem hx, zero_mul, le_rfl]
  have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (fun x => posCpow s (f x) * φ x) volume := by
    intro s
    have hU : MeasurableSet {x : ESpace n | 0 < f x} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    have hcontU : ContinuousOn (fun x => ((f x : ℂ) ^ s)) {x | 0 < f x} := fun x (hx : 0 < f x) =>
      (Complex.continuousAt_ofReal_cpow_const (f x) s (Or.inr hx.ne')).comp_continuousWithinAt
        hf_cont.continuousWithinAt
    have heq : (fun x => posCpow s (f x)) =
        Set.indicator {x | 0 < f x} (fun x => (f x : ℂ) ^ s) := by
      ext x; by_cases hfx : 0 < f x
      · rw [posCpow, if_pos hfx, Set.indicator_of_mem (show x ∈ {y | 0 < f y} from hfx)]
      · rw [posCpow, if_neg hfx, Set.indicator_of_notMem (show x ∉ {y | 0 < f y} from hfx)]
    rw [show (fun x => posCpow s (f x) * φ x) =
        (fun x => Set.indicator {x | 0 < f x} (fun x => (f x : ℂ) ^ s) x * φ x) from
      funext fun x => by rw [← heq]]
    exact ((aestronglyMeasurable_indicator_iff hU).mpr
      (hcontU.aestronglyMeasurable hU)).mul hφ_cont.aestronglyMeasurable
  have hpow_le : ∀ {x : ESpace n} {σ : ℝ}, x ∈ K → 0 < f x → -γ ≤ σ →
      (f x) ^ σ ≤ A ^ (σ + γ) * gγ x := by
    intro x σ hx hfx hσ
    have hg : gγ x = (f x) ^ (-γ) := if_neg hfx.ne'
    rw [hg]
    calc (f x) ^ σ = (f x) ^ (σ + γ) * (f x) ^ (-γ) := by
          rw [← Real.rpow_add hfx]; ring_nf
      _ ≤ A ^ (σ + γ) * (f x) ^ (-γ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hfx.le (hAf x hx) (by linarith))
            (Real.rpow_nonneg hfx.le _)
  intro s₀ (hs₀ : -γ < s₀.re)
  refine DifferentiableAt.differentiableWithinAt ?_
  let ε : ℝ := (s₀.re + γ) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let σmax : ℝ := |s₀.re| + ε + |γ| + 1
  let Cbd : ℝ := (1 / ε + (Real.log A + 1) * A ^ (σmax + γ))
  have hlog_bound : ∀ {x : ESpace n} {s : ℂ}, x ∈ K → 0 < f x → s ∈ ball s₀ ε →
      |Real.log (f x)| * (f x) ^ s.re ≤ Cbd * gγ x := by
    intro x s hx hfx hs
    have hsre_lo : -γ + ε ≤ s.re := by
      have hd : |s.re - s₀.re| < ε :=
        by
        simpa only [Complex.sub_re] using
          (Complex.abs_re_le_norm (s - s₀)).trans_lt
            (by simpa only [mem_ball, dist_eq_norm] using hs)
      rw [abs_lt] at hd; dsimp only [ε] at hd ⊢; linarith
    have hsre_hi : s.re ≤ σmax := by
      have hd : |s.re - s₀.re| < ε :=
        by
        simpa only [Complex.sub_re] using
          (Complex.abs_re_le_norm (s - s₀)).trans_lt
            (by simpa only [mem_ball, dist_eq_norm] using hs)
      rw [abs_lt] at hd; dsimp only [σmax]; linarith [le_abs_self s₀.re, abs_nonneg γ]
    have hg : gγ x = (f x) ^ (-γ) := if_neg hfx.ne'
    have hg0 : 0 ≤ gγ x := by rw [hg]; exact Real.rpow_nonneg hfx.le _
    by_cases hf1 : f x ≤ 1
    · have hlog : |Real.log (f x)| = -Real.log (f x) :=
        abs_of_nonpos (Real.log_nonpos hfx.le hf1)
      have heps : (-Real.log (f x)) * (f x) ^ ε ≤ 1 / ε := by
        have h1 : ε * (-Real.log (f x)) ≤ (f x) ^ (-ε) := by
          have hl : Real.log ((f x) ^ (-ε)) = ε * (-Real.log (f x)) := by
            rw [Real.log_rpow hfx]; ring
          rw [← hl]
          exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hfx _)).trans (by linarith)
        have h2 : ε * ((-Real.log (f x)) * (f x) ^ ε) ≤ 1 := by
          calc ε * ((-Real.log (f x)) * (f x) ^ ε)
              = (ε * (-Real.log (f x))) * (f x) ^ ε := by ring
            _ ≤ (f x) ^ (-ε) * (f x) ^ ε :=
                mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hfx.le _)
            _ = 1 := by rw [← Real.rpow_add hfx, neg_add_cancel, Real.rpow_zero]
        rw [le_div_iff₀' hε]
        exact h2
      have hrem : (f x) ^ (s.re - ε) ≤ gγ x := by
        rw [hg]
        exact Real.rpow_le_rpow_of_exponent_ge hfx hf1 (by linarith)
      have hterm_nn : 0 ≤ (Real.log A + 1) * A ^ (σmax + γ) :=
        mul_nonneg (by linarith [Real.log_nonneg hA1]) (by positivity)
      calc |Real.log (f x)| * (f x) ^ s.re
          = ((-Real.log (f x)) * (f x) ^ ε) * (f x) ^ (s.re - ε) := by
            rw [hlog, mul_assoc, ← Real.rpow_add hfx]; ring_nf
        _ ≤ (1 / ε) * gγ x :=
            mul_le_mul heps hrem (by positivity) (by positivity)
        _ ≤ Cbd * gγ x :=
            mul_le_mul_of_nonneg_right (by dsimp only [Cbd]; linarith) hg0
    · replace hf1 := not_le.mp hf1
      have hlog : |Real.log (f x)| ≤ Real.log A + 1 := by
        rw [abs_of_pos (Real.log_pos hf1)]
        linarith [Real.log_le_log hfx (hAf x hx)]
      have hpw : (f x) ^ s.re ≤ A ^ (σmax + γ) * gγ x := by
        refine (hpow_le hx hfx (by linarith)).trans ?_
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)) hg0
      calc |Real.log (f x)| * (f x) ^ s.re
          ≤ (Real.log A + 1) * (A ^ (σmax + γ) * gγ x) :=
            mul_le_mul hlog hpw (by positivity) (by linarith [Real.log_nonneg hA1])
        _ ≤ Cbd * gγ x := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hg0
            dsimp only [Cbd]; linarith [one_div_pos.mpr hε]
  let F' : ℂ → ESpace n → ℂ := fun s x =>
    (if 0 < f x then Complex.log (f x) * (f x : ℂ) ^ s else 0) * φ x
  have hint_s0 : Integrable (fun x => posCpow s₀ (f x) * φ x) := by
    refine (hgγ_int.const_mul (A ^ (s₀.re + γ))).mono' (hmeas_F s₀)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_posCpow]
    by_cases hx : x ∈ K
    · split_ifs with hfx
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpow_le hx hfx hs₀.le) (norm_nonneg _)
      · rw [zero_mul]
        have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hf_nn x) _]
        positivity
    · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, le_rfl]
  have hmeas_F' : AEStronglyMeasurable (F' s₀) volume := by
    have hU : MeasurableSet {x : ESpace n | 0 < f x} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    have hcontU : ContinuousOn (fun x => ((Real.log (f x) : ℝ) : ℂ) * (f x : ℂ) ^ s₀)
        {x | 0 < f x} := fun x (hx : 0 < f x) =>
      ((Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log hx.ne')).comp_continuousWithinAt
        hf_cont.continuousWithinAt).mul
        ((Complex.continuousAt_ofReal_cpow_const (f x) s₀
          (Or.inr hx.ne')).comp_continuousWithinAt hf_cont.continuousWithinAt)
    have heq : F' s₀ = fun x =>
        Set.indicator {x | 0 < f x}
          (fun y => ((Real.log (f y) : ℝ) : ℂ) * (f y : ℂ) ^ s₀) x * φ x := by
      ext x; dsimp only [F']
      by_cases hfx : 0 < f x
      · rw [if_pos hfx, Set.indicator_of_mem (show x ∈ {y | 0 < f y} from hfx),
          Complex.ofReal_log hfx.le]
      · rw [if_neg hfx, Set.indicator_of_notMem (show x ∉ {y | 0 < f y} from hfx)]
    rw [heq]
    exact ((aestronglyMeasurable_indicator_iff hU).mpr
      (hcontU.aestronglyMeasurable hU)).mul hφ_cont.aestronglyMeasurable
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball s₀ ε) (bound := fun x => Cbd * (gγ x * ‖φ x‖))
    (ball_mem_nhds s₀ hε)
    (Eventually.of_forall hmeas_F)
    hint_s0
    hmeas_F'
    (Eventually.of_forall fun x s hs => ?_)
    (hgγ_int.const_mul Cbd)
    (Eventually.of_forall fun x s _ => ?_)).2).differentiableAt
  · simp only [F', norm_mul]
    by_cases hx : x ∈ K
    · split_ifs with hfx
      · rw [norm_mul, ← Complex.ofReal_log hfx.le, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hfx, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hlog_bound hx hfx hs) (norm_nonneg _)
      · rw [norm_zero, zero_mul]
        have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hf_nn x) _]
        have hCbd0 : 0 ≤ Cbd := by
          dsimp only [Cbd]
          have : 0 ≤ Real.log A := Real.log_nonneg hA1
          positivity
        positivity
    · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, le_rfl]
  · simp only [F', posCpow]
    split_ifs with hfx
    · have hne : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfx.ne'
      have hd : HasDerivAt (fun w : ℂ => (f x : ℂ) ^ w)
          ((f x : ℂ) ^ s * Complex.log (f x)) s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_cpow (Or.inl hne)
      simpa only [mul_comm ((f x : ℂ) ^ s)] using hd.mul_const (φ x)
    · simp only [zero_mul]; exact hasDerivAt_const s 0

/-- Right-hand continuity at `s = -γ` along the real axis for `s ↦ ∫ posCpow s (f x) * φ x`. -/
private lemma tendsto_integral_posCpow_right {n : ℕ} {f : ESpace n → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) {φ : ESpace n → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) {γ : ℝ}
    (hloc : LocallyIntegrable (fun x => if f x = 0 then (0 : ℝ) else (f x) ^ (-γ))) :
    Tendsto (fun ε : ℝ => ∫ x : ESpace n, posCpow ((-γ : ℂ) + (ε : ℂ)) (f x) * φ x)
      (𝓝[>] 0) (𝓝 (∫ x : ESpace n, posCpow (-γ : ℂ) (f x) * φ x)) := by
  let K : Set (ESpace n) := tsupport φ
  have hK : IsCompact K := hφ_supp
  obtain ⟨A, hA1, hAf⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ K, f x ≤ A := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hf_cont.continuousOn
      exact ⟨max 1 (f x₀), le_max_left _ _, fun x hx => (hx₀ hx).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, le_rfl, fun _ hx => False.elim (Set.notMem_empty _ (hKne ▸ hx))⟩
  obtain ⟨B, _, hBφ⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖φ x‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hK.image (continuous_norm.comp hφ_cont)).bddAbove
    refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_left _ _
  let gγ : ESpace n → ℝ := fun x => if f x = 0 then 0 else (f x) ^ (-γ)
  have hgγ_int : Integrable (fun x => A * (gγ x * ‖φ x‖)) := by
    have h1 : IntegrableOn gγ K := hloc.integrableOn_isCompact hK
    have h2 : Integrable (K.indicator gγ) :=
      (integrable_indicator_iff hK.isClosed.measurableSet).mpr h1
    refine ((h2.mul_const B).const_mul A).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hm : AEStronglyMeasurable (fun x => A * (K.indicator gγ x * ‖φ x‖)) volume :=
        (h2.aestronglyMeasurable.mul
          (continuous_norm.comp hφ_cont).aestronglyMeasurable).const_mul A
      refine hm.congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero,
          mul_zero]
    · by_cases hx : x ∈ K
      · have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hf_nn x) _]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBφ x) hg0) (by linarith)
      · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero,
          Set.indicator_of_notMem hx, zero_mul, le_rfl]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => A * (gγ x * ‖φ x‖)) ?_ ?_ hgγ_int ?_
  · refine Eventually.of_forall fun ε => ?_
    have hU : MeasurableSet {x : ESpace n | 0 < f x} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    let s : ℂ := (-γ : ℂ) + (ε : ℂ)
    have hcontU : ContinuousOn (fun x => (f x : ℂ) ^ s) {x | 0 < f x} := fun x (hx : 0 < f x) =>
      (Complex.continuousAt_ofReal_cpow_const (f x) s (Or.inr hx.ne')).comp_continuousWithinAt
        hf_cont.continuousWithinAt
    have heq : (fun x => posCpow s (f x) * φ x) =
        fun x => Set.indicator {x | 0 < f x} (fun y => (f y : ℂ) ^ s) x * φ x := by
      ext x; by_cases hfx : 0 < f x
      · rw [posCpow, if_pos hfx, Set.indicator_of_mem (show x ∈ {y | 0 < f y} from hfx)]
      · rw [posCpow, if_neg hfx, Set.indicator_of_notMem (show x ∉ {y | 0 < f y} from hfx)]
    rw [heq]
    exact ((aestronglyMeasurable_indicator_iff hU).mpr
      (hcontU.aestronglyMeasurable hU)).mul hφ_cont.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_posCpow]
    by_cases hx : x ∈ K
    · split_ifs with hfx
      · have hre : ((-γ : ℂ) + (ε : ℂ)).re = -γ + ε := by
          simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
        rw [hre, Real.rpow_add hfx, show gγ x = (f x) ^ (-γ) from if_neg hfx.ne']
        have hfA : (f x) ^ ε ≤ A := by
          calc (f x) ^ ε ≤ A ^ ε := Real.rpow_le_rpow hfx.le (hAf x hx) hε.1.le
            _ ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hε.2.le
            _ = A := Real.rpow_one A
        calc (f x) ^ (-γ) * (f x) ^ ε * ‖φ x‖
            = (f x) ^ ε * ((f x) ^ (-γ) * ‖φ x‖) := by ring
          _ ≤ A * ((f x) ^ (-γ) * ‖φ x‖) :=
              mul_le_mul_of_nonneg_right hfA (by positivity)
      · rw [zero_mul]
        have hg0 : 0 ≤ gγ x := by
          dsimp only [gγ]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hf_nn x) _]
        positivity
    · simp only [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, le_rfl]
  · refine Eventually.of_forall fun x => ?_
    simp only [posCpow]
    split_ifs with hfx
    · have hne : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfx.ne'
      have hc : Continuous (fun ε : ℝ => (f x : ℂ) ^ ((-γ : ℂ) + (ε : ℂ)) * φ x) :=
        ((continuous_const.add Complex.continuous_ofReal).const_cpow (Or.inl hne)).mul
          continuous_const
      have ht : Tendsto (fun ε : ℝ => (f x : ℂ) ^ ((-γ : ℂ) + (ε : ℂ)) * φ x)
          (𝓝 0) (𝓝 ((f x : ℂ) ^ (-γ : ℂ) * φ x)) := by
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto 0
      exact ht.mono_left nhdsWithin_le_nhds
    · simp only [zero_mul]; exact tendsto_const_nhds

/-- **Pole-cancellation and maximum-modulus bound via iterated `dslope`**:
if `J` is holomorphic on an open set containing `closedBall s₀ ρ` (`ρ > 0`), satisfies
`J s = (s - s₀)^k * g s` for `s.re > s₀.re`, `g (s₀ + ε) → L` as `ε → 0⁺`, and `‖J s‖ ≤ C` on
`sphere s₀ ρ`, then `‖L‖ ≤ ρ^(-k) * C`. -/
private lemma norm_limit_le_of_pow_mul_eq {s₀ : ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∀ (k : ℕ) {U : Set ℂ}, IsOpen U → closedBall s₀ ρ ⊆ U →
      ∀ {J g : ℂ → ℂ} {L : ℂ},
      DifferentiableOn ℂ J U →
      (∀ s ∈ U, s₀.re < s.re → J s = (s - s₀) ^ k * g s) →
      Tendsto (fun ε : ℝ => g (s₀ + (ε : ℂ))) (𝓝[>] 0) (𝓝 L) →
      (∀ s ∈ sphere s₀ ρ, ‖J s‖ ≤ C) →
      ‖L‖ ≤ (ρ⁻¹) ^ k * C
  | 0, U, hU_open, hU_sub, J, g, L, hJ, hrel, hlim, hsph => by
    have hs0U : s₀ ∈ U := hU_sub (mem_closedBall_self hρ.le)
    have hcont : Tendsto (fun ε : ℝ => J (s₀ + (ε : ℂ))) (𝓝[>] 0) (𝓝 (J s₀)) := by
      have hc : ContinuousAt J s₀ := (hJ.differentiableAt (hU_open.mem_nhds hs0U)).continuousAt
      have hmap : Continuous (fun ε : ℝ => s₀ + (ε : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      have hca : ContinuousAt (fun ε : ℝ => J (s₀ + (ε : ℂ))) 0 :=
        ContinuousAt.comp (by simpa only [Complex.ofReal_zero, add_zero] using hc) hmap.continuousAt
      have ht0 : Tendsto (fun ε : ℝ => J (s₀ + (ε : ℂ))) (𝓝 0) (𝓝 (J s₀)) := by
        simpa only [Complex.ofReal_zero, add_zero] using hca.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hev : (fun ε : ℝ => J (s₀ + (ε : ℂ))) =ᶠ[𝓝[>] 0] fun ε => g (s₀ + (ε : ℂ)) := by
      filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
      have hmem : s₀ + (ε : ℂ) ∈ U := by
        apply hU_sub
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hε.1]
        exact hε.2.le
      have hre : s₀.re < (s₀ + (ε : ℂ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]; linarith [hε.1]
      simpa only [pow_zero, one_mul] using hrel _ hmem hre
    have hLJ : L = J s₀ := tendsto_nhds_unique hlim (hcont.congr' hev)
    rw [hLJ, pow_zero, one_mul]
    have hdcl : DiffContOnCl ℂ J (ball s₀ ρ) :=
      (hJ.mono ((closure_ball s₀ hρ.ne').symm ▸ hU_sub)).diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdcl ?_
      (closure_ball s₀ hρ.ne' ▸ mem_closedBall_self hρ.le)
    rw [frontier_ball s₀ hρ.ne']
    exact hsph
  | k + 1, U, hU_open, hU_sub, J, g, L, hJ, hrel, hlim, hsph => by
    have hs0U : s₀ ∈ U := hU_sub (mem_closedBall_self hρ.le)
    have hJ0 : J s₀ = 0 := by
      have hcont : Tendsto (fun ε : ℝ => J (s₀ + (ε : ℂ))) (𝓝[>] 0) (𝓝 (J s₀)) := by
        have hc : ContinuousAt J s₀ := (hJ.differentiableAt (hU_open.mem_nhds hs0U)).continuousAt
        have hmap : Continuous (fun ε : ℝ => s₀ + (ε : ℂ)) :=
          continuous_const.add Complex.continuous_ofReal
        have hca : ContinuousAt (fun ε : ℝ => J (s₀ + (ε : ℂ))) 0 :=
          ContinuousAt.comp (by simpa only [Complex.ofReal_zero, add_zero] using hc)
            hmap.continuousAt
        have ht0 : Tendsto (fun ε : ℝ => J (s₀ + (ε : ℂ))) (𝓝 0) (𝓝 (J s₀)) := by
          simpa only [Complex.ofReal_zero, add_zero] using hca.tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      have hpow0 : Tendsto (fun ε : ℝ => ((ε : ℂ) ^ (k + 1)) * g (s₀ + (ε : ℂ)))
          (𝓝[>] 0) (𝓝 0) := by
        have hp : Tendsto (fun ε : ℝ => (ε : ℂ) ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun ε : ℝ => (ε : ℂ) ^ (k + 1)) :=
            Complex.continuous_ofReal.pow (k + 1)
          have ht : Tendsto (fun ε : ℝ => (ε : ℂ) ^ (k + 1)) (𝓝 0) (𝓝 0) := by
            simpa only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k)] using hc.tendsto 0
          exact ht.mono_left nhdsWithin_le_nhds
        simpa only [zero_mul] using hp.mul hlim
      have hev : (fun ε : ℝ => J (s₀ + (ε : ℂ))) =ᶠ[𝓝[>] 0]
          fun ε => ((ε : ℂ) ^ (k + 1)) * g (s₀ + (ε : ℂ)) := by
        filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
        have hmem : s₀ + (ε : ℂ) ∈ U := hU_sub (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hε.1]; exact hε.2.le)
        have hre : s₀.re < (s₀ + (ε : ℂ)).re := by
          simp only [Complex.add_re, Complex.ofReal_re]; linarith [hε.1]
        simpa only [add_sub_cancel_left] using hrel _ hmem hre
      exact tendsto_nhds_unique (hcont.congr' hev) hpow0
    let J' : ℂ → ℂ := dslope J s₀
    have hJ' : DifferentiableOn ℂ J' U :=
      (Complex.differentiableOn_dslope (hU_open.mem_nhds hs0U)).mpr hJ
    have hrel' : ∀ s ∈ U, s₀.re < s.re → J' s = (s - s₀) ^ k * g s := by
      intro s hsU hsre
      have hne : s ≠ s₀ := fun h => (h ▸ hsre).false
      rw [show J' s = (s - s₀)⁻¹ * (J s - J s₀) by
        simp only [J', dslope_of_ne J hne, slope_def_field, div_eq_inv_mul]]
      rw [hJ0, sub_zero, hrel s hsU hsre, pow_succ']
      have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub]
    have hsph' : ∀ s ∈ sphere s₀ ρ, ‖J' s‖ ≤ ρ⁻¹ * C := by
      intro s hs
      rw [mem_sphere, dist_eq_norm] at hs
      have hne : s ≠ s₀ := by intro h; rw [h, sub_self, norm_zero] at hs; linarith
      rw [show J' s = (s - s₀)⁻¹ * (J s - J s₀) by
        simp only [J', dslope_of_ne J hne, slope_def_field, div_eq_inv_mul]]
      rw [hJ0, sub_zero, norm_mul, norm_inv, hs]
      exact mul_le_mul_of_nonneg_left (hsph s (by rwa [mem_sphere, dist_eq_norm]))
        (inv_nonneg.mpr hρ.le)
    have hres := norm_limit_le_of_pow_mul_eq (C := ρ⁻¹ * C) hρ (by positivity) k hU_open hU_sub
      hJ' hrel' hlim hsph'
    rwa [pow_succ, mul_assoc]

/-- Factorization of a nonzero complex polynomial around any point `s₀ : ℂ`. -/
private lemma factor_complex_poly (B : Polynomial ℂ) (hB : B ≠ 0) (s₀ : ℂ) :
    ∃ (k : ℕ) (B₁ : Polynomial ℂ),
      Polynomial.eval s₀ B₁ ≠ 0 ∧
      ∀ s : ℂ, Polynomial.eval s B = (s - s₀) ^ k * Polynomial.eval s B₁ := by
  let k := B.rootMultiplicity s₀
  obtain ⟨B₁, hB₁, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB s₀
  refine ⟨k, B₁, ?_, fun s => ?_⟩
  · intro hev
    exact hndvd (Polynomial.dvd_iff_isRoot.mpr hev)
  · have := congr_arg (Polynomial.eval s) hB₁
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using this

/-- Polynomial growth bound `|evalReal F x| ≤ C * (1 + ‖x‖²)^(F.totalDegree)`. -/
private lemma abs_evalReal_le {n : ℕ} (F : MvPolynomial (Fin n) ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ESpace n,
      |evalReal F x| ≤ C * ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree := by
  classical
  let C : ℝ := 1 + ∑ d ∈ F.support, |F.coeff d|
  refine ⟨C, by linarith [Finset.sum_nonneg (s := F.support) (fun d _ => abs_nonneg (F.coeff d))],
    fun x => ?_⟩
  unfold evalReal
  rw [MvPolynomial.eval_eq']
  have hcoord : ∀ i : Fin n, |x i| ≤ 1 + ‖x‖ ^ 2 := fun i => by
    have h1 : |x i| ≤ ‖x‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.abs_le_sqrt ?_
      have hs := Finset.single_le_sum (f := fun j : Fin n => ‖x j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rwa [Real.norm_eq_abs, sq_abs] at hs
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  calc |∑ d ∈ F.support, F.coeff d * ∏ i, x i ^ d i|
      ≤ ∑ d ∈ F.support, |F.coeff d| * ∏ i, |x i| ^ d i := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [abs_mul, Finset.abs_prod]
        exact le_of_eq (by congr 1; exact Finset.prod_congr rfl fun i _ => abs_pow (x i) (d i))
    _ ≤ ∑ d ∈ F.support, |F.coeff d| * ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree := by
        refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc ∏ i : Fin n, |x i| ^ d i
            ≤ ∏ i : Fin n, ((1 : ℝ) + ‖x‖ ^ 2) ^ d i :=
              finset_prod_mono_nonneg Finset.univ _ _ (fun _ _ => by positivity) fun i _ =>
                pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
          _ = ((1 : ℝ) + ‖x‖ ^ 2) ^ (∑ i : Fin n, d i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree := by
              refine pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖]) ?_
              have hds : (d.sum fun _ e => e) = ∑ i : Fin n, d i :=
                Finsupp.sum_fintype d _ (fun _ => rfl)
              rw [← hds]; exact MvPolynomial.le_totalDegree hd
    _ = (∑ d ∈ F.support, |F.coeff d|) * ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C * ((1 : ℝ) + ‖x‖ ^ 2) ^ F.totalDegree :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)

/-- One-step Bernstein-Sato weighted-`L¹` upgrade: if `F ≥ 0` is a nonzero real polynomial,
`F^(-α)` is locally integrable (`α ≥ 0`), and `F^(-α')` is globally weighted-`L¹` for an exponent
`α' ∈ [0, α]` with `α - 1 < α'`, then `F^(-α)` is globally weighted-`L¹`. -/
private lemma differentiable_eval_poly (P : Polynomial ℂ) :
    Differentiable ℂ (fun s : ℂ => P.eval s) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfn : (fun s : ℂ => (p + q).eval s) = fun s => p.eval s + q.eval s :=
      funext fun _ => Polynomial.eval_add
    rw [hfn]; exact hp.add hq
  | monomial k a =>
    have hfn : (fun s : ℂ => (Polynomial.monomial k a).eval s) = fun s => a * s ^ k :=
      funext fun _ => Polynomial.eval_monomial
    rw [hfn]; exact (differentiable_id.pow k).const_mul a

private lemma contDiff_prod_fin {n : ℕ} (m : ℕ) (f : Fin n → ESpace n → ℂ)
    (hf : ∀ j, ContDiff ℝ m (f j)) :
    ContDiff ℝ m (fun y : ESpace n => ∏ j : Fin n, f j y) := by
  have haux : ∀ s : Finset (Fin n), ContDiff ℝ m (fun y : ESpace n => ∏ j ∈ s, f j y) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiff_const
    | insert a s ha ih => simpa only [Finset.prod_insert ha] using (hf a).mul ih
  exact haux Finset.univ

private lemma weighted_integrable_step {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0)
    (hF_nn : ∀ x, 0 ≤ evalReal F x) {α α' : ℝ} (hα : 0 ≤ α) (hα'0 : 0 ≤ α')
    (hα_lt : α - 1 < α') (hα'_le : α' ≤ α)
    (hloc : LocallyIntegrable (fun x : ESpace n =>
      if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α)))
    {M' : ℕ}
    (hint' : Integrable (fun x : ESpace n =>
      (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α')) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)))) :
    ∃ M : ℕ, Integrable (fun x : ESpace n =>
      (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α)) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) := by
  classical
  obtain ⟨b, D, S, q, hb0, hD, hpt⟩ := bernstein_sato_pointwise F hF
  let dX : ℕ := S.sup fun p => ∑ i, p.1 i
  let dF : ℕ := F.totalDegree
  let M : ℕ := M' + 2 * dF + dX + n + 2
  let kcut : ℕ := D + 2
  let s₀ : ℂ := (-α : ℂ)
  let ρ : ℝ := min (1 / 2) ((α' - (α - 1)) / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ_half : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_gap : α - 1 + ρ < α' := by
    have : ρ ≤ (α' - (α - 1)) / 2 := min_le_right _ _
    linarith
  have hF_cont : Continuous (evalReal F) := (contDiff_evalReal F 0).continuous
  let gα : ESpace n → ℝ := fun x => if evalReal F x = 0 then 0 else (evalReal F x) ^ (-α)
  let gα' : ESpace n → ℝ := fun x => if evalReal F x = 0 then 0 else (evalReal F x) ^ (-α')
  -- Factor `b` over `ℂ` around `s₀ = -α`
  let bC : Polynomial ℂ := b.map Complex.ofRealHom
  have hbC0 : bC ≠ 0 := by
    intro h0
    exact hb0 (Polynomial.map_injective _ Complex.ofReal_injective
      (by simpa only [Polynomial.map_zero] using h0))
  obtain ⟨k, B₁, hB₁0, hbfac⟩ := factor_complex_poly bC hbC0 s₀
  have haeval_b : ∀ s : ℂ, Polynomial.aeval s b = Polynomial.eval s bC := fun s => by
    simp only [bC, Polynomial.aeval_def, Polynomial.eval_map]; rfl
  -- Choose uniform derivative bounds for every `p ∈ S`
  have hbd_S : ∀ p : S, ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : ESpace n,
      ‖listDeriv (multiIdxToList p.1.2).reverse
          (fun y => (∏ j, (y j : ℂ) ^ p.1.1 j) * (cutoffTerm M kcut R y : ℂ)) x‖ ≤
        Cp * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) := by
    intro ⟨p, hpS⟩
    obtain ⟨Cp, hCp0, hCp⟩ := listDeriv_monomial_cutoff_bound (n := n) M p.1
      (multiIdxToList p.2).reverse kcut
      (by rw [List.length_reverse]; have := hD p hpS; dsimp only [kcut]; omega)
    refine ⟨Cp, hCp0, fun R hR x => (hCp R hR x).trans (mul_le_mul_of_nonneg_left ?_ hCp0)⟩
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) ?_
    have : ((∑ j, p.1 j : ℕ) : ℝ) ≤ (dX : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun r => ∑ j, r.1 j) hpS)
    linarith
  choose Cp hCp0 hCp using hbd_S
  -- Uniform bound on `‖aeval s (q p)‖` over `closedBall s₀ ρ`
  have hq_S : ∀ p : S, ∃ Qp : ℝ, 0 ≤ Qp ∧
      ∀ s ∈ closedBall s₀ ρ, ‖Polynomial.aeval s (q p.1)‖ ≤ Qp := by
    intro p
    have hcont : Continuous (fun s : ℂ => ‖Polynomial.aeval s (q p.1)‖) := by
      have heq : (fun s : ℂ => ‖Polynomial.aeval s (q p.1)‖) =
          fun s => ‖Polynomial.eval s ((q p.1).map Complex.ofRealHom)‖ := funext fun s => by
        congr 1; simp only [Polynomial.aeval_def, Polynomial.eval_map]; rfl
      rw [heq]
      exact continuous_norm.comp (differentiable_eval_poly _).continuous
    obtain ⟨s₁, _, hs₁⟩ := (isCompact_closedBall s₀ ρ).exists_isMaxOn
      ⟨s₀, mem_closedBall_self hρ.le⟩ hcont.continuousOn
    exact ⟨‖Polynomial.aeval s₁ (q p.1)‖, norm_nonneg _, fun s hs => hs₁ hs⟩
  choose Qp hQp0 hQp using hq_S
  -- Uniform domination of `‖J_R(s)‖` on `sphere s₀ ρ` for all `R ≥ 1`
  obtain ⟨CF, hCF1, hCF⟩ := abs_evalReal_le F
  have hbase_int : Integrable (fun x : ESpace n =>
      ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ))) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ESpace n) (μ := volume)
      (r := 2 * ((n + 2 : ℕ) : ℝ))
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; push_cast; linarith)
    convert h using 2 with x
    congr 1; ring
  let domFn : ESpace n → ℝ := fun x =>
    gα' x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) +
      CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ))
  have hdom_int : Integrable domFn := hint'.add (hbase_int.const_mul (CF ^ 2))
  have hdom_nn : ∀ x, 0 ≤ domFn x := fun x => by
    have hg0 : 0 ≤ gα' x := by
      dsimp only [gα']; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hF_nn x) _]
    dsimp only [domFn]; positivity
  let Idom : ℝ := ∫ x : ESpace n, domFn x
  have hIdom0 : 0 ≤ Idom := integral_nonneg hdom_nn
  let Cstar : ℝ := ∑ p : S, Qp p * Cp p * Idom
  have hCstar0 : 0 ≤ Cstar :=
    Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hQp0 p) (hCp0 p)) hIdom0
  -- Prove the uniform cutoff integral bound for every `R ≥ 1`
  let Kbound : ℝ := (ρ⁻¹) ^ k * Cstar / ‖Polynomial.eval s₀ B₁‖
  have hR_bound : ∀ (R : ℝ), 1 ≤ R →
      ∫ x : ESpace n, gα x * cutoffTerm M kcut R x ≤ Kbound := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    let ψ : ESpace n → ℂ := fun x => (cutoffTerm M kcut R x : ℂ)
    have hψ_cd : ContDiff ℝ (D + 1) ψ :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_cutoffTerm M (D + 1) kcut (by dsimp only [kcut]; omega) hR0)
    have hψ_supp : HasCompactSupport ψ :=
      (hasCompactSupport_cutoffTerm M kcut hR0).comp_left Complex.ofReal_zero
    let IR : ℂ → ℂ := fun s => ∫ x : ESpace n, posCpow s (evalReal F x) * ψ x
    let vfn : ((Fin n → ℕ) × (Fin n → ℕ)) → ESpace n → ℂ := fun p x =>
      listDeriv (multiIdxToList p.2).reverse
        (fun y => (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) x
    let JR : ℂ → ℂ := fun s =>
      ∑ p ∈ S, Polynomial.aeval s (q p) * (-1 : ℂ) ^ (multiIdxToList p.2).length *
        ∫ x : ESpace n, posCpow (s + 1) (evalReal F x) * vfn p x
    -- Continuity and compact support of each `vfn p`
    have hv_cont : ∀ p ∈ S, Continuous (vfn p) := by
      intro p hpS
      have hlen : (multiIdxToList p.2).reverse.length ≤ D + 1 := by
        rw [List.length_reverse]; have := hD p hpS; omega
      have hmon : ContDiff ℝ (D + 1) (fun y : ESpace n => (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) :=
        (contDiff_prod_fin (D + 1) _ fun j =>
          (Complex.ofRealCLM.contDiff.comp
            (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow (p.1 j)).mul hψ_cd
      exact (contDiff_listDeriv _ hlen hmon).continuous
    have hv_supp : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), HasCompactSupport (vfn p) := by
      intro p
      have hbase_supp : HasCompactSupport (fun y : ESpace n =>
          (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) := hψ_supp.mul_left
      have hld_supp : ∀ (L : List (Fin n)) {w : ESpace n → ℂ},
          HasCompactSupport w → HasCompactSupport (listDeriv L w) := by
        intro L
        induction L with
        | nil => intro _ hw; exact hw
        | cons i A ih =>
          intro w hw
          have hA := ih hw
          refine HasCompactSupport.of_support_subset_isCompact hA.isCompact fun x hx => ?_
          rw [Function.mem_support] at hx
          by_contra hnx
          have hev : (fun t : ℝ => listDeriv A w (x + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 0]
              fun _ => 0 := by
            have hopen : IsOpen (tsupport (listDeriv A w))ᶜ := (isClosed_tsupport _).isOpen_compl
            have hcont : Continuous (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) :=
              continuous_const.add (continuous_id.smul continuous_const)
            filter_upwards [hcont.continuousAt.preimage_mem_nhds
              (hopen.mem_nhds (by
            rw [zero_smul, add_zero]; exact Set.mem_compl hnx))] with t ht
            exact image_eq_zero_of_notMem_tsupport ht
          exact hx ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev).deriv
      exact hld_supp _ hbase_supp
    -- Holomorphicity of `IR` on `{s | -α < s.re}` and `JR` on `{s | -(α' + 1) < s.re}`
    have hIR_diff : DifferentiableOn ℂ IR {s : ℂ | -α < s.re} :=
      differentiableOn_integral_posCpow hF_cont hF_nn hψ_cd.continuous hψ_supp hloc
    have hloc' : LocallyIntegrable gα' := by
      intro x₀
      obtain ⟨V, hV, hVint⟩ := hloc.add (locallyIntegrable_const (1 : ℝ)) x₀
      refine ⟨V, hV, hVint.mono' ?_ (Eventually.of_forall fun x => ?_)⟩
      · have hU : MeasurableSet {x : ESpace n | 0 < evalReal F x} :=
          (isOpen_lt continuous_const hF_cont).measurableSet
        have hcU : ContinuousOn (fun x => (evalReal F x) ^ (-α')) {x | 0 < evalReal F x} :=
          fun x (hx : 0 < evalReal F x) =>
            (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).comp_continuousWithinAt
              hF_cont.continuousWithinAt
        have heq : gα' =
            Set.indicator {x | 0 < evalReal F x} (fun x => (evalReal F x) ^ (-α')) := by
          ext x; dsimp only [gα']
          by_cases h0 : evalReal F x = 0
          · rw [if_pos h0, Set.indicator_of_notMem (by simp [h0])]
          · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
            rw [if_neg h0, Set.indicator_of_mem (show x ∈ {y | 0 < evalReal F y} from hp)]
        rw [heq]
        exact ((aestronglyMeasurable_indicator_iff hU).mpr
          (hcU.aestronglyMeasurable hU)).restrict
      · simp only [gα', Pi.add_apply, Real.norm_eq_abs]
        split_ifs with h0
        · rw [abs_zero]; linarith
        · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
          rw [abs_of_pos (Real.rpow_pos_of_pos hp _)]
          by_cases hf1 : evalReal F x ≤ 1
          · have : (evalReal F x) ^ (-α') ≤ (evalReal F x) ^ (-α) :=
              Real.rpow_le_rpow_of_exponent_ge hp hf1 (by linarith)
            linarith
          · replace hf1 := not_le.mp hf1
            have : (evalReal F x) ^ (-α') ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hf1.le (by linarith)
            linarith [Real.rpow_pos_of_pos hp (-α)]
    let UJ : Set ℂ := {s : ℂ | -(α' + 1) < s.re}
    have hUJ_open : IsOpen UJ := isOpen_lt continuous_const Complex.continuous_re
    have hUJ_sub : closedBall s₀ ρ ⊆ UJ := by
      intro s hs
      rw [mem_closedBall, dist_eq_norm] at hs
      have hd : |s.re - s₀.re| ≤ ρ := (Complex.abs_re_le_norm (s - s₀)).trans hs
      rw [abs_le] at hd
      change -(α' + 1) < s.re
      simp only [s₀, Complex.neg_re, Complex.ofReal_re] at hd
      linarith
    have hJR_diff : DifferentiableOn ℂ JR UJ := by
      refine DifferentiableOn.fun_sum (u := S) fun p hpS => ?_
      have hpoly : Differentiable ℂ (fun s : ℂ =>
          Polynomial.aeval s (q p) * (-1 : ℂ) ^ (multiIdxToList p.2).length) := by
        have heq : (fun s : ℂ => Polynomial.aeval s (q p) *
              (-1 : ℂ) ^ (multiIdxToList p.2).length) =
            fun s => Polynomial.eval s ((q p).map Complex.ofRealHom) *
              (-1 : ℂ) ^ (multiIdxToList p.2).length := funext fun s => by
          congr 1; simp only [Polynomial.aeval_def, Polynomial.eval_map]; rfl
        rw [heq]
        exact (differentiable_eval_poly _).mul_const _
      have hint_diff : DifferentiableOn ℂ
          (fun s : ℂ => ∫ x : ESpace n, posCpow (s + 1) (evalReal F x) * vfn p x) UJ := by
        have hbase := differentiableOn_integral_posCpow hF_cont hF_nn (hv_cont p hpS)
          (hv_supp p) hloc'
        exact hbase.comp (differentiable_id.add (differentiable_const 1)).differentiableOn
          fun s (hs : -(α' + 1) < s.re) => by
            change -α' < (s + 1).re
            simp only [Complex.add_re, Complex.one_re]; linarith
      exact hpoly.differentiableOn.mul hint_diff
    -- Functional equation `aeval s b * IR s = JR s` for `s.re > D`, hence on `{s | -α < s.re}`
    have hfe_large : ∀ s : ℂ, (D : ℝ) < s.re → Polynomial.aeval s b * IR s = JR s := by
      intro s hs
      dsimp only [IR, JR]
      rw [← integral_const_mul]
      have hcongr : (fun x : ESpace n => Polynomial.aeval s b * (posCpow s (evalReal F x) * ψ x)) =
          fun x => ∑ p ∈ S, Polynomial.aeval s (q p) *
            (listDeriv (multiIdxToList p.2) (fun y => posCpow (s + 1) (evalReal F y)) x *
              ((∏ j, (x j : ℂ) ^ p.1 j) * ψ x)) := by
        ext x
        rw [← mul_assoc, ← hpt s hs x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hcongr, integral_finsetSum S]
      · refine Finset.sum_congr rfl fun p hpS => ?_
        rw [integral_const_mul]
        have hlen := hD p hpS
        have hu_cd : ContDiff ℝ (multiIdxToList p.2).length
            (fun y : ESpace n => posCpow (s + 1) (evalReal F y)) :=
          (contDiff_posCpow (multiIdxToList p.2).length (by
            have : ((multiIdxToList p.2).length : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hlen
            simp only [Complex.add_re, Complex.one_re]; linarith)).comp (contDiff_evalReal F _)
        have hv_cd : ContDiff ℝ (multiIdxToList p.2).length
            (fun y : ESpace n => (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) :=
          ((contDiff_prod_fin (D + 1) _ fun j =>
            (Complex.ofRealCLM.contDiff.comp
              (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow (p.1 j)).mul
            hψ_cd).of_le (by exact_mod_cast (by omega : (multiIdxToList p.2).length ≤ D + 1))
        rw [integral_listDeriv_mul (multiIdxToList p.2) hu_cd hv_cd hψ_supp.mul_left, ← mul_assoc]
      · intro p hpS
        have hlen := hD p hpS
        have hu_cd : ContDiff ℝ (multiIdxToList p.2).length
            (fun y : ESpace n => posCpow (s + 1) (evalReal F y)) :=
          (contDiff_posCpow _ (by
            have : ((multiIdxToList p.2).length : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hlen
            simp only [Complex.add_re, Complex.one_re]; linarith)).comp (contDiff_evalReal F _)
        have hdu_cont : Continuous (listDeriv (multiIdxToList p.2)
            (fun y => posCpow (s + 1) (evalReal F y))) :=
          (contDiff_listDeriv _ le_rfl hu_cd).continuous
        have hw_cont : Continuous (fun y : ESpace n => (∏ j, (y j : ℂ) ^ p.1 j) * ψ y) :=
          (continuous_finsetProd _ fun j _ =>
            (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).pow _).mul
            hψ_cd.continuous
        exact ((hdu_cont.mul hw_cont).const_mul _).integrable_of_hasCompactSupport
          (hψ_supp.mul_left.mul_left.comp_left (mul_zero _))
    have hfe_all : ∀ s : ℂ, -α < s.re → JR s = Polynomial.aeval s b * IR s := by
      let W : Set ℂ := {s : ℂ | -α < s.re}
      have hW_open : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
      have hW_conn : IsPreconnected W :=
        Convex.isPreconnected fun a (ha : -α < a.re) b (hb : -α < b.re) t u ht hu htu => by
          change -α < (t • a + u • b).re
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have h1 : t * (-α) + u * (-α) = -α := by rw [← add_mul, htu, one_mul]
          rcases eq_or_lt_of_le ht with rfl | htp
          · simp only [zero_mul, zero_add] at h1 ⊢; rw [zero_add] at htu; subst htu; linarith
          · nlinarith [mul_lt_mul_of_pos_left ha htp, mul_le_mul_of_nonneg_left hb.le hu]
      have hW_sub : W ⊆ UJ := fun s (hs : -α < s.re) => by
        change -(α' + 1) < s.re; linarith
      have hb_diff : Differentiable ℂ (fun s : ℂ => Polynomial.aeval s b) := by
        have heq : (fun s : ℂ => Polynomial.aeval s b) = fun s => Polynomial.eval s bC :=
          funext haeval_b
        rw [heq]; exact differentiable_eval_poly bC
      have han1 : AnalyticOnNhd ℂ JR W := (hJR_diff.mono hW_sub).analyticOnNhd hW_open
      have han2 : AnalyticOnNhd ℂ (fun s => Polynomial.aeval s b * IR s) W :=
        (hb_diff.differentiableOn.mul hIR_diff).analyticOnNhd hW_open
      let z₁ : ℂ := ((D : ℝ) + 1 : ℂ)
      have hz₁ : z₁ ∈ W := by
        change -α < z₁.re
        simp only [z₁, Complex.add_re, Complex.ofReal_re, Complex.one_re]
        linarith [Nat.cast_nonneg (α := ℝ) D]
      have hev : JR =ᶠ[𝓝 z₁] fun s => Polynomial.aeval s b * IR s := by
        have hopenD : IsOpen {s : ℂ | (D : ℝ) < s.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        filter_upwards [hopenD.mem_nhds (by
          change (D : ℝ) < z₁.re
          simp only [z₁, Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith)]
          with s hs
        exact (hfe_large s hs).symm
      exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hW_conn hz₁ hev hs
    -- Uniform sphere bound `‖JR s‖ ≤ Cstar` on `sphere s₀ ρ`
    have hsph : ∀ s ∈ sphere s₀ ρ, ‖JR s‖ ≤ Cstar := by
      intro s hs
      have hs_cb : s ∈ closedBall s₀ ρ := sphere_subset_closedBall hs
      rw [mem_sphere, dist_eq_norm] at hs
      have hd : |s.re - s₀.re| ≤ ρ := (Complex.abs_re_le_norm (s - s₀)).trans hs.le
      rw [abs_le] at hd
      simp only [s₀, Complex.neg_re, Complex.ofReal_re] at hd
      have hre_lo : -α' ≤ (s + 1).re := by
        simp only [Complex.add_re, Complex.one_re]; linarith
      have hre_hi : (s + 1).re ≤ 2 := by
        simp only [Complex.add_re, Complex.one_re]; linarith
      dsimp only [JR, Cstar]
      rw [← Finset.sum_coe_sort S]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
      rw [mul_assoc]
      refine mul_le_mul (hQp p s hs_cb) ?_ (norm_nonneg _) (hQp0 p)
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [show Cp p * Idom = ∫ x : ESpace n, Cp p * domFn x from
        (integral_const_mul (Cp p) domFn).symm]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hdom_int.const_mul (Cp p)) (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [norm_mul, norm_posCpow]
      have hv_le := hCp p R hR x
      have hbase : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
      split_ifs with hfx
      · refine (mul_le_mul_of_nonneg_left hv_le (by positivity)).trans ?_
        rw [show (evalReal F x) ^ (s + 1).re *
              (Cp p * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ))) =
            Cp p * ((evalReal F x) ^ (s + 1).re *
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ))) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (hCp0 p)
        by_cases hf1 : evalReal F x ≤ 1
        · have h1 : (evalReal F x) ^ (s + 1).re ≤ gα' x := by
            dsimp only [gα']; rw [if_neg hfx.ne']
            exact Real.rpow_le_rpow_of_exponent_ge hfx hf1 hre_lo
          have h2 : ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) ≤
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hbase (by dsimp only [M]; push_cast; linarith)
          have hterm1 : (evalReal F x) ^ (s + 1).re *
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) ≤
              gα' x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by linarith [Real.rpow_pos_of_pos hfx (s + 1).re])
          have hterm2 : (0 : ℝ) ≤ CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ)) := by
            positivity
          dsimp only [domFn]; linarith
        · replace hf1 := not_le.mp hf1
          have h1 : (evalReal F x) ^ (s + 1).re ≤
              CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((2 * dF : ℕ) : ℝ) := by
            calc (evalReal F x) ^ (s + 1).re
                ≤ (evalReal F x) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hf1.le hre_hi
              _ = |evalReal F x| ^ 2 := by rw [Real.rpow_two, sq_abs]
              _ ≤ (CF * ((1 : ℝ) + ‖x‖ ^ 2) ^ dF) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hCF x) 2
              _ = CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((2 * dF : ℕ) : ℝ) := by
                  rw [mul_pow, ← pow_mul, mul_comm dF 2, Real.rpow_natCast]
          have hterm2 : (evalReal F x) ^ (s + 1).re *
              ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) ≤
              CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ)) := by
            calc (evalReal F x) ^ (s + 1).re *
                  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ))
                ≤ CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ ((2 * dF : ℕ) : ℝ) *
                    ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ) + (dX : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^
                    (((2 * dF : ℕ) : ℝ) + (-(M : ℝ) + (dX : ℝ))) := by
                  rw [mul_assoc, ← Real.rpow_add (by positivity)]
              _ ≤ CF ^ 2 * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 2 : ℕ) : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hbase ?_) (by positivity)
                  dsimp only [M]; push_cast; linarith
          have hg0 : 0 ≤ gα' x := by
            dsimp only [gα']; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hF_nn x) _]
          have hterm1 : (0 : ℝ) ≤ gα' x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M' : ℝ)) := by positivity
          dsimp only [domFn]; linarith
      · rw [zero_mul]; exact mul_nonneg (hCp0 p) (hdom_nn x)
    -- Apply pole cancellation via iterated `dslope`
    let gfn : ℂ → ℂ := fun s => Polynomial.eval s B₁ * IR s
    let Lval : ℂ := Polynomial.eval s₀ B₁ * IR s₀
    have hlim_IR : Tendsto (fun ε : ℝ => IR (s₀ + (ε : ℂ))) (𝓝[>] 0) (𝓝 (IR s₀)) :=
      tendsto_integral_posCpow_right hF_cont hF_nn hψ_cd.continuous hψ_supp hloc
    have hlim_B1 : Tendsto (fun ε : ℝ => Polynomial.eval (s₀ + (ε : ℂ)) B₁) (𝓝[>] 0)
        (𝓝 (Polynomial.eval s₀ B₁)) := by
      have hc : Continuous (fun ε : ℝ => Polynomial.eval (s₀ + (ε : ℂ)) B₁) :=
        (differentiable_eval_poly B₁).continuous.comp
          (continuous_const.add Complex.continuous_ofReal)
      have ht : Tendsto (fun ε : ℝ => Polynomial.eval (s₀ + (ε : ℂ)) B₁)
          (𝓝 0) (𝓝 (Polynomial.eval s₀ B₁)) := by
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto 0
      exact ht.mono_left nhdsWithin_le_nhds
    have hrel : ∀ s ∈ UJ, s₀.re < s.re → JR s = (s - s₀) ^ k * gfn s := by
      intro s _ hsre
      have hsre' : -α < s.re := by
        simpa only [s₀, Complex.neg_re, Complex.ofReal_re] using hsre
      rw [hfe_all s hsre', haeval_b, hbfac, mul_assoc]
    have hL_le : ‖Lval‖ ≤ (ρ⁻¹) ^ k * Cstar :=
      norm_limit_le_of_pow_mul_eq hρ hCstar0 k hUJ_open hUJ_sub hJR_diff hrel
        (hlim_B1.mul hlim_IR) hsph
    have hIR_le : ‖IR s₀‖ ≤ Kbound := by
      rw [le_div_iff₀' (norm_pos_iff.mpr hB₁0), ← norm_mul]
      exact hL_le
    -- Identify `IR s₀` with the real nonnegative integral `∫ gα x * cutoffTerm M kcut R x`
    have hreal_eq : IR s₀ = ((∫ x : ESpace n, gα x * cutoffTerm M kcut R x : ℝ) : ℂ) := by
      dsimp only [IR, ψ]
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [posCpow, gα, s₀, Complex.ofReal_mul]
      by_cases h0 : evalReal F x = 0
      · simp only [h0, lt_irrefl, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
        simp only [h0, hp, ↓reduceIte]
        congr 1
        rw [← Complex.ofReal_neg, Complex.ofReal_cpow hp.le]
    have hcut_nn : ∀ x : ESpace n, 0 ≤ cutoffTerm M kcut R x := fun x => by
      unfold cutoffTerm posPartPow
      split_ifs with h
      · exact mul_nonneg (by positivity) (pow_pos h kcut).le
      · rw [mul_zero]
    have hint_nn : 0 ≤ ∫ x : ESpace n, gα x * cutoffTerm M kcut R x :=
      integral_nonneg fun x => mul_nonneg
        (by dsimp only [gα]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hF_nn x) _])
        (hcut_nn x)
    rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hint_nn] at hIR_le
    exact hIR_le
  -- Pass to `R → ∞` along `R = m + 1` (`m : ℕ`) by monotone convergence (`lintegral_iSup`)!
  refine ⟨M, ?_⟩
  have hgα_meas : AEStronglyMeasurable gα volume := by
    have hU : MeasurableSet {x : ESpace n | 0 < evalReal F x} :=
      (isOpen_lt continuous_const hF_cont).measurableSet
    have hcU : ContinuousOn (fun x => (evalReal F x) ^ (-α)) {x | 0 < evalReal F x} :=
      fun x (hx : 0 < evalReal F x) =>
        (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).comp_continuousWithinAt
          hF_cont.continuousWithinAt
    have heq : gα = Set.indicator {x | 0 < evalReal F x} (fun x => (evalReal F x) ^ (-α)) := by
      ext x; dsimp only [gα]
      by_cases h0 : evalReal F x = 0
      · rw [if_pos h0, Set.indicator_of_notMem (by simp [h0])]
      · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
        rw [if_neg h0, Set.indicator_of_mem (show x ∈ {y | 0 < evalReal F y} from hp)]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff hU).mpr (hcU.aestronglyMeasurable hU)
  have hw_cont : Continuous (fun x : ESpace n => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)))
  refine ⟨hgα_meas.mul hw_cont.aestronglyMeasurable, ?_⟩
  have hgα_nn : ∀ x, 0 ≤ gα x := fun x => by
    dsimp only [gα]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hF_nn x) _]
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
    mul_nonneg (hgα_nn x) (by positivity))]
  let seq : ℕ → ESpace n → ℝ := fun m x => gα x * cutoffTerm M kcut ((m : ℝ) + 1) x
  have hseq_nn : ∀ m x, 0 ≤ seq m x := fun m x => by
    dsimp only [seq, cutoffTerm, posPartPow]
    have hg0 : 0 ≤ gα x := by
      dsimp only [gα]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hF_nn x) _]
    split_ifs with h
    · exact mul_nonneg hg0 (mul_nonneg (by positivity) (pow_pos h kcut).le)
    · rw [mul_zero, mul_zero]
  have hseq_int : ∀ m : ℕ, Integrable (seq m) := by
    intro m
    let R : ℝ := (m : ℝ) + 1
    have hR0 : 0 < R := by positivity
    let K : Set (ESpace n) := closedBall 0 R
    have h1 : IntegrableOn gα K := hloc.integrableOn_isCompact (isCompact_closedBall 0 R)
    have h2 : Integrable (K.indicator gα) :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr h1
    refine h2.mono'
      (hgα_meas.mul
        (contDiff_cutoffTerm M 0 kcut (by dsimp only [kcut]; omega)
          hR0).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hseq_nn m x)]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hcut1 : cutoffTerm M kcut R x ≤ 1 :=
        (le_abs_self _).trans ((abs_cutoffTerm_le M kcut hR0 x).trans
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
            (neg_nonpos.mpr (Nat.cast_nonneg M))))
      exact mul_le_of_le_one_right
        (by dsimp only [gα]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hF_nn x) _])
        hcut1
    · have hgt : R < ‖x‖ := by
        rw [mem_closedBall, dist_zero_right] at hx; linarith
      simp only [seq, R, cutoffTerm_eq_zero_of_lt M kcut hR0 hgt, mul_zero,
        Set.indicator_of_notMem hx, le_rfl]
  have hmono_cut : ∀ x : ESpace n, Monotone (fun m : ℕ => ENNReal.ofReal (seq m x)) := by
    intro x m₁ m₂ hm
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [seq, cutoffTerm, posPartPow]
    have hg0 : 0 ≤ gα x := by
      dsimp only [gα]; split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hF_nn x) _]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hg0
    have hR1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have hR2 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    have hdiv : ‖x‖ ^ 2 / ((m₂ : ℝ) + 1) ^ 2 ≤ ‖x‖ ^ 2 / ((m₁ : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg ‖x‖) (sq_pos_of_pos hR1)
        (pow_le_pow_left₀ hR1.le hR2 2)
    split_ifs with h1 h2 h2
    · exact pow_le_pow_left₀ h1.le (by linarith) kcut
    · linarith
    · exact (pow_pos h2 kcut).le
    · exact le_rfl
  have hsup_eq : ∀ x : ESpace n,
      ENNReal.ofReal (gα x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) =
        ⨆ m : ℕ, ENNReal.ofReal (seq m x) := by
    intro x
    have htend : Tendsto (fun m : ℕ => seq m x) atTop
        (𝓝 (gα x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)))) := by
      have hdiv0 : Tendsto (fun m : ℕ => ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hsub1 : Tendsto (fun m : ℕ => 1 - ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hdiv0
      have hpp : Tendsto (fun m : ℕ => posPartPow kcut (1 - ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2))
          atTop (𝓝 1) := by
        have hc : Continuous (posPartPow kcut) :=
          (contDiff_posPartPow 0 kcut (by dsimp only [kcut]; omega)).continuous
        have h1 : posPartPow kcut 1 = 1 := by
          simp only [posPartPow, zero_lt_one, ↓reduceIte, one_pow]
        have ht1 := (hc.tendsto 1).comp hsub1
        rwa [h1] at ht1
      simpa only [seq, cutoffTerm, mul_one, mul_assoc] using
        (hpp.const_mul (((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)))).const_mul (gα x)
    have ht1 : Tendsto (fun m : ℕ => ENNReal.ofReal (seq m x)) atTop
        (𝓝 (ENNReal.ofReal (gα x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp htend
    exact tendsto_nhds_unique ht1 (tendsto_atTop_iSup (hmono_cut x))
  have haemeas : ∀ m : ℕ, AEMeasurable (fun x => ENNReal.ofReal (seq m x)) volume := fun m =>
    ENNReal.measurable_ofReal.comp_aemeasurable (hseq_int m).1.aemeasurable
  have hl_eq : (∫⁻ x : ESpace n, ENNReal.ofReal (gα x * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ)))) =
      ⨆ m : ℕ, ∫⁻ x : ESpace n, ENNReal.ofReal (seq m x) := by
    simp_rw [hsup_eq]
    exact MeasureTheory.lintegral_iSup' haemeas
      (Eventually.of_forall fun x _ _ hm => hmono_cut x hm)
  rw [hl_eq]
  have hK0 : 0 ≤ Kbound := by
    have h01 := hR_bound 1 le_rfl
    have hnn : 0 ≤ ∫ x : ESpace n, gα x * cutoffTerm M kcut 1 x := by
      have h00 : 0 ≤ ∫ x : ESpace n, seq 0 x := integral_nonneg fun x => hseq_nn 0 x
      simpa only [seq, Nat.cast_zero, zero_add] using h00
    exact hnn.trans h01
  refine lt_of_le_of_lt (b := ENNReal.ofReal Kbound) (iSup_le fun m => ?_) ENNReal.ofReal_lt_top
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hseq_int m)
    (Eventually.of_forall (hseq_nn m))]
  exact ENNReal.ofReal_le_ofReal (hR_bound ((m : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) m]))

/-- Global weighted-`L¹` integrability of `F(x)^(-α)` for every nonzero polynomial `F ≥ 0` on
`ℝⁿ` and every real exponent `α ≥ 0` such that `F^(-α)` is locally integrable. -/
private theorem integrable_rpow_nonneg_poly_weight {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (hF : F ≠ 0) (hF_nn : ∀ x : ESpace n, 0 ≤ evalReal F x) {α : ℝ} (hα : 0 ≤ α)
    (hloc : LocallyIntegrable (fun x : ESpace n =>
      if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α))) :
    ∃ M : ℕ, Integrable (fun x : ESpace n =>
      (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-α)) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) := by
  suffices hind : ∀ (m : ℕ) (γ : ℝ), 0 ≤ γ → γ < (m : ℝ) →
      LocallyIntegrable (fun x : ESpace n =>
        if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-γ)) →
      ∃ M : ℕ, Integrable (fun x : ESpace n =>
        (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-γ)) *
          ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) from
    hind (Nat.floor α + 1) α hα (by push_cast; exact Nat.lt_floor_add_one α) hloc
  intro m
  induction m with
  | zero => intro γ hγ0 hγlt; rw [Nat.cast_zero] at hγlt; linarith
  | succ m ih =>
    intro γ hγ0 hγlt hlocγ
    rw [Nat.cast_succ] at hγlt
    have hw_base : Integrable (fun x : ESpace n =>
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) := by
      have h := integrable_rpow_neg_one_add_norm_sq (E := ESpace n) (μ := volume)
        (r := 2 * ((n + 1 : ℕ) : ℝ))
        (by rw [finrank_euclideanSpace, Fintype.card_fin]; push_cast; linarith)
      convert h using 2 with x
      congr 1; ring
    cases m with
    | zero =>
      -- `0 ≤ γ < 1`: choose `α' = 0` directly!
      have hint0 : Integrable (fun x : ESpace n =>
          (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-(0 : ℝ))) *
            ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) := by
        have hF_cont : Continuous (evalReal F) := (contDiff_evalReal F 0).continuous
        have hU : MeasurableSet {x : ESpace n | evalReal F x ≠ 0} :=
          (isOpen_ne_fun hF_cont continuous_const).measurableSet
        refine hw_base.mono' ?_ (Eventually.of_forall fun x => ?_)
        · have heq : (fun x : ESpace n =>
              (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-(0 : ℝ)))) =
              Set.indicator {x | evalReal F x ≠ 0} (fun _ => (1 : ℝ)) := by
            ext x
            by_cases h0 : evalReal F x = 0
            · rw [if_pos h0, Set.indicator_of_notMem (by simp [h0])]
            · rw [if_neg h0, neg_zero, Real.rpow_zero,
                Set.indicator_of_mem (show x ∈ {y | evalReal F y ≠ 0} from h0)]
          rw [show (fun x : ESpace n =>
                (if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-(0 : ℝ))) *
                  ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) =
              fun x => Set.indicator {y | evalReal F y ≠ 0} (fun _ => (1 : ℝ)) x *
                ((1 : ℝ) + ‖x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) from
            funext fun x => by rw [← heq]]
          exact (aestronglyMeasurable_const.indicator hU).mul hw_base.aestronglyMeasurable
        · rw [Real.norm_eq_abs]
          split_ifs with h0
          · rw [zero_mul, abs_zero]; positivity
          · rw [neg_zero, Real.rpow_zero, one_mul, abs_of_pos (by positivity)]
      exact weighted_integrable_step F hF hF_nn hγ0 le_rfl
        (by rw [Nat.cast_zero, zero_add] at hγlt; linarith) hγ0 hlocγ hint0
    | succ m' =>
      by_cases hsmall : γ < ((m' + 1 : ℕ) : ℝ)
      · exact ih γ hγ0 hsmall hlocγ
      · replace hsmall := not_lt.mp hsmall
        let m1 : ℝ := ((m' + 1 : ℕ) : ℝ)
        have hm1_ge : 1 ≤ m1 := by dsimp only [m1]; exact_mod_cast Nat.succ_pos m'
        let γ' : ℝ := (γ - 1 + m1) / 2
        have hγ'0 : 0 ≤ γ' := by dsimp only [γ']; linarith
        have hγ'_lt_m1 : γ' < m1 := by dsimp only [γ', m1] at *; linarith
        have hγ_sub : γ - 1 < γ' := by dsimp only [γ', m1] at *; linarith
        have hγ'_le : γ' ≤ γ := by dsimp only [γ', m1] at *; linarith
        have hloc' : LocallyIntegrable (fun x : ESpace n =>
            if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-γ')) := by
          have hF_cont : Continuous (evalReal F) := (contDiff_evalReal F 0).continuous
          have hU : MeasurableSet {x : ESpace n | 0 < evalReal F x} :=
            (isOpen_lt continuous_const hF_cont).measurableSet
          have hcU : ContinuousOn (fun x => (evalReal F x) ^ (-γ')) {x | 0 < evalReal F x} :=
            fun x (hx : 0 < evalReal F x) =>
              (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).comp_continuousWithinAt
                hF_cont.continuousWithinAt
          refine fun x₀ => ?_
          obtain ⟨V, hV, hVint⟩ := hlocγ.add (locallyIntegrable_const (1 : ℝ)) x₀
          refine ⟨V, hV, hVint.mono' ?_ (Eventually.of_forall fun x => ?_)⟩
          · have heq : (fun x : ESpace n =>
                if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-γ')) =
                Set.indicator {x | 0 < evalReal F x} (fun x => (evalReal F x) ^ (-γ')) := by
              ext x
              by_cases h0 : evalReal F x = 0
              · rw [if_pos h0, Set.indicator_of_notMem (by simp [h0])]
              · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
                rw [if_neg h0, Set.indicator_of_mem (show x ∈ {y | 0 < evalReal F y} from hp)]
            rw [heq]
            exact ((aestronglyMeasurable_indicator_iff hU).mpr
              (hcU.aestronglyMeasurable hU)).restrict
          · simp only [Pi.add_apply, Real.norm_eq_abs]
            split_ifs with h0
            · rw [abs_zero]; linarith
            · have hp : 0 < evalReal F x := lt_of_le_of_ne (hF_nn x) (Ne.symm h0)
              rw [abs_of_pos (Real.rpow_pos_of_pos hp _)]
              by_cases hf1 : evalReal F x ≤ 1
              · linarith [Real.rpow_le_rpow_of_exponent_ge hp hf1 (by linarith : -γ ≤ -γ')]
              · replace hf1 := not_le.mp hf1
                linarith [Real.rpow_le_one_of_one_le_of_nonpos hf1.le (by linarith : -γ' ≤ 0),
                  Real.rpow_pos_of_pos hp (-γ)]
        obtain ⟨M', hint'⟩ := ih γ' hγ'0 hγ'_lt_m1 hloc'
        exact weighted_integrable_step F hF hF_nn hγ0 hγ'0 hγ_sub hγ'_le hlocγ hint'

end AnalyticContinuation

/-! ### Part 4: Main theorems on complex polynomials and tempered distributions -/

section MainTheorems

/-- Multi-index coordinate partial derivative `∂^β = ∂_{x₁}^{β₁} ⋯ ∂_{xₙ}^{βₙ}` acting on
`u : EuclideanSpace ℝ (Fin n) → ℂ`. -/
noncomputable def multiPartial {n : ℕ} (β : Fin n → ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  ((List.finRange n).flatMap fun i => List.replicate (β i) i).foldr
    (fun i g x => deriv (fun t : ℝ => g (x + t • EuclideanSpace.single i 1)) 0) u

private lemma multiPartial_eq_listDeriv {n : ℕ} (β : Fin n → ℕ) (u : ESpace n → ℂ) :
    multiPartial β u = listDeriv (multiIdxToList β) u := by
  unfold multiPartial
  change (multiIdxToList β).foldr coordDeriv u = listDeriv (multiIdxToList β) u
  induction multiIdxToList β with
  | nil => rfl
  | cons i rest ih => simp only [List.foldr_cons, listDeriv, ih]

/-- **Bernstein-Sato Functional Equation**: For every `n : ℕ` and every nonzero real polynomial
`F : MvPolynomial (Fin n) ℝ`, there exist a nonzero polynomial `b : Polynomial ℝ` (the
`b`-function relation), an order bound `D : ℕ`, and a polynomial differential operator
`∑_{p ∈ S} q_p(s) x^{p.1} ∂^{p.2}` with coefficients in `ℝ[s][x₁, ..., xₙ]` of differential
order at most `D` sending the truncated complex power `F(x)_{+}^{s + 1}` to `b(s) F(x)_{+}^s`
pointwise on all of `ℝⁿ` whenever `D < s.re`. -/
theorem bernstein_sato_functional_equation (n : ℕ) (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0) :
    ∃ (b : Polynomial ℝ) (D : ℕ) (S : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (q : (Fin n → ℕ) × (Fin n → ℕ) → Polynomial ℝ),
      b ≠ 0 ∧
      (∀ p ∈ S, ∑ i, p.2 i ≤ D) ∧
      ∀ (s : ℂ), (D : ℝ) < s.re → ∀ (x : EuclideanSpace ℝ (Fin n)),
        (∑ p ∈ S, Polynomial.aeval s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
            multiPartial p.2
              (fun y => if 0 < MvPolynomial.eval (fun i => y i) F
                then ((MvPolynomial.eval (fun i => y i) F : ℝ) : ℂ) ^ (s + 1) else 0) x) =
          Polynomial.aeval s b *
            (if 0 < MvPolynomial.eval (fun i => x i) F
              then ((MvPolynomial.eval (fun i => x i) F : ℝ) : ℂ) ^ s else 0) := by
  obtain ⟨b, D, S, q, hb0, hD, hpt⟩ := bernstein_sato_pointwise F hF
  refine ⟨b, D, S, q, hb0, fun p hp => ?_, fun s hs x => ?_⟩
  · simpa only [multiIdxToList_length] using hD p hp
  · simp only [multiPartial_eq_listDeriv]
    exact hpt s hs x

/-- Evaluation of a complex multivariate polynomial on `ℝⁿ`. -/
noncomputable def evalComplexPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (x : ESpace n) : ℂ :=
  MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P

/-- Reciprocal of a complex polynomial `P` on `ℝⁿ`, defined as `0` on the real zero locus of `P`. -/
noncomputable def recipPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (x : ESpace n) : ℂ :=
  if MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P = 0 then 0
  else (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P)⁻¹

/-- Real norm-squared polynomial `F = (Re P)² + (Im P)² ∈ ℝ[x₁, ..., xₙ]`. -/
private noncomputable def normSqPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℝ :=
  let pre : MvPolynomial (Fin n) ℝ :=
    ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).re
  let pim : MvPolynomial (Fin n) ℝ :=
    ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).im
  pre ^ 2 + pim ^ 2

private lemma evalReal_normSqPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : ESpace n) :
    evalReal (normSqPoly P) x = ‖evalComplexPoly n P x‖ ^ 2 := by
  classical
  let pre : MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).re
  let pim : MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).im
  have hre : evalReal pre x = (evalComplexPoly n P x).re := by
    simp only [pre, evalReal, evalComplexPoly, map_sum, MvPolynomial.eval_monomial]
    rw [MvPolynomial.eval_eq', Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprod : (∏ i : Fin n, ((x i : ℝ) : ℂ) ^ d i) = ((∏ i : Fin n, x i ^ d i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have him : evalReal pim x = (evalComplexPoly n P x).im := by
    simp only [pim, evalReal, evalComplexPoly, map_sum, MvPolynomial.eval_monomial]
    rw [MvPolynomial.eval_eq', Complex.im_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprod : (∏ i : Fin n, ((x i : ℝ) : ℂ) ^ d i) = ((∏ i : Fin n, x i ^ d i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change evalReal (pre ^ 2 + pim ^ 2) x = ‖evalComplexPoly n P x‖ ^ 2
  simp only [evalReal, map_add, map_pow] at hre him ⊢
  rw [hre, him, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma normSqPoly_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    normSqPoly P ≠ 0 := by
  classical
  have hex : ∃ d, P.coeff d ≠ 0 := by
    by_contra hno
    apply hP; ext d
    rw [MvPolynomial.coeff_zero]
    by_contra hd; exact hno ⟨d, hd⟩
  obtain ⟨d₀, hd₀⟩ := hex
  let pre : MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).re
  let pim : MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).im
  have hcoeff_re : pre.coeff d₀ = (P.coeff d₀).re := by
    simp only [pre, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' P.support d₀]
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp h, Complex.zero_re]
  have hcoeff_im : pim.coeff d₀ = (P.coeff d₀).im := by
    simp only [pim, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' P.support d₀]
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp h, Complex.zero_im]
  have hne : pre ≠ 0 ∨ pim ≠ 0 := by
    by_cases hr : (P.coeff d₀).re ≠ 0
    · exact Or.inl fun h => hr (by rw [← hcoeff_re, h, MvPolynomial.coeff_zero])
    · replace hr : (P.coeff d₀).re = 0 := not_ne_iff.mp hr
      have hi : (P.coeff d₀).im ≠ 0 := fun hi => hd₀ (Complex.ext hr hi)
      exact Or.inr fun h => hi (by rw [← hcoeff_im, h, MvPolynomial.coeff_zero])
  -- Factor `map ofReal (pre^2 + pim^2) = P * conj(P) ≠ 0` in `MvPolynomial (Fin n) ℂ`
  intro hsum0
  let Pbar : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.map Complex.ofRealHom pre -
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom pim
  have hPeq : MvPolynomial.map Complex.ofRealHom pre +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom pim = P := by
    ext d
    simp only [pre, pim, map_sum, MvPolynomial.map_monomial, Complex.ofRealHom_eq_coe,
      MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hd : d ∈ P.support
    · simp only [hd, ↓reduceIte]; rw [mul_comm Complex.I, Complex.re_add_im]
    · simp only [hd, ↓reduceIte, mul_zero, add_zero, MvPolynomial.notMem_support_iff.mp hd]
  have hprod : P * Pbar = MvPolynomial.map Complex.ofRealHom (normSqPoly P) := by
    have hns : normSqPoly P = pre ^ 2 + pim ^ 2 := rfl
    rw [hns, ← hPeq]
    have hI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    dsimp only [Pbar]
    simp only [map_add, map_pow]
    linear_combination -(MvPolynomial.map Complex.ofRealHom pim) ^ 2 * hI2
  have hPbar0 : Pbar ≠ 0 := by
    intro hb0
    have hcd := congr_arg (MvPolynomial.coeff d₀) hb0
    simp only [Pbar, MvPolynomial.coeff_sub, MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe,
      MvPolynomial.coeff_C_mul, hcoeff_re, hcoeff_im, MvPolynomial.coeff_zero] at hcd
    have hre0 : (P.coeff d₀).re = 0 := by
      have h1 := congr_arg Complex.re hcd
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Complex.zero_re] using h1
    have him0 : (P.coeff d₀).im = 0 := by
      have h1 := congr_arg Complex.im hcd
      have h2 : 0 - (P.coeff d₀).im = 0 := by
        simpa only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] using h1
      linarith
    exact hd₀ (Complex.ext hre0 him0)
  have _ := hne
  rw [hsum0, map_zero] at hprod
  exact mul_ne_zero hP hPbar0 hprod

/-- **Sharp Weighted-`L¹` Theorem for Negative Powers of Polynomials**:
for every dimension `n : ℕ`, every complex polynomial `P : MvPolynomial (Fin n) ℂ`, and every real
exponent `β > 0`, if `x ↦ ‖P(x)‖ ^ (-β)` (set to `0` on the real zero locus of `P`) is locally
integrable on `ℝⁿ`, then there exists `M : ℕ` such that
`x ↦ ‖P(x)‖ ^ (-β) * (1 + ‖x‖ ^ 2) ^ (-(M : ℝ))` is globally integrable on `ℝⁿ`. -/
theorem integrable_rpow_norm_poly_weight (n : ℕ) (P : MvPolynomial (Fin n) ℂ) {β : ℝ}
    (hβ : 0 < β)
    (hloc : LocallyIntegrable (fun x : ESpace n =>
      if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β))) :
    ∃ M : ℕ, Integrable (fun x : ESpace n =>
      (if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β)) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) := by
  by_cases hP : P = 0
  · subst hP
    refine ⟨0, ?_⟩
    simp only [evalComplexPoly, map_zero, ↓reduceIte, zero_mul]
    exact integrable_zero _ _ _
  · let F := normSqPoly P
    have hF0 : F ≠ 0 := normSqPoly_ne_zero hP
    have hF_nn : ∀ x : ESpace n, 0 ≤ evalReal F x := fun x => by
      rw [evalReal_normSqPoly]; exact sq_nonneg _
    have hfn_eq : (fun x : ESpace n =>
          if evalReal F x = 0 then (0 : ℝ) else (evalReal F x) ^ (-(β / 2))) =
        fun x : ESpace n =>
          if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β) := by
      ext x
      rw [evalReal_normSqPoly]
      by_cases h0 : evalComplexPoly n P x = 0
      · simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          ↓reduceIte]
      · have hnp : 0 < ‖evalComplexPoly n P x‖ := norm_pos_iff.mpr h0
        simp only [h0, pow_eq_zero_iff, norm_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, ↓reduceIte]
        rw [← Real.rpow_natCast ‖evalComplexPoly n P x‖ 2, ← Real.rpow_mul hnp.le]
        congr 1; push_cast; ring
    rw [← hfn_eq] at hloc
    obtain ⟨M, hint⟩ := integrable_rpow_nonneg_poly_weight F hF0 hF_nn (by linarith) hloc
    refine ⟨M, hint.congr (Eventually.of_forall fun x => ?_)⟩
    exact congr_arg (· * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) (congr_fun hfn_eq x)

/-- Pointwise polynomial bound for Schwartz functions: `(1 + ‖x‖²)^M * ‖φ x‖` is controlled by
the supremum of the Schwartz seminorms `(0, 0)` and `(2M, 0)`. -/
private lemma schwartz_weight_bound {n : ℕ} (M : ℕ) (φ : SchwartzMap (ESpace n) ℂ) (x : ESpace n) :
    ((1 : ℝ) + ‖x‖ ^ 2) ^ (M : ℝ) * ‖φ x‖ ≤
      (2 : ℝ) ^ (M + 1) *
        (({(0, 0), (2 * M, 0)} : Finset (ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (ESpace n) ℂ)) φ := by
  let Sfin : Finset (ℕ × ℕ) := {(0, 0), (2 * M, 0)}
  let supVal : ℝ := (Sfin.sup (schwartzSeminormFamily ℂ (ESpace n) ℂ)) φ
  have h0 : ‖φ x‖ ≤ supVal := by
    have h1 : ‖φ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℂ 0 0 φ x
    refine h1.trans ?_
    exact Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ (ESpace n) ℂ)
        (Finset.mem_insert_self (0, 0) _)) φ
  have h2M : ‖x‖ ^ (2 * M) * ‖φ x‖ ≤ supVal := by
    have h1 : ‖x‖ ^ (2 * M) * ‖φ x‖ ≤ SchwartzMap.seminorm ℂ (2 * M) 0 φ := by
      simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ (2 * M) 0 φ x
    refine h1.trans ?_
    exact Seminorm.le_def.mp
      (Finset.le_sup (f := schwartzSeminormFamily ℂ (ESpace n) ℂ)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2 * M, 0)))) φ
  have hpow : ((1 : ℝ) + ‖x‖ ^ 2) ^ (M : ℝ) ≤ (2 : ℝ) ^ M * (1 + ‖x‖ ^ (2 * M)) := by
    rw [Real.rpow_natCast]
    by_cases hx1 : ‖x‖ ≤ 1
    · have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      calc ((1 : ℝ) + ‖x‖ ^ 2) ^ M ≤ (2 : ℝ) ^ M :=
            pow_le_pow_left₀ (by positivity) (by linarith) M
        _ ≤ (2 : ℝ) ^ M * (1 + ‖x‖ ^ (2 * M)) :=
            le_mul_of_one_le_right (by positivity)
              (by linarith [pow_nonneg (norm_nonneg x) (2 * M)])
    · replace hx1 := not_le.mp hx1
      have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      calc ((1 : ℝ) + ‖x‖ ^ 2) ^ M ≤ (2 * ‖x‖ ^ 2) ^ M :=
            pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = (2 : ℝ) ^ M * ‖x‖ ^ (2 * M) := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 : ℝ) ^ M * (1 + ‖x‖ ^ (2 * M)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ((1 : ℝ) + ‖x‖ ^ 2) ^ (M : ℝ) * ‖φ x‖
      ≤ (2 : ℝ) ^ M * (1 + ‖x‖ ^ (2 * M)) * ‖φ x‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ M * (‖φ x‖ + ‖x‖ ^ (2 * M) * ‖φ x‖) := by ring
    _ ≤ (2 : ℝ) ^ M * (supVal + supVal) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 h2M) (by positivity)
    _ = (2 : ℝ) ^ (M + 1) * supVal := by rw [pow_succ]; ring

/-- **Strengthened Resolution of MathOverflow 263092**: if `recipPoly n P` is locally integrable on
`ℝⁿ`, then `recipPoly n P * φ` is globally Lebesgue integrable for every Schwartz function
`φ ∈ 𝓢(ℝⁿ, ℂ)`, and `φ ↦ ∫ x, recipPoly n P x * φ x` is a continuous `ℂ`-linear functional on the
entire Schwartz space `𝓢(ℝⁿ, ℂ)`. -/
theorem mathoverflow_263092_all_schwartz (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (hloc : LocallyIntegrable (recipPoly n P)) :
    ∃ L : SchwartzMap (ESpace n) ℂ →L[ℂ] ℂ,
      ∀ φ : SchwartzMap (ESpace n) ℂ,
        Integrable (fun x => recipPoly n P x * φ x) ∧
        L φ = ∫ x, recipPoly n P x * φ x := by
  have hnorm_eq : (fun x : ESpace n => ‖recipPoly n P x‖) =
      fun x : ESpace n =>
        if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-(1 : ℝ)) := by
    ext x
    unfold recipPoly evalComplexPoly
    by_cases h0 : MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P = 0
    · simp only [h0, ↓reduceIte, norm_zero]
    · simp only [h0, ↓reduceIte, norm_inv, Real.rpow_neg_one]
  have hloc_norm : LocallyIntegrable (fun x : ESpace n =>
      if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-(1 : ℝ))) := by
    rw [← hnorm_eq]
    exact fun x₀ => let ⟨V, hV, hi⟩ := hloc x₀; ⟨V, hV, hi.norm⟩
  obtain ⟨M, hintM0⟩ := integrable_rpow_norm_poly_weight n P one_pos hloc_norm
  have hintM : Integrable (fun x : ESpace n =>
      ‖recipPoly n P x‖ * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) :=
    hintM0.congr (Eventually.of_forall fun x =>
      congr_arg (· * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) (congr_fun hnorm_eq x).symm)
  have hmeas_H : AEStronglyMeasurable (recipPoly n P) volume :=
    hloc.aestronglyMeasurable
  let Sfin : Finset (ℕ × ℕ) := {(0, 0), (2 * M, 0)}
  have hint_all : ∀ φ : SchwartzMap (ESpace n) ℂ, Integrable (fun x => recipPoly n P x * φ x) := by
    intro φ
    let Kφ : ℝ := (2 : ℝ) ^ (M + 1) *
      (Sfin.sup (schwartzSeminormFamily ℂ (ESpace n) ℂ)) φ
    refine (hintM.mul_const Kφ).mono'
      (hmeas_H.mul φ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    calc ‖recipPoly n P x‖ * ‖φ x‖
        = ‖recipPoly n P x‖ * ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))) *
            ((1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖φ x‖) := by
          rw [mul_assoc, ← mul_assoc ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))), ← Real.rpow_add hpos,
            neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ ‖recipPoly n P x‖ * ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))) * Kφ :=
          mul_le_mul_of_nonneg_left (schwartz_weight_bound M φ x) (by positivity)
  let Ctot : ℝ := (2 : ℝ) ^ (M + 1) *
    ∫ x : ESpace n, ‖recipPoly n P x‖ * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))
  have hCtot0 : 0 ≤ Ctot :=
    mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
  let L : SchwartzMap (ESpace n) ℂ →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ)
      (fun φ : SchwartzMap (ESpace n) ℂ => ∫ x, recipPoly n P x * φ x)
      (fun φ₁ φ₂ => by
        have hadd : (fun x => recipPoly n P x * (φ₁ + φ₂) x) =
            fun x => recipPoly n P x * φ₁ x + recipPoly n P x * φ₂ x := by
          ext x; simp only [add_apply, mul_add]
        rw [hadd, integral_add (hint_all φ₁) (hint_all φ₂)])
      (fun a φ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsm : (fun x => recipPoly n P x * (a • φ) x) =
            fun x => a * (recipPoly n P x * φ x) := by
          ext x; simp only [smul_apply, smul_eq_mul]; ring
        rw [hsm, integral_const_mul])
      ⟨Sfin, Ctot, hCtot0, fun φ => by
        let supVal : ℝ := (Sfin.sup (schwartzSeminormFamily ℂ (ESpace n) ℂ)) φ
        let Kφ : ℝ := (2 : ℝ) ^ (M + 1) * supVal
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ x, ‖recipPoly n P x * φ x‖
            ≤ ∫ x, (‖recipPoly n P x‖ * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) * Kφ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hintM.mul_const Kφ) (Eventually.of_forall fun x => ?_)
              dsimp only
              rw [norm_mul]
              have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
              calc ‖recipPoly n P x‖ * ‖φ x‖
                  = ‖recipPoly n P x‖ * ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))) *
                      ((1 + ‖x‖ ^ 2) ^ (M : ℝ) * ‖φ x‖) := by
                    rw [mul_assoc, ← mul_assoc ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ))),
                      ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul]
                _ ≤ (‖recipPoly n P x‖ * ((1 + ‖x‖ ^ 2) ^ (-(M : ℝ)))) * Kφ :=
                    mul_le_mul_of_nonneg_left (schwartz_weight_bound M φ x) (by positivity)
          _ = Ctot * supVal := by
              rw [integral_mul_const]
              dsimp only [Ctot, Kφ]; ring⟩
  exact ⟨L, fun φ => ⟨hint_all φ, rfl⟩⟩

/-- **MathOverflow 263092**: For every `n : ℕ` and every complex polynomial
`P : MvPolynomial (Fin n) ℂ`, if `recipPoly n P` is locally integrable on `ℝⁿ`, then the
distribution `φ ↦ ∫ x, recipPoly n P x * φ x` extends from compactly supported Schwartz functions
to a continuous `ℂ`-linear functional on `𝓢(ℝⁿ, ℂ)`. -/
theorem mathoverflow_263092 :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ),
      MeasureTheory.LocallyIntegrable (recipPoly n P) →
      ∃ L : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ,
        ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, HasCompactSupport (⇑φ) →
          L φ = ∫ x, recipPoly n P x * φ x := by
  intro n P hloc
  obtain ⟨L, hL⟩ := mathoverflow_263092_all_schwartz n P hloc
  exact ⟨L, fun φ _ => (hL φ).2⟩

end MainTheorems

end Mathoverflow263092

/-- Affirmative resolution of MathOverflow 263092. -/
theorem OMA.solution : type_of% @OMA.S_mo_263092.main :=
  Mathoverflow263092.mathoverflow_263092
