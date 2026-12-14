import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OMA.S_mo_319191

noncomputable section

/-- An element of `SL_2(ℤ)` represented by its four integer entries with `ad - bc = 1`. -/
structure SL2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_eq : a * d - b * c = 1

/-- Identity element of `SL_2(ℤ)`. -/
def SL2Z.one : SL2Z where
  a := 1
  b := 0
  c := 0
  d := 1
  det_eq := by decide

/-- Matrix multiplication in `SL_2(ℤ)`. -/
def SL2Z.mul (g h : SL2Z) : SL2Z where
  a := g.a * h.a + g.b * h.c
  b := g.a * h.b + g.b * h.d
  c := g.c * h.a + g.d * h.c
  d := g.c * h.b + g.d * h.d
  det_eq := by
    have h1 := g.det_eq
    have h2 := h.det_eq
    nlinarith

/-- Matrix inverse in `SL_2(ℤ)`. -/
def SL2Z.inv (g : SL2Z) : SL2Z where
  a := g.d
  b := -g.b
  c := -g.c
  d := g.a
  det_eq := by
    have h1 := g.det_eq
    linarith

/-- The inversion generator `S = [[0, -1], [1, 0]] ∈ SL_2(ℤ)`. -/
def SL2Z.S : SL2Z where
  a := 0
  b := -1
  c := 1
  d := 0
  det_eq := by decide

/-- The translation power `T^j = [[1, j], [0, 1]] ∈ SL_2(ℤ)`. -/
def SL2Z.Tpow (j : ℤ) : SL2Z where
  a := 1
  b := j
  c := 0
  d := 1
  det_eq := by ring

/-- Membership in the Hecke congruence subgroup `Γ_0(M) = {g ∈ SL_2(ℤ) | M ∣ c}`. -/
def InGamma0 (M : ℕ) (g : SL2Z) : Prop :=
  (M : ℤ) ∣ g.c

/-- Automorphy factor `j(g, z) = c z + d`. -/
def jFactor (g : SL2Z) (z : ℂ) : ℂ :=
  (g.c : ℂ) * z + (g.d : ℂ)

/-- Mobius fractional linear action `g · z = (a z + b) / (c z + d)`. -/
def mobius (g : SL2Z) (z : ℂ) : ℂ :=
  ((g.a : ℂ) * z + (g.b : ℂ)) / jFactor g z

/-- Weight-`k` right slash operator `(f |_k g)(z) = (c z + d)^(-k) f((a z + b)/(c z + d))`. -/
def slash (k : ℤ) (f : ℂ → ℂ) (g : SL2Z) (z : ℂ) : ℂ :=
  (jFactor g z) ^ (-k) * f (mobius g z)

/-- Weight-`k` invariance under `Γ_0(M)` on the upper half-plane `ℍ = {z ∈ ℂ | Im(z) > 0}`. -/
def IsWeightKInvariant (k : ℤ) (M : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ g : SL2Z, InGamma0 M g → ∀ z : ℂ, 0 < z.im → slash k f g z = f z

/-- A finite duplicate-free list `R` of right coset representatives for `Γ_0(M) \ Γ_0(N)`. -/
def IsRightTransversal (M N : ℕ) (R : List SL2Z) : Prop :=
  (∀ r ∈ R, InGamma0 N r) ∧
  R.Nodup ∧
  ∀ δ : SL2Z, InGamma0 N δ → ∃! r, r ∈ R ∧ InGamma0 M (SL2Z.mul δ (SL2Z.inv r))

/-- The trace operator `(Tr_N^M f)(z) = ∑_{r ∈ R} (f |_k r)(z)` along a transversal `R`. -/
def traceOp (k : ℤ) (R : List SL2Z) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (R.map (fun r => slash k f r z)).sum

/-- Canonical right transversal `{I} ∪ {S T^j | 0 ≤ j < p}` for `Γ_0(p) \ SL_2(ℤ)`. -/
def canonicalPrimeTransversal (p : ℕ) : List SL2Z :=
  SL2Z.one :: (List.range p).map (fun j => SL2Z.mul SL2Z.S (SL2Z.Tpow (j : ℤ)))

/-- Algebraic Fricke operator `(W_p^alg f)(w) = (f |_k S)(p w) = (p w)^(-k) f(-1 / (p w))`. -/
def frickeAlg (k : ℤ) (p : ℕ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  slash k f SL2Z.S ((p : ℂ) * w)

/-- The exponential character `e(n z) = exp(2 π i n z)`. -/
def fourierMode (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z)

/-- Complete resolution of the three questions on the trace operator `Tr_N^M` for modular forms:
    1. General `N ∣ M` trace formula: `Γ_0(N)`-invariance, scaling by the index on `Γ_0(N)`-forms,
       projection formula `Tr_N^M(f g) = (Tr_N^M f) g` for `Γ_0(N)`-invariant `g`, and tower
       transitivity `Tr_N^K ∘ Tr_K^M = Tr_N^M` for `N ∣ K ∣ M`.
    2. Complete independence of `Tr_N^M f` (and hence its Fourier coefficients) from the choice
       of right coset representatives `R`.
    3. Refutation of multiplicativity `Tr(f g) = Tr(f) Tr(g)` whenever `[Γ_0(N) : Γ_0(M)] ≥ 2`.
    4. Exactness of the canonical transversal `{I} ∪ {S T^j | 0 ≤ j < p}` of size `p + 1` for
       every prime `p`, yielding `Tr_1^p f(z) = f(z) + ∑_{j=0}^{p-1} (W_p^alg f)((z + j)/p)`.
    5. Exact Gross-Zagier / Serre Fourier coefficient formula: if `f(z) = ∑_{n ≤ L} a_n e(n z)`
       and `(W_p^alg f)(z) = ∑_{n ≤ pL} b_n e(n z)`, then
       `(Tr_1^p f)(z) = ∑_{m ≤ L} (a_m + p b_{p m}) e(m z)`. -/
theorem main :
    -- Part 1: General N | M trace operator properties
    (∀ (N M : ℕ), N ∣ M → ∀ (R : List SL2Z), IsRightTransversal M N R →
      (∀ (k : ℤ) (f : ℂ → ℂ), IsWeightKInvariant k M f →
        IsWeightKInvariant k N (traceOp k R f)) ∧
      (∀ (k : ℤ) (g : ℂ → ℂ), IsWeightKInvariant k N g →
        ∀ z : ℂ, 0 < z.im → traceOp k R g z = (R.length : ℂ) * g z) ∧
      (∀ (k₁ k₂ : ℤ) (f g : ℂ → ℂ), IsWeightKInvariant k₁ M f → IsWeightKInvariant k₂ N g →
        ∀ z : ℂ, 0 < z.im →
          traceOp (k₁ + k₂) R (fun w => f w * g w) z = traceOp k₁ R f z * g z) ∧
      (∀ (K : ℕ), N ∣ K → K ∣ M → ∀ (R₁ R₂ : List SL2Z),
        IsRightTransversal M K R₁ → IsRightTransversal K N R₂ →
        let R₁₂ := R₁.flatMap (fun r₁ => R₂.map (fun r₂ => SL2Z.mul r₁ r₂))
        IsRightTransversal M N R₁₂ ∧
        ∀ (k : ℤ) (f : ℂ → ℂ) (z : ℂ), 0 < z.im →
          traceOp k R₂ (traceOp k R₁ f) z = traceOp k R₁₂ f z)) ∧
    -- Part 2: Independence of choice of coset representatives
    (∀ (N M : ℕ), N ∣ M → ∀ (R₁ R₂ : List SL2Z),
      IsRightTransversal M N R₁ → IsRightTransversal M N R₂ →
      R₁.length = R₂.length ∧
      ∀ (k : ℤ) (f : ℂ → ℂ), IsWeightKInvariant k M f →
        ∀ z : ℂ, 0 < z.im → traceOp k R₁ f z = traceOp k R₂ f z) ∧
    -- Part 3: Refutation of multiplicativity Tr(f * g) = Tr(f) * Tr(g)
    (∀ (N M : ℕ), N ∣ M → ∀ (R : List SL2Z), IsRightTransversal M N R → 2 ≤ R.length →
      ∃ (f g : ℂ → ℂ), IsWeightKInvariant 0 M f ∧ IsWeightKInvariant 0 M g ∧
        ∀ z : ℂ, 0 < z.im →
          traceOp 0 R (fun w => f w * g w) z ≠ traceOp 0 R f z * traceOp 0 R g z) ∧
    -- Part 4: Canonical prime transversal of size p + 1 and U_p / Fricke decomposition
    (∀ (p : ℕ), Nat.Prime p →
      IsRightTransversal p 1 (canonicalPrimeTransversal p) ∧
      (canonicalPrimeTransversal p).length = p + 1 ∧
      ∀ (k : ℤ) (f : ℂ → ℂ) (z : ℂ), 0 < z.im →
        traceOp k (canonicalPrimeTransversal p) f z =
          f z + ∑ j ∈ Finset.range p, frickeAlg k p f ((z + (j : ℂ)) / (p : ℂ))) ∧
    -- Part 5: Exact Fourier coefficient formula for Tr_1^p via U_p and W_p^alg
    (∀ (p : ℕ), Nat.Prime p → ∀ (k : ℤ) (L : ℕ) (a b : ℕ → ℂ) (f : ℂ → ℂ),
      (∀ z : ℂ, 0 < z.im → f z = ∑ n ∈ Finset.range (L + 1), a n * fourierMode n z) →
      (∀ z : ℂ, 0 < z.im →
        frickeAlg k p f z = ∑ n ∈ Finset.range (p * L + 1), b n * fourierMode n z) →
      ∀ z : ℂ, 0 < z.im →
        traceOp k (canonicalPrimeTransversal p) f z =
          ∑ m ∈ Finset.range (L + 1), (a m + (p : ℂ) * b (p * m)) * fourierMode m z) := by
  sorry

end

end OMA.S_mo_319191
