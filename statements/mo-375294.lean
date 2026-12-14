import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Alexander–Hirschowitz Theorem and `ℙʳ/G` Quotient 1-Point Variation (`mo-375294`)

Formalization of MathOverflow 375294 (*On the Alexander–Hirschowitz theorem*):

Establishes from first principles both the classical interpolation behavior (and explicit
exceptional defect families) of homogeneous polynomials with prescribed values and first
partial derivatives on `ℙʳ`, and the quotient variation on `ℙʳ/G` for a finite group `G`
acting linearly on `ℙʳ` at a single point:

1. **1-Point Non-Defectivity on `ℙʳ`**: For every field `k`, `r ≥ 0`, `d ≥ 1` with `(d : k) ≠ 0`,
   and nonzero point `p ∈ kʳ⁺¹`, the first-order jet map `f ↦ (∂ᵢf(p))ᵢ` from degree-`d`
   homogeneous polynomials to `kʳ⁺¹` is surjective (zero 1-point exceptions on `ℙʳ`), and
   vanishing of all first partials at `p` forces `f(p) = 0` by Euler's identity.
2. **Classical Alexander–Hirschowitz Exceptions on `ℙʳ`**:
   - *Quadratic family (`d = 2`, `2 ≤ n ≤ r`)*: The space of degree-2 homogeneous polynomials
     vanishing with all first partial derivatives at `n` standard basis points contains a
     linearly independent family of size `C(r + 2 - n, 2)`, exceeding the naive expected
     dimension `C(r + 2, 2) - n(r + 1)` by exactly `C(n, 2) > 0`.
   - *Sporadic quartic exceptions `(2, 4, 5)`, `(3, 4, 9)`, `(4, 4, 14)`*: Whenever
     `n < C(r + 2, 2)`, for every `n`-tuple of points `p₁, …, pₙ ∈ kʳ⁺¹` there exists a
     nonzero quartic `f = Q²` vanishing with all first partials at all `pⱼ`, even though for
     `(r, n) ∈ {(2, 5), (3, 9), (4, 14)}` we have `C(r + 4, 4) ≤ n(r + 1)` (naive expected
     dimension `0`).
3. **1-Point Alexander–Hirschowitz on `ℙʳ/G` for All Large Degrees**: For any finite group `G`
   acting linearly on `kʳ⁺¹` via `ρ : G →* GL_{r+1}(k)` and any nonzero `p ∈ kʳ⁺¹` with free
   projective `G`-orbit (`ρ(g)p ∉ k·p` for `g ≠ 1`), for every degree `d ≥ 2|G| - 1` with
   `(d : k) ≠ 0`, the 1-point jet map on `G`-invariant degree-`d` homogeneous polynomials is
   surjective onto `kʳ⁺¹`; moreover, vanishing of all first partials of a `G`-invariant
   polynomial at `p` automatically propagates to every orbit point `ρ(g)p`.
4. **Sharpness at Orbifold Fixed Points**: For `G = ℤ/2ℤ` acting linearly on `ℙ²` by
   `diag(1, -1, -1)` (with `2 ≠ 0`), every `G`-invariant polynomial has `∂₁f(1,0,0) = ∂₂f(1,0,0) = 0`,
   so 1-point jet surjectivity fails in every degree at non-free orbits.
-/

namespace OMA.S_mo_375294

/-- Linear substitution action `(M · f)(x) = f(M x)` of an `(r+1) × (r+1)` matrix on
`MvPolynomial (Fin (r + 1)) k`. -/
noncomputable def linAct {k : Type*} [CommSemiring k] {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (f : MvPolynomial (Fin (r + 1)) k) : MvPolynomial (Fin (r + 1)) k :=
  MvPolynomial.aeval (fun i => ∑ j : Fin (r + 1), MvPolynomial.C (M i j) * MvPolynomial.X j) f

/-- Classical Alexander–Hirschowitz phenomena on `ℙʳ` and 1-point jet surjectivity on `ℙʳ/G`. -/
theorem main :
    (∀ {k : Type*} [Field k] (r d : ℕ) (p : Fin (r + 1) → k),
      1 ≤ d → (d : k) ≠ 0 → p ≠ 0 →
      (∀ v : Fin (r + 1) → k,
        ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
          ∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = v i) ∧
      (∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
        (∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0) →
          MvPolynomial.eval p f = 0)) ∧
    ((∀ {k : Type*} [Field k] (r n : ℕ), 2 ≤ n → ∀ (hnr : n ≤ r),
      ∃ φ : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} →
          MvPolynomial (Fin (r + 1)) k,
        (∀ ab, φ ab ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 2) ∧
        (∀ ab (j : Fin n),
          MvPolynomial.eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k)) (φ ab) = 0 ∧
          ∀ i : Fin (r + 1),
            MvPolynomial.eval (Pi.single (⟨j.1, by omega⟩ : Fin (r + 1)) (1 : k))
              (MvPolynomial.pderiv i (φ ab)) = 0) ∧
        (∀ c : {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} → k,
          (∑ ab, MvPolynomial.C (c ab) * φ ab) = 0 → ∀ ab, c ab = 0) ∧
        Fintype.card {ab : Fin (r + 1) × Fin (r + 1) // n ≤ ab.1.1 ∧ ab.1 ≤ ab.2} =
          Nat.choose (r + 2 - n) 2 ∧
        Nat.choose (r + 2 - n) 2 + n * (r + 1) = Nat.choose (r + 2) 2 + Nat.choose n 2 ∧
        0 < Nat.choose n 2) ∧
      ((∀ {k : Type*} [Field k] (r n : ℕ), n < Nat.choose (r + 2) 2 →
        ∀ p : Fin n → Fin (r + 1) → k,
          ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 4,
            f ≠ 0 ∧
            ∀ j : Fin n,
              MvPolynomial.eval (p j) f = 0 ∧
              ∀ i : Fin (r + 1), MvPolynomial.eval (p j) (MvPolynomial.pderiv i f) = 0) ∧
        (5 < Nat.choose (2 + 2) 2 ∧ Nat.choose (2 + 4) 4 ≤ 5 * (2 + 1)) ∧
        (9 < Nat.choose (3 + 2) 2 ∧ Nat.choose (3 + 4) 4 ≤ 9 * (3 + 1)) ∧
        (14 < Nat.choose (4 + 2) 2 ∧ Nat.choose (4 + 4) 4 ≤ 14 * (4 + 1)))) ∧
    (∀ {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
      (r d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin (r + 1)) k)
      (p : Fin (r + 1) → k),
      p ≠ 0 →
      (∀ g : G, g ≠ 1 → ∀ c : k, (ρ g).1.mulVec p ≠ c • p) →
      2 * Fintype.card G - 1 ≤ d → (d : k) ≠ 0 →
      (∀ v : Fin (r + 1) → k,
        ∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k d,
          (∀ g : G, linAct (ρ g).1 f = f) ∧
          ∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = v i) ∧
      (∀ f : MvPolynomial (Fin (r + 1)) k,
        (∀ g : G, linAct (ρ g).1 f = f) →
        (∀ i : Fin (r + 1), MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0) →
        ∀ g : G, ∀ i : Fin (r + 1),
          MvPolynomial.eval ((ρ g).1.mulVec p) (MvPolynomial.pderiv i f) = 0)) ∧
    (∀ {k : Type*} [Field k], (2 : k) ≠ 0 →
      ∀ f : MvPolynomial (Fin 3) k,
        linAct (Matrix.of ![![(1 : k), 0, 0], ![0, -1, 0], ![0, 0, -1]]) f = f →
        MvPolynomial.eval (![(1 : k), 0, 0]) (MvPolynomial.pderiv 1 f) = 0 ∧
        MvPolynomial.eval (![(1 : k), 0, 0]) (MvPolynomial.pderiv 2 f) = 0) := by
  sorry

end OMA.S_mo_375294
