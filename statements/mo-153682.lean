import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Curves of Low Degree on Diagonal Hypersurfaces (MathOverflow 153682)

We formalize sharp existence and obstruction theorems for low-degree polynomial curves
on diagonal hypersurfaces

  `a_1 x_1^{d_1} + a_2 x_2^{d_2} + ... + a_n x_n^{d_n} = 0`

with `d_i >= 2` and nonzero coefficients `a_i`:

1. **Universal degree lower bound & line obstruction**: Over any field `K`, every
   non-constant polynomial curve `γ : 𝔸¹ → X` has a pair of distinct indices `i ≠ j`
   with `d_i * deg(γ_i) = d_j * deg(γ_j) > 0`, forcing
   `(d_j / gcd(d_i, d_j)) ∣ deg(γ_i)`, `(d_i / gcd(d_i, d_j)) ∣ deg(γ_j)`, and
   `deg(γ) ≥ max(d_i, d_j) / gcd(d_i, d_j)`. In particular, when all exponents `d_i`
   are pairwise distinct, `X` contains no affine lines (`deg(γ) ≥ 2`).
2. **Exact sharpness over algebraically closed fields**: Over any algebraically closed
   field `K`, every distinct pair `(i, j)` realizes a non-constant polynomial curve on `X`
   of exact degree `max(d_i, d_j) / gcd(d_i, d_j)` (a line whenever `d_i = d_j`).
3. **Weighted-homogeneous curves in the LCM regime**: If `d_i ∣ D` for all `i` with
   weights `w_i = D / d_i`, every nonzero point `p ∈ X(K)` generates a non-constant
   monomial curve `t ↦ (p_i t^{w_i})` on `X` of degree at most `max_i w_i ≤ D / 2`,
   with `w_{i_0} = 1` when `D = d_{i_0}`.
4. **Concrete arithmetic benchmark `(d_1, d_2, d_3) = (6, 3, 2)`**: Universal line
   obstruction (`deg(γ) ≥ 2`) over every field, exact attainment of minimum degree `2`
   over `ℚ` on `x_1^6 - x_2^3 + a_3 x_3^2 = 0`, and a full-support degree-`3`
   weighted-homogeneous curve `(t, t^2, t^3)` over `ℚ` on `x_1^6 + x_2^3 - 2 x_3^2 = 0`.
-/

namespace OMA.S_mo_153682

/-- Evaluation of the diagonal hypersurface polynomial `∑ a_i x_i^{d_i}` at a point `x`. -/
def diagEval {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (d : Fin n → ℕ) (x : Fin n → R) : R :=
  ∑ i : Fin n, a i * (x i) ^ (d i)

/-- A polynomial curve `γ : 𝔸¹_K → 𝔸^n_K` lies on the diagonal hypersurface
`∑ a_i x_i^{d_i} = 0` when `∑ C(a_i) * γ_i(t)^{d_i} = 0` identically in `K[t]`. -/
def OnDiagHypersurface {n : ℕ} {K : Type*} [Field K]
    (a : Fin n → K) (d : Fin n → ℕ) (γ : Fin n → Polynomial K) : Prop :=
  ∑ i : Fin n, Polynomial.C (a i) * (γ i) ^ (d i) = 0

/-- A polynomial curve `γ` is non-constant if at least one coordinate has degree `≥ 1`. -/
def IsNonConstCurve {n : ℕ} {K : Type*} [Field K] (γ : Fin n → Polynomial K) : Prop :=
  ∃ i : Fin n, 1 ≤ (γ i).natDegree

/-- The degree of a polynomial curve `γ : 𝔸¹_K → 𝔸^n_K`, defined as `max_i deg(γ_i)`. -/
def curveDeg {n : ℕ} {K : Type*} [Field K] (γ : Fin n → Polynomial K) : ℕ :=
  Finset.univ.sup (fun i => (γ i).natDegree)

/-- The reduced pairwise minimal degree `max(d₁, d₂) / gcd(d₁, d₂)` for two exponents. -/
def pairMinDeg (d₁ d₂ : ℕ) : ℕ :=
  max d₁ d₂ / Nat.gcd d₁ d₂

/-- The weighted-homogeneous monomial curve `t ↦ (p_1 t^{w_1}, ..., p_n t^{w_n})`. -/
noncomputable def monomialCurve {n : ℕ} {K : Type*} [Field K]
    (p : Fin n → K) (w : Fin n → ℕ) : Fin n → Polynomial K :=
  fun i => Polynomial.C (p i) * Polynomial.X ^ (w i)

/-- Main theorem for MO-153682: sharp degree bounds, line obstructions, weighted-homogeneous
curves in the LCM regime, and concrete rational benchmarks for diagonal hypersurfaces. -/
theorem main :
    -- Part 1: Universal degree lower bound and line obstruction over any field
    (∀ {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (d : Fin n → ℕ)
      (γ : Fin n → Polynomial K),
      (∀ i, a i ≠ 0) → (∀ i, 2 ≤ d i) →
      OnDiagHypersurface a d γ → IsNonConstCurve γ →
      (∃ i j : Fin n, i ≠ j ∧
        1 ≤ (γ i).natDegree ∧ 1 ≤ (γ j).natDegree ∧
        d i * (γ i).natDegree = d j * (γ j).natDegree ∧
        (d j / Nat.gcd (d i) (d j)) ∣ (γ i).natDegree ∧
        (d i / Nat.gcd (d i) (d j)) ∣ (γ j).natDegree ∧
        pairMinDeg (d i) (d j) ≤ curveDeg γ) ∧
      (Function.Injective d → 2 ≤ curveDeg γ)) ∧
    -- Part 2: Exact attainment of `pairMinDeg (d i) (d j)` over any algebraically closed field
    (∀ {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K] (a : Fin n → K) (d : Fin n → ℕ),
      (∀ i, a i ≠ 0) → (∀ i, 2 ≤ d i) →
      ∀ i j : Fin n, i ≠ j →
        ∃ γ : Fin n → Polynomial K,
          OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
          curveDeg γ = pairMinDeg (d i) (d j)) ∧
    -- Part 3: Weighted-homogeneous monomial curves in the common-multiple / LCM regime
    (∀ {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (d : Fin n → ℕ) (D : ℕ)
      (p : Fin n → K),
      (∀ i, 2 ≤ d i) → 0 < D → (∀ i, d i ∣ D) →
      diagEval a d p = 0 → (∃ i, p i ≠ 0) →
      let w : Fin n → ℕ := fun i => D / d i
      let γ := monomialCurve p w
      OnDiagHypersurface a d γ ∧ IsNonConstCurve γ ∧
      curveDeg γ ≤ Finset.univ.sup w ∧
      (∀ i, 2 * w i ≤ D) ∧
      (∀ t : K, diagEval a d (fun i => (γ i).eval t) = 0) ∧
      (∀ i₀ : Fin n, d i₀ = D → w i₀ = 1)) ∧
    -- Part 4: Concrete `(6, 3, 2)` benchmark in the `d = d_1 = lcm(d_2, d_3)` regime
    (let d632 : Fin 3 → ℕ := fun i => if i = 0 then 6 else if i = 1 then 3 else 2
     (∀ {K : Type*} [Field K] (a : Fin 3 → K) (γ : Fin 3 → Polynomial K),
       (∀ i, a i ≠ 0) → OnDiagHypersurface a d632 γ → IsNonConstCurve γ →
       2 ≤ curveDeg γ) ∧
     (∀ a₃ : ℚ,
       let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then -1 else a₃
       ∃ γ : Fin 3 → Polynomial ℚ,
         OnDiagHypersurface a d632 γ ∧ IsNonConstCurve γ ∧ curveDeg γ = 2) ∧
     (let a : Fin 3 → ℚ := fun i => if i = 0 then 1 else if i = 1 then 1 else -2
      let p : Fin 3 → ℚ := fun _ => 1
      let w : Fin 3 → ℕ := fun i => 6 / d632 i
      let γ := monomialCurve p w
      OnDiagHypersurface a d632 γ ∧
      (∀ i : Fin 3, 1 ≤ (γ i).natDegree) ∧
      curveDeg γ = 3)) := by
  sorry

end OMA.S_mo_153682
