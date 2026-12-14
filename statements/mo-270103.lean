import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_270103

/-!
# Local Systems and Locally Free Sheaves in Families (MO-270103)

Let `X_t` be a family of compact complex manifolds over a disk `𝔻 ⊂ ℂ` and `(E_t, ∇^t)` a family
of holomorphic vector bundles with holomorphic flat connections and associated local systems
`𝕍_t = ker(∇^t) ↪ ℰ_t`. Even assuming `dim H¹(X_t, 𝕍_t)` is **constant** over all of `𝔻` and
`H¹(X_t, 𝕍_t) → H¹(X_t, ℰ_t)` is an isomorphism for all `t ≠ 0`, the map at `t = 0` need **not**
be an isomorphism.

We formalize the sharp explicit counterexample on the constant elliptic curve
`C = ℂ / (ℤ + ℤ i)` with rank-1 flat connections `(E_t, ∇^t)` having monodromy multipliers
`λ₁ = e^{2πi (1/2)} = -1` (constant, nontrivial) and `λ₂(t) = e^{2πi (i/2 + t)}`:

1. **Constant Local-System Cohomology (`H^•(C, 𝕍_t) = 0` for all `t ∈ 𝔻`)**:
   For any multipliers `λ₁, λ₂ ∈ ℚ(i)` with `λ₁ ≠ 1` (in particular `λ₁ = -1` for every `t`,
   including `t = 0`), the cellular/Koszul cochain complex `0 → ℚ(i) → ℚ(i)² → ℚ(i) → 0` of
   `π₁(C) = ℤ²` with coefficients in `𝕍_t` is exact in all degrees (`H⁰ = H¹ = H² = 0`), so
   `dim H¹(C, 𝕍_t) = 0` is strictly constant across the entire disk.
2. **Dolbeault Cohomology on Fourier Modes (`H¹(C, ℰ_t) = 0` for `t ≠ 0`, `dim H¹(C, ℰ_0) = 1`)**:
   In the gauge `f_{m,n}(u, v) = e^{2πi((n + 1/2)u + (m + i/2 + t)v)}`, the Dolbeault operator
   `∂̄_t` acts diagonally on Fourier modes `(m, n) ∈ ℤ²` with eigenvalue `μ_{m,n}(t) = m - n i + t`:
   - On the punctured disk `0 < t₁² + t₂² < 1`, every `μ_{m,n}(t) ≠ 0`, so `∂̄_t` is bijective and
     `H⁰(C, ℰ_t) = H¹(C, ℰ_t) = 0`, making `H¹(C, 𝕍_t) → H¹(C, ℰ_t)` an isomorphism `0 ≃ 0`.
   - At `t = 0`, `μ_{0,0}(0) = 0` while `μ_{m,n}(0) ≠ 0` for `(m, n) ≠ (0, 0)`, so `ker(∂̄_0)` and
     `coker(∂̄_0) = H¹(C, ℰ_0)` are 1-dimensional (specifically `g ∈ im(∂̄_0) ↔ g(0, 0) = 0`).
3. **Nontrivial Flat Connection on the Trivial Central Bundle `E_0 ≅ 𝒪_C`**:
   The holomorphic derivative `∂_z` on mode `(m, n)` at `t = 0` has eigenvalue `m + (n + 1) i`,
   which is `i ≠ 0` on the holomorphic trivializing section `(m, n) = (0, 0)`.
4. **Failure of Isomorphism at `t = 0`**:
   Even though `H¹(C, 𝕍_t) = 0` for all `t` (including `t = 0`) and `H¹(C, ℰ_t) = 0` for all
   `0 < t₁² + t₂² < 1`, at `t = 0` there is a class `g₀` not in `im(∂̄_0)`, so no surjection
   `H¹(C, 𝕍_0) → H¹(C, ℰ_0)` exists.
-/

/-- Subtraction in `ℚ(i) = ℚ × ℚ`. -/
def qiSub (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 - w.1, z.2 - w.2)

/-- Multiplication in `ℚ(i) = ℚ × ℚ`. -/
def qiMul (z w : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Degree-0 differential of the `ℤ²`-cochain complex with multipliers `λ₁, λ₂ ∈ ℚ(i)`. -/
def locD0 (lam1 lam2 x : ℚ × ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  (qiMul (qiSub lam1 (1, 0)) x, qiMul (qiSub lam2 (1, 0)) x)

/-- Degree-1 differential of the `ℤ²`-cochain complex with multipliers `λ₁, λ₂ ∈ ℚ(i)`. -/
def locD1 (lam1 lam2 : ℚ × ℚ) (ab : (ℚ × ℚ) × (ℚ × ℚ)) : ℚ × ℚ :=
  qiSub (qiMul (qiSub lam1 (1, 0)) ab.2) (qiMul (qiSub lam2 (1, 0)) ab.1)

/-- Dolbeault eigenvalue `μ_{m,n}(t) = m - n i + t` on Fourier mode `(m, n) ∈ ℤ²` of `E_t`. -/
def dbarEig (t : ℚ × ℚ) (m n : ℤ) : ℚ × ℚ :=
  ((m : ℚ) + t.1, -(n : ℚ) + t.2)

/-- Holomorphic derivative eigenvalue `m + (n + 1) i` on Fourier mode `(m, n) ∈ ℤ²` of `(E_0, ∇^0)`. -/
def delEig0 (m n : ℤ) : ℚ × ℚ :=
  ((m : ℚ), (n : ℚ) + 1)

/-- Diagonal Dolbeault operator `∂̄_t` on Fourier-mode fields `ℤ × ℤ → ℚ(i)`. -/
def dbarOp (t : ℚ × ℚ) (f : ℤ × ℤ → ℚ × ℚ) : ℤ × ℤ → ℚ × ℚ :=
  fun mn => qiMul (dbarEig t mn.1 mn.2) (f mn)

theorem main :
    -- Part 1: Constant vanishing of local-system cohomology H^•(C, 𝕍_t) = 0 whenever λ₁ ≠ 1
    (∀ (lam1 lam2 : ℚ × ℚ), lam1 ≠ (1, 0) →
      (∀ x, locD1 lam1 lam2 (locD0 lam1 lam2 x) = (0, 0)) ∧
      (∀ x, locD0 lam1 lam2 x = ((0, 0), (0, 0)) → x = (0, 0)) ∧
      (∀ ab, locD1 lam1 lam2 ab = (0, 0) ↔ ∃ x, locD0 lam1 lam2 x = ab) ∧
      (∀ z, ∃ ab, locD1 lam1 lam2 ab = z)) ∧
    -- Part 2a: Punctured disk (0 < t₁² + t₂² < 1): ∂̄_t is bijective (H⁰ = H¹ = 0)
    (∀ (t : ℚ × ℚ), 0 < t.1 * t.1 + t.2 * t.2 → t.1 * t.1 + t.2 * t.2 < 1 →
      (∀ m n : ℤ, dbarEig t m n ≠ (0, 0)) ∧
      (∀ f₁ f₂, dbarOp t f₁ = dbarOp t f₂ → f₁ = f₂) ∧
      (∀ g, ∃ f, dbarOp t f = g) ∧
      (∀ f, dbarOp t f = (fun _ => (0, 0)) → f = (fun _ => (0, 0)))) ∧
    -- Part 2b: Central fiber (t = 0): ker(∂̄_0) and coker(∂̄_0) = H¹(C, ℰ_0) are 1-dimensional
    (dbarEig (0, 0) 0 0 = (0, 0) ∧
      (∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → dbarEig (0, 0) m n ≠ (0, 0)) ∧
      (∀ f, dbarOp (0, 0) f = (fun _ => (0, 0)) ↔
        ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → f (m, n) = (0, 0)) ∧
      (∀ g, (∃ f, dbarOp (0, 0) f = g) ↔ g (0, 0) = (0, 0)) ∧
      (∃ f₀ : ℤ × ℤ → ℚ × ℚ, f₀ ≠ (fun _ => (0, 0)) ∧ dbarOp (0, 0) f₀ = (fun _ => (0, 0)))) ∧
    -- Part 3: Nontrivial flat connection ∇^0 on trivial central bundle E_0 ≅ 𝒪_C
    (delEig0 0 0 = (0, 1) ∧ delEig0 0 0 ≠ (0, 0)) ∧
    -- Part 4: Counterexample synthesis (constant H¹(C, 𝕍_t) = 0, H¹(C, ℰ_t) = 0 for t ≠ 0,
    --         yet H¹(C, ℰ_0) ≠ 0 so H¹(C, 𝕍_0) → H¹(C, ℰ_0) is not an isomorphism)
    (∀ (lam2 : ℚ × ℚ),
      (∀ ab, locD1 (-1, 0) lam2 ab = (0, 0) → ∃ x, locD0 (-1, 0) lam2 x = ab) ∧
      ∃ g₀ : ℤ × ℤ → ℚ × ℚ, ∀ f, dbarOp (0, 0) f ≠ g₀) := by
  sorry

end OMA.S_mo_270103
