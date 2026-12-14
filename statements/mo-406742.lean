import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

/-!
# Formalization of MathOverflow 406742: Trace Forms and the Basic Inner Product

For a simple Lie algebra `g` and a finite-dimensional representation `rho`, consider the
normalized trace form `B_rho(X, Y) = -(1/2) * tr(rho(X) rho(Y))` (on the compact form, or
`+(1/2) * tr(rho(X) rho(Y))` on the split form). The basic inner product is the minimal
invariant inner product taking values in `2Z` on every coroot (equivalently taking value `2`
on a short coroot `h_theta` dual to a long root `theta`).

We formalize:
1. The exact `sl_2`-multiplicity classification: for an irreducible `(m+1)`-dimensional
   `sl_2`-module `V_m` with `h`-weights `{m - 2j | 0 <= j <= m}`, the normalized trace form
   satisfies `(1/2) * sum_j (m - 2j)^2 = choose (m + 2) 3`. Consequently, a representation
   with `sl_2(theta)`-multiplicities `c_m` satisfies `B_rho(h_theta, h_theta) = 2` if and
   only if `c_1 = 2` and `c_m = 0` for all `m >= 2`.
2. Concrete verification for `so_m` (`m >= 4`): the defining representation on `Q^m` yields
   a symmetric, `ad`-invariant, positive-definite bilinear form taking value `2` on the
   standard long-root coroot `h_0`, hence minimal among invariant multiples in `2Z` on `h_0`.
3. Exact Killing-vs-trace identity on `so_m`: the adjoint trace form equals `(m - 2)` times
   the defining trace form for every `m`, refuting the conjecture that fundamental
   representations (such as `Lambda^2 R^(2n) = so_{2n}` for `n >= 4`) always induce the
   basic inner product.
4. Concrete `sl_n` (`n >= 2`) contrast: the defining fundamental representation evaluates to
   `1 != 2` on `E_00 - E_11`, whereas its doubled representation `rho_def + rho_def` evaluates
   to `2`.
-/

namespace OMA.S_mo_406742

/-- Sum of squares of the `h`-weights `{m - 2j | 0 <= j <= m}` on the irreducible
`(m + 1)`-dimensional `sl_2`-module `V_m`. -/
def sl2WeightSqSum (m : ℕ) : ℚ :=
  ∑ j : Fin (m + 1), ((m : ℚ) - 2 * (j : ℚ)) ^ 2

/-- Normalized trace-form value `(1/2) * tr(rho(h)^2)` for a representation whose restriction
to a long-root `sl_2`-subalgebra has multiplicity `c m` of `V_m`. -/
def sl2TraceFormVal {N : ℕ} (c : Fin N → ℕ) : ℚ :=
  (1 / 2 : ℚ) * ∑ m : Fin N, (c m : ℚ) * sl2WeightSqSum m.1

/-- Skew-symmetry predicate defining the Lie algebra `so_m(Q)`. -/
def isSkew {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  A.transpose = -A

/-- Matrix commutator `[A, B] = AB - BA`. -/
def lieBracket {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  A * B - B * A

/-- Normalized defining trace form `-(1/2) * tr(XY)` on `so_m(Q)`. -/
def soTraceForm {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) : ℚ :=
  -(1 / 2 : ℚ) * (X * Y).trace

/-- Canonical skew-symmetric basis matrix `E_{a,b} - E_{b,a}` in `so_m(Q)`. -/
def skewBasis {m : ℕ} (a b : Fin m) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => (if i = a ∧ j = b then (1 : ℚ) else 0) -
    (if i = b ∧ j = a then (1 : ℚ) else 0)

/-- Standard long-root coroot `(E_{0,1} - E_{1,0}) - (E_{2,3} - E_{3,2})` in `so_m(Q)`
for `m >= 4`. -/
def soCoroot (m : ℕ) (hm : 4 ≤ m) : Matrix (Fin m) (Fin m) ℚ :=
  skewBasis ⟨0, by omega⟩ ⟨1, by omega⟩ - skewBasis ⟨2, by omega⟩ ⟨3, by omega⟩

/-- Normalized adjoint trace form `-(1/2) * tr_{so_m}(ad(X) ad(Y))` computed in the
canonical basis `{E_{a,b} - E_{b,a} | a < b}` of `so_m(Q)`. -/
def soAdTraceForm {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) : ℚ :=
  -(1 / 2 : ℚ) * ∑ a : Fin m, ∑ b : Fin m,
    if a < b then (lieBracket X (lieBracket Y (skewBasis a b))) a b else 0

/-- Split normalized trace form `(1/2) * tr(XY)` on `sl_n(Q)`. -/
def slTraceForm {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  (1 / 2 : ℚ) * (X * Y).trace

/-- Standard coroot `E_{0,0} - E_{1,1}` in `sl_n(Q)` for `n >= 2`. -/
def slCoroot (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    (if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then (1 : ℚ) else 0) -
      (if i = ⟨1, by omega⟩ ∧ j = ⟨1, by omega⟩ then (1 : ℚ) else 0)

theorem main :
    -- Part 1: Exact `sl_2` binomial formula and multiplicity criterion for basic trace form
    (∀ m : ℕ, (1 / 2 : ℚ) * sl2WeightSqSum m = (Nat.choose (m + 2) 3 : ℚ)) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (c : Fin N → ℕ),
      sl2TraceFormVal c = 2 ↔
        c ⟨1, by omega⟩ = 2 ∧ ∀ m : Fin N, 2 ≤ m.1 → c m = 0) ∧
    -- Part 2: Defining representation of `so_m` (`m >= 4`) yields the basic inner product
    (∀ (m : ℕ) (hm : 4 ≤ m),
      (∀ X Y : Matrix (Fin m) (Fin m) ℚ, soTraceForm X Y = soTraceForm Y X) ∧
      (∀ X Y Z : Matrix (Fin m) (Fin m) ℚ,
        soTraceForm (lieBracket Z X) Y + soTraceForm X (lieBracket Z Y) = 0) ∧
      (∀ X : Matrix (Fin m) (Fin m) ℚ, isSkew X → X ≠ 0 → 0 < soTraceForm X X) ∧
      isSkew (soCoroot m hm) ∧
      soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 ∧
      (∀ (α : ℚ), 0 < α → (∃ k : ℤ, α * soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * k) →
        1 ≤ α)) ∧
    -- Part 3: Adjoint trace form on `so_m` equals `(m - 2)` times the defining trace form,
    -- refuting sufficiency of fundamental representations (e.g. `Lambda^2 R^(2n) = so_{2n}`)
    (∀ (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℚ),
      isSkew X → isSkew Y → soAdTraceForm X Y = ((m : ℚ) - 2) * soTraceForm X Y) ∧
    (∀ (m : ℕ) (hm : 4 ≤ m),
      soAdTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * ((m : ℚ) - 2) ∧
      soAdTraceForm (soCoroot m hm) (soCoroot m hm) ≠ 2) ∧
    -- Part 4: `sl_n` (`n >= 2`) defining fundamental rep gives `1 != 2`, while `rho + rho` gives `2`
    (∀ (n : ℕ) (hn : 2 ≤ n),
      (slCoroot n hn).trace = 0 ∧
      slTraceForm (slCoroot n hn) (slCoroot n hn) = 1 ∧
      (1 / 2 : ℚ) *
        (Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn) *
          Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn)).trace = 2) := by
  sorry

end OMA.S_mo_406742
