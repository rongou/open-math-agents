import Mathlib.Algebra.Field.Defs

/-!
# Brauer Group Elements Associated to Conic Bundles

This file formalizes the relationship between the Brauer residue `res_v(A)` of a conic
bundle `π : Y → X` along a discriminant divisor `D`, the splitting of the singular conic
fibre `π⁻¹(D)` over `k(D)`, and the contractibility of a component of `π⁻¹(D)`
(MathOverflow 118449):

1. **Tame Symbol / Brauer Residue of Quaternion Algebras**: Modeling `K^× ≅ U × ℤ` via
   units `U` of the DVR `𝒪_v` with residue homomorphism `ρ : U → κ^×`, we define the tame
   symbol `tameSymbol ρ eps (u, m) (w, n) = eps^(m*n) * ρ(u)^n * ρ(w)^(-m)`, prove
   bimultiplicativity, symmetry modulo squares, unramifiedness on units, square invariance,
   and exact evaluation on conic bundles `(α, ϖ^n)`: for standard singular fibres (`n = 1`),
   `res_v(α, ϖ) = ρ(α) mod (κ^×)²`, while for even valuation (`n = 2m`), `res_v(α, ϖ^(2m)) = 1`
   unconditionally.
2. **Question 2 (Split Singular Conic ↔ Trivial Residue)**: Over any field `κ` of
   characteristic `≠ 2`, the singular conic `x² - α y² = 0` (`α ≠ 0`) splits into two
   distinct lines defined over `κ` if and only if `α` is a square in `κ`. Combined with
   Part 1, `res_v(A) = 0 ↔ π⁻¹(D)` is split for standard models (`v(Δ) = 1`), while
   even-valuation models (such as `x² - 2 y² = ϖ² z²` over `ℚ`) have trivial residue yet
   non-split special fibre.
3. **Question 3 (Codimension-1 Contraction & Even-Valuation Smoothing)**: Over any
   commutative ring `R`, when the special fibre splits (`α = r²`), the explicit birational
   contraction `(u, y, z) ↦ (ϖ u + r y, y, z)` transforms `x² - r² y² = ϖ z²` into
   `u (ϖ u + 2 r y) = z²`, whose special fibre `2 r u y - z² = 0` has Gram determinant
   `r²` (smooth over `k(D)` when `r` is a unit). Likewise `x² - α y² = ϖ^(2m) z²` smooths
   via `z' = ϖ^m z` to `x² - α y² = (z')²` of Gram determinant `α`.
4. **Question 3 (Higher-Dimensional Global Monodromy Obstruction)**: On a double cover
   `(E, τ)` of `D` representing the two line components in each fibre, if monodromy `γ`
   sends some `e` to `τ e` in finitely many steps, no `γ`-invariant single-sheet section
   exists (witnessed on `Bool`), obstructing global contraction when `dim X ≥ 2`.
-/

namespace OMA.S_mo_118449

/-- Natural-number power in a multiplicative group. -/
def npowG {G : Type} [Group G] (g : G) : Nat → G
  | 0 => 1
  | n + 1 => npowG g n * g

/-- Integer power in a multiplicative group. -/
def zpowG {G : Type} [Group G] (g : G) : Int → G
  | Int.ofNat n => npowG g n
  | Int.negSucc n => (npowG g (n + 1))⁻¹

/-- Equality modulo squares in a commutative group `G` (modeling `H¹(κ, ℤ/2ℤ) ≅ κ^×/(κ^×)²`). -/
def sameModSq {G : Type} [CommGroup G] (x y : G) : Prop :=
  ∃ r : G, x = y * (r * r)

/-- Tame symbol `res_v((a, b)) ∈ κ^×` for `a = u · ϖ^m` and `b = w · ϖ^n` in `K^× ≅ U × ℤ`. -/
def tameSymbol {U Kstar : Type} [CommGroup U] [CommGroup Kstar]
    (ρ : U → Kstar) (eps : Kstar) (a b : U × Int) : Kstar :=
  zpowG eps (a.2 * b.2) * zpowG (ρ a.1) b.2 * zpowG (ρ b.1) (-a.2)

/-- A singular plane conic `x² - α y² = 0` over a field `κ` is split over `κ` if it factors
into two distinct linear forms defined over `κ`. -/
def isSplitSingularConic {κ : Type} [Field κ] (α : κ) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : κ,
    a₁ * b₂ - a₂ * b₁ ≠ 0 ∧
    ∀ x y : κ, (a₁ * x + b₁ * y) * (a₂ * x + b₂ * y) = x * x - α * (y * y)

/-- Natural-number power in a commutative ring. -/
def npowR {R : Type} [CommRing R] (a : R) : Nat → R
  | 0 => 1
  | n + 1 => npowR a n * a

/-- Determinant of a `3 × 3` symmetric Gram matrix (used to certify smoothness of plane conics). -/
def mat3Det {R : Type} [CommRing R]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) : R :=
  a11 * (a22 * a33 - a23 * a32) -
  a12 * (a21 * a33 - a23 * a31) +
  a13 * (a21 * a32 - a22 * a31)

/-- `k`-fold iteration of an endomap `γ : E → E`. -/
def iter {E : Type} (γ : E → E) : Nat → E → E
  | 0, e => e
  | k + 1, e => γ (iter γ k e)

/-- Main theorem formalizing the Brauer residue, splitting criterion, codimension-1 contraction,
and higher-dimensional monodromy obstruction for conic bundles (MathOverflow 118449). -/
theorem main :
    -- Part 1: Tame symbol / Brauer residue properties and exact evaluation on conic bundles.
    (∀ (U Kstar : Type) [CommGroup U] [CommGroup Kstar]
      (ρ : U → Kstar) (eps : Kstar),
      (∀ u₁ u₂, ρ (u₁ * u₂) = ρ u₁ * ρ u₂) →
      eps * eps = 1 →
      -- (1a) Bimultiplicativity and symmetry modulo squares.
      (∀ (a₁ a₂ b : U × Int),
        tameSymbol ρ eps (a₁.1 * a₂.1, a₁.2 + a₂.2) b =
          tameSymbol ρ eps a₁ b * tameSymbol ρ eps a₂ b) ∧
      (∀ (a b₁ b₂ : U × Int),
        tameSymbol ρ eps a (b₁.1 * b₂.1, b₁.2 + b₂.2) =
          tameSymbol ρ eps a b₁ * tameSymbol ρ eps a b₂) ∧
      (∀ (a b : U × Int),
        sameModSq (tameSymbol ρ eps a b) (tameSymbol ρ eps b a)) ∧
      -- (1b) Unramified on units and diagonal evaluation.
      (∀ (u w : U), tameSymbol ρ eps (u, 0) (w, 0) = 1) ∧
      (∀ (a : U × Int), tameSymbol ρ eps a a = zpowG eps (a.2 * a.2)) ∧
      -- (1c) Invariance modulo squares in the first argument.
      (∀ (a b c : U × Int),
        sameModSq
          (tameSymbol ρ eps (a.1 * (c.1 * c.1), a.2 + 2 * c.2) b)
          (tameSymbol ρ eps a b)) ∧
      -- (1d) Exact residue of standard (v = 1) and even-valuation (v = 2m) conic bundles.
      (∀ (u : U),
        tameSymbol ρ eps (u, 0) (1, 1) = ρ u ∧
        (sameModSq (tameSymbol ρ eps (u, 0) (1, 1)) 1 ↔ ∃ r : Kstar, r * r = ρ u)) ∧
      (∀ (u : U) (m : Int),
        sameModSq (tameSymbol ρ eps (u, 0) (1, 2 * m)) 1)) ∧
    -- Part 2: Question 2 — split singular conic iff square in residue field, plus even-valuation contrast.
    (∀ (κ : Type) [Field κ], (2 : κ) ≠ 0 →
      ∀ (α : κ), α ≠ 0 →
        (isSplitSingularConic α ↔ ∃ r : κ, r * r = α)) ∧
    (∀ (p q : Int), q ≠ 0 → 2 * (q * q) ≠ p * p) ∧
    -- Part 3: Question 3 (codimension 1 / DVR) — explicit contraction of a split singular fibre
    -- to a smooth conic and even-valuation birational smoothing.
    (∀ (R : Type) [CommRing R] (ϖ r : R),
      (∀ u y z : R,
        (ϖ * u + r * y) * (ϖ * u + r * y) - (r * r) * (y * y) - ϖ * (z * z) =
          ϖ * (u * (ϖ * u + 2 * r * y) - z * z)) ∧
      ((∀ a : R, ϖ * a = 0 → a = 0) →
        ∀ u y z : R,
          (ϖ * u + r * y) * (ϖ * u + r * y) - (r * r) * (y * y) = ϖ * (z * z) ↔
            u * (ϖ * u + 2 * r * y) = z * z) ∧
      mat3Det (0 : R) r 0 r 0 0 0 0 (-1) = r * r ∧
      (∀ (α : R) (m : Nat) (x y z : R),
        let p := npowR ϖ m
        (x * x - α * (y * y) = (p * p) * (z * z) ↔
          x * x - α * (y * y) = (p * z) * (p * z)) ∧
        mat3Det (1 : R) 0 0 0 (-α) 0 0 0 (-1) = α)) ∧
    -- Part 4: Question 3 (higher dimension) — global monodromy obstruction to contracting one component.
    ((∀ (E : Type) (τ γ : E → E),
        (∀ e, τ (τ e) = e) →
        (∀ e, τ e ≠ e) →
        (∃ (e : E) (k : Nat), iter γ k e = τ e) →
        ¬ ∃ (S : E → Prop), (∀ x, S x ↔ ¬ S (τ x)) ∧ (∀ x, S (γ x) ↔ S x)) ∧
     (¬ ∃ (S : Bool → Prop), (∀ b, S b ↔ ¬ S (!b)) ∧ (∀ b, S (!b) ↔ S b)) ∧
     (∃ (S : Bool → Prop), (∀ b, S b ↔ ¬ S (!b)) ∧ (∀ b, S b ↔ S b))) := by
  sorry

end OMA.S_mo_118449
