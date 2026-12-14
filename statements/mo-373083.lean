import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Combinatorial Meaning of Kazhdan–Lusztig–Stanley Polynomials

For a finite graded poset `(P, ≤, ρ)`, a `P`-kernel `κ` is a family of polynomials
`κ x y ∈ ℤ[t]` on intervals `[x, y]` with `κ x x = 1`, `deg(κ x y) ≤ ρ y - ρ x`, and
`κ * bar(κ) = δ` in the polynomial incidence algebra, where `bar` reverses coefficients
with respect to the interval rank `ρ y - ρ x`.

We formalize:
1. **Stanley–Proudfoot Existence & Uniqueness**: Every `P`-kernel on a finite graded poset
   admits a unique Kazhdan–Lusztig–Stanley (KLS) polynomial family `f x y ∈ ℤ[t]` satisfying
   `f x x = 1`, `deg(f x y) < (ρ y - ρ x) / 2` for `x < y`, and `bar(f) = κ * f`.
2. **Boolean Lattice `B_n`**: On `Finset (Fin n)` with rank `Finset.card`, the Eulerian
   kernel `(t - 1)^(ρ y - ρ x)` is a `P`-kernel whose unique KLS polynomial is identically `1`
   (the toric `g`-polynomial of the simplex).
3. **Face Lattice of an `m`-gon (`m ≥ 3`)**: The Eulerian kernel is a `P`-kernel whose
   unique KLS polynomial on `[bot, top]` is `1 + (m - 3) t`, recovering the toric
   `g`-polynomial (`g_0 = 1`, `g_1 = m - 3`).
4. **Uniform Matroid `U_{3, m}` (`m ≥ 3`)**: The characteristic-polynomial kernel is a
   `P`-kernel whose unique KLS polynomial on `[bot, top]` is `1 + (m (m - 3) / 2) t`,
   recovering the matroid Kazhdan–Lusztig polynomial.
-/

namespace OMA.S_mo_373083

open Polynomial
open scoped BigOperators

/-- Reversal of a polynomial `p` of degree at most `r`:
    `revPoly r p = ∑_{k=0}^r coeff p (r - k) * X^k`. -/
noncomputable def revPoly (r : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (r + 1), C (p.coeff (r - k)) * X ^ k

/-- Incidence-algebra convolution `(f * g) x y = ∑_{x ≤ z ≤ y} f x z * g z y`. -/
noncomputable def incConv {P : Type} [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (f g : P → P → Polynomial ℤ) (x y : P) : Polynomial ℤ :=
  ∑ z ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y), f x z * g z y

/-- Identity element `δ` of the polynomial incidence algebra. -/
noncomputable def incDelta {P : Type} [DecidableEq P] (x y : P) : Polynomial ℤ :=
  if x = y then 1 else 0

/-- Bar involution on the polynomial incidence algebra induced by a rank function `ρ`. -/
noncomputable def barInv {P : Type} (ρ : P → ℕ) (f : P → P → Polynomial ℤ)
    (x y : P) : Polynomial ℤ :=
  revPoly (ρ y - ρ x) (f x y)

/-- A rank function `ρ : P → ℕ` is strictly monotone on a poset `P`. -/
def IsGradedRank {P : Type} [PartialOrder P] (ρ : P → ℕ) : Prop :=
  ∀ x y : P, x < y → ρ x < ρ y

/-- `κ` is a `P`-kernel on a finite graded poset `(P, ≤, ρ)`. -/
def IsPKernel {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (ρ : P → ℕ) (κ : P → P → Polynomial ℤ) : Prop :=
  (∀ x : P, κ x x = 1) ∧
  (∀ x y : P, x ≤ y → ∀ k : ℕ, ρ y - ρ x < k → (κ x y).coeff k = 0) ∧
  (∀ x y : P, x ≤ y → incConv κ (barInv ρ κ) x y = incDelta x y)

/-- `f` is the right Kazhdan–Lusztig–Stanley (KLS) polynomial family associated to `κ`. -/
def IsKLSPoly {P : Type} [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (ρ : P → ℕ) (κ f : P → P → Polynomial ℤ) : Prop :=
  (∀ x y : P, ¬ x ≤ y → f x y = 0) ∧
  (∀ x : P, f x x = 1) ∧
  (∀ x y : P, x < y → ∀ k : ℕ, ¬ (2 * k < ρ y - ρ x) → (f x y).coeff k = 0) ∧
  (∀ x y : P, x ≤ y → barInv ρ f x y = incConv κ f x y)

/-- The canonical Eulerian kernel `κ(x, y) = (X - 1)^(ρ y - ρ x)`. -/
noncomputable def eulerKernel {P : Type} (ρ : P → ℕ) (x y : P) : Polynomial ℤ :=
  (X - 1) ^ (ρ y - ρ x)

/-- Face poset of a convex `m`-gon: `bot` (rank 0), `m` vertices (rank 1),
    `m` edges (rank 2), and `top` (rank 3). -/
inductive PolygonFace (m : ℕ) where
  | bot : PolygonFace m
  | vert (i : Fin m) : PolygonFace m
  | edge (j : Fin m) : PolygonFace m
  | top : PolygonFace m
  deriving DecidableEq

/-- Rank function on the `m`-gon face poset. -/
def polyRank {m : ℕ} : PolygonFace m → ℕ
  | .bot => 0
  | .vert _ => 1
  | .edge _ => 2
  | .top => 3

/-- Incidence relation on the `m`-gon face poset (edge `j` contains vertices `j` and `j + 1 mod m`). -/
def polyLE {m : ℕ} : PolygonFace m → PolygonFace m → Prop
  | .bot, _ => True
  | _, .top => True
  | .vert i, .vert j => i = j
  | .edge i, .edge j => i = j
  | .vert i, .edge j => i = j ∨ i.val = (j.val + 1) % m
  | _, _ => False

instance instPartialOrderPolygonFace {m : ℕ} : PartialOrder (PolygonFace m) where
  le := polyLE
  le_refl a := by cases a <;> simp [polyLE]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [polyLE] at hab hbc ⊢
    · exact hab.trans hbc
    · subst hab; exact hbc
    · subst hbc; exact hab
    · exact hab.trans hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp [polyLE] at hab hba ⊢
    · exact hab
    · exact hab

instance instDecidableLEPolygonFace {m : ℕ} :
    DecidableRel ((· ≤ ·) : PolygonFace m → PolygonFace m → Prop) := by
  intro a b
  change Decidable (polyLE a b)
  cases a <;> cases b <;> unfold polyLE <;> infer_instance

instance instFintypePolygonFace {m : ℕ} : Fintype (PolygonFace m) :=
  Fintype.ofEquiv (Unit ⊕ Fin m ⊕ Fin m ⊕ Unit)
    { toFun := fun
        | .inl () => .bot
        | .inr (.inl i) => .vert i
        | .inr (.inr (.inl j)) => .edge j
        | .inr (.inr (.inr ())) => .top
      invFun := fun
        | .bot => .inl ()
        | .vert i => .inr (.inl i)
        | .edge j => .inr (.inr (.inl j))
        | .top => .inr (.inr (.inr ()))
      left_inv := fun x => by rcases x with ⟨⟩ | i | j | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Flat lattice of the uniform matroid `U_{3, m}`: `bot` (rank 0), `m` atoms (rank 1),
    `m(m-1)/2` lines (rank 2), and `top` (rank 3). -/
inductive UniformMatroid3 (m : ℕ) where
  | bot : UniformMatroid3 m
  | atom (i : Fin m) : UniformMatroid3 m
  | line (p : { p : Fin m × Fin m // p.1 < p.2 }) : UniformMatroid3 m
  | top : UniformMatroid3 m
  deriving DecidableEq

/-- Rank function on the flat lattice of `U_{3, m}`. -/
def u3Rank {m : ℕ} : UniformMatroid3 m → ℕ
  | .bot => 0
  | .atom _ => 1
  | .line _ => 2
  | .top => 3

/-- Containment relation on flats of `U_{3, m}`. -/
def u3LE {m : ℕ} : UniformMatroid3 m → UniformMatroid3 m → Prop
  | .bot, _ => True
  | _, .top => True
  | .atom i, .atom j => i = j
  | .line p, .line q => p = q
  | .atom i, .line p => i = p.val.1 ∨ i = p.val.2
  | _, _ => False

instance instPartialOrderUniformMatroid3 {m : ℕ} : PartialOrder (UniformMatroid3 m) where
  le := u3LE
  le_refl a := by cases a <;> simp [u3LE]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [u3LE] at hab hbc ⊢
    · exact hab.trans hbc
    · subst hab; exact hbc
    · subst hbc; exact hab
    · exact hab.trans hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp [u3LE] at hab hba ⊢
    · exact hab
    · exact hab

instance instDecidableLEUniformMatroid3 {m : ℕ} :
    DecidableRel ((· ≤ ·) : UniformMatroid3 m → UniformMatroid3 m → Prop) := by
  intro a b
  change Decidable (u3LE a b)
  cases a <;> cases b <;> unfold u3LE <;> infer_instance

instance instFintypeUniformMatroid3 {m : ℕ} : Fintype (UniformMatroid3 m) :=
  Fintype.ofEquiv (Unit ⊕ Fin m ⊕ { p : Fin m × Fin m // p.1 < p.2 } ⊕ Unit)
    { toFun := fun
        | .inl () => .bot
        | .inr (.inl i) => .atom i
        | .inr (.inr (.inl p)) => .line p
        | .inr (.inr (.inr ())) => .top
      invFun := fun
        | .bot => .inl ()
        | .atom i => .inr (.inl i)
        | .line p => .inr (.inr (.inl p))
        | .top => .inr (.inr (.inr ()))
      left_inv := fun x => by rcases x with ⟨⟩ | i | p | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Characteristic-polynomial kernel `χ_{[x, y]}(t)` on the flat lattice of `U_{3, m}`. -/
noncomputable def charKernelU3 (m : ℕ) (x y : UniformMatroid3 m) : Polynomial ℤ :=
  match x, y with
  | .bot, .bot => 1
  | .bot, .atom _ => X - 1
  | .bot, .line _ => (X - 1) ^ 2
  | .bot, .top =>
      X ^ 3 - C (m : ℤ) * X ^ 2 + C ((m.choose 2 : ℕ) : ℤ) * X -
        C (((m.choose 2 : ℕ) : ℤ) - (m : ℤ) + 1)
  | .atom _, .atom _ => 1
  | .atom _, .line _ => X - 1
  | .atom _, .top => (X - 1) * (X - C ((m : ℤ) - 2))
  | .line _, .line _ => 1
  | .line _, .top => X - 1
  | .top, .top => 1
  | _, _ => 0

/-- General existence and uniqueness of Kazhdan–Lusztig–Stanley polynomials for every
    `P`-kernel on a finite graded poset, together with three canonical combinatorial
    realizations: the Boolean lattice `B_n`, the `m`-gon face lattice (toric `g`-polynomial),
    and the uniform matroid `U_{3, m}` (matroid Kazhdan–Lusztig polynomial). -/
theorem main :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
       [DecidableRel ((· ≤ ·) : P → P → Prop)]
       (ρ : P → ℕ) (κ : P → P → Polynomial ℤ),
       IsGradedRank ρ → IsPKernel ρ κ →
       ∃! f : P → P → Polynomial ℤ, IsKLSPoly ρ κ f) ∧
    (∀ n : ℕ,
       IsGradedRank (Finset.card : Finset (Fin n) → ℕ) ∧
       IsPKernel (Finset.card : Finset (Fin n) → ℕ)
         (eulerKernel (Finset.card : Finset (Fin n) → ℕ)) ∧
       IsKLSPoly (Finset.card : Finset (Fin n) → ℕ)
         (eulerKernel (Finset.card : Finset (Fin n) → ℕ))
         (fun s t => if s ≤ t then 1 else 0)) ∧
    (∀ m : ℕ, 3 ≤ m →
       IsGradedRank (@polyRank m) ∧
       IsPKernel (@polyRank m) (eulerKernel (@polyRank m)) ∧
       ∀ f : PolygonFace m → PolygonFace m → Polynomial ℤ,
         IsKLSPoly (@polyRank m) (eulerKernel (@polyRank m)) f →
         f .bot .top = 1 + C ((m : ℤ) - 3) * X) ∧
    (∀ m : ℕ, 3 ≤ m →
       IsGradedRank (@u3Rank m) ∧
       IsPKernel (@u3Rank m) (charKernelU3 m) ∧
       ∀ f : UniformMatroid3 m → UniformMatroid3 m → Polynomial ℤ,
         IsKLSPoly (@u3Rank m) (charKernelU3 m) f →
         f .bot .top = 1 + C (((m * (m - 3)) / 2 : ℕ) : ℤ) * X) := by
  sorry

end OMA.S_mo_373083
