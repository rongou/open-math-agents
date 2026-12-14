import Mathlib.Algebra.Field.Defs

/-!
# Categorical quotients for quasi-affine varieties (MO 264121)

Let `X` be an affine variety with an action of a reductive algebraic group `G`,
and let `U ⊆ X` be a `G`-invariant open subset. We formalize the complete
geometric-invariant-theory picture answering MO 264121 (including Jason Starr's
refutation and counterexamples):

1. **Algebraic Hartogs & affine-target invariant ring on `U = 𝔸² \ {0}`**:
   For `G = 𝔾_m` acting on `X = 𝔸²` by `α · (x, y) = (α x, α⁻¹ y)`, the
   Laurent-monomial intersection `R[x, x⁻¹, y] ∩ R[x, y, y⁻¹] = R[x, y]` gives
   `𝒪(U) = 𝒪(X)`, and the `𝔾_m`-invariant rings on `D(x)`, `D(y)`, `X`, and `U`
   all equal `R[xy]`, explaining why every `𝔾_m`-invariant morphism `U → Y` to
   an *affine* target factors through `X // G = Spec R[xy] = 𝔸¹`.
2. **Refutation of `X // G = 𝔸¹` & the doubled-origin categorical quotient**:
   Over any field `k`, the categorical (in fact geometric) quotient of
   `U = k² \ {(0, 0)}` by `k×` is *not* `X // G = 𝔸¹`, but rather the affine
   line with doubled origin `DoubledLine k`, glued from the two charts
   `D(x) // 𝔾_m ≅ 𝔸¹` and `D(y) // 𝔾_m ≅ 𝔸¹` along `𝔸¹ \ {0}`. The quotient
   map `qDbl : U → DoubledLine k` is `k×`-invariant, separates precisely the
   `k×`-orbits, satisfies the universal property of a categorical quotient, and
   cannot factor through `π(x, y) = x y`.
3. **Gluing categorical quotients from a `G`-invariant cover**:
   Whenever a `G`-invariant set `U = U₁ ∪ U₂` is covered by `G`-invariant
   pieces admitting categorical quotients `q₁ : U₁ → Q₁` and `q₂ : U₂ → Q₂`,
   gluing `Q₁` and `Q₂` along the overlap relation yields a categorical
   quotient of `U` by `G`.
4. **Nilpotent-cone counterexample (not covered by `G`-invariant affines)**:
   For `G = GL₂(k)` acting by conjugation on the nilpotent cone
   `X = {M ∈ M₂(k) : tr(M) = 0, det(M) = 0}` and `U = X \ {0}`:
   - `U` is a single `GL₂(k)`-orbit (every `M ∈ U` is conjugate to the Jordan
     block `J = [[0, 1], [0, 0]]`);
   - algebraic Hartogs on `R = k[a, b, c]/(a² + b c)` gives `𝒪(U) = 𝒪(X)`
     while `0 ∈ X \ U`, so `U` is quasi-affine but not affine, and having no
     proper non-empty `GL₂`-invariant subset, `U` admits no covering by
     `GL₂`-invariant open affines;
   - nevertheless, `U → Unit` is a categorical quotient of `U` by `GL₂(k)`.
-/

namespace OMA.S_mo_264121

/-! ### Part 1: Laurent Monomials, Algebraic Hartogs, and `𝔾_m`-Action on `𝔸²` -/

/-- A function `p : Int → Int → R` represents a formal Laurent series
`∑_{i, j ∈ ℤ} p(i, j) x^i y^j` in `R[x, x⁻¹, y, y⁻¹]`. -/
abbrev Laurent2 (R : Type) : Type := Int → Int → R

/-- Regularity on `D(x) = {x ≠ 0}`: no negative powers of `y`. -/
def isRegOnX {R : Type} [CommRing R] (p : Laurent2 R) : Prop :=
  ∀ i j : Int, j < 0 → p i j = 0

/-- Regularity on `D(y) = {y ≠ 0}`: no negative powers of `x`. -/
def isRegOnY {R : Type} [CommRing R] (p : Laurent2 R) : Prop :=
  ∀ i j : Int, i < 0 → p i j = 0

/-- Regularity on all of `𝔸² = Spec R[x, y]`: no negative powers of `x` or `y`. -/
def isPoly2 {R : Type} [CommRing R] (p : Laurent2 R) : Prop :=
  ∀ i j : Int, (i < 0 ∨ j < 0) → p i j = 0

/-- Weight-`0` (`𝔾_m`-invariance) under `α · (x, y) = (α x, α⁻¹ y)`:
only diagonal terms `x^n y^n = (x y)^n` may be nonzero. -/
def isGmInv {R : Type} [CommRing R] (p : Laurent2 R) : Prop :=
  ∀ i j : Int, i ≠ j → p i j = 0

/-- Elements of `R[x y]`: supported strictly on `{(n, n) : n ≥ 0}`. -/
def isPolyInXY {R : Type} [CommRing R] (p : Laurent2 R) : Prop :=
  isGmInv p ∧ ∀ n : Int, n < 0 → p n n = 0

/-- Hyperbolic action of `k×` on `k²`: `α · (x, y) = (α x, α⁻¹ y)`. -/
def gmAct {k : Type} [Field k] (α : k) (p : k × k) : k × k :=
  (α * p.1, α⁻¹ * p.2)

/-- Punctured affine plane `U = k² \ {(0, 0)}`. -/
def inPuncturedPlane {k : Type} [Field k] (p : k × k) : Prop :=
  p.1 ≠ 0 ∨ p.2 ≠ 0

/-! ### Part 2: Affine Line with Doubled Origin `DoubledLine k` -/

/-- The affine line with doubled origin `𝔸¹ ∪_{𝔸¹ \ {0}} 𝔸¹` over `k`. -/
inductive DoubledLine (k : Type) [Zero k] where
  | origin1 : DoubledLine k
  | origin2 : DoubledLine k
  | nonzero (t : k) (ht : t ≠ 0) : DoubledLine k

/-- First affine chart `𝔸¹ ↪ DoubledLine k` sending `0 ↦ origin1`. -/
def chart1 {k : Type} [Field k] [DecidableEq k] (t : k) : DoubledLine k :=
  if h : t = 0 then DoubledLine.origin1 else DoubledLine.nonzero t h

/-- Second affine chart `𝔸¹ ↪ DoubledLine k` sending `0 ↦ origin2`. -/
def chart2 {k : Type} [Field k] [DecidableEq k] (t : k) : DoubledLine k :=
  if h : t = 0 then DoubledLine.origin2 else DoubledLine.nonzero t h

/-- Quotient morphism `q : k² \ {(0, 0)} → DoubledLine k` glued from
`D(x) → 𝔸¹` and `D(y) → 𝔸¹`. -/
def qDbl {k : Type} [Field k] [DecidableEq k] (p : k × k) : DoubledLine k :=
  if h : p.1 * p.2 = 0 then
    if p.1 ≠ 0 then DoubledLine.origin1 else DoubledLine.origin2
  else
    DoubledLine.nonzero (p.1 * p.2) h

/-! ### Part 3: Gluing Categorical Quotients from a `G`-Invariant Cover -/

/-- Overlap gluing relation on `Q₁ ⊕ Q₂` generated by identifying `q₁(u) ~ q₂(u)`
for every `u ∈ U₁ ∩ U₂`. -/
inductive GlueRel {X Q₁ Q₂ : Type} {U₁ U₂ : X → Prop}
    (q₁ : {x : X // U₁ x} → Q₁) (q₂ : {x : X // U₂ x} → Q₂) :
    (Q₁ ⊕ Q₂) → (Q₁ ⊕ Q₂) → Prop where
  | overlap (x : X) (h1 : U₁ x) (h2 : U₂ x) :
      GlueRel q₁ q₂ (Sum.inl (q₁ ⟨x, h1⟩)) (Sum.inr (q₂ ⟨x, h2⟩))

/-! ### Part 4: `GL₂` Conjugation Action on the Nilpotent Cone -/

/-- Concrete `2 × 2` matrix over a ring `k`. -/
structure Mat2 (k : Type) where
  a : k
  b : k
  c : k
  d : k

/-- Matrix multiplication on `Mat2 k`. -/
def m2Mul {k : Type} [CommRing k] (M N : Mat2 k) : Mat2 k :=
  { a := M.a * N.a + M.b * N.c
    b := M.a * N.b + M.b * N.d
    c := M.c * N.a + M.d * N.c
    d := M.c * N.b + M.d * N.d }

/-- Determinant of a `2 × 2` matrix. -/
def m2Det {k : Type} [CommRing k] (M : Mat2 k) : k :=
  M.a * M.d - M.b * M.c

/-- Trace of a `2 × 2` matrix. -/
def m2Tr {k : Type} [CommRing k] (M : Mat2 k) : k :=
  M.a + M.d

/-- Zero `2 × 2` matrix. -/
def m2Zero {k : Type} [CommRing k] : Mat2 k :=
  { a := 0, b := 0, c := 0, d := 0 }

/-- Standard nonzero nilpotent Jordan block `[[0, 1], [0, 0]]`. -/
def m2Jordan {k : Type} [CommRing k] : Mat2 k :=
  { a := 0, b := 1, c := 0, d := 0 }

/-- Membership in the nilpotent cone `X = {M ∈ M₂(k) : tr(M) = 0, det(M) = 0}`. -/
def inNilpCone {k : Type} [CommRing k] (M : Mat2 k) : Prop :=
  m2Tr M = 0 ∧ m2Det M = 0

/-- Two `2 × 2` matrices are `GL₂(k)`-conjugate (`M g = g N` for some `g` with `det g ≠ 0`). -/
def isGL2Conj {k : Type} [CommRing k] (M N : Mat2 k) : Prop :=
  ∃ g : Mat2 k, m2Det g ≠ 0 ∧ m2Mul M g = m2Mul g N

/-- Regular functions on `D(b) ∩ D(c)` in the nilpotent-cone coordinate ring
`k[a, b, c]/(a² + b c) = k[b, c] ⊕ a · k[b, c]`, represented by pairs `(p₀, p₁)`
of Laurent series in `(b, c)`. -/
abbrev NilpRingLaurent (k : Type) : Type := Laurent2 k × Laurent2 k

/-- Complete formalization of MO 264121 (*Categorical quotients for quasi-affine varieties*):
1. Algebraic Hartogs and `𝔾_m`-invariant rings on `𝔸² \ {0}`.
2. Construction of the doubled-origin categorical (geometric) quotient
   `qDbl : 𝔸² \ {0} → DoubledLine k` and refutation of `X // G = 𝔸¹`.
3. General gluing theorem for categorical quotients over a `G`-invariant cover.
4. `GL₂`-conjugation on the nilpotent cone `X \ {0}`: single orbit, algebraic
   Hartogs obstruction to affineness (hence no `GL₂`-invariant affine cover),
   yet existence of the categorical quotient `U → Unit`. -/
theorem main :
    -- Part 1: Algebraic Hartogs & 𝔾_m-invariant rings on 𝔸² \ {0}
    ((∀ (R : Type) [CommRing R] (p : Laurent2 R),
        (isRegOnX p ∧ isRegOnY p ↔ isPoly2 p) ∧
        (isRegOnX p ∧ isGmInv p ↔ isPolyInXY p) ∧
        (isRegOnY p ∧ isGmInv p ↔ isPolyInXY p) ∧
        (isPoly2 p ∧ isGmInv p ↔ isPolyInXY p)) ∧
      (∀ (k : Type) [Field k] (p : k × k),
        gmAct (1 : k) p = p ∧
        (∀ α β : k, α ≠ 0 → β ≠ 0 → gmAct α (gmAct β p) = gmAct (α * β) p) ∧
        (∀ α : k, α ≠ 0 → (inPuncturedPlane (gmAct α p) ↔ inPuncturedPlane p)))) ∧
    -- Part 2: Doubled-origin geometric/categorical quotient & refutation of X // G = 𝔸¹
    (∀ (k : Type) [Field k] [DecidableEq k],
      -- Two affine charts gluing along 𝔸¹ \ {0} with distinct origins
      (chart1 (0 : k) ≠ chart2 (0 : k) ∧
        (∀ t : k, t ≠ 0 → chart1 t = chart2 t) ∧
        (∀ t₁ t₂ : k, chart1 t₁ = chart1 t₂ → t₁ = t₂) ∧
        (∀ t₁ t₂ : k, chart2 t₁ = chart2 t₂ → t₁ = t₂)) ∧
      -- qDbl is 𝔾_m-invariant and separates precisely the 𝔾_m-orbits on U
      (∀ (α : k) (p : k × k), α ≠ 0 → qDbl (gmAct α p) = qDbl p) ∧
      (∀ p₁ p₂ : k × k, inPuncturedPlane p₁ → inPuncturedPlane p₂ →
        (qDbl p₁ = qDbl p₂ ↔ ∃ α : k, α ≠ 0 ∧ gmAct α p₁ = p₂)) ∧
      -- Universal property of the categorical quotient U → DoubledLine k
      (∀ (Y : Type) (f : {p : k × k // inPuncturedPlane p} → Y),
        (∀ (α : k) (hα : α ≠ 0) (u : {p : k × k // inPuncturedPlane p})
           (hu' : inPuncturedPlane (gmAct α u.1)),
          f ⟨gmAct α u.1, hu'⟩ = f u) →
        ∃ g : DoubledLine k → Y,
          (∀ u : {p : k × k // inPuncturedPlane p}, g (qDbl u.1) = f u) ∧
          (∀ g' : DoubledLine k → Y,
            (∀ u : {p : k × k // inPuncturedPlane p}, g' (qDbl u.1) = f u) → g' = g)) ∧
      -- Refutation: qDbl cannot factor through π(x, y) = x y : U → 𝔸¹ = X // G
      (¬ ∃ h : k → DoubledLine k,
        ∀ p : k × k, inPuncturedPlane p → h (p.1 * p.2) = qDbl p)) ∧
    -- Part 3: Gluing categorical quotients from a G-invariant two-chart cover
    (∀ (G X Q₁ Q₂ : Type) (act : G → X → X)
       (U₁ U₂ : X → Prop) [DecidablePred U₁] [DecidablePred U₂]
       (q₁ : {x : X // U₁ x} → Q₁) (q₂ : {x : X // U₂ x} → Q₂),
      (∀ g x, U₁ x → U₁ (act g x)) →
      (∀ g x, U₂ x → U₂ (act g x)) →
      (∀ g (u : {x : X // U₁ x}) (hu' : U₁ (act g u.1)), q₁ ⟨act g u.1, hu'⟩ = q₁ u) →
      (∀ g (u : {x : X // U₂ x}) (hu' : U₂ (act g u.1)), q₂ ⟨act g u.1, hu'⟩ = q₂ u) →
      (∀ (Y : Type) (f : {x : X // U₁ x} → Y),
        (∀ g (u : {x : X // U₁ x}) (hu' : U₁ (act g u.1)), f ⟨act g u.1, hu'⟩ = f u) →
        ∃ g₁ : Q₁ → Y,
          (∀ u, g₁ (q₁ u) = f u) ∧
          (∀ g₁' : Q₁ → Y, (∀ u, g₁' (q₁ u) = f u) → g₁' = g₁)) →
      (∀ (Y : Type) (f : {x : X // U₂ x} → Y),
        (∀ g (u : {x : X // U₂ x}) (hu' : U₂ (act g u.1)), f ⟨act g u.1, hu'⟩ = f u) →
        ∃ g₂ : Q₂ → Y,
          (∀ u, g₂ (q₂ u) = f u) ∧
          (∀ g₂' : Q₂ → Y, (∀ u, g₂' (q₂ u) = f u) → g₂' = g₂)) →
      ∃ q : {x : X // U₁ x ∨ U₂ x} → Quot (GlueRel q₁ q₂),
        (∀ g (u : {x : X // U₁ x ∨ U₂ x}) (hu' : U₁ (act g u.1) ∨ U₂ (act g u.1)),
          q ⟨act g u.1, hu'⟩ = q u) ∧
        (∀ (Y : Type) (f : {x : X // U₁ x ∨ U₂ x} → Y),
          (∀ g (u : {x : X // U₁ x ∨ U₂ x}) (hu' : U₁ (act g u.1) ∨ U₂ (act g u.1)),
            f ⟨act g u.1, hu'⟩ = f u) →
          ∃ g : Quot (GlueRel q₁ q₂) → Y,
            (∀ u, g (q u) = f u) ∧
            (∀ g' : Quot (GlueRel q₁ q₂) → Y, (∀ u, g' (q u) = f u) → g' = g))) ∧
    -- Part 4: GL₂ nilpotent cone U = X \ {0}
    (∀ (k : Type) [Field k] [DecidableEq k],
      -- 0 ∈ X \ U and J ∈ U
      (inNilpCone (m2Zero (k := k)) ∧ inNilpCone (m2Jordan (k := k)) ∧ m2Jordan (k := k) ≠ m2Zero) ∧
      -- Single GL₂-orbit: every M ∈ U is conjugate to J
      (∀ M : Mat2 k, inNilpCone M → M ≠ m2Zero → isGL2Conj M m2Jordan) ∧
      -- No proper non-empty GL₂-invariant subset of U
      (∀ S : Mat2 k → Prop,
        (∀ M, S M → inNilpCone M ∧ M ≠ m2Zero) →
        (∀ M N, S M → isGL2Conj M N → S N) →
        (∃ M, S M) →
        ∀ M, inNilpCone M → M ≠ m2Zero → S M) ∧
      -- Algebraic Hartogs on X = Spec k[a, b, c]/(a² + b c): 𝒪(U) = 𝒪(X)
      (∀ p : NilpRingLaurent k,
        ((isRegOnX p.1 ∧ isRegOnX p.2) ∧ (isRegOnY p.1 ∧ isRegOnY p.2)) ↔
        (isPoly2 p.1 ∧ isPoly2 p.2)) ∧
      -- Categorical quotient U → Unit still exists
      (∀ (Y : Type) (f : {M : Mat2 k // inNilpCone M ∧ M ≠ m2Zero} → Y),
        (∀ u v : {M : Mat2 k // inNilpCone M ∧ M ≠ m2Zero}, isGL2Conj u.1 v.1 → f u = f v) →
        ∃ g : Unit → Y,
          (∀ u, g () = f u) ∧
          (∀ g' : Unit → Y, (∀ u, g' () = f u) → g' = g))) := by
  sorry

end OMA.S_mo_264121
