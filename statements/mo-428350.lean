import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.Finsupp.SMul

/-!
# Crossed Product Algebras from Galois 2-Cocycles

Source: https://mathoverflow.net/questions/428350

In the discussion of the relation between central simple algebras / Brauer groups
and Galois cohomology (comment 8 and comment 11), a crossed product algebra over a
field `F` associated to a field extension `E / F`, a group `G` acting on `E` by
`F`-algebra automorphisms `τ : G →* (E ≃ₐ[F] E)`, and a 2-cocycle
`c : G → G → Eˣ` is formed on the free `E`-module `G →₀ E` with basis `u_g`
(`g : G`) and twisted multiplication `(a u_g)(b u_h) = (a τ_g(b) c(g, h)) u_{gh}`.

We formalize the foundational algebra statement:
1. For any 2-cocycle `c`, the crossed product multiplication and unit
   `c(1, 1)⁻¹ u_1` make `G →₀ E` an associative unital `F`-algebra.
2. Cohomologous 2-cocycles `c'` and `c` (differing by a coboundary
   `α(g) τ_g(α(h)) α(gh)⁻¹`) yield isomorphic `F`-algebras via
   `a u'_g ↦ (a α(g)) u_g`.

Credit: @yhay81
-/

namespace OMA.S_mo_428350

/-- The 2-cocycle condition for `c : G → G → Eˣ` with respect to an action
`τ : G →* (E ≃ₐ[F] E)`. -/
def IsTwoCocycle {F E G : Type} [Field F] [Field E] [Algebra F E] [Group G]
    (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ) : Prop :=
  ∀ g h k : G,
    (τ g (c h k : E)) * (c g (h * k) : E) = (c (g * h) k : E) * (c g h : E)

/-- The crossed product multiplication on `G →₀ E`. -/
noncomputable def crossedMul {F E G : Type} [Field F] [Field E] [Algebra F E] [Group G]
    (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ) (x y : G →₀ E) : G →₀ E :=
  x.sum fun g a => y.sum fun h b =>
    Finsupp.single (g * h) (a * τ g b * (c g h : E))

/-- The crossed product identity element `c(1, 1)⁻¹ u_1` in `G →₀ E`. -/
noncomputable def crossedOne {E G : Type} [Field E] [Group G]
    (c : G → G → Eˣ) : G →₀ E :=
  Finsupp.single 1 (((c 1 1)⁻¹ : Eˣ) : E)

/-- Predicate asserting that a `Ring` and `Algebra F` structure on `G →₀ E`
realizes the crossed product algebra for `(τ, c)`. -/
def IsCrossedProductAlgebra {F E G : Type} [Field F] [Field E] [Algebra F E] [Group G]
    (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ)
    (r : Ring (G →₀ E)) (a : @Algebra F (G →₀ E) _ r.toSemiring) : Prop :=
  (∀ x y : G →₀ E, r.add x y = x + y) ∧
  (r.zero = 0) ∧
  (∀ x y : G →₀ E, r.mul x y = crossedMul τ c x y) ∧
  (r.one = crossedOne c) ∧
  (∀ (t : F) (x : G →₀ E), a.smul t x = (algebraMap F E t) • x)

theorem main :
    ∀ (F E G : Type) [Field F] [Field E] [Algebra F E] [Group G]
      (τ : G →* (E ≃ₐ[F] E)) (c : G → G → Eˣ),
      IsTwoCocycle τ c →
      ∃ (r : Ring (G →₀ E)) (a : @Algebra F (G →₀ E) _ r.toSemiring),
        IsCrossedProductAlgebra τ c r a ∧
        ∀ (c' : G → G → Eˣ) (α : G → Eˣ),
          (∀ g h : G, (c' g h : E) =
            (α g : E) * τ g (α h : E) * (((α (g * h))⁻¹ : Eˣ) : E) * (c g h : E)) →
          ∀ (r' : Ring (G →₀ E)) (a' : @Algebra F (G →₀ E) _ r'.toSemiring),
            IsCrossedProductAlgebra τ c' r' a' →
            ∃ e : @AlgEquiv F (G →₀ E) (G →₀ E) _ r'.toSemiring r.toSemiring a' a,
              ∀ (g : G) (x : E),
                e (Finsupp.single g x) = Finsupp.single g (x * (α g : E)) := by
  sorry

end OMA.S_mo_428350
