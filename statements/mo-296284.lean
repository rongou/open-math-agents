import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Structure of Derived Category of Sheaves on a curve (Hereditary Splitting)

Source: https://mathoverflow.net/questions/296284

The question asks when an object `A` in the bounded (or bounded-below) derived category
of an abelian category splits as the direct sum of its shifted cohomology objects
`A ≅ ⊕ Hⁱ(A)[-i]`. A fundamental sufficient condition (comment 2) is that the category is
hereditary (`Extⁱ = 0` for `i > 1`), as for coherent sheaves on a smooth curve or modules
over a PID. We formalize the hereditary splitting theorem for bounded-below cochain
complexes of finitely generated free modules over any PID `R`: every such complex `(C, d)`
admits a cochain quasi-isomorphism `φ : (C, d) → (H•(C), 0)` to its cohomology complex
with zero differentials, realizing the canonical identification on cohomology in every
degree.

Credit: @yhay81
-/

namespace OMA.S_mo_296284

/-- The `n`-th cohomology module of a bounded-below cochain complex `(C, d)`. -/
def cohom {R : Type} [CommRing R] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n : ℕ, C n →ₗ[R] C (n + 1)) : ℕ → Type
  | 0 => LinearMap.ker (d 0)
  | n + 1 =>
      LinearMap.ker (d (n + 1)) ⧸
        (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype

instance cohomAddCommGroup {R : Type} [CommRing R] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n : ℕ, C n →ₗ[R] C (n + 1)) (n : ℕ) : AddCommGroup (cohom d n) := by
  cases n with
  | zero => exact inferInstanceAs (AddCommGroup (LinearMap.ker (d 0)))
  | succ n => exact inferInstanceAs (AddCommGroup (_ ⧸ _))

instance cohomModule {R : Type} [CommRing R] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n : ℕ, C n →ₗ[R] C (n + 1)) (n : ℕ) : Module R (cohom d n) := by
  cases n with
  | zero => exact inferInstanceAs (Module R (LinearMap.ker (d 0)))
  | succ n => exact inferInstanceAs (Module R (_ ⧸ _))

/-- Over any principal ideal domain `R`, every bounded-below cochain complex `(C, d)` of
finitely generated free `R`-modules admits a cochain map `φ : (C, d) → (H•(C), 0)` to its
cohomology complex with zero differentials that induces the canonical identity isomorphism
on cohomology in every degree (hence is a quasi-isomorphism). -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
      [∀ n, Module.Free R (C n)] [∀ n, Module.Finite R (C n)]
      (d : ∀ n : ℕ, C n →ₗ[R] C (n + 1)),
      (∀ n x, d (n + 1) (d n x) = 0) →
      ∃ (φ : ∀ n : ℕ, C n →ₗ[R] cohom d n),
        (∀ n x, φ (n + 1) (d n x) = 0) ∧
        (∀ z : LinearMap.ker (d 0), φ 0 z.1 = z) ∧
        (∀ n (z : LinearMap.ker (d (n + 1))),
          φ (n + 1) z.1 = Submodule.Quotient.mk z) := by
  sorry

end OMA.S_mo_296284
