import Mathlib

/-!
# Existence of Gorenstein Projective Precovers over Arbitrary Rings

Problem: `arxiv-2403.10727`
Reference: https://arxiv.org/abs/2403.10727

Open question: Does every left `R`-module over an arbitrary associative unital ring `R`
admit a Gorenstein projective precover?
-/

namespace OMA.S_arxiv_2403_10727

/-- A complete projective resolution over a ring `R` is a `ℤ`-indexed exact sequence of
projective left `R`-modules that remains exact after applying `Hom_R(-, Q)` for every
projective left `R`-module `Q`. -/
structure CompleteProjectiveResolution (R : Type) [Ring R] where
  P : ℤ → Type
  [addCommGroup : ∀ n, AddCommGroup (P n)]
  [module : ∀ n, Module R (P n)]
  [projective : ∀ n, Module.Projective R (P n)]
  d : ∀ n : ℤ, P (n + 1) →ₗ[R] P n
  exact : ∀ n : ℤ, LinearMap.ker (d n) = LinearMap.range (d (n + 1))
  hom_exact :
    ∀ (Q : Type) [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
      (n : ℤ) (f : P (n + 1) →ₗ[R] Q),
      f.comp (d (n + 1)) = 0 → ∃ g : P n →ₗ[R] Q, g.comp (d n) = f

/-- A left `R`-module `G` is Gorenstein projective if it is isomorphic to the kernel of `d 0`
in some complete projective resolution over `R`. -/
def IsGorensteinProjective (R : Type) [Ring R] (G : Type) [AddCommGroup G] [Module R G] : Prop :=
  ∃ C : CompleteProjectiveResolution R,
    letI := C.addCommGroup
    letI := C.module
    Nonempty (G ≃ₗ[R] LinearMap.ker (C.d 0))

/-- A left `R`-module `M` admits a Gorenstein projective precover if there is a Gorenstein
projective left `R`-module `G` and an `R`-linear map `φ : G →ₗ[R] M` through which every
`R`-linear map from any Gorenstein projective left `R`-module `G'` into `M` factors. -/
def HasGorensteinProjectivePrecover (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] :
    Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Module R G) (_ : IsGorensteinProjective R G)
    (φ : G →ₗ[R] M),
    ∀ (G' : Type) [AddCommGroup G'] [Module R G'],
      IsGorensteinProjective R G' →
      ∀ f : G' →ₗ[R] M, ∃ h : G' →ₗ[R] G, φ.comp h = f

theorem main :
    ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M],
      HasGorensteinProjectivePrecover R M := by
  sorry

end OMA.S_arxiv_2403_10727
