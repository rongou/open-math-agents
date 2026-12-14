import Mathlib

namespace OMA.S_mo_500484

/-- Smooth diffeomorphisms of ℝ^d. -/
structure Diff (d : ℕ) where
  toEquiv : (Fin d → ℝ) ≃ (Fin d → ℝ)
  contDiff_toFun : ContDiff ℝ (⊤ : WithTop ℕ∞) toEquiv
  contDiff_invFun : ContDiff ℝ (⊤ : WithTop ℕ∞) toEquiv.symm

/-- Identity diffeomorphism of ℝ^d. -/
def Diff.id (d : ℕ) : Diff d where
  toEquiv := Equiv.refl _
  contDiff_toFun := contDiff_id
  contDiff_invFun := contDiff_id

/-- Composition of diffeomorphisms of ℝ^d. -/
def Diff.comp {d : ℕ} (g f : Diff d) : Diff d where
  toEquiv := f.toEquiv.trans g.toEquiv
  contDiff_toFun := g.contDiff_toFun.comp f.contDiff_toFun
  contDiff_invFun := f.contDiff_invFun.comp g.contDiff_invFun

/-- The derivative at a point x ∈ ℝ^d gives an explicit functor from the action groupoid
    ℝ^d // Diff(ℝ^d) (which is weakly equivalent to BDiff(ℝ^d)) to BGL(d, ℝ):
    1. It assigns to each (f, x) an invertible linear map D(f, x) ∈ GL(d, ℝ).
    2. It preserves identities: D(id, x) = 1.
    3. It preserves composition (chain rule): D(g ∘ f, x) = D(g, f(x)) ∘ D(f, x).
    4. Every A ∈ GL(d, ℝ) embeds as a linear diffeomorphism fixing 0 with D(A, 0) = A.
    5. Alexander's trick: for any f fixing 0 and v ∈ ℝ^d, t⁻¹ • f(t • v) → D(f, 0)(v) as t → 0. -/
theorem main :
    ∀ (d : ℕ),
    ∃ (D : Diff d → (Fin d → ℝ) → ((Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))),
      (∀ x, D (Diff.id d) x = ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) ∧
      (∀ g f x, D (g.comp f) x = (D f x).trans (D g (f.toEquiv x))) ∧
      (∀ A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
        ∃ f : Diff d, f.toEquiv 0 = 0 ∧ D f 0 = A) ∧
      (∀ (f : Diff d) (v : Fin d → ℝ), f.toEquiv 0 = 0 →
        Filter.Tendsto (fun t : ℝ => t⁻¹ • f.toEquiv (t • v))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (D f 0 v))) := by
  sorry

end OMA.S_mo_500484
