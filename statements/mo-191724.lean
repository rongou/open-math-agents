import Mathlib

namespace OMA.S_mo_191724

/-- There exists an infinite-dimensional compact Hausdorff space `X` (containing a continuous
injective copy of `[0, 1]^n` for every `n`) together with a faithful unital algebra
representation `π : C(X, ℂ) →ₐ[ℂ] (H →L[ℂ] H)` on `H = ℓ²(ℕ, ℂ)` and an unbounded
symmetric diagonal operator `D` (with real eigenvalues `d k → ∞`) such that every `π f`
preserves the domain of `D` and has bounded commutator `[D, π f]` on the domain. -/
theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X),
      (∀ n : ℕ, ∃ e : (Fin n → Set.Icc (0 : ℝ) 1) → X, Continuous e ∧ Function.Injective e) ∧
      ∃ (π : C(X, ℂ) →ₐ[ℂ] (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2))
        (d : ℕ → ℝ),
        Function.Injective π ∧
        Filter.Tendsto (fun k => |d k|) Filter.atTop Filter.atTop ∧
        (∀ (f : C(X, ℂ)) (ψ φ : lp (fun _ : ℕ => ℂ) 2),
          (∀ k, φ k = (d k : ℂ) * ψ k) →
          ∃ η : lp (fun _ : ℕ => ℂ) 2,
            (∀ k, η k = (d k : ℂ) * (π f ψ) k) ∧ η = π f φ) := by
  sorry

end OMA.S_mo_191724
