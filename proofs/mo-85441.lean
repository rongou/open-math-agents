import OMAStatements.S_mo_85441
import Mathlib

/-! Define `v t x` by the second clause, which also gives uniqueness. Joint smoothness makes each
trajectory `s ↦ φ s a` differentiable, and `v t (φ t a)` is its derivative at `t` because
`(φ t).symm (φ t a) = a`. The remaining clauses follow by the chain rule with the differentiable
maps `(φ t).symm` and `ψ`. -/

theorem OMA.solution : type_of% @OMA.S_mo_85441.main := by
  intro E _ _ φ hφ hsymm _
  have hdiff : ∀ a t, DifferentiableAt ℝ (fun s => φ s a) t := by
    intro a t
    have h1 : Differentiable ℝ (fun p : ℝ × E => φ p.1 p.2) := hφ.differentiable (by simp)
    have h2 : DifferentiableAt ℝ (fun s : ℝ => (s, a)) t :=
      (differentiableAt_id.prodMk (differentiableAt_const a))
    exact (h1 _).comp t h2
  set v : ℝ → E → E := fun t x => deriv (fun s => φ s ((φ t).symm x)) t with hv
  have hva : ∀ t a, v t (φ t a) = deriv (fun s => φ s a) t := by
    intro t a
    simp only [hv, Equiv.symm_apply_apply]
  have h1 : ∀ t a, HasDerivAt (fun s => φ s a) (v t (φ t a)) t := by
    intro t a
    rw [hva]
    exact (hdiff a t).hasDerivAt
  refine ⟨v, ⟨h1, fun t x => rfl, fun t x => (hdiff _ t).hasDerivAt, ?_, ?_, ?_⟩, ?_⟩
  · intro t a
    have hs : DifferentiableAt ℝ (φ t).symm (φ t a) :=
      (hsymm t).differentiable (by simp) _
    exact hs.hasFDerivAt.comp_hasDerivAt t (h1 t a)
  · intro ψ t x
    exact h1 t (ψ x)
  · intro ψ hψ t x
    exact (hψ _).hasFDerivAt.comp_hasDerivAt t (h1 t x)
  · rintro w ⟨_, hw2, _⟩
    funext t x
    exact hw2 t x
