import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Orthogonal decomposition of the permutation representation on ℓ²(H ⊔ ℕ)

Source: https://mathoverflow.net/questions/398376 (comments on the question by Diego Martínez and
Caleb Eckhardt).
Conventions: For a discrete group `H`, `ℓ²(H ⊔ ℕ)` is `lp (fun _ : H ⊕ ℕ => ℂ) 2`. The permutation
representation `π : H → (ℓ²(H ⊔ ℕ) →ₗᵢ[ℂ] ℓ²(H ⊔ ℕ))` acts by `(π_h f)(Sum.inl x) = f(Sum.inl (h⁻¹ * x))`
and `(π_h f)(Sum.inr n) = f(Sum.inr n)` (so `π_h δ_x = δ_{hx}` for `x ∈ H` and `π_h δ_n = δ_n` for
`n ∈ ℕ`). This formalizes that `π` is a multiplicative unitary (isometric) representation that
splits `ℓ²(H ⊔ ℕ)` as the orthogonal direct sum of the `π`-invariant subspace supported on `H`
(the left regular representation) and the subspace supported on `ℕ` (where `π` acts trivially).
Credit: @yhay81

Not stated here: quasi-diagonality of the reduced groupoid C*-algebra `C_r^*(G)` for non-amenable
`H`, and weak containment of the left regular representation in the trivial representation.
-/

namespace OMA.S_mo_398376

/-- The permutation representation of `H` on `ℓ²(H ⊔ ℕ)` acting by left multiplication on `H` and
trivially on `ℕ` is a multiplicative family of linear isometries whose action decomposes `ℓ²(H ⊔ ℕ)`
into two orthogonal invariant subspaces (supported on `H` and on `ℕ`, with trivial action on `ℕ`). -/
theorem main :
    ∀ (H : Type) [Group H],
      ∃ π : H → (lp (fun _ : H ⊕ ℕ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : H ⊕ ℕ => ℂ) 2),
        (∀ (h : H) (f : lp (fun _ : H ⊕ ℕ => ℂ) 2) (x : H),
          π h f (Sum.inl x) = f (Sum.inl (h⁻¹ * x))) ∧
        (∀ (h : H) (f : lp (fun _ : H ⊕ ℕ => ℂ) 2) (n : ℕ),
          π h f (Sum.inr n) = f (Sum.inr n)) ∧
        (∀ f : lp (fun _ : H ⊕ ℕ => ℂ) 2, π 1 f = f) ∧
        (∀ (g h : H) (f : lp (fun _ : H ⊕ ℕ => ℂ) 2), π (g * h) f = π g (π h f)) ∧
        (∃ (VH VN : Submodule ℂ (lp (fun _ : H ⊕ ℕ => ℂ) 2)),
          (∀ f ∈ VH, ∀ g ∈ VN, inner ℂ f g = 0) ∧
          (∀ h : H, (∀ f ∈ VH, π h f ∈ VH) ∧ (∀ g ∈ VN, π h g = g)) ∧
          (∀ f : lp (fun _ : H ⊕ ℕ => ℂ) 2, ∃ fH ∈ VH, ∃ fN ∈ VN, f = fH + fN)) := by
  sorry

end OMA.S_mo_398376
