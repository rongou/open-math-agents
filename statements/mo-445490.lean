import Mathlib

/-!
# MathOverflow 445490: Transforming a Fuchsian equation with four finite singularities to the Heun equation

Source: https://mathoverflow.net/questions/445490
Credit: @YevhenDiachenko0

The asker writes the Fuchsian equation displayed in the post (singular points `α, β, γ, δ`,
`p(z) = (z-α)(z-β)(z-γ)(z-δ)`, exponents with `a₁+a₂+b₁+b₂+c₁+c₂+d₁+d₂ = 2`), applies the Moebius map
`t = (z-α)/(β-α) · (β-δ)/(z-δ)` and the substitution
`w = ((z-α)/(z-δ))^a₁ ((z-β)/(z-δ))^b₁ ((z-γ)/(z-δ))^c₁ y(t)`, obtains the solution
`w = (that prefactor) · Hℓ(A, q; a₁+b₁+c₁+d₁, a₁+b₁+c₁+d₂, 1+a₁-a₂, 1+b₁-b₂; t)` with
`A = (γ-α)/(β-α) · (β-δ)/(γ-δ)` and the displayed accessory parameter `q`, and asks whether it really
looks like this (whether the substitutions and this `q` are right). We formalize "yes": whenever `y`
is holomorphic on an open set `U` and solves Heun's equation there (DLMF 31.2.1:
`y'' + (γ/t + δ/(t-1) + ε/(t-A)) y' + (αβ t - q)/(t(t-1)(t-A)) y = 0` with `ε = α+β-γ-δ+1`,
the equation of `Hℓ`), the function `w` solves the asker's Fuchsian equation at every `z` with
`t(z) ∈ U`. Powers are principal complex powers, so we require the three ratios to lie in
`Complex.slitPlane`, where they are holomorphic. The singular points are distinct complex numbers,
`p'(α)` is `deriv p α`, and `q` is copied verbatim from the post.
-/

namespace OMA.S_mo_445490

/-- The polynomial `p(z) = (z-α)(z-β)(z-γ)(z-δ)` of the post. -/
def pPoly (α β γ δ : ℂ) (z : ℂ) : ℂ := (z - α) * (z - β) * (z - γ) * (z - δ)

/-- Left side of the asker's Fuchsian equation, evaluated at `z`, for a function `w`. -/
noncomputable def fuchsOp (α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv w) z
    + ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)
        + (1 - d₁ - d₂) / (z - δ)) * deriv w z
    + (a₁ * a₂ * deriv (pPoly α β γ δ) α / (z - α) + b₁ * b₂ * deriv (pPoly α β γ δ) β / (z - β)
        + c₁ * c₂ * deriv (pPoly α β γ δ) γ / (z - γ) + d₁ * d₂ * deriv (pPoly α β γ δ) δ / (z - δ))
      * w z / pPoly α β γ δ z

/-- Left side of Heun's equation (DLMF 31.2.1) with parameters `A, q, α, β, γ, δ` and
`ε = α + β - γ - δ + 1`, evaluated at `t`. -/
noncomputable def heunOp (A q α β γ δ : ℂ) (y : ℂ → ℂ) (t : ℂ) : ℂ :=
  deriv (deriv y) t + (γ / t + δ / (t - 1) + (α + β - γ - δ + 1) / (t - A)) * deriv y t
    + (α * β * t - q) / (t * (t - 1) * (t - A)) * y t

/-- The accessory parameter `q` exactly as displayed in the post. -/
noncomputable def qPost (α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℂ) : ℂ :=
  -(a₁ + b₁) * (a₂ + b₂ - 1) * (β - δ) ^ 2 / ((α - β) * (γ - δ))
    + (a₁ * a₂ * (γ - α) + (β - δ) * (-a₁ * a₂ - a₁ * b₂ + a₁ - a₂ * b₁ + b₁)) / (γ - δ)
    + (β - δ) * (a₁ * a₂ + a₁ * b₂ - a₁ + a₂ * b₁ + b₁ * b₂ - b₁ + c₁ * c₂ - d₁ * d₂) / (α - β)
    - a₁ * a₂ - a₁ * c₂ + a₁ - a₂ * c₁ - c₁ * c₂ * (γ - δ) / (α - β) + c₁

theorem main : ∀ (α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℂ),
    α ≠ β → α ≠ γ → α ≠ δ → β ≠ γ → β ≠ δ → γ ≠ δ →
    a₁ + a₂ + b₁ + b₂ + c₁ + c₂ + d₁ + d₂ = 2 →
    ∀ (y : ℂ → ℂ) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ y U →
    (∀ t ∈ U, heunOp ((γ - α) / (β - α) * (β - δ) / (γ - δ))
      (qPost α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)
      (a₁ + b₁ + c₁ + d₁) (a₁ + b₁ + c₁ + d₂) (1 + a₁ - a₂) (1 + b₁ - b₂) y t = 0) →
    ∀ z : ℂ, (z - α) / (z - δ) ∈ Complex.slitPlane → (z - β) / (z - δ) ∈ Complex.slitPlane →
      (z - γ) / (z - δ) ∈ Complex.slitPlane → (z - α) / (β - α) * (β - δ) / (z - δ) ∈ U →
      fuchsOp α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
        (fun x => ((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁ * ((x - γ) / (x - δ)) ^ c₁
          * y ((x - α) / (β - α) * (β - δ) / (x - δ))) z = 0 := by
  sorry

end OMA.S_mo_445490
