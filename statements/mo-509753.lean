import Mathlib

/-!
# Cyclic character multiplicities of tangent Chern numbers

Source: https://mathoverflow.net/questions/509753

Buchstaber and Veselov, https://arxiv.org/abs/2601.06814, Eq. (24), identify
the tangent Chern polynomial of complex projective n-space with the
coefficient of x^n in (1 + t₁ x + ⋯ + tₙ xⁿ)^(n+1). Homogenizing by a
variable t₀ for the constant term makes its multigraded coefficients exactly
the coefficients of (t₀ + ⋯ + tₙ)^(n+1) of weighted degree n. The exponent of
t₀ in each such coefficient is determined by the positive-index exponents
and the ordinary degree n+1.

On the weight space of the complex tensor power with those exponents, the
cyclic group of order n+1 acts by rotating tensor factors. The coefficient
for every profile of weighted degree n is n+1 times the multiplicity of
each cyclic character. Thus every character carries the same graded
multiplicities, given by the refined Narayana coefficients.
-/

namespace OMA.S_mo_509753

/-- The cyclic position set of the tensor factors. -/
abbrev Position (n : ℕ) := ZMod (n + 1)

/-- The exponent profile of a tensor basis word. -/
noncomputable def content (n : ℕ) (w : Position n → Fin (n + 1)) :
    Fin (n + 1) →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

/-- Tensor basis words in the prescribed weight. -/
abbrev Word (n : ℕ) (c : Fin (n + 1) →₀ ℕ) := {w // content n w = c}

/-- The shift of the cyclically indexed tensor factors. -/
noncomputable def rotate (n : ℕ) (c : Fin (n + 1) →₀ ℕ) (k : Position n)
    (w : Word n c) : Word n c :=
  ⟨fun i => w.val (i + k), by
    change (∑ i, Finsupp.single (w.val (i + k)) 1) = c
    exact (Equiv.sum_comp (Equiv.addRight k) (fun i => Finsupp.single (w.val i) 1)).trans
      w.property⟩

/-- The chosen character evaluated on an additive cyclic position. -/
def characterValue {n : ℕ} (χ : Multiplicative (Position n) →* ℂˣ)
    (k : Position n) : ℂ :=
  χ (Multiplicative.ofAdd k)

/-- The simultaneous character eigenspace in the cyclic permutation representation. -/
noncomputable def characterSpace (n : ℕ) (c : Fin (n + 1) →₀ ℕ)
    (χ : Multiplicative (Position n) →* ℂˣ) : Submodule ℂ (Word n c → ℂ) where
  carrier := {f | ∀ k w, f (rotate n c k w) = characterValue χ k * f w}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg k w
    change f (rotate n c k w) + g (rotate n c k w) =
      characterValue χ k * (f w + g w)
    rw [hf k w, hg k w, mul_add]
  smul_mem' := by
    intro a f hf k w
    change a * f (rotate n c k w) = characterValue χ k * (a * f w)
    rw [hf k w, mul_left_comm a]

/-- A coefficient of the homogeneous lift of the tangent Chern polynomial. -/
noncomputable def chernCoefficient (n : ℕ) (c : Fin (n + 1) →₀ ℕ) : ℕ :=
  MvPolynomial.coeff c ((∑ j : Fin (n + 1), MvPolynomial.X j) ^ (n + 1))

theorem main :
    ∀ (n : ℕ) (c : Fin (n + 1) →₀ ℕ),
      (∑ j : Fin (n + 1), j.val * c j) = n →
      ∀ χ : Multiplicative (Position n) →* ℂˣ,
        chernCoefficient n c = (n + 1) * Module.finrank ℂ (characterSpace n c χ) := by
  sorry

end OMA.S_mo_509753
