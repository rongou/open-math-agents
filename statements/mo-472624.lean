import Mathlib

/-!
# The ring of integer-valued polynomials is not a polynomial ring over `ℤ`

Source: https://mathoverflow.net/questions/472624 (The `K_1`-group of integer valued
polynomials). The question studies `R = Int(ℤ) = {f ∈ ℚ[x] : f(ℤ) ⊆ ℤ}`. The only comment asks:
since any element can be written as a finite `ℤ`-linear combination of binomial polynomials,
does `R` have a presentation as `ℤ[x]`? This file states that `Int(ℤ)` is isomorphic, as a
ring, to `ℤ[X]`; that is false (prove `OMA.disproof`): `x² - x ∈ 2 Int(ℤ)` while neither `x`
nor `x - 1` is in `2 Int(ℤ)`, whereas in `ℤ[X]` every `y` with `y² - y ∈ 2ℤ[X]` has `y` or
`y - 1` in `2ℤ[X]` (as `𝔽₂[X]` is a domain).

Conventions: `Int(ℤ)` is the subring `intValued` of `ℚ[X]` of polynomials taking integer
values at every integer; a presentation as `ℤ[x]` is read as a ring isomorphism with
`Polynomial ℤ`.

Credit: @yhay81

Not stated: the question's actual ask, the computation of `K₁(Int(ℤ))`.
-/

namespace OMA.S_mo_472624

open Polynomial

/-- `Int(ℤ) = {f ∈ ℚ[X] : f(ℤ) ⊆ ℤ}`. -/
def intValued : Subring ℚ[X] where
  carrier := {f | ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m}
  mul_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a * b, by simp [ha, hb]⟩
  one_mem' n := ⟨1, by simp⟩
  add_mem' {f g} hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' n := ⟨0, by simp⟩
  neg_mem' {f} hf n := by
    obtain ⟨a, ha⟩ := hf n
    exact ⟨-a, by simp [ha]⟩

theorem main : Nonempty (intValued ≃+* ℤ[X]) := by
  sorry

end OMA.S_mo_472624
