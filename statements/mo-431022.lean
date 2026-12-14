import Mathlib

/-!
# A periodic semigroup of complex matrices closed under conjugate transpose is an inverse semigroup

Source: https://mathoverflow.net/questions/431022

The question recalls that every periodic sub-`⋆`-semigroup of `(M_n(ℂ), ·, *)` is an inverse
`⋆`-semigroup, and asks for a reference for this result. Here `*` is the conjugate transpose,
periodic means every element `a` has some `m ≥ 1` with `a ^ (2 * m) = a ^ m`, and an inverse
`⋆`-semigroup is one satisfying `x x* x = x` and `x x* y y* = y y* x x*`. We state exactly that:
if a set `S` of complex `n × n` matrices is closed under products and conjugate transposes and
is periodic, then both equations hold for all `x` and `y` in `S`.
-/

namespace OMA.S_mo_431022

theorem main : ∀ (n : ℕ) (S : Set (Matrix (Fin n) (Fin n) ℂ)),
    (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
    (∀ a ∈ S, a.conjTranspose ∈ S) →
    (∀ a ∈ S, ∃ m : ℕ, 1 ≤ m ∧ a ^ (2 * m) = a ^ m) →
    ∀ x ∈ S, ∀ y ∈ S,
      x * x.conjTranspose * x = x ∧
      x * x.conjTranspose * (y * y.conjTranspose) = y * y.conjTranspose * (x * x.conjTranspose) := by
  sorry

end OMA.S_mo_431022
