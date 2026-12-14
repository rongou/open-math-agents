import Mathlib

/-!
# Variety over `𝔽_p` that does not embed into flat scheme over `ℤ/p²ℤ`

Source: https://mathoverflow.net/questions/368100
Listed on the desk as https://lefttosolve.com/p/mo-368100

Source text (the question, verbatim): "Let `X → Spec 𝔽_p` be a smooth proper morphism. Is there a
closed immersion `X → Y` where `Y` is flat of finite type over `ℤ/p²ℤ`?" The source adds: "As
mentioned in the comments if `X` is projective the problem is solved immediately. So a
counterexample would have `dim(X) ≥ 3`."

Claim, in our words: for every prime `p`, every smooth proper scheme `X` over `𝔽_p` (not required to be
projective, connected, integral or of any particular dimension) admits a closed immersion
`X → Y` into a scheme `Y` that is flat and of finite type over `ℤ/p²ℤ`.

What is stated. `main` is the universal reading of the source question: for all primes `p`, all
`X` with a smooth proper morphism `f : X → Spec 𝔽_p`, there exist a scheme `Y` with a flat,
locally of finite type, quasi-compact morphism `g : Y → Spec (ℤ/p²ℤ)`, and a closed immersion
`i : X → Y`. Nothing else is assumed. The projective case is not excluded (it is part of the
universal claim); the dimension remark in the source is commentary and is not part of the statement.

Conventions.
- `Spec (.of (ZMod p))` is `Spec 𝔽_p`, `Spec (.of (ZMod (p ^ 2)))` is `Spec (ℤ/p²ℤ)`.
- "Smooth" and "proper" are Mathlib's `AlgebraicGeometry.Smooth` and `AlgebraicGeometry.IsProper`
  for morphisms (proper = separated, universally closed, locally of finite type).
- "Flat of finite type over `ℤ/p²ℤ`" is `Flat g`, `LocallyOfFiniteType g` and `QuasiCompact g`
  (Mathlib's finite type = locally of finite type + quasi-compact).
- "Closed immersion `X → Y`" is `AlgebraicGeometry.IsClosedImmersion i` for a morphism of schemes.
  No compatibility `i ≫ g = f ≫ (Spec 𝔽_p → Spec ℤ/p²ℤ)` is written, because it holds
  automatically: `Spec (ℤ/p²ℤ) → Spec ℤ` is a closed immersion, hence a monomorphism into the
  terminal scheme, so any two morphisms `X → Spec (ℤ/p²ℤ)` are equal (ring maps out of `ℤ/p²ℤ`
  are unique). So `i` is automatically a morphism of `ℤ/p²ℤ`-schemes, as the source intends.
- Schemes are taken in universe `0`.
-/

namespace OMA.S_mo_368100

open AlgebraicGeometry

/-- For every prime `p`, every smooth proper scheme `X` over `𝔽_p` admits a closed immersion into a
scheme `Y` that is flat and of finite type over `ℤ/p²ℤ`. -/
theorem main :
    ∀ p : ℕ, p.Prime →
      ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of (ZMod p))),
        AlgebraicGeometry.Smooth f → AlgebraicGeometry.IsProper f →
          ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (ZMod (p ^ 2)))) (i : X ⟶ Y),
            AlgebraicGeometry.Flat g ∧ AlgebraicGeometry.LocallyOfFiniteType g ∧
              AlgebraicGeometry.QuasiCompact g ∧ AlgebraicGeometry.IsClosedImmersion i := by
  sorry

end OMA.S_mo_368100
