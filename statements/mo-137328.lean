import Mathlib

/-!
# Central extensions of special linear groups by linear groups

Source: https://mathoverflow.net/questions/137328
Credit: @markbentzjr

The question asks whether the following conditions force a central extension to be trivial:
`F` is an algebraically closed field of characteristic zero, `G` is a connected simply
connected simple algebraic group over `F` (for instance `SL(n, F)`), `V` is a
finite-dimensional `F`-vector space, `H ≤ GL(V)` is a linear group which equals its own
derived group, and `π : H → G` is an epimorphism of abstract groups whose kernel lies in
the center of `H`. Do these conditions imply that `π` has trivial kernel?

## Conventions

* The question is formalized for the special linear group `G = SL(n, F)`, the explicit
  instance named in the post; the general case over arbitrary simply connected simple
  algebraic groups is not expressible in current Mathlib.
* The rank of `SL(n)` is `n - 1`. The post hedges "maybe of rank `≠ 1, 2` to be on the safe
  side"; excluding ranks `1` and `2` means `n ∉ {2, 3}`, and the nondegenerate range is
  `4 ≤ n`, which is the hypothesis used here.
* `π` is a bare group homomorphism (an epimorphism "of abstract groups"), with no
  algebraicity or continuity requirement.
* "Whose kernel lies in the center of `H`" is `π.ker ≤ Subgroup.center ↥H`.
* "`H` is equal to its derived group" (the condition added in the post's edit) is
  `⁅H, H⁆ = H`, the commutator of the subgroup with itself inside `GL(V)`.
* The conclusion "trivial kernel" is `π.ker = ⊥`, equivalent to injectivity of `π`.
-/

namespace OMA.S_mo_137328

/-- For every algebraically closed field `F` of characteristic zero, every `4 ≤ n`,
every finite-dimensional `F`-vector space `V`, and every perfect linear group
`H ≤ GL(V)` with a surjective homomorphism `π : H →* SL(n, F)` whose kernel is central
in `H`, the kernel of `π` is trivial. -/
def CentralExtensionsOfSLnAreTrivial : Prop :=
  ∀ (F : Type*) [Field F] [IsAlgClosed F] [CharZero F]
    (n : ℕ), 4 ≤ n →
    ∀ (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V]
    (H : Subgroup (LinearMap.GeneralLinearGroup F V)), ⁅H, H⁆ = H →
    ∀ (π : ↥H →* Matrix.SpecialLinearGroup (Fin n) F),
    Function.Surjective π → π.ker ≤ Subgroup.center ↥H →
    π.ker = ⊥

/-- Are these conditions enough to imply that `π` has trivial kernel? -/
theorem main : CentralExtensionsOfSLnAreTrivial := by
  sorry

end OMA.S_mo_137328
