import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Congruence subgroup Γ₀(p) of GL₃(ℤ)

Source: https://mathoverflow.net/questions/483813 (question body:
"Let Γ₀(p) = {g ∈ GL₃(ℤ) : g ≡ [[*, *, *], [*, *, *], [0, 0, *]] mod p}").

For any integer `p : ℤ` (in particular a prime), we prove that the congruence
set `{g : Matrix.GeneralLinearGroup (Fin 3) ℤ | p ∣ g.1 2 0 ∧ p ∣ g.1 2 1}`
is a subgroup of `Matrix.GeneralLinearGroup (Fin 3) ℤ`.

Credit: @yhay81

Not stated: `GL₃ × GL₂` Rankin-Selberg `L`-functions, Hecke-Maass forms, or
root numbers / local `ε`-factors.
-/

namespace OMA.S_mo_483813

/-- For any `p : ℤ`, the congruence set `Γ₀(p)` of matrices in `GL₃(ℤ)` whose
bottom row is congruent to `(0, 0, *)` modulo `p` forms a subgroup of `GL₃(ℤ)`. -/
theorem main :
    ∀ p : ℤ,
      ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℤ),
        ∀ g : Matrix.GeneralLinearGroup (Fin 3) ℤ,
          g ∈ H ↔ p ∣ g.1 2 0 ∧ p ∣ g.1 2 1 := by
  sorry

end OMA.S_mo_483813
