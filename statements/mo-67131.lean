import Mathlib

/-! # Dimension of Lie group embedding
https://mathoverflow.net/questions/67131

For the finite (discrete compact Lie) groups `(S₃)^r`, the dimension `m²` of any unitary ambient group is at least `r`.
-/
namespace OMA.S_mo_67131

theorem main : ∀ (r m : ℕ) (f : (Fin r → Equiv.Perm (Fin 3)) →* Matrix.unitaryGroup (Fin m) ℂ), Function.Injective f → r ≤ m * m := by sorry
end OMA.S_mo_67131
