import OMAStatements.S_mo_408947
import Mathlib

/-!
The statement is false. On the chain `0 ≤ 1 ≤ 2` take for `E` the identities and `0 ≤ 1`, for `M`
the identities and `1 ≤ 2`, and `K a b = 1` when `a = 0 ≠ b`, `K a b = a` otherwise: this is a
functorial factorization system. Let `H` be equality together with the pair `(0, 2)`. Then
`H 0 2` and `H 2 2` hold, but `K 0 2 = 1` and `K 2 2 = 2` are not related by `H`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408947.main) := by
  intro h
  have h1 := h (Fin 3) (fun a b => a ≤ b) (fun x y => x = y ∨ (x = 0 ∧ y = 2))
    (fun a b => a = b ∨ (a = 0 ∧ b = 1)) (fun c d => c = d ∨ (c = 1 ∧ d = 2))
    (fun a b => if a = 0 ∧ b ≠ 0 then 1 else a)
    (by unfold OMA.S_mo_408947.CatRel; decide)
    (by unfold OMA.S_mo_408947.CatRel; decide)
    (by
      unfold OMA.S_mo_408947.FunOFS OMA.S_mo_408947.Orth
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide)
    0 2 2 2 (by decide) (by decide) (by decide) (by decide)
  exact absurd h1 (by decide)
