import OMAStatements.S_mo_104523
import Mathlib

/-!
The claim fails for the central involution `σ = -id`, as noted in a comment on the question:
its invariant lattice is `0`, while its coinvariant lattice is all of `E_8`. An isomorphism
would send the zero vector both to `0` and to a nonzero basis vector.
-/

namespace OMA.P104523

open OMA.S_mo_104523

lemma mem_plus (x : Fin 8 → ℤ) (hx : x ∈ Lplus (AddEquiv.neg (Fin 8 → ℤ))) : x = 0 := by
  exact neg_eq_self.mp (sub_eq_zero.mp hx)

lemma mem_minus (x : Fin 8 → ℤ) : x ∈ Lminus (AddEquiv.neg (Fin 8 → ℤ)) := by
  show -x + x = 0
  simp

lemma isom (x y : Fin 8 → ℤ) :
    B (AddEquiv.neg (Fin 8 → ℤ) x) (AddEquiv.neg (Fin 8 → ℤ) y) = B x y := by
  simp [B, Matrix.mulVec_neg]

end OMA.P104523

open OMA.P104523 OMA.S_mo_104523 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104523.main) := by
  intro h
  obtain ⟨e, -⟩ := h (AddEquiv.neg (Fin 8 → ℤ)) (fun x => neg_neg x) isom
  set v : Lminus (AddEquiv.neg (Fin 8 → ℤ)) := ⟨Pi.single 0 1, mem_minus _⟩
  have h2 : e.symm v = 0 := Subtype.ext (mem_plus _ (e.symm v).2)
  have h3 : v = 0 := by rw [← e.apply_symm_apply v, h2, map_zero]
  have h4 := congrFun (congrArg Subtype.val h3) 0
  simp [v] at h4

