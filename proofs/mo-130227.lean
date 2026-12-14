import OMAStatements.S_mo_130227
import Mathlib

/-! Proof. A counterexample in dimension `d = 3` with `p = 0`. Let `X` be the 13-point set
below: it contains exactly one point of each pair `{v, -v}` (`v ≠ 0`) and not `0`, but it
contains no affine plane `{x | a ⬝ x = b}` (`a ≠ 0`). All three facts are finite checks. -/

namespace OMA.P130227

/-- The counterexample set. -/
def Xs : Finset (Fin 3 → ZMod 3) :=
  {![1, 2, 1], ![2, 1, 1], ![1, 0, 1], ![1, 1, 0], ![0, 1, 0], ![1, 2, 0], ![1, 1, 2],
    ![1, 0, 0], ![0, 1, 2], ![1, 0, 2], ![0, 0, 1], ![1, 1, 1], ![0, 1, 1]}

lemma not_zero : 0 ∉ Xs := by decide

lemma pairs : ∀ v, v ≠ 0 → ((0 + v) ∈ Xs ↔ (0 - v) ∉ Xs) := by decide

lemma no_plane : ∀ a : Fin 3 → ZMod 3, a ≠ 0 → ∀ b, ∃ x, (∑ i, a i * x i) = b ∧ x ∉ Xs := by decide

end OMA.P130227

open OMA.P130227 in
theorem OMA.solution : type_of% @OMA.S_mo_130227.main := by
  intro h
  obtain ⟨a, b, ha, hab⟩ := h 3 (by norm_num) 0 Xs
    (by exact_mod_cast not_zero) (fun v hv => by exact_mod_cast pairs v hv)
  obtain ⟨x, hx, hxX⟩ := no_plane a ha b
  exact hxX (by exact_mod_cast hab x hx)

