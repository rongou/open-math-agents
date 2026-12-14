import OMAStatements.S_oeis_a068722
import Mathlib

namespace OMA.S_oeis_a068722

abbrev HT := Fin 3 → Fin 2 → Fin (2 * 1 + 1)
abbrev VT := Fin 2 → Fin 3 → Fin (2 * 1 + 1)

def z0 : HT × VT := (fun _ _ => 1, fun _ _ => 1)
def tl : HT × VT :=
  (fun i j => if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 0 then 0 else 1,
   fun i j => if i = 0 ∧ j = 1 then 2 else if i = 0 ∧ j = 0 then 0 else 1)
def tr : HT × VT :=
  (fun i j => if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 1 then 0 else 1,
   fun i j => if i = 0 ∧ j = 2 then 2 else if i = 0 ∧ j = 1 then 0 else 1)
def bl : HT × VT :=
  (fun i j => if i = 1 ∧ j = 0 then 2 else if i = 2 ∧ j = 0 then 0 else 1,
   fun i j => if i = 1 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then 0 else 1)

instance : DecidablePred (fun p : HT × VT => IsFlow 1 p.1 p.2) :=
  fun p => by unfold IsFlow; infer_instance

lemma f0 : IsFlow 1 z0.1 z0.2 := by unfold IsFlow z0; decide +kernel
lemma f1 : IsFlow 1 tl.1 tl.2 := by unfold IsFlow tl; decide +kernel
lemma f2 : IsFlow 1 tr.1 tr.2 := by unfold IsFlow tr; decide +kernel
lemma f3 : IsFlow 1 bl.1 bl.2 := by unfold IsFlow bl; decide +kernel

lemma four_le : 4 ≤ a 1 := by
  let g : Fin 4 → {p : HT × VT // IsFlow 1 p.1 p.2} :=
    ![⟨z0, f0⟩, ⟨tl, f1⟩, ⟨tr, f2⟩, ⟨bl, f3⟩]
  have hg : Function.Injective g := by decide +kernel
  have := Nat.card_le_card_of_injective g hg
  simpa [a] using this

end OMA.S_oeis_a068722

open OMA.S_oeis_a068722

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068722.main) := by
  intro h
  obtain ⟨h1, h2⟩ := h 1
  have := four_le
  have h3 := h2 3 (by omega) (by omega)
  revert h3
  have : A255437 3 = 3 := by decide +kernel
  simp [this]

