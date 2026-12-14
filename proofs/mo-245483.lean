import OMAStatements.S_mo_245483
import Mathlib
open OMA.S_mo_245483
abbrev C := Multiplicative (ZMod 2)
def g : C := Multiplicative.ofAdd 1
noncomputable def f (a b : C) : A C := if a = 1 ∨ b = 1 then 0 else 1
lemma twice (x : A C) : x + x = 0 := by
  ext i
  change x.coeff i + x.coeff i = 0
  exact (by decide : ∀ y : ZMod 2, y + y = 0) _
lemma casesC (a : C) : a = 1 ∨ a = g := by revert a; decide
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245483.main) := by
  intro H
  have hg : g ≠ 1 := by decide
  have hgg : g*g = 1 := by decide
  have he : e (1 : C) = 1 := rfl
  obtain ⟨h,hn,hd⟩ := H C f (by simp [f]) (by
    intro a b c
    rcases casesC a with rfl | rfl <;> rcases casesC b with rfl | rfl <;> rcases casesC c with rfl | rfl <;> simp [f, hg, hgg, he, twice])
  have z := hd g g g g
  rw [hgg, (hn g g).1, (hn g g).2.1, (hn g g).2.2, mul_comm (e g)] at z
  simpa [f, hg, twice] using z

