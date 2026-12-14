import OMAStatements.S_mo_201008
open OMA.S_mo_201008 Multiplicative
abbrev T := Multiplicative (ZMod 2)
def f {n : ℕ} (_ : Fin n) : T := ofAdd 1
theorem valw {n} (w : Word n) : toAdd (FreeGroup.lift f (word w)) = (w.length : ZMod 2) := by
  induction w with
  | nil => simp [word]
  | cons a w ih =>
    obtain ⟨s,b⟩ := a
    cases b <;> simp [word, f, ih, add_comm, show (-1 : ZMod 2) = 1 by decide] at *
theorem OMA.solution : type_of% @OMA.S_mo_201008.main := by
  intro n R
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    have hr : ∀ r ∈ rels R, (FreeGroup.lift f) r = 1 := by
      rintro r ⟨w,hw,rfl⟩
      change toAdd (FreeGroup.lift f (word w)) = 0
      rw [valw, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero (h w hw)
    let F := PresentedGroup.toGroup hr
    refine ⟨fun g => toAdd (F g), ?_⟩
    intro g s
    simp [F, f]
  · rintro ⟨c,h⟩
    let M := PresentedGroup.mk (rels R)
    have step (g : PresentedGroup (rels R)) (s : Fin n) : c (g * PresentedGroup.of s) = c g + 1 :=
      (show ∀ a b : ZMod 2, a ≠ b → a = b+1 by decide) _ _ (h g s)
    have walk (w : Word n) (g : PresentedGroup (rels R)) : c (g * M (word w)) = c g + w.length := by
      induction w generalizing g with
      | nil => simp [word]
      | cons a w ih =>
        obtain ⟨s,b⟩ := a
        cases b <;> simp only [word, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, ← mul_assoc, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
        · change c (g * (PresentedGroup.of s)⁻¹) + _ = _
          have hh := step (g * (PresentedGroup.of s)⁻¹) s
          simp at hh
          rw [(show ∀ a b : ZMod 2, a = b+1 → b = a+1 by decide) _ _ hh]; ring
        · change c (g * PresentedGroup.of s) + _ = _
          rw [step]; ring
    intro w hw
    have hh := walk w 1
    have he : M (word w) = 1 := PresentedGroup.one_of_mem ⟨w,hw,rfl⟩
    simp [he] at hh
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp hh)

