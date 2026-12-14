import OMAStatements.S_mo_204434
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_204434.main := by
  classical
  intro A B _ _ hA _ e F _ _ f b
  obtain ⟨e⟩ := e
  obtain ⟨s, hs⟩ := hA.out
  let ev (g : A →* F) : (↥s → F) := fun x => g x
  have hev : Function.Injective ev := by
    intro g h eq
    apply MonoidHom.ext
    intro a
    have ha : a ∈ Subgroup.closure (↑s : Set A) := by rw [hs]; trivial
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact congrFun eq ⟨x,hx⟩
    | one => simp
    | mul x y _ _ hx hy => simp_all
    | inv x _ hx => simp_all
  letI : Finite (A →* F) := Finite.of_injective ev hev
  let i (g : A →* F) := (g.comp (MonoidHom.fst A B)).comp e.toMonoidHom
  have hi : Function.Injective i := by
    intro g h eq
    ext a
    have hh := DFunLike.congr_fun eq (e.symm (a,1))
    simpa [i] using hh
  obtain ⟨g,hg⟩ := (Finite.surjective_of_injective hi) ((f.comp (MonoidHom.snd A B)).comp e.toMonoidHom)
  have hh := DFunLike.congr_fun hg (e.symm (1,b))
  simpa [i] using hh.symm
