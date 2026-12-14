import OMAStatements.S_mo_454455
import Mathlib
open OMA.S_mo_454455
theorem OMA.solution : type_of% @OMA.S_mo_454455.main := by
  classical
  intro H E A hA
  constructor
  · intro sub
    by_contra hinf
    have hi : Set.Infinite (E.std ⁻¹' A) := by
      intro hf
      apply hinf
      apply (hf.image E.std).subset
      intro y hy
      obtain ⟨x,rfl⟩ := sub hy
      exact ⟨x,hy,rfl⟩
    let u := hi.natEmbedding
    let T (n : ℕ) : Set ℝ := {x | ∃ j ≥ n, (u j : ℝ) = x}
    obtain ⟨y,hy⟩ := E.saturation (fun n => A ∩ E.star (T n))
      (fun n => E.interInternal _ _ hA (E.starInternal _)) (by
        intro k
        refine ⟨E.std (u k), fun n hn => ⟨(u k).property, (E.transferMem _ _).2 ⟨k,hn,rfl⟩⟩⟩)
    obtain ⟨x,rfl⟩ := sub (hy 0).1
    obtain ⟨i,_,hi'⟩ := (E.transferMem _ _).1 (hy 0).2
    obtain ⟨j,hj,hj'⟩ := (E.transferMem _ _).1 (hy (i+1)).2
    have eq : i = j := u.injective (Subtype.ext (hi'.trans hj'.symm))
    omega
  · intro p hp
    obtain ⟨y,hy⟩ := E.saturation (fun n => A ∩ E.star (punctured p n))
      (fun n => E.interInternal _ _ hA (E.starInternal _)) (by
        intro k
        obtain ⟨x,hx,ha⟩ := hp k
        refine ⟨E.std x, fun n hn => ⟨ha,(E.transferMem _ _).2 ⟨hx.1,hx.2.trans_le ?_⟩⟩⟩
        apply one_div_le_one_div_of_le (by positivity)
        gcongr)
    refine ⟨y,(hy 0).1,?_,fun n => (hy n).2⟩
    rintro rfl
    exact ((E.transferMem _ _).1 (hy 0).2).1 rfl
