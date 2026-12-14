import OMAStatements.S_mo_472581
import Mathlib
open OMA.S_mo_472581
theorem OMA.solution : type_of% @OMA.S_mo_472581.main := by
  intro n k hn hk G hG E hE Q hQ hd ⟨s, hs, hsec⟩ f hf hi
  refine ⟨f ∘ s, (hE f hf).comp hs, fun x => by_contra fun h => ?_⟩
  let y := s fun i => Q i x
  obtain ⟨p, pe, pp, pi, ha⟩ := hd f hf hi {x, y} (Set.toFinite _).isCompact (|f x - f y| / 2) (by simpa [sub_eq_zero] using h)
  have he : p x = p y := Algebra.adjoin_le (S := AlgHom.equalizer (Pi.evalAlgHom ℝ (fun _ => ℝ) x) (Pi.evalAlgHom ℝ _ _)) (by rintro _ ⟨i, rfl⟩; exact (hsec x i).symm) ((hQ p).2 ⟨pe, pp, pi⟩)
  have := abs_sub (p y - f y) (p x - f x)
  rw [show p y - f y - (p x - f x) = f x - f y by rw [he]; ring] at this
  linarith [ha x (by simp), ha y (by simp)]

