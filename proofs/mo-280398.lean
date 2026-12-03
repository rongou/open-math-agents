import OMAStatements.S_mo_280398
import Mathlib

open OMA.S_mo_280398

theorem OMA.solution : type_of% @OMA.S_mo_280398.main := by
  intro C m V tc hV he hs hO ac ht
  obtain ⟨e, ev, empty⟩ := he
  obtain ⟨s, sv, sdef⟩ := hs e ev
  obtain ⟨a, av, adef⟩ := hs s sv
  have es := (sdef e).2 rfl
  have sa := (adef s).2 rfl
  have na : ¬ Tr m a := by
    intro h
    have eqs := (adef e).1 (h s sa e es)
    exact empty e (eqs ▸ es : m e e)
  obtain ⟨O, ho⟩ := hO
  have oo : OrdLike m O := by
    constructor
    · intro t h u hu
      obtain ⟨tv, tt, tm⟩ := (ho t).1 h
      exact (ho u).2 ⟨hV t tv u hu, tm u hu, fun v hv => tm v (tt u hu v hv)⟩
    · intro t h
      exact ((ho t).1 h).2.1
  refine ⟨a, av, ?_, ?_⟩
  · rintro ⟨x,z,hx,hz,hsub⟩
    have ha := hsub a ((hx a).2 ⟨av, Or.inr rfl⟩)
    rcases hz with hz | hz
    · exact na (hz.2 a ((ht z).2.2 z (fun _ h => h) hz.1 a ha))
    · subst z
      exact ac a av ha
  · intro h
    have ov := h O (Or.inl oo)
    exact ac O ov ((ht O).1 O ((ho O).2 ⟨ov, oo⟩))
