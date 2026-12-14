import OMAStatements.S_arxiv_2410_05598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_05598.main := by
  intro A B _ _ M unit hinj hstable x y hxy
  induction x using AddLocalization.induction_on with
  | H p =>
  induction y using AddLocalization.induction_on with
  | H q =>
  obtain ⟨a, s⟩ := p
  obtain ⟨b, t⟩ := q
  simp only [AddLocalization.mk_eq_addMonoidOf_mk'_apply] at hxy ⊢
  simp only [OMA.S_arxiv_2410_05598.completionMap, AddSubmonoid.LocalizationMap.map_mk'] at hxy
  rw [AddSubmonoid.LocalizationMap.mk'_eq_iff_eq, AddSubmonoid.LocalizationMap.eq_iff_exists] at hxy ⊢
  obtain ⟨c, hc⟩ := hxy
  obtain ⟨n, hn⟩ := hstable ((t : A) + a) ((s : A) + b) ⟨(c : B), by simpa [map_add, add_comm] using hc⟩
  refine ⟨⟨n • unit, AddSubmonoid.mem_top _⟩, hinj ?_⟩
  simpa [map_add, map_nsmul, add_comm, add_left_comm, add_assoc] using hn
