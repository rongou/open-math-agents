import OMAStatements.S_mo_456872

namespace Mo456872Counterexample

open OMA.S_mo_456872

private def s (w : Word 2) : ℂ := if w = [] then 1 else 0

private def t (w : Word 2) : ℂ := if w = [(1, false)] then 1 else 0

private theorem trace_s : Trace s := by
  intro a b
  cases a <;> cases b <;> simp [s, deg, signC]

private theorem trace_t : Trace t := by
  intro a b
  cases a <;> cases b
  all_goals simp [t, deg, signC, List.append_eq_nil_iff]

end Mo456872Counterexample

open OMA.S_mo_456872 Mo456872Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456872.main) := by
  intro h
  have he := h 2 (by decide) [(0, false), (0, true), (1, false)] s t trace_s trace_t
  norm_num [nu, Fin.sum_univ_two, twice, cut, flipped, s, t, deg, signC] at he
