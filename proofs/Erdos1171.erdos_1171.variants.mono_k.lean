import FormalConjectures.ErdosProblems.«1171»

/-!
Shortening of the accepted proof; see also the explicit lift in PR #251800.
Transport edges to the larger palette. Outside the original palette no
two distinct vertices can form an edge, contradicting cardinality three.
-/
open Ordinal Cardinal
abbrev W := (ω_ 1 ^ 2).ToType

theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k := by
  intro j k l h c
  let ⟨r⟩ := (@lift_type_eq.{_, _, 0} W W LT.lt LT.lt _ _).1 (by simp [sq])
  obtain ⟨A, m, t⟩ | ⟨i, A, m, t⟩ := h fun p => ⟨c (p.map r), by omega⟩
  refine .inl ⟨r '' A, ?_, ?_⟩
  on_goal 3 => refine .inr ⟨⟨i, ?_⟩, r '' A, ?_, ?_⟩
  any_goals
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩ n
    exact Fin.ext congr($(m x a y b (by grind)).1)
  · rw [← Ordinal.lift_inj.{u_1}, ← lift_type_eq (r := LT.lt) |>.2 ⟨⟨r.1.image A, r.2⟩⟩]
    simp [t]
  · by_contra q
    let := t ▸ mk_le_one_iff_set_subsingleton.2 (by intro; grind)
    simp at this
  · simpa [t] using mk_image_eq_lift r A r.injective

