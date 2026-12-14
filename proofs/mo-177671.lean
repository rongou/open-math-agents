import OMAStatements.S_mo_177671

open OMA.S_mo_177671

namespace OMA.P_mo_177671

lemma models_iff (G : Type) [Group G] : ctClause.Models G ↔ CT G := by
  constructor
  · intro h x hx y z hy hz
    have := h (fun n => if n = 0 then x else if n = 1 then y else z)
    simp [ctClause, Equation.Holds, Term.eval] at this
    tauto
  · intro h v
    simp only [ctClause, Equation.Holds, Term.eval, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left]
    by_cases h0 : v 0 = 1
    · exact Or.inl (Or.inl h0)
    by_cases h1 : v 0 * v 1 = v 1 * v 0
    · by_cases h2 : v 0 * v 2 = v 2 * v 0
      · exact Or.inl (Or.inr (h (v 0) h0 (v 1) (v 2) h1 h2))
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)

lemma abel_ct (G : Type) [Group G] (h : Abelian G) : CT G :=
  fun _ _ y z _ _ => h y z

end OMA.P_mo_177671

theorem OMA.solution : type_of% @OMA.S_mo_177671.main := by
  refine ⟨?_, OMA.P_mo_177671.models_iff, OMA.P_mo_177671.abel_ct, ?_⟩
  · simp [Clause.SourceHorn, ctClause]
  · intro G H _ _ _ _
    constructor
    · intro hct
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      obtain ⟨k, hk⟩ := exists_ne (1 : H)
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · have := hct ((1 : G), k) (by simp [Prod.ext_iff, hk]) (a, 1) (b, 1)
          (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
        simpa [Prod.ext_iff] using this
      · have := hct (g, (1 : H)) (by simp [Prod.ext_iff, hg]) (1, a) (1, b)
          (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
        simpa [Prod.ext_iff] using this
    · rintro ⟨hG, hH⟩
      exact OMA.P_mo_177671.abel_ct _ (fun x y => Prod.ext (hG _ _) (hH _ _))
