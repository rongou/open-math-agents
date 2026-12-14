import OMAStatements.S_mo_131186
import Mathlib.Data.Fintype.Prod

/-
Crux:
∀ y : Fin 3 × Fin 3, y ≠ (0, 0) →
  ((∃ x : Fin 3 × Fin 3, x ≠ (0, 0) ∧ f9Lang x = y) ↔
    f9Mul y (f9Fr y) = (1, 0))
-/

open OMA.S_mo_131186

private theorem undo_translation {A : Type} (GA : AbGroupData A) (h : IsAbGroup GA)
    {x y z : A} (e : GA.add x y = z) : GA.add (GA.neg x) z = y := by
  rw [← e, ← h.1, h.2.2.2.1 (GA.neg x) x, h.2.2.2.2, h.2.1]

private theorem eq_neg_of_add_eq_zero {A : Type} (GA : AbGroupData A) (h : IsAbGroup GA)
    {x y : A} (e : GA.add x y = GA.zero) : y = GA.neg x := by
  have cancel := undo_translation GA h e
  rw [h.2.2.1] at cancel
  exact cancel.symm

private theorem translation_eq_self_iff {A : Type} (GA : AbGroupData A) (h : IsAbGroup GA)
    (x y : A) : GA.add x y = y ↔ x = GA.zero := by
  constructor
  · intro e
    calc
      x = GA.add x GA.zero := (h.2.2.1 x).symm
      _ = GA.add x (GA.add y (GA.neg y)) := by rw [h.2.2.2.2]
      _ = GA.add (GA.add x y) (GA.neg y) := (h.1 _ _ _).symm
      _ = GA.zero := by rw [e, h.2.2.2.2]
  · rintro rfl
    exact h.2.1 y

private theorem langMap_eq_zero_iff {A : Type} (GA : AbGroupData A) (h : IsAbGroup GA)
    (fr : A → A) (x : A) : langMap GA fr x = GA.zero ↔ fr x = x := by
  unfold langMap
  constructor
  · intro e
    have hfr := eq_neg_of_add_eq_zero GA h ((h.2.2.2.1 _ _).trans e)
    have hx := eq_neg_of_add_eq_zero GA h
      ((h.2.2.2.1 (GA.neg x) x).trans (h.2.2.2.2 x))
    exact hfr.trans hx.symm
  · intro e
    rw [e, h.2.2.2.2]

private theorem langMap_isGroupHom {A : Type} (GA : AbGroupData A) (h : IsAbGroup GA)
    (fr : A → A) (hf : IsGroupHom GA GA fr) : IsGroupHom GA GA (langMap GA fr) := by
  letI : Std.Associative GA.add := ⟨h.1⟩
  letI : Std.Commutative GA.add := ⟨h.2.2.2.1⟩
  have neg_zero : GA.neg GA.zero = GA.zero :=
    (h.2.1 _).symm.trans (h.2.2.2.2 GA.zero)
  have neg_add (x y : A) : GA.neg (GA.add x y) = GA.add (GA.neg x) (GA.neg y) := by
    symm
    apply eq_neg_of_add_eq_zero GA h
    calc
      _ = GA.add (GA.add x (GA.neg x)) (GA.add y (GA.neg y)) := by ac_rfl
      _ = GA.zero := by rw [h.2.2.2.2 x, h.2.2.2.2 y, h.2.1]
  have map_zero : langMap GA fr GA.zero = GA.zero := by
    rw [langMap, hf.1, neg_zero, h.2.1]
  have map_add (x y : A) :
      langMap GA fr (GA.add x y) = GA.add (langMap GA fr x) (langMap GA fr y) := by
    rw [langMap, hf.2.1, neg_add]
    unfold langMap
    ac_rfl
  refine ⟨map_zero, map_add, ?_⟩
  intro x
  apply eq_neg_of_add_eq_zero GA h
  rw [← map_add, h.2.2.2.2, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_131186.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H G GH GG d frH frG hH hG hd hfH hfG hcomm
    have langH := langMap_isGroupHom GH hH frH hfH
    have langG := langMap_isGroupHom GG hG frG hfG
    refine ⟨⟨langH, langG, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro u
      unfold langMap
      rw [hd.2.1, hd.2.2, hcomm]
    · intro obj
      unfold HofibMor
      rw [hd.1, langH.1, hG.2.1, hH.2.1]
      exact ⟨rfl, rfl⟩
    · intro a b c u v hu hv
      unfold HofibMor at hu hv ⊢
      constructor
      · rw [hd.2.1, hG.1, hu.1, hv.1]
      · rw [langH.2.1, hH.1, hu.2, hv.2]
    · intro a b u hu
      unfold HofibMor at hu ⊢
      constructor
      · rw [hd.2.2]
        exact undo_translation GG hG hu.1
      · rw [langH.2.2]
        exact undo_translation GH hH hu.2
    · intro u
      change (GG.add (d u) GG.zero = GG.zero ∧
        GH.add (langMap GH frH u) GH.zero = GH.zero) ↔ _
      rw [hG.2.2.1, hH.2.2.1, langMap_eq_zero_iff GH hH]
    · intro d_zero lang_surj
      refine ⟨?_, ?_, ?_⟩
      · intro obj
        simp only [HofibObj, d_zero, hG.2.1, langMap_eq_zero_iff GG hG]
      · intro a b
        constructor
        · rintro ⟨u, hu⟩
          have hg := hu.1
          rw [d_zero, hG.2.1] at hg
          exact hg
        · intro hab
          obtain ⟨u, hu⟩ := lang_surj (GH.add b.2 (GH.neg a.2))
          refine ⟨u, ?_⟩
          unfold HofibMor
          constructor
          · rw [d_zero, hG.2.1]
            exact hab
          · rw [hu, hH.1, hH.2.2.2.1 (GH.neg a.2) a.2, hH.2.2.2.2, hH.2.2.1]
      · intro obj u
        simp only [HofibMor, d_zero, hG.2.1, eq_self, true_and,
          translation_eq_self_iff GH hH, langMap_eq_zero_iff GH hH]
  · decide
  · decide
