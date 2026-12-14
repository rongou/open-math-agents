import OMAStatements.S_mo_451072
import Mathlib
-- Credit: @pankajarm

namespace OMA.X451072

open OMA.S_mo_451072

/-- flattening of a term: `fl h a b t` says that the value of `t` equals the hub `h`. -/
def fl (h a b : Nat) : ArithTerm → ArithForm
  | .zero => .eq .zero (.var h)
  | .var x => .eq (.var x) (.var h)
  | .succ t => .ex a (.and (.ex h (.and (fl h a b t) (.eq (.var a) (.var h))))
      (.eq (.succ (.var a)) (.var h)))
  | .add t1 t2 => .ex a (.and (.ex h (.and (fl h a b t1) (.eq (.var a) (.var h))))
      (.ex b (.and (.ex h (.and (fl h a b t2) (.eq (.var b) (.var h))))
        (.eq (.add (.var a) (.var b)) (.var h)))))
  | .mul t1 t2 => .ex a (.and (.ex h (.and (fl h a b t1) (.eq (.var a) (.var h))))
      (.ex b (.and (.ex h (.and (fl h a b t2) (.eq (.var b) (.var h))))
        (.eq (.mul (.var a) (.var b)) (.var h)))))

def tr (h a b : Nat) : ArithForm → ArithForm
  | .eq t1 t2 => .ex h (.and (fl h a b t1) (fl h a b t2))
  | .lt t1 t2 => .ex a (.and (.ex h (.and (fl h a b t1) (.eq (.var a) (.var h))))
      (.ex h (.and (fl h a b t2) (.lt (.var a) (.var h)))))
  | .bot => .bot
  | .and f g => .and (tr h a b f) (tr h a b g)
  | .or f g => .or (tr h a b f) (tr h a b g)
  | .imp f g => .imp (tr h a b f) (tr h a b g)
  | .all w f => .all w (tr h a b f)
  | .ex w f => .ex w (tr h a b f)

def tb : ArithTerm → Nat
  | .zero => 0
  | .var v => v + 1
  | .succ t => tb t
  | .add t1 t2 => max (tb t1) (tb t2)
  | .mul t1 t2 => max (tb t1) (tb t2)

def fb : ArithForm → Nat
  | .eq t1 t2 => max (tb t1) (tb t2)
  | .lt t1 t2 => max (tb t1) (tb t2)
  | .bot => 0
  | .and f g => max (fb f) (fb g)
  | .or f g => max (fb f) (fb g)
  | .imp f g => max (fb f) (fb g)
  | .all _ f => fb f
  | .ex _ f => fb f

def HubF (h : Nat) : ArithForm → Prop
  | .eq _ t2 => t2 = .var h
  | .lt _ t2 => t2 = .var h
  | .bot => True
  | .and f g => HubF h f ∧ HubF h g
  | .or f g => HubF h f ∧ HubF h g
  | .imp f g => HubF h f ∧ HubF h g
  | .all _ f => HubF h f
  | .ex _ f => HubF h f

lemma tb_lt {t : ArithTerm} {v : Nat} (h : TermHasVar t v) : v < tb t := by
  induction t with
  | zero => exact h.elim
  | var w => simp only [TermHasVar] at h; subst h; simp [tb]
  | succ t ih => exact ih h
  | add t1 t2 ih1 ih2 =>
    rcases h with h | h
    · have := ih1 h; simp only [tb]; omega
    · have := ih2 h; simp only [tb]; omega
  | mul t1 t2 ih1 ih2 =>
    rcases h with h | h
    · have := ih1 h; simp only [tb]; omega
    · have := ih2 h; simp only [tb]; omega

lemma no_var {t : ArithTerm} {N v : Nat} (hN : tb t ≤ N) (hv : N ≤ v) : ¬ TermHasVar t v := by
  intro h; have := tb_lt h; omega

lemma upd_same {α : Type} (ρ : Nat → α) (v : Nat) (d : α) : updateEnv ρ v d v = d := by
  simp [updateEnv]

lemma upd_ne {α : Type} (ρ : Nat → α) {v w : Nat} (d : α) (h : w ≠ v) :
    updateEnv ρ v d w = ρ w := by
  simp [updateEnv, h]

lemma evalTerm_upd (M : ArithStruct) (ρ : Nat → M.Dom) (t : ArithTerm) (v : Nat) (d : M.Dom)
    (h : ¬ TermHasVar t v) : evalTerm M (updateEnv ρ v d) t = evalTerm M ρ t := by
  induction t with
  | zero => rfl
  | var w =>
    simp only [TermHasVar] at h
    simp [evalTerm, updateEnv, h]
  | succ t ih => simp only [evalTerm]; rw [ih h]
  | add t1 t2 ih1 ih2 =>
    simp only [TermHasVar, not_or] at h
    simp only [evalTerm]; rw [ih1 h.1, ih2 h.2]
  | mul t1 t2 ih1 ih2 =>
    simp only [TermHasVar, not_or] at h
    simp only [evalTerm]; rw [ih1 h.1, ih2 h.2]

lemma fl_sat (M : ArithStruct) (N : Nat) (t : ArithTerm) (ht : tb t ≤ N) :
    ∀ ρ : Nat → M.Dom, Sat M ρ (fl N (N + 1) (N + 2) t) ↔ evalTerm M ρ t = ρ N := by
  induction t with
  | zero => intro ρ; simp [fl, Sat, evalTerm]
  | var w => intro ρ; simp [fl, Sat, evalTerm]
  | succ t ih =>
    intro ρ
    have ht' : tb t ≤ N := ht
    have h0 := no_var ht' (le_refl N)
    have h1 := no_var ht' (show N ≤ N + 1 by omega)
    simp only [fl, Sat, evalTerm, ih ht', evalTerm_upd _ _ _ _ _ h0, evalTerm_upd _ _ _ _ _ h1,
      upd_same, upd_ne _ _ (show N ≠ N + 1 by omega), upd_ne _ _ (show N + 1 ≠ N by omega)]
    constructor
    · rintro ⟨d, ⟨e, h1, h2⟩, h3⟩
      rw [h1, ← h2]; exact h3
    · intro h
      exact ⟨_, ⟨_, rfl, rfl⟩, h⟩
  | add t1 t2 ih1 ih2 =>
    intro ρ
    have ht1 : tb t1 ≤ N := le_trans (le_max_left _ _) ht
    have ht2 : tb t2 ≤ N := le_trans (le_max_right _ _) ht
    simp only [fl, Sat, evalTerm, ih1 ht1, ih2 ht2,
      evalTerm_upd _ _ _ _ _ (no_var ht1 (le_refl N)),
      evalTerm_upd _ _ _ _ _ (no_var ht1 (show N ≤ N + 1 by omega)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (le_refl N)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (show N ≤ N + 1 by omega)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (show N ≤ N + 2 by omega)),
      upd_same, upd_ne _ _ (show N ≠ N + 1 by omega), upd_ne _ _ (show N ≠ N + 2 by omega),
      upd_ne _ _ (show N + 1 ≠ N + 2 by omega), upd_ne _ _ (show N + 1 ≠ N by omega),
      upd_ne _ _ (show N + 2 ≠ N by omega), upd_ne _ _ (show N + 2 ≠ N + 1 by omega)]
    constructor
    · rintro ⟨d, ⟨e, h1, h2⟩, d', ⟨e', h1', h2'⟩, h3⟩
      rw [h1, h1', ← h2, ← h2']; exact h3
    · intro h
      exact ⟨_, ⟨_, rfl, rfl⟩, _, ⟨_, rfl, rfl⟩, h⟩
  | mul t1 t2 ih1 ih2 =>
    intro ρ
    have ht1 : tb t1 ≤ N := le_trans (le_max_left _ _) ht
    have ht2 : tb t2 ≤ N := le_trans (le_max_right _ _) ht
    simp only [fl, Sat, evalTerm, ih1 ht1, ih2 ht2,
      evalTerm_upd _ _ _ _ _ (no_var ht1 (le_refl N)),
      evalTerm_upd _ _ _ _ _ (no_var ht1 (show N ≤ N + 1 by omega)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (le_refl N)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (show N ≤ N + 1 by omega)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (show N ≤ N + 2 by omega)),
      upd_same, upd_ne _ _ (show N ≠ N + 1 by omega), upd_ne _ _ (show N ≠ N + 2 by omega),
      upd_ne _ _ (show N + 1 ≠ N + 2 by omega), upd_ne _ _ (show N + 1 ≠ N by omega),
      upd_ne _ _ (show N + 2 ≠ N by omega), upd_ne _ _ (show N + 2 ≠ N + 1 by omega)]
    constructor
    · rintro ⟨d, ⟨e, h1, h2⟩, d', ⟨e', h1', h2'⟩, h3⟩
      rw [h1, h1', ← h2, ← h2']; exact h3
    · intro h
      exact ⟨_, ⟨_, rfl, rfl⟩, _, ⟨_, rfl, rfl⟩, h⟩

lemma tr_sat (M : ArithStruct) (N : Nat) (f : ArithForm) (hf : fb f ≤ N) :
    ∀ ρ : Nat → M.Dom, Sat M ρ (tr N (N + 1) (N + 2) f) ↔ Sat M ρ f := by
  induction f with
  | eq t1 t2 =>
    intro ρ
    have ht1 : tb t1 ≤ N := le_trans (le_max_left _ _) hf
    have ht2 : tb t2 ≤ N := le_trans (le_max_right _ _) hf
    simp only [tr, Sat, fl_sat M N t1 ht1, fl_sat M N t2 ht2,
      evalTerm_upd _ _ _ _ _ (no_var ht1 (le_refl N)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (le_refl N)), upd_same]
    constructor
    · rintro ⟨e, h1, h2⟩; rw [h1, h2]
    · intro h; exact ⟨_, rfl, h.symm⟩
  | lt t1 t2 =>
    intro ρ
    have ht1 : tb t1 ≤ N := le_trans (le_max_left _ _) hf
    have ht2 : tb t2 ≤ N := le_trans (le_max_right _ _) hf
    simp only [tr, Sat, evalTerm, fl_sat M N t1 ht1, fl_sat M N t2 ht2,
      evalTerm_upd _ _ _ _ _ (no_var ht1 (le_refl N)),
      evalTerm_upd _ _ _ _ _ (no_var ht1 (show N ≤ N + 1 by omega)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (le_refl N)),
      evalTerm_upd _ _ _ _ _ (no_var ht2 (show N ≤ N + 1 by omega)),
      upd_same, upd_ne _ _ (show N + 1 ≠ N by omega)]
    constructor
    · rintro ⟨d, ⟨e, h1, h2⟩, e', h1', h3⟩
      rw [h1, ← h2, h1']; exact h3
    · intro h
      exact ⟨_, ⟨_, rfl, rfl⟩, _, rfl, h⟩
  | bot => intro ρ; rfl
  | and f g ihf ihg =>
    intro ρ
    simp only [tr, Sat, ihf (le_trans (le_max_left _ _) hf) ρ,
      ihg (le_trans (le_max_right _ _) hf) ρ]
  | or f g ihf ihg =>
    intro ρ
    simp only [tr, Sat, ihf (le_trans (le_max_left _ _) hf) ρ,
      ihg (le_trans (le_max_right _ _) hf) ρ]
  | imp f g ihf ihg =>
    intro ρ
    simp only [tr, Sat, ihf (le_trans (le_max_left _ _) hf) ρ,
      ihg (le_trans (le_max_right _ _) hf) ρ]
  | all w f ih =>
    intro ρ
    simp only [tr, Sat, ih hf]
  | ex w f ih =>
    intro ρ
    simp only [tr, Sat, ih hf]

lemma fl_free (N : Nat) (t : ArithTerm) (ht : tb t ≤ N) (v : Nat) :
    FormHasFreeVar (fl N (N + 1) (N + 2) t) v ↔ TermHasVar t v ∨ v = N := by
  induction t generalizing v with
  | zero => simp [fl, FormHasFreeVar, TermHasVar, eq_comm]
  | var w => simp [fl, FormHasFreeVar, TermHasVar, eq_comm]
  | succ t ih =>
    have ht' : tb t ≤ N := ht
    simp only [fl, FormHasFreeVar, TermHasVar, ih ht']
    by_cases h0 : v = N
    · subst h0; simp
    by_cases h1 : v = N + 1
    · subst h1; simp [no_var ht' (show N ≤ N + 1 by omega)]
    simp [h0, h1, Ne.symm h0, Ne.symm h1]
  | add t1 t2 ih1 ih2 =>
    have ht1 : tb t1 ≤ N := le_trans (le_max_left _ _) ht
    have ht2 : tb t2 ≤ N := le_trans (le_max_right _ _) ht
    simp only [fl, FormHasFreeVar, TermHasVar, ih1 ht1, ih2 ht2]
    by_cases h0 : v = N
    · subst h0; simp
    by_cases h1 : v = N + 1
    · subst h1; simp [no_var ht1 (show N ≤ N + 1 by omega), no_var ht2 (show N ≤ N + 1 by omega)]
    by_cases h2 : v = N + 2
    · subst h2; simp [no_var ht1 (show N ≤ N + 2 by omega), no_var ht2 (show N ≤ N + 2 by omega)]
    simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
  | mul t1 t2 ih1 ih2 =>
    have ht1 : tb t1 ≤ N := le_trans (le_max_left _ _) ht
    have ht2 : tb t2 ≤ N := le_trans (le_max_right _ _) ht
    simp only [fl, FormHasFreeVar, TermHasVar, ih1 ht1, ih2 ht2]
    by_cases h0 : v = N
    · subst h0; simp
    by_cases h1 : v = N + 1
    · subst h1; simp [no_var ht1 (show N ≤ N + 1 by omega), no_var ht2 (show N ≤ N + 1 by omega)]
    by_cases h2 : v = N + 2
    · subst h2; simp [no_var ht1 (show N ≤ N + 2 by omega), no_var ht2 (show N ≤ N + 2 by omega)]
    simp [h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]

lemma tr_free (N : Nat) (f : ArithForm) (hf : fb f ≤ N) (v : Nat) :
    FormHasFreeVar (tr N (N + 1) (N + 2) f) v ↔ FormHasFreeVar f v := by
  induction f generalizing v with
  | eq t1 t2 =>
    have ht1 : tb t1 ≤ N := le_trans (le_max_left _ _) hf
    have ht2 : tb t2 ≤ N := le_trans (le_max_right _ _) hf
    simp only [tr, FormHasFreeVar, fl_free N t1 ht1, fl_free N t2 ht2]
    by_cases h0 : v = N
    · subst h0; simp [no_var ht1 (le_refl v), no_var ht2 (le_refl v)]
    simp [h0, Ne.symm h0]
  | lt t1 t2 =>
    have ht1 : tb t1 ≤ N := le_trans (le_max_left _ _) hf
    have ht2 : tb t2 ≤ N := le_trans (le_max_right _ _) hf
    simp only [tr, FormHasFreeVar, TermHasVar, fl_free N t1 ht1, fl_free N t2 ht2]
    by_cases h0 : v = N
    · subst h0; simp [no_var ht1 (le_refl v), no_var ht2 (le_refl v)]
    by_cases h1 : v = N + 1
    · subst h1; simp [no_var ht1 (show N ≤ N + 1 by omega), no_var ht2 (show N ≤ N + 1 by omega)]
    simp [h0, h1, Ne.symm h0, Ne.symm h1]
  | bot => rfl
  | and f g ihf ihg =>
    simp only [tr, FormHasFreeVar, ihf (le_trans (le_max_left _ _) hf),
      ihg (le_trans (le_max_right _ _) hf)]
  | or f g ihf ihg =>
    simp only [tr, FormHasFreeVar, ihf (le_trans (le_max_left _ _) hf),
      ihg (le_trans (le_max_right _ _) hf)]
  | imp f g ihf ihg =>
    simp only [tr, FormHasFreeVar, ihf (le_trans (le_max_left _ _) hf),
      ihg (le_trans (le_max_right _ _) hf)]
  | all w f ih => simp only [tr, FormHasFreeVar, ih hf]
  | ex w f ih => simp only [tr, FormHasFreeVar, ih hf]

lemma fl_flat (h a b : Nat) (t : ArithTerm) : IsFlatAtom (fl h a b t) ∧ HubF h (fl h a b t) := by
  induction t with
  | zero => simp [fl, IsFlatAtom, IsFlatTerm, HubF]
  | var w => simp [fl, IsFlatAtom, IsFlatTerm, HubF]
  | succ t ih => simp [fl, IsFlatAtom, IsFlatTerm, HubF, ih.1, ih.2]
  | add t1 t2 ih1 ih2 => simp [fl, IsFlatAtom, IsFlatTerm, HubF, ih1.1, ih1.2, ih2.1, ih2.2]
  | mul t1 t2 ih1 ih2 => simp [fl, IsFlatAtom, IsFlatTerm, HubF, ih1.1, ih1.2, ih2.1, ih2.2]

lemma tr_flat (h a b : Nat) (f : ArithForm) : IsFlatAtom (tr h a b f) ∧ HubF h (tr h a b f) := by
  induction f with
  | eq t1 t2 =>
    simp [tr, IsFlatAtom, HubF, (fl_flat h a b t1).1, (fl_flat h a b t1).2,
      (fl_flat h a b t2).1, (fl_flat h a b t2).2]
  | lt t1 t2 =>
    simp [tr, IsFlatAtom, IsFlatTerm, HubF, (fl_flat h a b t1).1, (fl_flat h a b t1).2,
      (fl_flat h a b t2).1, (fl_flat h a b t2).2]
  | bot => simp [tr, IsFlatAtom, HubF]
  | and f g ihf ihg => exact ⟨⟨ihf.1, ihg.1⟩, ⟨ihf.2, ihg.2⟩⟩
  | or f g ihf ihg => exact ⟨⟨ihf.1, ihg.1⟩, ⟨ihf.2, ihg.2⟩⟩
  | imp f g ihf ihg => exact ⟨⟨ihf.1, ihg.1⟩, ⟨ihf.2, ihg.2⟩⟩
  | all w f ih => exact ih
  | ex w f ih => exact ih

lemma hub_star (h : Nat) (f : ArithForm) (hf : HubF h f) :
    ∀ u v, AcrossEdge f u v → u = h ∨ v = h := by
  induction f with
  | eq t1 t2 =>
    intro u v H
    simp only [HubF] at hf; subst hf
    simp only [AcrossEdge, TermHasVar] at H
    rcases H with ⟨_, ⟨_, h2⟩ | ⟨h2, _⟩⟩
    · exact Or.inr h2.symm
    · exact Or.inl h2.symm
  | lt t1 t2 =>
    intro u v H
    simp only [HubF] at hf; subst hf
    simp only [AcrossEdge, TermHasVar] at H
    rcases H with ⟨_, ⟨_, h2⟩ | ⟨h2, _⟩⟩
    · exact Or.inr h2.symm
    · exact Or.inl h2.symm
  | bot => intro u v H; exact H.elim
  | and f g ihf ihg =>
    intro u v H
    rcases H with H | H
    · exact ihf hf.1 u v H
    · exact ihg hf.2 u v H
  | or f g ihf ihg =>
    intro u v H
    rcases H with H | H
    · exact ihf hf.1 u v H
    · exact ihg hf.2 u v H
  | imp f g ihf ihg =>
    intro u v H
    rcases H with H | H
    · exact ihf hf.1 u v H
    · exact ihg hf.2 u v H
  | all w f ih => exact ih hf
  | ex w f ih => exact ih hf

lemma star_acyclic (f : ArithForm) (hs : IsStarGraph f) : IsAcyclic f := by
  obtain ⟨hub, hh⟩ := hs
  rintro l ⟨hlen, hnd, hedge, hlast⟩
  have e01 := hh _ _ (hedge 0 (by omega))
  have e12 := hh _ _ (hedge 1 (by omega))
  have eL := hh _ _ (hlast (by omega) (by omega))
  simp only [zero_add] at e01
  by_cases h1 : l[1] = hub
  · rcases eL with h | h
    · have := (List.Nodup.getElem_inj_iff hnd).mp (h.trans h1.symm); omega
    · have := (List.Nodup.getElem_inj_iff hnd).mp (h.trans h1.symm); omega
  · have h0 : l[0] = hub := by
      rcases e01 with h | h
      · exact h
      · exact absurd h h1
    have h2 : l[2] = hub := by
      rcases e12 with h | h
      · exact absurd h h1
      · exact h
    have := (List.Nodup.getElem_inj_iff hnd).mp (h0.trans h2.symm); omega

lemma part1 (f : ArithForm) :
    ∃ g : ArithForm,
      IsFlatAtom g ∧
      IsStarGraph g ∧
      IsAcyclic g ∧
      (∀ v, FormHasFreeVar g v ↔ FormHasFreeVar f v) ∧
      (∀ (M : ArithStruct) (ρ : Nat → M.Dom), Sat M ρ g ↔ Sat M ρ f) := by
  set N := fb f
  have hst : IsStarGraph (tr N (N + 1) (N + 2) f) :=
    ⟨N, hub_star N _ (tr_flat N (N + 1) (N + 2) f).2⟩
  exact ⟨tr N (N + 1) (N + 2) f, (tr_flat N (N + 1) (N + 2) f).1, hst, star_acyclic _ hst,
    tr_free N f le_rfl, fun M ρ => tr_sat M N f le_rfl ρ⟩

lemma entails_congr (T : ArithForm → Prop) (f g : ArithForm)
    (h : ∀ (M : ArithStruct) (ρ : Nat → M.Dom), Sat M ρ g ↔ Sat M ρ f) :
    (Entails T g ↔ Entails T f) ∧ (Entails T (negForm g) ↔ Entails T (negForm f)) := by
  constructor
  · simp only [Entails, ModelsSentence, h]
  · simp only [Entails, ModelsSentence, negForm, Sat, h]

lemma part2 (T : ArithForm → Prop) : IsComplete T ↔ IsAcyclicallyComplete T := by
  constructor
  · intro hc f hs _ _
    exact hc f hs
  · intro ha f hs
    obtain ⟨g, hfl, _, hac, hfv, hsat⟩ := part1 f
    have hgs : IsSentence g := fun v hv => hs v ((hfv v).mp hv)
    have := entails_congr T f g hsat
    rw [← this.1, ← this.2]
    exact ha g hgs hfl hac

lemma part3 (T : ArithForm → Prop) (M1 M2 : ArithStruct) (f : ArithForm)
    (h1 : ModelsTheory M1 T) (h2 : ModelsTheory M2 T) (hs : IsSentence f)
    (hm1 : ModelsSentence M1 f) (hm2 : ModelsSentence M2 (negForm f)) :
    ∃ g : ArithForm,
      IsSentence g ∧ IsFlatAtom g ∧ IsAcyclic g ∧
      ModelsSentence M1 g ∧ ModelsSentence M2 (negForm g) ∧
      ¬ Entails T g ∧ ¬ Entails T (negForm g) ∧ ¬ IsAcyclicallyComplete T := by
  obtain ⟨g, hfl, _, hac, hfv, hsat⟩ := part1 f
  have hgs : IsSentence g := fun v hv => hs v ((hfv v).mp hv)
  have g1 : ModelsSentence M1 g := fun ρ => (hsat M1 ρ).mpr (hm1 ρ)
  have g2 : ModelsSentence M2 (negForm g) := fun ρ hg => hm2 ρ ((hsat M2 ρ).mp hg)
  have n1 : ¬ Entails T g := fun he =>
    g2 (fun _ => M2.zero) (he M2 h2 (fun _ => M2.zero))
  have n2 : ¬ Entails T (negForm g) := fun he =>
    he M1 h1 (fun _ => M1.zero) (g1 (fun _ => M1.zero))
  refine ⟨g, hgs, hfl, hac, g1, g2, n1, n2, ?_⟩
  intro hac'
  rcases hac' g hgs hfl hac with h | h
  · exact n1 h
  · exact n2 h

def osucc : Option ℕ → Option ℕ
  | none => none
  | some n => some (n + 1)

def oadd : Option ℕ → Option ℕ → Option ℕ
  | some m, some n => some (m + n)
  | _, _ => none

def omul : Option ℕ → Option ℕ → Option ℕ
  | _, some 0 => some 0
  | some m, some n => some (m * n)
  | _, _ => none

def olt : Option ℕ → Option ℕ → Prop
  | _, none => True
  | some m, some n => m < n
  | none, some _ => False

def MInf : ArithStruct where
  Dom := Option ℕ
  zero := some 0
  succ := osucc
  add := oadd
  mul := omul
  lt := olt

def MNat : ArithStruct where
  Dom := ℕ
  zero := 0
  succ := fun n => n + 1
  add := fun m n => m + n
  mul := fun m n => m * n
  lt := fun m n => m < n

lemma MInf_Q : ModelsTheory MInf robinsonQ := by
  intro f hf ρ
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Sat, negForm, evalTerm, updateEnv, if_pos]
    intro x
    rcases x with _ | n <;> simp [MInf, osucc]
  · simp only [Sat, evalTerm, updateEnv]
    intro x y
    rcases x with _ | m <;> rcases y with _ | n <;> simp [MInf, osucc]
  · simp only [Sat, evalTerm, updateEnv]
    intro x
    rcases x with _ | n
    · exact Or.inr ⟨none, by simp [MInf, osucc]⟩
    · rcases n with _ | n
      · exact Or.inl rfl
      · exact Or.inr ⟨some n, by simp [MInf, osucc]⟩
  · simp only [Sat, evalTerm, updateEnv]
    intro x
    rcases x with _ | n <;> simp [MInf, oadd]
  · simp only [Sat, evalTerm, updateEnv]
    intro x y
    rcases x with _ | m <;> rcases y with _ | n <;> simp [MInf, oadd, osucc] <;> omega
  · simp only [Sat, evalTerm, updateEnv]
    intro x
    rcases x with _ | n <;> simp [MInf, omul]
  · simp only [Sat, evalTerm, updateEnv]
    intro x y
    rcases x with _ | m <;> rcases y with _ | n <;> simp [MInf, oadd, osucc, omul] <;>
      (try rcases n with _ | n) <;> (try simp [omul, oadd]) <;> ring
  · simp only [Sat, negForm, evalTerm, updateEnv]
    intro x
    rcases x with _ | n <;> simp [MInf, olt]
  · simp only [Sat, evalTerm, updateEnv]
    intro x y
    rcases x with _ | m <;> rcases y with _ | n <;> simp [MInf, olt, osucc] <;> omega

lemma MNat_Q : ModelsTheory MNat robinsonQ := by
  intro f hf ρ
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Sat, negForm, evalTerm, updateEnv, MNat]
  · simp [Sat, evalTerm, updateEnv, MNat]
  · simp only [Sat, evalTerm, updateEnv]
    intro x
    rcases x with _ | n
    · exact Or.inl rfl
    · exact Or.inr ⟨n, by simp [MNat]⟩
  · simp [Sat, evalTerm, updateEnv, MNat]
  · simp [Sat, evalTerm, updateEnv, MNat]; omega
  · simp [Sat, evalTerm, updateEnv, MNat]
  · simp [Sat, evalTerm, updateEnv, MNat, Nat.mul_succ]
  · simp [Sat, negForm, evalTerm, updateEnv, MNat]
  · simp only [Sat, evalTerm, updateEnv]
    intro x y
    simp [MNat]; omega

def gW : ArithForm := .ex 0 (.lt (.var 0) (.var 0))

lemma part4 : ∃ (M1 M2 : ArithStruct) (g : ArithForm),
      ModelsTheory M1 robinsonQ ∧
      ModelsTheory M2 robinsonQ ∧
      IsSentence g ∧ IsFlatAtom g ∧ IsAcyclic g ∧ IsRectified g ∧
      ModelsSentence M1 g ∧ ModelsSentence M2 (negForm g) ∧
      ¬ IsAcyclicallyComplete robinsonQ := by
  have hs : IsSentence gW := by
    intro v hv
    simp [gW, FormHasFreeVar, TermHasVar] at hv
    omega
  have hfl : IsFlatAtom gW := by simp [gW, IsFlatAtom, IsFlatTerm]
  have hac : IsAcyclic gW := by
    apply star_acyclic
    refine ⟨0, fun u v H => ?_⟩
    simp [gW, AcrossEdge, TermHasVar] at H
    omega
  have hr : IsRectified gW := by simp [gW, IsRectified, FormHasBoundVar]
  have m1 : ModelsSentence MInf gW := fun ρ => ⟨none, by simp [Sat, evalTerm, updateEnv, MInf, olt]⟩
  have m2 : ModelsSentence MNat (negForm gW) := by
    intro ρ
    simp [negForm, gW, Sat, evalTerm, updateEnv, MNat]
  obtain ⟨_, _, _, _, _, _, _, _, hna⟩ := part3 robinsonQ MInf MNat gW MInf_Q MNat_Q hs m1 m2
  exact ⟨MInf, MNat, gW, MInf_Q, MNat_Q, hs, hfl, hac, hr, m1, m2, hna⟩

end OMA.X451072

theorem OMA.solution : type_of% @OMA.S_mo_451072.main :=
  ⟨OMA.X451072.part1, OMA.X451072.part2, OMA.X451072.part3, OMA.X451072.part4⟩
