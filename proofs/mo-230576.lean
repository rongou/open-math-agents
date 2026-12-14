import OMAStatements.S_mo_230576

namespace OMA.P_mo_230576

open OMA.S_mo_230576

private lemma principal_isRelIdeal {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (b : L) : IsRelIdeal f (fun z => FL.le z b) := by
  refine ⟨⟨FL.bot_le b, fun h₁ h₂ => FL.le_trans h₁ h₂, fun h₁ h₂ => FL.sup_le h₁ h₂⟩, ?_⟩
  intro x S hS
  rw [FL.inf_sSup_eq]
  apply FL.sSup_le
  rintro z ⟨s, ⟨u, hu, rfl⟩, rfl⟩
  exact hS u hu

private lemma relWayBelow_le {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (a b : L) (h : RelWayBelow f a b) : FL.le a b :=
  h (fun z => FL.le z b) (principal_isRelIdeal f b) (FL.le_sSup (FL.le_refl b))

private lemma relWayBelow_mono {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (a' a b b' : L) (ha : FL.le a' a) (h : RelWayBelow f a b)
    (hb : FL.le b b') : RelWayBelow f a' b' := by
  intro I hI hb'
  exact hI.1.2.1 ha (h I hI (FL.le_trans hb hb'))

private lemma relWayBelow_bot {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (b : L) : RelWayBelow f FL.bot b := by
  intro I hI _
  exact hI.1.1

private lemma relWayBelow_sup {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (a₁ a₂ b : L) (h₁ : RelWayBelow f a₁ b) (h₂ : RelWayBelow f a₂ b) :
    RelWayBelow f (FL.sup a₁ a₂) b := by
  intro I hI hb
  exact hI.1.2.2 (h₁ I hI hb) (h₂ I hI hb)

private lemma relWayBelow_locality {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (x b : L) (S : M → Prop)
    (hS : ∀ u, S u → RelWayBelow f (FL.inf x (f.toFun u)) b) :
    RelWayBelow f (FL.inf x (f.toFun (FM.sSup S))) b := by
  intro I hI hb
  rw [f.map_sSup]
  exact hI.2 x S (fun u hu => hS u hu I hI hb)

private lemma wayBelow_implies_relWayBelow {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (a b : L) (h : WayBelow FL a b) : RelWayBelow f a b := by
  intro I hI hb
  exact h I hI.1 hb

private lemma ideal_isRelIdeal_terminal {L : Type} (FL : Frame L) {I : L → Prop}
    (hI : IsIdeal FL I) : IsRelIdeal (terminalHom FL) I := by
  refine ⟨hI, ?_⟩
  intro x S hS
  rw [← (terminalHom FL).map_sSup]
  by_cases h : ∃ u, S u ∧ u
  · rcases h with ⟨u, huS, hu⟩
    have hle : FL.le ((terminalHom FL).toFun (propFrame.sSup S)) ((terminalHom FL).toFun u) := by
      apply FL.sSup_le
      rintro y ⟨_, rfl⟩
      exact FL.le_sSup ⟨hu, rfl⟩
    have hinf_le : FL.le (FL.inf x ((terminalHom FL).toFun (propFrame.sSup S)))
        (FL.inf x ((terminalHom FL).toFun u)) :=
      FL.le_inf (FL.inf_le_left _ _) (FL.le_trans (FL.inf_le_right _ _) hle)
    exact hI.2.1 hinf_le (hS u huS)
  · have hbot : FL.le ((terminalHom FL).toFun (propFrame.sSup S)) FL.bot := by
      apply FL.sSup_le
      rintro y ⟨hsup, _⟩
      exact False.elim (h hsup)
    have hinf_bot : FL.le (FL.inf x ((terminalHom FL).toFun (propFrame.sSup S))) FL.bot :=
      FL.le_trans (FL.inf_le_right _ _) hbot
    exact hI.2.1 hinf_bot hI.1

private lemma terminal_relWayBelow_iff {L : Type} (FL : Frame L) (a b : L) :
    RelWayBelow (terminalHom FL) a b ↔ WayBelow FL a b := by
  constructor
  · intro h I hI hb
    exact h I (ideal_isRelIdeal_terminal FL hI) hb
  · exact wayBelow_implies_relWayBelow (terminalHom FL) a b

private lemma terminal_relLocallyCompact_iff {L : Type} (FL : Frame L) :
    IsRelLocallyCompact (terminalHom FL) ↔ IsLocallyCompact FL := by
  have heq : (fun b => (fun a => RelWayBelow (terminalHom FL) a b)) =
      (fun b => (fun a => WayBelow FL a b)) := by
    funext b a
    exact propext (terminal_relWayBelow_iff FL a b)
  unfold IsRelLocallyCompact IsLocallyCompact
  constructor
  · intro h b
    have h' := congrFun heq b
    rw [← h']
    exact h b
  · intro h b
    have h' := congrFun heq b
    rw [h']
    exact h b

private lemma relWayBelow_comp {N M L : Type} {FN : Frame N} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (g : FrameHom FN FM) (a b : L)
    (h : RelWayBelow (compHom f g) a b) : RelWayBelow f a b := by
  intro I hI hb
  apply h I _ hb
  refine ⟨hI.1, ?_⟩
  intro x S hS
  let S' : M → Prop := fun m => ∃ u, S u ∧ m = g.toFun u
  have hS' : ∀ m, S' m → I (FL.inf x (f.toFun m)) := by
    rintro m ⟨u, hu, rfl⟩
    exact hS u hu
  have hsup_eq : FL.sSup (fun y => ∃ u, S u ∧ y = (compHom f g).toFun u) =
      FL.sSup (fun y => ∃ m, S' m ∧ y = f.toFun m) := by
    apply FL.le_antisymm
    · apply FL.sSup_le
      rintro y ⟨u, hu, rfl⟩
      exact FL.le_sSup ⟨g.toFun u, ⟨u, hu, rfl⟩, rfl⟩
    · apply FL.sSup_le
      rintro y ⟨m, ⟨u, hu, rfl⟩, rfl⟩
      exact FL.le_sSup ⟨u, hu, rfl⟩
  rw [hsup_eq]
  exact hI.2 x S' hS'

private lemma surjective_relWayBelow_self {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (hsurj : ∀ y : L, ∃ u : M, f.toFun u = y) (x : L) :
    RelWayBelow f x x := by
  intro I hI hx
  let S : M → Prop := fun u => I (f.toFun u)
  have hloc : I (FL.inf x (FL.sSup (fun y => ∃ u, S u ∧ y = f.toFun u))) := by
    apply hI.2 x S
    intro u hu
    exact hI.1.2.1 (FL.inf_le_right x (f.toFun u)) hu
  have hI_le : FL.le (FL.sSup I) (FL.sSup (fun y => ∃ u, S u ∧ y = f.toFun u)) := by
    apply FL.sSup_le
    intro y hy
    rcases hsurj y with ⟨u, hu⟩
    have hSu : S u := by
      dsimp only [S]
      rw [hu]
      exact hy
    exact FL.le_sSup ⟨u, hSu, hu.symm⟩
  have hx_le : FL.le x (FL.inf x (FL.sSup (fun y => ∃ u, S u ∧ y = f.toFun u))) :=
    FL.le_inf (FL.le_refl x) (FL.le_trans hx hI_le)
  exact hI.1.2.1 hx_le hloc

private lemma surjective_relLocallyCompact {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (hsurj : ∀ y : L, ∃ u : M, f.toFun u = y) :
    IsRelLocallyCompact f := by
  intro b
  apply FL.le_antisymm
  · exact FL.le_sSup (surjective_relWayBelow_self f hsurj b)
  · apply FL.sSup_le
    intro a ha
    exact relWayBelow_le f a b ha

private lemma ideal_list_ub {L : Type} (FL : Frame L) {I : L → Prop} (hI : IsIdeal FL I) :
    ∀ l : List L, ∃ s : L, I s ∧ ∀ a ∈ l, I a → FL.le a s
  | [] => ⟨FL.bot, hI.1, fun _ h => nomatch h⟩
  | a :: t => by
    rcases ideal_list_ub FL hI t with ⟨s, hsI, hst⟩
    by_cases ha : I a
    · refine ⟨FL.sup a s, hI.2.2 ha hsI, fun x hx hxI => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact FL.le_sup_left x s
      · exact FL.le_trans (hst x hxt hxI) (FL.le_sup_right a s)
    · refine ⟨s, hsI, fun x hx hxI => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact absurd hxI ha
      · exact hst x hxt hxI

private lemma finite_wayBelow_self {L : Type} (FL : Frame L) (hfin : IsFiniteType L) (x : L) :
    WayBelow FL x x := by
  intro I hI hx
  rcases hfin with ⟨elems, helems⟩
  rcases ideal_list_ub FL hI elems with ⟨s, hsI, hub⟩
  have hsup_le : FL.le (FL.sSup I) s := FL.sSup_le (fun a ha => hub a (helems a) ha)
  exact hI.2.1 (FL.le_trans hx hsup_le) hsI

private lemma finite_locallyCompact {L : Type} (FL : Frame L) (hfin : IsFiniteType L) :
    IsLocallyCompact FL := by
  intro b
  apply FL.le_antisymm
  · exact FL.le_sSup (finite_wayBelow_self FL hfin b)
  · apply FL.sSup_le
    intro a ha
    exact relWayBelow_le (terminalHom FL) a b (wayBelow_implies_relWayBelow (terminalHom FL) a b ha)

private lemma finite_relLocallyCompact {M L : Type} {FM : Frame M} {FL : Frame L}
    (f : FrameHom FM FL) (hfin : IsFiniteType L) : IsRelLocallyCompact f := by
  intro b
  apply FL.le_antisymm
  · exact FL.le_sSup (wayBelow_implies_relWayBelow f b b (finite_wayBelow_self FL hfin b))
  · apply FL.sSup_le
    intro a ha
    exact relWayBelow_le f a b ha

end OMA.P_mo_230576

theorem OMA.solution : type_of% @OMA.S_mo_230576.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M L FM FL f
    exact ⟨OMA.P_mo_230576.relWayBelow_le f,
      OMA.P_mo_230576.relWayBelow_mono f,
      OMA.P_mo_230576.relWayBelow_bot f,
      OMA.P_mo_230576.relWayBelow_sup f,
      OMA.P_mo_230576.relWayBelow_locality f⟩
  · intro M L FM FL f a b h
    exact OMA.P_mo_230576.wayBelow_implies_relWayBelow f a b h
  · intro L FL
    exact ⟨OMA.P_mo_230576.terminal_relWayBelow_iff FL,
      OMA.P_mo_230576.terminal_relLocallyCompact_iff FL⟩
  · intro N M L FN FM FL f g a b h
    exact OMA.P_mo_230576.relWayBelow_comp f g a b h
  · intro M L FM FL f hsurj
    exact ⟨OMA.P_mo_230576.surjective_relWayBelow_self f hsurj,
      OMA.P_mo_230576.surjective_relLocallyCompact f hsurj⟩
  · intro M L FM FL f hfin
    exact ⟨OMA.P_mo_230576.finite_wayBelow_self FL hfin,
      OMA.P_mo_230576.finite_locallyCompact FL hfin,
      OMA.P_mo_230576.finite_relLocallyCompact f hfin⟩
