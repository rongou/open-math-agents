import OMAStatements.S_mo_58682

/-!
# Proof for MathOverflow #58682: Adjunction Between Classical and Intuitionistic Logic

We prove all four parts of `OMA.S_mo_58682.main`:
1. `canonEmbed H : twoCHA → H` is a complete Heyting algebra embedding for every nontrivial `H`,
   inducing the logical system morphism `L = (pushforwardModel (canonEmbedHom H), id)`.
2. When `H` is nontrivial and `BotCompletelyMeetPrime`, `nonzeroHom H : H → twoCHA` (`x ↦ x ≠ ⊥`)
   is a complete Heyting algebra homomorphism left adjoint to `canonEmbed H` (`f ⊣ ι`) satisfying
   `¬¬x = ⊤ ↔ x ≠ ⊥`, inducing `R = (pushforwardModel (nonzeroHom H), Formula.dneg)` and an
   exact 2-categorical adjunction `LogSysAdjunction L R`.
3. `threeCHA` is nontrivial, non-Boolean (`mid ∨ ¬mid = mid ≠ top`), and `BotCompletelyMeetPrime`,
   with an explicit countermodel to excluded middle `r ∨ ¬r`.
4. Exact obstructions on `fourCHA` (no `f ⊣ ι`) and on `topModelFunctor` over `threeCHA`
   (using `nonzeroHom threeCHA` to force `N_mid ⊨ χ → N_top ⊨ χ` for every sentence `χ`).
-/

namespace OMA.S_mo_58682_Proof

open OMA.S_mo_58682

/-! ### 1. Generic Pushforward Along a Complete Heyting Algebra Homomorphism -/

/-- Pushforward of models along a complete Heyting algebra homomorphism `φ : H → K`. -/
def pushModel {H K : CompleteHeytingAlg} {Sig : Signature}
    (φ : CHAHom H K) (M : HModel H Sig) : HModel K Sig where
  carrier := M.carrier
  funcInterp := M.funcInterp
  relInterp r args := φ.toFun (M.relInterp r args)

private lemma chaHom_mono {H K : CompleteHeytingAlg} (φ : CHAHom H K)
    {x y : H.carrier} (h : H.le x y) : K.le (φ.toFun x) (φ.toFun y) := by
  have hinf : H.inf x y = x := H.le_antisymm (H.inf_le_left x y) (H.le_inf (H.le_refl x) h)
  have h1 : K.inf (φ.toFun x) (φ.toFun y) = φ.toFun x := by
    rw [← φ.map_inf, hinf]
  rw [← h1]
  exact K.inf_le_right _ _

/-- Model functor `φ_* : Mod_H(Sig) → Mod_K(Sig)` induced by `φ : CHAHom H K`. -/
def pushModelFunctor {H K : CompleteHeytingAlg} (Sig : Signature) (φ : CHAHom H K) :
    ModelFunctor H K Sig where
  obj := pushModel φ
  map h :=
    { toFun := h.toFun
      map_func := h.map_func
      map_rel := fun r args => chaHom_mono φ (h.map_rel r args) }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma evalTerm_pushModel {H K : CompleteHeytingAlg} {Sig : Signature} {n : Nat}
    (φ : CHAHom H K) (M : HModel H Sig) (ρ : Fin n → M.carrier) (t : Term Sig n) :
    evalTerm (pushModel φ M) ρ t = evalTerm M ρ t := by
  induction t with
  | var i => rfl
  | func f args ih =>
    simp only [evalTerm, pushModel]
    congr 1
    funext i
    exact ih i

private lemma evalFormula_pushModel {H K : CompleteHeytingAlg} {Sig : Signature}
    (φ : CHAHom H K) {n : Nat} (M : HModel H Sig) (ρ : Fin n → M.carrier) (ψ : Formula Sig n) :
    evalFormula (pushModel φ M) ρ ψ = φ.toFun (evalFormula M ρ ψ) := by
  induction ψ with
  | bot => exact φ.map_bot.symm
  | top => exact φ.map_top.symm
  | rel r args =>
    simp only [evalFormula, pushModel]
    congr 1
    congr 1
    funext i
    exact evalTerm_pushModel φ M ρ (args i)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [evalFormula, ih₁, ih₂, φ.map_inf]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [evalFormula, ih₁, ih₂, φ.map_sup]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [evalFormula, ih₁, ih₂, φ.map_himp]
  | all ψ ih =>
    simp only [evalFormula, φ.map_sInf]
    congr 1
    funext y
    apply propext
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨evalFormula M (extendEnv ρ a) ψ, ⟨a, rfl⟩, (ih (extendEnv ρ a)).symm⟩
    · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, ih (extendEnv ρ a)⟩
  | ex ψ ih =>
    simp only [evalFormula, φ.map_sSup]
    congr 1
    funext y
    apply propext
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨evalFormula M (extendEnv ρ a) ψ, ⟨a, rfl⟩, (ih (extendEnv ρ a)).symm⟩
    · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, ih (extendEnv ρ a)⟩

/-! ### 2. Canonical Embedding `ι : twoCHA → H` and Part 1 -/

private lemma satisfies_pushModel {H K : CompleteHeytingAlg} {Sig : Signature}
    (φ : CHAHom H K) (M : HModel H Sig) (ψ : Sentence Sig) :
    satisfies (pushModel φ M) ψ ↔ φ.toFun (evalFormula M Fin.elim0 ψ) = K.top := by
  change evalFormula (pushModel φ M) (Fin.elim0 : Fin 0 → M.carrier) ψ = K.top ↔ _
  rw [evalFormula_pushModel]

private lemma canonEmbed_false (H : CompleteHeytingAlg) : canonEmbed H False = H.bot :=
  H.le_antisymm (H.sSup_le fun _ h => False.elim (Eq.mp h.2.symm trivial)) (H.bot_le _)

private lemma canonEmbed_true (H : CompleteHeytingAlg) : canonEmbed H True = H.top :=
  H.le_antisymm (H.le_top _) (H.le_sSup ⟨rfl, rfl⟩)

private lemma canonEmbed_eq_top_iff {H : CompleteHeytingAlg} (hnt : H.Nontrivial) (p : Prop) :
    canonEmbed H p = H.top ↔ p := by
  by_cases hp : p
  · have hpt : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
    rw [hpt, canonEmbed_true]
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  · have hpf : p = False := propext ⟨hp, False.elim⟩
    rw [hpf, canonEmbed_false]
    exact ⟨fun h => (hnt h).elim, False.elim⟩

/-- `canonEmbed H` as a complete Heyting algebra homomorphism `twoCHA → H`. -/
def canonEmbedHom (H : CompleteHeytingAlg) : CHAHom twoCHA H where
  toFun := canonEmbed H
  map_bot := canonEmbed_false H
  map_top := canonEmbed_true H
  map_inf p q := by
    change Prop at p q
    by_cases hp : p <;> by_cases hq : q
    · have h1 : (p ∧ q) = True := propext ⟨fun _ => trivial, fun _ => ⟨hp, hq⟩⟩
      have h2 : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
      have h3 : q = True := propext ⟨fun _ => trivial, fun _ => hq⟩
      change canonEmbed H (p ∧ q) = H.inf (canonEmbed H p) (canonEmbed H q)
      rw [h1, h2, h3, canonEmbed_true]
      exact (H.le_antisymm (H.inf_le_left _ _) (H.le_inf (H.le_refl _) (H.le_refl _))).symm
    · have h1 : (p ∧ q) = False := propext ⟨fun h => hq h.2, False.elim⟩
      have h3 : q = False := propext ⟨hq, False.elim⟩
      change canonEmbed H (p ∧ q) = H.inf (canonEmbed H p) (canonEmbed H q)
      rw [h1, h3, canonEmbed_false]
      exact (H.le_antisymm (H.inf_le_right _ _) (H.bot_le _)).symm
    · have h1 : (p ∧ q) = False := propext ⟨fun h => hp h.1, False.elim⟩
      have h2 : p = False := propext ⟨hp, False.elim⟩
      change canonEmbed H (p ∧ q) = H.inf (canonEmbed H p) (canonEmbed H q)
      rw [h1, h2, canonEmbed_false]
      exact (H.le_antisymm (H.inf_le_left _ _) (H.bot_le _)).symm
    · have h1 : (p ∧ q) = False := propext ⟨fun h => hp h.1, False.elim⟩
      have h2 : p = False := propext ⟨hp, False.elim⟩
      change canonEmbed H (p ∧ q) = H.inf (canonEmbed H p) (canonEmbed H q)
      rw [h1, h2, canonEmbed_false]
      exact (H.le_antisymm (H.inf_le_left _ _) (H.bot_le _)).symm
  map_sup p q := by
    change Prop at p q
    by_cases hp : p
    · have h1 : (p ∨ q) = True := propext ⟨fun _ => trivial, fun _ => Or.inl hp⟩
      have h2 : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
      change canonEmbed H (p ∨ q) = H.sup (canonEmbed H p) (canonEmbed H q)
      rw [h1, h2, canonEmbed_true]
      exact (H.le_antisymm (H.le_top _) (H.le_sup_left _ _)).symm
    · by_cases hq : q
      · have h1 : (p ∨ q) = True := propext ⟨fun _ => trivial, fun _ => Or.inr hq⟩
        have h3 : q = True := propext ⟨fun _ => trivial, fun _ => hq⟩
        change canonEmbed H (p ∨ q) = H.sup (canonEmbed H p) (canonEmbed H q)
        rw [h1, h3, canonEmbed_true]
        exact (H.le_antisymm (H.le_top _) (H.le_sup_right _ _)).symm
      · have h1 : (p ∨ q) = False := propext ⟨fun h => h.elim hp hq, False.elim⟩
        have h2 : p = False := propext ⟨hp, False.elim⟩
        have h3 : q = False := propext ⟨hq, False.elim⟩
        change canonEmbed H (p ∨ q) = H.sup (canonEmbed H p) (canonEmbed H q)
        rw [h1, h2, h3, canonEmbed_false]
        exact (H.le_antisymm (H.sup_le (H.le_refl _) (H.le_refl _)) (H.bot_le _)).symm
  map_himp p q := by
    change Prop at p q
    by_cases hp : p
    · by_cases hq : q
      · have h1 : (p → q) = True := propext ⟨fun _ => trivial, fun _ _ => hq⟩
        have h2 : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
        have h3 : q = True := propext ⟨fun _ => trivial, fun _ => hq⟩
        change canonEmbed H (p → q) = H.himp (canonEmbed H p) (canonEmbed H q)
        rw [h1, h2, h3, canonEmbed_true]
        exact (H.le_antisymm (H.le_top _) ((H.himp_spec _ _ _).mp (H.le_top _))).symm
      · have h1 : (p → q) = False := propext ⟨fun h => hq (h hp), False.elim⟩
        have h2 : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
        have h3 : q = False := propext ⟨hq, False.elim⟩
        change canonEmbed H (p → q) = H.himp (canonEmbed H p) (canonEmbed H q)
        rw [h1, h2, h3, canonEmbed_false, canonEmbed_true]
        have hle : H.le (H.himp H.top H.bot) H.bot := by
          have hinf := (H.himp_spec (H.himp H.top H.bot) H.top H.bot).mpr (H.le_refl _)
          exact H.le_trans (H.le_inf (H.le_refl _) (H.le_top _)) hinf
        exact (H.le_antisymm hle (H.bot_le _)).symm
    · have h1 : (p → q) = True := propext ⟨fun _ => trivial, fun _ h => (hp h).elim⟩
      have h2 : p = False := propext ⟨hp, False.elim⟩
      change canonEmbed H (p → q) = H.himp (canonEmbed H p) (canonEmbed H q)
      rw [h1, h2, canonEmbed_true, canonEmbed_false]
      exact (H.le_antisymm (H.le_top _) ((H.himp_spec _ _ _).mp (H.le_trans (H.inf_le_right _ _) (H.bot_le _)))).symm
  map_sInf S := by
    by_cases hall : ∀ p, S p → p
    · have h1 : (∀ p, S p → p) = True := propext ⟨fun _ => trivial, fun _ => hall⟩
      change canonEmbed H (∀ p, S p → p) = H.sInf (fun y => ∃ p, S p ∧ canonEmbed H p = y)
      rw [h1, canonEmbed_true]
      apply H.le_antisymm
      · apply H.le_sInf
        rintro y ⟨p, hp, rfl⟩
        have hpt : p = True := propext ⟨fun _ => trivial, fun _ => hall p hp⟩
        rw [hpt, canonEmbed_true]
        exact H.le_refl _
      · exact H.le_top _
    · have h1 : (∀ p, S p → p) = False := propext ⟨hall, False.elim⟩
      change canonEmbed H (∀ p, S p → p) = H.sInf (fun y => ∃ p, S p ∧ canonEmbed H p = y)
      rw [h1, canonEmbed_false]
      apply H.le_antisymm (H.bot_le _)
      have hex : ∃ p, S p ∧ ¬ p := by
        by_contra h
        exact hall fun p hp => by by_contra hnp; exact h ⟨p, hp, hnp⟩
      rcases hex with ⟨p, hp, hnp⟩
      have hpf : p = False := propext ⟨hnp, False.elim⟩
      have hmem : ∃ q, S q ∧ canonEmbed H q = H.bot := ⟨p, hp, by rw [hpf, canonEmbed_false]⟩
      exact H.sInf_le hmem
  map_sSup S := by
    by_cases hex : ∃ p, S p ∧ p
    · have h1 : (∃ p, S p ∧ p) = True := propext ⟨fun _ => trivial, fun _ => hex⟩
      change canonEmbed H (∃ p, S p ∧ p) = H.sSup (fun y => ∃ p, S p ∧ canonEmbed H p = y)
      rw [h1, canonEmbed_true]
      apply H.le_antisymm _ (H.le_top _)
      rcases hex with ⟨p, hp, hpv⟩
      have hpt : p = True := propext ⟨fun _ => trivial, fun _ => hpv⟩
      exact H.le_sSup ⟨p, hp, by rw [hpt, canonEmbed_true]⟩
    · have h1 : (∃ p, S p ∧ p) = False := propext ⟨hex, False.elim⟩
      change canonEmbed H (∃ p, S p ∧ p) = H.sSup (fun y => ∃ p, S p ∧ canonEmbed H p = y)
      rw [h1, canonEmbed_false]
      apply H.le_antisymm (H.bot_le _)
      apply H.sSup_le
      rintro y ⟨p, hp, rfl⟩
      have hnp : ¬ p := fun hpv => hex ⟨p, hp, hpv⟩
      have hpf : p = False := propext ⟨hnp, False.elim⟩
      rw [hpf, canonEmbed_false]
      exact H.le_refl _

/-- Canonical logical system morphism `L : L_H(Sig) → L_2(Sig)` with `L.logF = id`. -/
noncomputable def canonMorphL {H : CompleteHeytingAlg} (Sig : Signature) (hnt : H.Nontrivial) :
    LogSysMorphism H twoCHA Sig where
  modF := pushModelFunctor Sig (canonEmbedHom H)
  logF := id
  logF_mono {φ ψ} h M hM := by
    have hsat : satisfies (pushModel (canonEmbedHom H) M) φ := by
      rw [satisfies_pushModel]
      change canonEmbed H (evalFormula M Fin.elim0 φ) = H.top
      rw [show (evalFormula M Fin.elim0 φ : Prop) = True from hM, canonEmbed_true H]
    have hres := h (pushModel (canonEmbedHom H) M) hsat
    rw [satisfies_pushModel] at hres
    have hres' : canonEmbed H (evalFormula M Fin.elim0 ψ) = H.top := hres
    exact propext ⟨fun _ => trivial, fun _ => (canonEmbed_eq_top_iff hnt _).mp hres'⟩
  sat_compat M φ := by
    change satisfies M φ ↔ satisfies (pushModel (canonEmbedHom H) M) φ
    rw [satisfies_pushModel]
    exact ⟨fun h => (canonEmbed_eq_top_iff hnt _).mpr (of_eq_true h),
           fun h => eq_true ((canonEmbed_eq_top_iff hnt _).mp h)⟩

/-! ### 3. Left Adjoint `f : H → twoCHA` (`x ≠ ⊥`) and Part 2 (2-Categorical Adjunction) -/

private lemma bot_meet_prime {H : CompleteHeytingAlg} (hmp : H.BotCompletelyMeetPrime)
    {x y : H.carrier} (h : H.inf x y = H.bot) : x = H.bot ∨ y = H.bot := by
  let S : H.carrier → Prop := fun z => z = x ∨ z = y
  have hsInf : H.sInf S = H.bot := by
    apply H.le_antisymm _ (H.bot_le _)
    rw [← h]
    exact H.le_inf (H.sInf_le (Or.inl rfl)) (H.sInf_le (Or.inr rfl))
  rcases hmp S hsInf with hb | hb
  · exact Or.inl hb.symm
  · exact Or.inr hb.symm

private lemma himp_bot_eq_bot_iff {H : CompleteHeytingAlg} (hnt : H.Nontrivial)
    (hmp : H.BotCompletelyMeetPrime) (x : H.carrier) :
    H.himp x H.bot = H.bot ↔ x ≠ H.bot := by
  constructor
  · intro h hx
    rw [hx] at h
    have htop : H.himp H.bot H.bot = H.top :=
      H.le_antisymm (H.le_top _) ((H.himp_spec _ _ _).mp (H.inf_le_right _ _))
    exact hnt (htop.symm.trans h).symm
  · intro hx
    have hinf : H.inf x (H.himp x H.bot) = H.bot := by
      apply H.le_antisymm _ (H.bot_le _)
      have h1 := (H.himp_spec (H.himp x H.bot) x H.bot).mpr (H.le_refl _)
      exact H.le_trans (H.le_inf (H.inf_le_right _ _) (H.inf_le_left _ _)) h1
    rcases bot_meet_prime hmp hinf with h1 | h2
    · exact (hx h1).elim
    · exact h2

/-- When `H` is nontrivial and `BotCompletelyMeetPrime`, `x ↦ (x ≠ ⊥)` is a `CHAHom H twoCHA`. -/
def nonzeroHom {H : CompleteHeytingAlg} (hnt : H.Nontrivial) (hmp : H.BotCompletelyMeetPrime) :
    CHAHom H twoCHA where
  toFun x := x ≠ H.bot
  map_bot := propext ⟨fun h => h rfl, False.elim⟩
  map_top := propext ⟨fun _ => trivial, fun _ h => hnt h.symm⟩
  map_inf x y := propext
    ⟨fun h => ⟨fun hx => h (H.le_antisymm (hx ▸ H.inf_le_left x y) (H.bot_le _)),
               fun hy => h (H.le_antisymm (hy ▸ H.inf_le_right x y) (H.bot_le _))⟩,
     fun ⟨hx, hy⟩ h => (bot_meet_prime hmp h).elim hx hy⟩
  map_sup x y := propext
    ⟨fun h => by
      by_contra hne
      have hx : x = H.bot := by by_contra h1; exact hne (Or.inl h1)
      have hy : y = H.bot := by by_contra h2; exact hne (Or.inr h2)
      exact h (H.le_antisymm (H.sup_le (hx ▸ H.le_refl _) (hy ▸ H.le_refl _)) (H.bot_le _)),
     fun h hsup => h.elim
       (fun hx => hx (H.le_antisymm (hsup ▸ H.le_sup_left x y) (H.bot_le _)))
       (fun hy => hy (H.le_antisymm (hsup ▸ H.le_sup_right x y) (H.bot_le _)))⟩
  map_himp x y := propext
    ⟨fun h hx => by
      intro hy
      rw [hy] at h
      exact h ((himp_bot_eq_bot_iff hnt hmp x).mpr hx),
     fun h hbot => by
      by_cases hx : x = H.bot
      · rw [hx] at hbot
        have htop : H.himp H.bot y = H.top :=
          H.le_antisymm (H.le_top _) ((H.himp_spec _ _ _).mp (H.le_trans (H.inf_le_right _ _) (H.bot_le _)))
        exact hnt (htop.symm.trans hbot).symm
      · have hy := h hx
        have hle : H.le y (H.himp x y) := (H.himp_spec y x y).mp (H.inf_le_left _ _)
        rw [hbot] at hle
        exact hy (H.le_antisymm hle (H.bot_le _))⟩
  map_sInf S := propext
    ⟨fun h p ⟨x, hx, hxp⟩ => by
      rw [← hxp]
      intro hxb
      exact h (H.le_antisymm (hxb ▸ H.sInf_le hx) (H.bot_le _)),
     fun h hbot => by
      have hb : S H.bot := hmp S hbot
      exact h (H.bot ≠ H.bot) ⟨H.bot, hb, rfl⟩ rfl⟩
  map_sSup S := propext
    ⟨fun h => by
      by_contra hne
      apply h
      apply H.le_antisymm _ (H.bot_le _)
      apply H.sSup_le
      intro x hx
      by_contra hnb
      have hxb : x ≠ H.bot := fun heq => hnb (heq ▸ H.le_refl _)
      exact hne ⟨x ≠ H.bot, ⟨x, hx, rfl⟩, hxb⟩,
     fun ⟨_, ⟨x, hx, rfl⟩, hxb⟩ hbot =>
      hxb (H.le_antisymm (hbot ▸ H.le_sSup hx) (H.bot_le _))⟩

private lemma dneg_eq_top_iff {H : CompleteHeytingAlg} (hnt : H.Nontrivial)
    (hmp : H.BotCompletelyMeetPrime) (x : H.carrier) :
    H.himp (H.himp x H.bot) H.bot = H.top ↔ x ≠ H.bot := by
  constructor
  · intro h
    rw [← himp_bot_eq_bot_iff hnt hmp]
    have hle : H.le (H.himp x H.bot) H.bot := by
      have h1 := (H.himp_spec H.top (H.himp x H.bot) H.bot).mpr (h ▸ H.le_refl _)
      exact H.le_trans (H.le_inf (H.le_top _) (H.le_refl _)) h1
    exact H.le_antisymm hle (H.bot_le _)
  · intro hx
    rw [(himp_bot_eq_bot_iff hnt hmp x).mpr hx]
    exact H.le_antisymm (H.le_top _) ((H.himp_spec _ _ _).mp (H.inf_le_right _ _))

/-- Right-adjoint logical system morphism `R = (f_*, ¬¬) : L_2(Sig) → L_H(Sig)`. -/
noncomputable def dnegMorphR {H : CompleteHeytingAlg} (Sig : Signature)
    (hnt : H.Nontrivial) (hmp : H.BotCompletelyMeetPrime) :
    LogSysMorphism twoCHA H Sig where
  modF := pushModelFunctor Sig (nonzeroHom hnt hmp)
  logF := Formula.dneg
  logF_mono {φ ψ} h M hM := by
    simp only [satisfies, Formula.dneg, Formula.neg, evalFormula] at hM ⊢
    rw [dneg_eq_top_iff hnt hmp] at hM ⊢
    have h1 : satisfies (pushModel (nonzeroHom hnt hmp) M) φ := by
      rw [satisfies_pushModel]
      exact propext ⟨fun _ => trivial, fun _ => hM⟩
    have h2 := h (pushModel (nonzeroHom hnt hmp) M) h1
    rw [satisfies_pushModel] at h2
    exact of_eq_true h2
  sat_compat M φ := by
    change satisfies M (Formula.dneg φ) ↔ satisfies (pushModel (nonzeroHom hnt hmp) M) φ
    rw [satisfies_pushModel]
    simp only [satisfies, Formula.dneg, Formula.neg, evalFormula]
    rw [dneg_eq_top_iff hnt hmp]
    change (evalFormula M Fin.elim0 φ ≠ H.bot) ↔ ((evalFormula M Fin.elim0 φ ≠ H.bot) = True)
    rw [eq_iff_iff, iff_true]

/-- Exact 2-categorical adjunction `canonMorphL ⊣ dnegMorphR`. -/
def canonAdjunction {H : CompleteHeytingAlg} (Sig : Signature)
    (hnt : H.Nontrivial) (hmp : H.BotCompletelyMeetPrime) :
    LogSysAdjunction (canonMorphL Sig hnt) (dnegMorphR Sig hnt hmp) where
  etaMod M :=
    { toFun := id
      map_func := fun _ _ => rfl
      map_rel := fun r args => by
        change H.le (M.relInterp r args) (canonEmbed H (M.relInterp r args ≠ H.bot))
        by_cases h : M.relInterp r args = H.bot
        · rw [h]; exact H.bot_le _
        · have ht : (M.relInterp r args ≠ H.bot) = True := propext ⟨fun _ => trivial, fun _ => h⟩
          rw [ht, canonEmbed_true]
          exact H.le_top _ }
  etaMod_nat _ := rfl
  epsMod N :=
    { toFun := id
      map_func := fun _ _ => rfl
      map_rel := fun r args h => by
        change canonEmbed H (N.relInterp r args) ≠ H.bot at h
        by_contra hnp
        have hf : N.relInterp r args = False := propext ⟨hnp, False.elim⟩
        exact h (by rw [hf, canonEmbed_false]) }
  epsMod_nat _ := rfl
  triangle_left_mod _ := rfl
  triangle_right_mod _ := rfl
  etaLog φ M hM := by
    change satisfies M φ at hM
    change satisfies M (Formula.dneg φ)
    simp only [satisfies, Formula.dneg, Formula.neg, evalFormula] at hM ⊢
    rw [hM, dneg_eq_top_iff hnt hmp]
    exact hnt.symm
  epsLog ψ M hM := by
    change satisfies M (Formula.dneg ψ) at hM
    simp only [satisfies, Formula.dneg, Formula.neg, evalFormula] at hM ⊢
    have h1 : (evalFormula M Fin.elim0 ψ → False) → False := of_eq_true hM
    exact propext ⟨fun _ => trivial, fun _ => by by_contra h; exact h1 h⟩

/-! ### 4. Concrete Witness `threeCHA` (Part 3) and Exact Obstructions (Part 4) -/

private lemma threeCHA_props :
    threeCHA.Nontrivial ∧ ¬ threeCHA.IsBoolean ∧ threeCHA.BotCompletelyMeetPrime := by
  refine ⟨fun h => Three.noConfusion h, fun hbool => ?_, fun S hS => ?_⟩
  · have h := hbool .mid
    exact Three.noConfusion h
  · by_contra hnb
    change ¬ S Three.bot at hnb
    by_cases hm : S .mid
    · simp [threeCHA, hm] at hS; exact hnb hS
    · simp [threeCHA, hm] at hS; exact hnb hS

private lemma threeCHA_lem_sep (Sig : Signature) (r : Sig.Rel) (hr : Sig.relArity r = 0) :
    let atom : Sentence Sig := Formula.rel r (fun i => (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim)
    entails twoCHA Sig Formula.top (Formula.or atom atom.neg) ∧
    ¬ entails threeCHA Sig Formula.top (Formula.or atom atom.neg) := by
  intro atom
  constructor
  · intro M _
    simp only [satisfies, evalFormula, Formula.neg, atom]
    exact propext ⟨fun _ => trivial, fun _ => Classical.em _⟩
  · intro hent
    let M : HModel threeCHA Sig :=
      { carrier := Unit
        funcInterp := fun _ _ => ()
        relInterp := fun _ _ => Three.mid }
    have hsat := hent M rfl
    simp only [satisfies, evalFormula, Formula.neg, atom, M, threeCHA] at hsat
    exact Three.noConfusion hsat

private lemma fourCHA_obstruction :
    ∀ f : CHAHom fourCHA twoCHA,
      ¬ ∀ (x : fourCHA.carrier) (p : twoCHA.carrier),
        (f.toFun x → p) ↔ fourCHA.le x (canonEmbed fourCHA p) := by
  intro f hadj
  have hf_iff : ∀ x, f.toFun x ↔ x ≠ fourCHA.bot := fun x => by
    have h0 := hadj x False
    rw [canonEmbed_false] at h0
    constructor
    · intro hfx hbot
      have hle : fourCHA.le x fourCHA.bot := hbot ▸ fourCHA.le_refl _
      exact h0.mpr hle hfx
    · intro hne
      by_contra hnf
      have hle : fourCHA.le x fourCHA.bot := h0.mp (fun h => (hnf h).elim)
      exact hne (fourCHA.le_antisymm hle (fourCHA.bot_le _))
  let a : fourCHA.carrier := (true, false)
  let b : fourCHA.carrier := (false, true)
  have ha : a ≠ fourCHA.bot := fun h => Bool.noConfusion (congrArg Prod.fst h)
  have hb : b ≠ fourCHA.bot := fun h => Bool.noConfusion (congrArg Prod.snd h)
  have h1 : f.toFun a := (hf_iff a).mpr ha
  have h2 : f.toFun b := (hf_iff b).mpr hb
  have hinf : f.toFun (fourCHA.inf a b) := by
    rw [f.map_inf]
    exact ⟨h1, h2⟩
  have hbot : fourCHA.inf a b = fourCHA.bot := rfl
  rw [hbot, f.map_bot] at hinf
  exact hinf

private lemma topModelFunctor_obstruction (Sig : Signature) (r : Sig.Rel) (hr : Sig.relArity r = 0) :
    ¬ ∃ R : LogSysMorphism twoCHA threeCHA Sig, R.modF = topModelFunctor Sig := by
  rintro ⟨R, hR⟩
  let atom : Sentence Sig := Formula.rel r (fun i => (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim)
  let Nmid : HModel threeCHA Sig :=
    { carrier := Unit, funcInterp := fun _ _ => (), relInterp := fun _ _ => Three.mid }
  let Ntop : HModel threeCHA Sig :=
    { carrier := Unit, funcInterp := fun _ _ => (), relInterp := fun _ _ => Three.top }
  have hmid_sat : satisfies Nmid (R.logF atom.neg) := by
    rw [R.sat_compat Nmid atom.neg, hR]
    simp only [satisfies, topModelFunctor, evalFormula, Formula.neg, atom, Nmid]
    exact propext ⟨fun _ => trivial, fun _ h => Three.noConfusion h⟩
  have htop_nsat : ¬ satisfies Ntop (R.logF atom.neg) := by
    rw [R.sat_compat Ntop atom.neg, hR]
    simp only [satisfies, topModelFunctor, evalFormula, Formula.neg, atom, Ntop]
    intro h
    exact (of_eq_true h) rfl
  have h3 := threeCHA_props
  let f3 := nonzeroHom h3.1 h3.2.2
  have hf_eq : pushModel f3 Nmid = pushModel f3 Ntop := by
    simp only [pushModel, Nmid, Ntop, f3, nonzeroHom]
    congr 1
    funext r' args
    exact propext ⟨fun _ h => Three.noConfusion h, fun _ h => Three.noConfusion h⟩
  have hpush_mid : satisfies (pushModel f3 Nmid) (R.logF atom.neg) := by
    rw [satisfies_pushModel, hmid_sat, f3.map_top]
  rw [hf_eq] at hpush_mid
  have hcanon : pushModel (canonEmbedHom threeCHA) (pushModel f3 Ntop) = Ntop := by
    simp only [pushModel, Ntop, f3, nonzeroHom, canonEmbedHom]
    congr 1
    funext r' args
    have ht : (Three.top ≠ threeCHA.bot) = True :=
      propext ⟨fun _ => trivial, fun _ h => Three.noConfusion h⟩
    change canonEmbed threeCHA (Three.top ≠ threeCHA.bot) = Three.top
    rw [ht, canonEmbed_true]; rfl
  have htop_sat : satisfies Ntop (R.logF atom.neg) := by
    rw [← hcanon]
    refine (satisfies_pushModel (canonEmbedHom threeCHA) (pushModel f3 Ntop) (R.logF atom.neg)).mpr ?_
    exact (congrArg (canonEmbed threeCHA) hpush_mid).trans (canonEmbed_true threeCHA)
  exact htop_nsat htop_sat

end OMA.S_mo_58682_Proof

theorem OMA.solution : type_of% @OMA.S_mo_58682.main :=
  ⟨fun _ Sig hnt => ⟨OMA.S_mo_58682_Proof.canonMorphL Sig hnt, rfl⟩,
   fun _ Sig hnt hmp =>
     ⟨OMA.S_mo_58682_Proof.canonMorphL Sig hnt,
      OMA.S_mo_58682_Proof.dnegMorphR Sig hnt hmp,
      rfl, rfl, ⟨OMA.S_mo_58682_Proof.canonAdjunction Sig hnt hmp⟩⟩,
   ⟨OMA.S_mo_58682_Proof.threeCHA_props.1,
    OMA.S_mo_58682_Proof.threeCHA_props.2.1,
    OMA.S_mo_58682_Proof.threeCHA_props.2.2,
    OMA.S_mo_58682_Proof.threeCHA_lem_sep⟩,
   ⟨OMA.S_mo_58682_Proof.fourCHA_obstruction,
    OMA.S_mo_58682_Proof.topModelFunctor_obstruction⟩⟩
