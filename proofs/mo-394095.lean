import OMAStatements.S_mo_394095

namespace OMA.P_mo_394095

open OMA.S_mo_394095

/-! ### Part 1: Autosubst renaming/substitution & Church-Rosser for PTS `β`-reduction -/

private lemma liftRen_ext {ξ₁ ξ₂ : Nat → Nat} (h : ∀ n, ξ₁ n = ξ₂ n) :
    ∀ n, liftRen ξ₁ n = liftRen ξ₂ n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (h n)

private lemma ren_ext {S : Type} {ξ₁ ξ₂ : Nat → Nat} (h : ∀ n, ξ₁ n = ξ₂ n) :
    ∀ t : Term S, ren ξ₁ t = ren ξ₂ t
  | .var n => congrArg Term.var (h n)
  | .sort _ => rfl
  | .app f a => congrArg₂ Term.app (ren_ext h f) (ren_ext h a)
  | .lam A t => congrArg₂ Term.lam (ren_ext h A) (ren_ext (liftRen_ext h) t)
  | .pi A B => congrArg₂ Term.pi (ren_ext h A) (ren_ext (liftRen_ext h) B)

private lemma liftRen_comp (ξ₁ ξ₂ : Nat → Nat) :
    ∀ n, liftRen ξ₂ (liftRen ξ₁ n) = liftRen (fun k => ξ₂ (ξ₁ k)) n
  | 0 => rfl
  | _ + 1 => rfl

private lemma ren_comp {S : Type} (ξ₁ ξ₂ : Nat → Nat) :
    ∀ t : Term S, ren ξ₂ (ren ξ₁ t) = ren (fun n => ξ₂ (ξ₁ n)) t
  | .var _ => rfl
  | .sort _ => rfl
  | .app f a => congrArg₂ Term.app (ren_comp ξ₁ ξ₂ f) (ren_comp ξ₁ ξ₂ a)
  | .lam A t => congrArg₂ Term.lam (ren_comp ξ₁ ξ₂ A)
      ((ren_comp (liftRen ξ₁) (liftRen ξ₂) t).trans (ren_ext (liftRen_comp ξ₁ ξ₂) t))
  | .pi A B => congrArg₂ Term.pi (ren_comp ξ₁ ξ₂ A)
      ((ren_comp (liftRen ξ₁) (liftRen ξ₂) B).trans (ren_ext (liftRen_comp ξ₁ ξ₂) B))

private lemma liftSub_ext {S : Type} {σ₁ σ₂ : Nat → Term S} (h : ∀ n, σ₁ n = σ₂ n) :
    ∀ n, liftSub σ₁ n = liftSub σ₂ n
  | 0 => rfl
  | n + 1 => congrArg (ren Nat.succ) (h n)

private lemma sub_ext {S : Type} {σ₁ σ₂ : Nat → Term S} (h : ∀ n, σ₁ n = σ₂ n) :
    ∀ t : Term S, sub σ₁ t = sub σ₂ t
  | .var n => h n
  | .sort _ => rfl
  | .app f a => congrArg₂ Term.app (sub_ext h f) (sub_ext h a)
  | .lam A t => congrArg₂ Term.lam (sub_ext h A) (sub_ext (liftSub_ext h) t)
  | .pi A B => congrArg₂ Term.pi (sub_ext h A) (sub_ext (liftSub_ext h) B)

private lemma liftSub_ren {S : Type} (σ : Nat → Term S) (ξ : Nat → Nat) :
    ∀ n, liftSub σ (liftRen ξ n) = liftSub (fun k => σ (ξ k)) n
  | 0 => rfl
  | _ + 1 => rfl

private lemma sub_ren {S : Type} (σ : Nat → Term S) (ξ : Nat → Nat) :
    ∀ t : Term S, sub σ (ren ξ t) = sub (fun n => σ (ξ n)) t
  | .var _ => rfl
  | .sort _ => rfl
  | .app f a => congrArg₂ Term.app (sub_ren σ ξ f) (sub_ren σ ξ a)
  | .lam A t => congrArg₂ Term.lam (sub_ren σ ξ A)
      ((sub_ren (liftSub σ) (liftRen ξ) t).trans (sub_ext (liftSub_ren σ ξ) t))
  | .pi A B => congrArg₂ Term.pi (sub_ren σ ξ A)
      ((sub_ren (liftSub σ) (liftRen ξ) B).trans (sub_ext (liftSub_ren σ ξ) B))

private lemma ren_liftSub {S : Type} (ξ : Nat → Nat) (σ : Nat → Term S) :
    ∀ n, ren (liftRen ξ) (liftSub σ n) = liftSub (fun k => ren ξ (σ k)) n
  | 0 => rfl
  | n + 1 => (ren_comp Nat.succ (liftRen ξ) (σ n)).trans (ren_comp ξ Nat.succ (σ n)).symm

private lemma ren_sub {S : Type} (ξ : Nat → Nat) (σ : Nat → Term S) :
    ∀ t : Term S, ren ξ (sub σ t) = sub (fun n => ren ξ (σ n)) t
  | .var _ => rfl
  | .sort _ => rfl
  | .app f a => congrArg₂ Term.app (ren_sub ξ σ f) (ren_sub ξ σ a)
  | .lam A t => congrArg₂ Term.lam (ren_sub ξ σ A)
      ((ren_sub (liftRen ξ) (liftSub σ) t).trans (sub_ext (ren_liftSub ξ σ) t))
  | .pi A B => congrArg₂ Term.pi (ren_sub ξ σ A)
      ((ren_sub (liftRen ξ) (liftSub σ) B).trans (sub_ext (ren_liftSub ξ σ) B))

private lemma liftSub_comp {S : Type} (σ τ : Nat → Term S) :
    ∀ n, sub (liftSub τ) (liftSub σ n) = liftSub (fun k => sub τ (σ k)) n
  | 0 => rfl
  | n + 1 => (sub_ren (liftSub τ) Nat.succ (σ n)).trans (ren_sub Nat.succ τ (σ n)).symm

private lemma sub_comp {S : Type} (σ τ : Nat → Term S) :
    ∀ t : Term S, sub τ (sub σ t) = sub (fun n => sub τ (σ n)) t
  | .var _ => rfl
  | .sort _ => rfl
  | .app f a => congrArg₂ Term.app (sub_comp σ τ f) (sub_comp σ τ a)
  | .lam A t => congrArg₂ Term.lam (sub_comp σ τ A)
      ((sub_comp (liftSub σ) (liftSub τ) t).trans (sub_ext (liftSub_comp σ τ) t))
  | .pi A B => congrArg₂ Term.pi (sub_comp σ τ A)
      ((sub_comp (liftSub σ) (liftSub τ) B).trans (sub_ext (liftSub_comp σ τ) B))

private lemma ren_subst0 {S : Type} (ξ : Nat → Nat) (u t : Term S) :
    ren ξ (subst0 u t) = subst0 (ren ξ u) (ren (liftRen ξ) t) := by
  unfold subst0
  rw [ren_sub, sub_ren]
  apply sub_ext
  intro n
  cases n <;> rfl

private lemma sub_subst0 {S : Type} (σ : Nat → Term S) (u t : Term S) :
    sub σ (subst0 u t) = subst0 (sub σ u) (sub (liftSub σ) t) := by
  unfold subst0
  rw [sub_comp, sub_comp]
  apply sub_ext
  intro n
  cases n with
  | zero => rfl
  | succ k =>
    show σ k = sub (fun n => match n with | 0 => sub σ u | m + 1 => Term.var m) (ren Nat.succ (σ k))
    rw [sub_ren]
    have hvar : ∀ s : Term S, sub Term.var s = s := by
      intro s
      induction s with
      | var _ => rfl
      | sort _ => rfl
      | app f a ihf iha => exact congrArg₂ Term.app ihf iha
      | lam A t ihA iht =>
        refine congrArg₂ Term.lam ihA ?_
        have hlift : ∀ n, liftSub (Term.var (S := S)) n = Term.var n := by
          intro n; cases n <;> rfl
        rw [sub_ext hlift t, iht]
      | pi A B ihA ihB =>
        refine congrArg₂ Term.pi ihA ?_
        have hlift : ∀ n, liftSub (Term.var (S := S)) n = Term.var n := by
          intro n; cases n <;> rfl
        rw [sub_ext hlift B, ihB]
    exact (hvar (σ k)).symm

/-- Tait-Martin-Löf parallel `β`-reduction. -/
private inductive ParRed {S : Type} : Term S → Term S → Prop
  | var (n : Nat) : ParRed (.var n) (.var n)
  | sort (s : S) : ParRed (.sort s) (.sort s)
  | app {f f' a a' : Term S} : ParRed f f' → ParRed a a' → ParRed (.app f a) (.app f' a')
  | lam {A A' t t' : Term S} : ParRed A A' → ParRed t t' → ParRed (.lam A t) (.lam A' t')
  | pi {A A' B B' : Term S} : ParRed A A' → ParRed B B' → ParRed (.pi A B) (.pi A' B')
  | beta {A t t' u u' : Term S} :
      ParRed t t' → ParRed u u' → ParRed (.app (.lam A t) u) (subst0 u' t')

private lemma parRed_refl {S : Type} : ∀ t : Term S, ParRed t t
  | .var n => ParRed.var n
  | .sort s => ParRed.sort s
  | .app f a => ParRed.app (parRed_refl f) (parRed_refl a)
  | .lam A t => ParRed.lam (parRed_refl A) (parRed_refl t)
  | .pi A B => ParRed.pi (parRed_refl A) (parRed_refl B)

private lemma betaStep_to_parRed {S : Type} {t u : Term S} (h : BetaStep t u) : ParRed t u := by
  induction h with
  | beta A t u => exact ParRed.beta (parRed_refl t) (parRed_refl u)
  | appL _ ih => exact ParRed.app ih (parRed_refl _)
  | appR _ ih => exact ParRed.app (parRed_refl _) ih
  | lamL _ ih => exact ParRed.lam ih (parRed_refl _)
  | lamR _ ih => exact ParRed.lam (parRed_refl _) ih
  | piL _ ih => exact ParRed.pi ih (parRed_refl _)
  | piR _ ih => exact ParRed.pi (parRed_refl _) ih

private lemma betaSteps_trans {S : Type} {t u v : Term S}
    (h1 : BetaSteps t u) (h2 : BetaSteps u v) : BetaSteps t v := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact BetaSteps.step hs (ih h2)

private lemma betaSteps_app {S : Type} {f f' a a' : Term S}
    (hf : BetaSteps f f') (ha : BetaSteps a a') : BetaSteps (.app f a) (.app f' a') :=
  betaSteps_trans (u := .app f' a)
    (by
      induction hf with
      | refl _ => exact BetaSteps.refl _
      | step hs _ ih => exact BetaSteps.step (BetaStep.appL hs) ih)
    (by
      induction ha with
      | refl _ => exact BetaSteps.refl _
      | step hs _ ih => exact BetaSteps.step (BetaStep.appR hs) ih)

private lemma betaSteps_lam {S : Type} {A A' t t' : Term S}
    (hA : BetaSteps A A') (ht : BetaSteps t t') : BetaSteps (.lam A t) (.lam A' t') :=
  betaSteps_trans (u := .lam A' t)
    (by
      induction hA with
      | refl _ => exact BetaSteps.refl _
      | step hs _ ih => exact BetaSteps.step (BetaStep.lamL hs) ih)
    (by
      induction ht with
      | refl _ => exact BetaSteps.refl _
      | step hs _ ih => exact BetaSteps.step (BetaStep.lamR hs) ih)

private lemma betaSteps_pi {S : Type} {A A' B B' : Term S}
    (hA : BetaSteps A A') (hB : BetaSteps B B') : BetaSteps (.pi A B) (.pi A' B') :=
  betaSteps_trans (u := .pi A' B)
    (by
      induction hA with
      | refl _ => exact BetaSteps.refl _
      | step hs _ ih => exact BetaSteps.step (BetaStep.piL hs) ih)
    (by
      induction hB with
      | refl _ => exact BetaSteps.refl _
      | step hs _ ih => exact BetaSteps.step (BetaStep.piR hs) ih)

private lemma parRed_to_betaSteps {S : Type} {t u : Term S} (h : ParRed t u) : BetaSteps t u := by
  induction h with
  | var _ => exact BetaSteps.refl _
  | sort _ => exact BetaSteps.refl _
  | app _ _ ihf iha => exact betaSteps_app ihf iha
  | lam _ _ ihA iht => exact betaSteps_lam ihA iht
  | pi _ _ ihA ihB => exact betaSteps_pi ihA ihB
  | beta _ _ iht ihu =>
    exact betaSteps_trans
      (betaSteps_app (betaSteps_lam (BetaSteps.refl _) iht) ihu)
      (BetaSteps.step (BetaStep.beta _ _ _) (BetaSteps.refl _))

private lemma parRed_ren {S : Type} {t u : Term S} (h : ParRed t u) :
    ∀ ξ : Nat → Nat, ParRed (ren ξ t) (ren ξ u) := by
  induction h with
  | var n => intro ξ; exact ParRed.var (ξ n)
  | sort s => intro _; exact ParRed.sort s
  | app _ _ ihf iha => intro ξ; exact ParRed.app (ihf ξ) (iha ξ)
  | lam _ _ ihA iht => intro ξ; exact ParRed.lam (ihA ξ) (iht (liftRen ξ))
  | pi _ _ ihA ihB => intro ξ; exact ParRed.pi (ihA ξ) (ihB (liftRen ξ))
  | beta _ _ iht ihu =>
    intro ξ
    rw [ren_subst0]
    exact ParRed.beta (iht (liftRen ξ)) (ihu ξ)

private lemma parRed_sub {S : Type} {t u : Term S} (h : ParRed t u) :
    ∀ {σ τ : Nat → Term S}, (∀ n, ParRed (σ n) (τ n)) → ParRed (sub σ t) (sub τ u) := by
  induction h with
  | var n => intro σ τ hst; exact hst n
  | sort s => intro _ _ _; exact ParRed.sort s
  | app _ _ ihf iha => intro σ τ hst; exact ParRed.app (ihf hst) (iha hst)
  | lam _ _ ihA iht =>
    intro σ τ hst
    refine ParRed.lam (ihA hst) (iht ?_)
    intro n
    cases n with
    | zero => exact ParRed.var 0
    | succ k => exact parRed_ren (hst k) Nat.succ
  | pi _ _ ihA ihB =>
    intro σ τ hst
    refine ParRed.pi (ihA hst) (ihB ?_)
    intro n
    cases n with
    | zero => exact ParRed.var 0
    | succ k => exact parRed_ren (hst k) Nat.succ
  | beta _ _ iht ihu =>
    intro σ τ hst
    rw [sub_subst0]
    refine ParRed.beta (iht ?_) (ihu hst)
    intro n
    cases n with
    | zero => exact ParRed.var 0
    | succ k => exact parRed_ren (hst k) Nat.succ

private lemma parRed_subst0 {S : Type} {t t' u u' : Term S}
    (ht : ParRed t t') (hu : ParRed u u') : ParRed (subst0 u t) (subst0 u' t') := by
  apply parRed_sub ht
  intro n
  cases n with
  | zero => exact hu
  | succ k => exact ParRed.var k

/-- Complete development of a raw PTS term. -/
private def dev {S : Type} : Term S → Term S
  | .var n => .var n
  | .sort s => .sort s
  | .app (.lam _ t) u => subst0 (dev u) (dev t)
  | .app f a => .app (dev f) (dev a)
  | .lam A t => .lam (dev A) (dev t)
  | .pi A B => .pi (dev A) (dev B)

private lemma parRed_dev {S : Type} {t u : Term S} (h : ParRed t u) : ParRed u (dev t) := by
  induction h with
  | var n => exact ParRed.var n
  | sort s => exact ParRed.sort s
  | lam _ _ ihA iht => exact ParRed.lam ihA iht
  | pi _ _ ihA ihB => exact ParRed.pi ihA ihB
  | beta _ _ iht ihu => exact parRed_subst0 iht ihu
  | app hf ha ihf iha =>
    cases hf with
    | lam hA ht =>
      cases ihf with
      | lam _ iht' => exact ParRed.beta iht' iha
    | var _ => exact ParRed.app ihf iha
    | sort _ => exact ParRed.app ihf iha
    | app _ _ => exact ParRed.app ihf iha
    | pi _ _ => exact ParRed.app ihf iha
    | beta _ _ => exact ParRed.app ihf iha

private inductive ParSteps {S : Type} : Term S → Term S → Prop
  | refl (t : Term S) : ParSteps t t
  | step {t u v : Term S} : ParRed t u → ParSteps u v → ParSteps t v

private lemma parSteps_trans {S : Type} {t u v : Term S}
    (h1 : ParSteps t u) (h2 : ParSteps u v) : ParSteps t v := by
  induction h1 with
  | refl _ => exact h2
  | step hr _ ih => exact ParSteps.step hr (ih h2)

private lemma parSteps_strip {S : Type} {t u₁ u₂ : Term S}
    (h1 : ParRed t u₁) (h2 : ParSteps t u₂) :
    ∃ v : Term S, ParSteps u₁ v ∧ ParRed u₂ v := by
  induction h2 generalizing u₁ with
  | refl _ => exact ⟨u₁, ParSteps.refl u₁, h1⟩
  | step hr _ ih =>
    have hd1 : ParRed u₁ (dev _) := parRed_dev h1
    have hd2 : ParRed _ (dev _) := parRed_dev hr
    rcases ih hd2 with ⟨v, hv1, hv2⟩
    exact ⟨v, ParSteps.step hd1 hv1, hv2⟩

private lemma parSteps_confluent {S : Type} {t u₁ u₂ : Term S}
    (h1 : ParSteps t u₁) (h2 : ParSteps t u₂) :
    ∃ v : Term S, ParSteps u₁ v ∧ ParSteps u₂ v := by
  induction h1 generalizing u₂ with
  | refl _ => exact ⟨u₂, h2, ParSteps.refl u₂⟩
  | step hr _ ih =>
    rcases parSteps_strip hr h2 with ⟨w, hw1, hw2⟩
    rcases ih hw1 with ⟨v, hv1, hv2⟩
    exact ⟨v, hv1, ParSteps.step hw2 hv2⟩

private lemma parSteps_to_betaSteps {S : Type} {t u : Term S} (h : ParSteps t u) : BetaSteps t u := by
  induction h with
  | refl _ => exact BetaSteps.refl _
  | step hr _ ih => exact betaSteps_trans (parRed_to_betaSteps hr) ih

private lemma part1 (S : Type) (t u : Term S) (h : BetaConv t u) :
    ∃ v : Term S, BetaSteps t v ∧ BetaSteps u v := by
  have hps : ∃ v : Term S, ParSteps t v ∧ ParSteps u v := by
    induction h with
    | step hs => exact ⟨_, ParSteps.step (betaStep_to_parRed hs) (ParSteps.refl _), ParSteps.refl _⟩
    | refl t => exact ⟨t, ParSteps.refl t, ParSteps.refl t⟩
    | symm _ ih => rcases ih with ⟨v, h1, h2⟩; exact ⟨v, h2, h1⟩
    | trans _ _ ih1 ih2 =>
      rcases ih1 with ⟨v1, h1a, h1b⟩
      rcases ih2 with ⟨v2, h2a, h2b⟩
      rcases parSteps_confluent h1b h2a with ⟨w, hw1, hw2⟩
      exact ⟨w, parSteps_trans h1a hw1, parSteps_trans h2b hw2⟩
  rcases hps with ⟨v, h1, h2⟩
  exact ⟨v, parSteps_to_betaSteps h1, parSteps_to_betaSteps h2⟩

/-! ### Part 2: Combinatorial 2-level consistency criterion for PTS -/

private def isSort {S : Type} : Term S → Bool
  | .sort _ => true
  | _ => false

private lemma isSort_ren {S : Type} (ξ : Nat → Nat) : ∀ t : Term S, isSort (ren ξ t) = isSort t
  | .var _ => rfl
  | .sort _ => rfl
  | .app _ _ => rfl
  | .lam _ _ => rfl
  | .pi _ _ => rfl

/-- Free de Bruijn variable occurrence in a term. -/
private inductive FreeIn {S : Type} : Nat → Term S → Prop
  | var (n : Nat) : FreeIn n (.var n)
  | appL {n : Nat} {f a : Term S} : FreeIn n f → FreeIn n (.app f a)
  | appR {n : Nat} {f a : Term S} : FreeIn n a → FreeIn n (.app f a)
  | lamL {n : Nat} {A t : Term S} : FreeIn n A → FreeIn n (.lam A t)
  | lamR {n : Nat} {A t : Term S} : FreeIn (n + 1) t → FreeIn n (.lam A t)
  | piL {n : Nat} {A B : Term S} : FreeIn n A → FreeIn n (.pi A B)
  | piR {n : Nat} {A B : Term S} : FreeIn (n + 1) B → FreeIn n (.pi A B)

private lemma freeIn_ren {S : Type} {ξ : Nat → Nat} :
    ∀ {t : Term S} {m : Nat}, FreeIn m (ren ξ t) → ∃ n : Nat, FreeIn n t ∧ ξ n = m
  | .var k, _, hf => by
    cases hf
    exact ⟨k, FreeIn.var k, rfl⟩
  | .sort _, _, hf => by cases hf
  | .app f a, _, hf => by
    cases hf with
    | appL h => rcases freeIn_ren h with ⟨n, hn, heq⟩; exact ⟨n, FreeIn.appL hn, heq⟩
    | appR h => rcases freeIn_ren h with ⟨n, hn, heq⟩; exact ⟨n, FreeIn.appR hn, heq⟩
  | .lam A t, _, hf => by
    cases hf with
    | lamL h => rcases freeIn_ren h with ⟨n, hn, heq⟩; exact ⟨n, FreeIn.lamL hn, heq⟩
    | lamR h =>
      rcases freeIn_ren h with ⟨k, hk, heq⟩
      cases k with
      | zero => exact Nat.noConfusion heq
      | succ n => exact ⟨n, FreeIn.lamR hk, Nat.succ.inj heq⟩
  | .pi A B, _, hf => by
    cases hf with
    | piL h => rcases freeIn_ren h with ⟨n, hn, heq⟩; exact ⟨n, FreeIn.piL hn, heq⟩
    | piR h =>
      rcases freeIn_ren h with ⟨k, hk, heq⟩
      cases k with
      | zero => exact Nat.noConfusion heq
      | succ n => exact ⟨n, FreeIn.piR hk, Nat.succ.inj heq⟩

private lemma freeIn_sub {S : Type} {σ : Nat → Term S} :
    ∀ {t : Term S} {m : Nat}, FreeIn m (sub σ t) → ∃ n : Nat, FreeIn n t ∧ FreeIn m (σ n)
  | .var k, _, hf => ⟨k, FreeIn.var k, hf⟩
  | .sort _, _, hf => by cases hf
  | .app f a, _, hf => by
    cases hf with
    | appL h => rcases freeIn_sub h with ⟨n, hn, hs⟩; exact ⟨n, FreeIn.appL hn, hs⟩
    | appR h => rcases freeIn_sub h with ⟨n, hn, hs⟩; exact ⟨n, FreeIn.appR hn, hs⟩
  | .lam A t, _, hf => by
    cases hf with
    | lamL h => rcases freeIn_sub h with ⟨n, hn, hs⟩; exact ⟨n, FreeIn.lamL hn, hs⟩
    | lamR h =>
      rcases freeIn_sub h with ⟨k, hk, hs⟩
      cases k with
      | zero => cases hs
      | succ n =>
        rcases freeIn_ren hs with ⟨j, hj, heq⟩
        cases Nat.succ.inj heq
        exact ⟨n, FreeIn.lamR hk, hj⟩
  | .pi A B, _, hf => by
    cases hf with
    | piL h => rcases freeIn_sub h with ⟨n, hn, hs⟩; exact ⟨n, FreeIn.piL hn, hs⟩
    | piR h =>
      rcases freeIn_sub h with ⟨k, hk, hs⟩
      cases k with
      | zero => cases hs
      | succ n =>
        rcases freeIn_ren hs with ⟨j, hj, heq⟩
        cases Nat.succ.inj heq
        exact ⟨n, FreeIn.piR hk, hj⟩

private lemma not_freeIn_zero_ren_lift {S : Type} (ξ : Nat → Nat) {B : Term S}
    (h0 : ¬ FreeIn 0 B) : ¬ FreeIn 0 (ren (liftRen ξ) B) := by
  intro hf
  rcases freeIn_ren hf with ⟨n, hn, heq⟩
  cases n with
  | zero => exact h0 hn
  | succ k => exact Nat.noConfusion heq

private lemma not_freeIn_zero_sub_lift {S : Type} (σ : Nat → Term S) {B : Term S}
    (h0 : ¬ FreeIn 0 B) : ¬ FreeIn 0 (sub (liftSub σ) B) := by
  intro hf
  rcases freeIn_sub hf with ⟨n, hn, hs⟩
  cases n with
  | zero => exact h0 hn
  | succ k =>
    rcases freeIn_ren hs with ⟨j, _, heq⟩
    exact Nat.noConfusion heq

/-- Normal types (terms without `lam` or `app` whose domains are either lower sorts or types
    unused in the codomain). -/
private inductive IsType {S : Type} (cls : S → Bool) : Term S → Prop
  | var (n : Nat) : IsType cls (.var n)
  | piSort {s : S} {B : Term S} : cls s = false → IsType cls B → IsType cls (.pi (.sort s) B)
  | piType {A B : Term S} : IsType cls A → IsType cls B → ¬ FreeIn 0 B → IsType cls (.pi A B)

private lemma isType_isSort_false {S : Type} {cls : S → Bool} {t : Term S} (h : IsType cls t) :
    isSort t = false := by
  cases h <;> rfl

private lemma isType_ren {S : Type} {cls : S → Bool} (ξ : Nat → Nat) {t : Term S} (h : IsType cls t) :
    IsType cls (ren ξ t) := by
  induction h generalizing ξ with
  | var n => exact IsType.var (ξ n)
  | piSort hs _ ih => exact IsType.piSort hs (ih (liftRen ξ))
  | piType _ _ h0 ihA ihB =>
    exact IsType.piType (ihA ξ) (ihB (liftRen ξ)) (not_freeIn_zero_ren_lift ξ h0)

private def IsNormalType {S : Type} (cls : S → Bool) (t : Term S) : Prop :=
  (∃ s : S, t = .sort s) ∨ IsType cls t

private lemma isNormalType_no_betaStep {S : Type} {cls : S → Bool} :
    ∀ {t u : Term S}, IsNormalType cls t → BetaStep t u → False
  | _, _, Or.inl ⟨_, h⟩, hs => by cases h; cases hs
  | _, u, Or.inr ht, hs => by
    induction ht generalizing u with
    | var _ => cases hs
    | piSort _ _ ih =>
      cases hs with
      | piL hL => cases hL
      | piR hR => exact ih _ hR
    | piType _ _ _ ihA ihB =>
      cases hs with
      | piL hL => exact ihA _ hL
      | piR hR => exact ihB _ hR

private lemma isNormalType_betaSteps_eq {S : Type} {cls : S → Bool} {t u : Term S}
    (ht : IsNormalType cls t) (hs : BetaSteps t u) : u = t := by
  cases hs with
  | refl _ => rfl
  | step hstep _ => exact False.elim (isNormalType_no_betaStep ht hstep)

private lemma isNormalType_betaConv_eq {S : Type} {cls : S → Bool} {A B : Term S}
    (hA : IsNormalType cls A) (hB : IsNormalType cls B) (hconv : BetaConv A B) : A = B := by
  rcases part1 S A B hconv with ⟨v, hvA, hvB⟩
  have h1 : v = A := isNormalType_betaSteps_eq hA hvA
  have h2 : v = B := isNormalType_betaSteps_eq hB hvB
  exact h1.symm.trans h2

/-- Context lookup with appropriate de Bruijn shifting. -/
private def ctxAt {S : Type} : List (Term S) → Nat → Option (Term S)
  | [], _ => none
  | A :: _, 0 => some (ren Nat.succ A)
  | _ :: Γ, n + 1 => (ctxAt Γ n).map (ren Nat.succ)

/-- Every free variable of `t` has a sort type in `Γ`. -/
private def AllVarSort {S : Type} (Γ : List (Term S)) (t : Term S) : Prop :=
  ∀ n : Nat, FreeIn n t → ∃ A : Term S, ctxAt Γ n = some A ∧ isSort A = true

private lemma allVarSort_weak {S : Type} {Γ : List (Term S)} {A t : Term S}
    (h : AllVarSort Γ t) : AllVarSort (A :: Γ) (ren Nat.succ t) := by
  intro m hm
  rcases freeIn_ren hm with ⟨n, hn, heq⟩
  cases heq
  rcases h n hn with ⟨B, hB, hsB⟩
  refine ⟨ren Nat.succ B, ?_, ?_⟩
  · show (ctxAt Γ n).map (ren Nat.succ) = some (ren Nat.succ B)
    rw [hB]; rfl
  · rw [isSort_ren]; exact hsB

private lemma isType_sub {S : Type} {cls : S → Bool} {σ : Nat → Term S} :
    ∀ {t : Term S}, IsType cls t → (∀ n, FreeIn n t → IsType cls (σ n)) → IsType cls (sub σ t)
  | _, IsType.var n, hσ => hσ n (FreeIn.var n)
  | _, IsType.piSort hs hB, hσ =>
    IsType.piSort hs (isType_sub hB (fun n hn => by
      cases n with
      | zero => exact IsType.var 0
      | succ k => exact isType_ren Nat.succ (hσ k (FreeIn.piR hn))))
  | _, IsType.piType hA hB h0, hσ =>
    IsType.piType
      (isType_sub hA (fun n hn => hσ n (FreeIn.piL hn)))
      (isType_sub hB (fun n hn => by
        cases n with
        | zero => exact IsType.var 0
        | succ k => exact isType_ren Nat.succ (hσ k (FreeIn.piR hn))))
      (not_freeIn_zero_sub_lift σ h0)

private lemma isType_subst0_sort {S : Type} {cls : S → Bool} {a B : Term S}
    (ha : IsType cls a) (hB : IsType cls B) : IsType cls (subst0 a B) := by
  apply isType_sub hB
  intro n _
  cases n with
  | zero => exact ha
  | succ k => exact IsType.var k

private lemma isType_subst0_unused {S : Type} {cls : S → Bool} {a B : Term S}
    (h0 : ¬ FreeIn 0 B) (hB : IsType cls B) : IsType cls (subst0 a B) := by
  apply isType_sub hB
  intro n hn
  cases n with
  | zero => exact False.elim (h0 hn)
  | succ k => exact IsType.var k

private lemma allVarSort_subst0_sort {S : Type} {Γ : List (Term S)} {A a B : Term S}
    (ha : AllVarSort Γ a) (hB : AllVarSort (A :: Γ) B) : AllVarSort Γ (subst0 a B) := by
  intro m hm
  rcases freeIn_sub hm with ⟨n, hn, hmn⟩
  cases n with
  | zero => exact ha m hmn
  | succ k =>
    cases hmn
    rcases hB (m + 1) hn with ⟨C, hC, hsC⟩
    cases hck : ctxAt Γ m with
    | none =>
      change (ctxAt Γ m).map (ren Nat.succ) = some C at hC
      rw [hck] at hC
      exact nomatch hC
    | some D =>
      change (ctxAt Γ m).map (ren Nat.succ) = some C at hC
      rw [hck] at hC
      cases hC
      rw [isSort_ren] at hsC
      exact ⟨D, rfl, hsC⟩

private lemma allVarSort_subst0_pi_unused {S : Type} {Γ : List (Term S)} {A a B : Term S}
    (h0 : ¬ FreeIn 0 B) (hpi : AllVarSort Γ (.pi A B)) : AllVarSort Γ (subst0 a B) := by
  intro m hm
  rcases freeIn_sub hm with ⟨n, hn, hmn⟩
  cases n with
  | zero => exact False.elim (h0 hn)
  | succ k =>
    cases hmn
    exact hpi m (FreeIn.piR hn)

/-- Boolean truth-value interpretation of PTS terms. -/
private def consEnv (b : Bool) (ρ : Nat → Bool) : Nat → Bool
  | 0 => b
  | n + 1 => ρ n

private def eval {S : Type} (ρ : Nat → Bool) : Term S → Bool
  | .var n => ρ n
  | .sort _ => true
  | .app _ _ => true
  | .lam _ _ => true
  | .pi A B =>
    if isSort A then
      eval (consEnv false ρ) B && eval (consEnv true ρ) B
    else
      (!eval ρ A) || eval (consEnv true ρ) B

private lemma eval_ext {S : Type} {ρ₁ ρ₂ : Nat → Bool} (h : ∀ n, ρ₁ n = ρ₂ n) :
    ∀ t : Term S, eval ρ₁ t = eval ρ₂ t
  | .var n => h n
  | .sort _ => rfl
  | .app _ _ => rfl
  | .lam _ _ => rfl
  | .pi A B => by
    unfold eval
    have hcons : ∀ b n, consEnv b ρ₁ n = consEnv b ρ₂ n := fun b n => by
      cases n with
      | zero => rfl
      | succ k => exact h k
    rw [eval_ext h A, eval_ext (hcons false) B, eval_ext (hcons true) B]

private lemma eval_ren {S : Type} (ξ : Nat → Nat) :
    ∀ (t : Term S) (ρ : Nat → Bool), eval ρ (ren ξ t) = eval (fun n => ρ (ξ n)) t
  | .var _, _ => rfl
  | .sort _, _ => rfl
  | .app _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .pi A B, ρ => by
    unfold ren eval
    rw [isSort_ren, eval_ren ξ A ρ, eval_ren (liftRen ξ) B (consEnv false ρ),
      eval_ren (liftRen ξ) B (consEnv true ρ)]
    have hcons : ∀ b n, consEnv b ρ (liftRen ξ n) = consEnv b (fun k => ρ (ξ k)) n := fun b n => by
      cases n <;> rfl
    rw [eval_ext (hcons false) B, eval_ext (hcons true) B]

private lemma isSort_sub_of_nonSort {S : Type} {σ : Nat → Term S}
    (hσ : ∀ n, isSort (σ n) = false) : ∀ t : Term S, isSort (sub σ t) = isSort t
  | .var n => hσ n
  | .sort _ => rfl
  | .app _ _ => rfl
  | .lam _ _ => rfl
  | .pi _ _ => rfl

private lemma eval_sub {S : Type} {cls : S → Bool} :
    ∀ (t : Term S) (σ : Nat → Term S) (ρ : Nat → Bool),
      (∀ n, isSort (σ n) = false) →
      IsType cls t →
      eval ρ (sub σ t) = eval (fun n => eval ρ (σ n)) t
  | _, σ, ρ, _, IsType.var n => rfl
  | _, σ, ρ, hσ, IsType.piSort _ hB => by
    unfold sub eval
    have hlift : ∀ n, isSort (liftSub σ n) = false := fun n => by
      cases n with
      | zero => rfl
      | succ k => rw [liftSub, isSort_ren]; exact hσ k
    have hcons : ∀ b n, eval (consEnv b ρ) (liftSub σ n) = consEnv b (fun k => eval ρ (σ k)) n :=
      fun b n => by
        cases n with
        | zero => rfl
        | succ k =>
          show eval (consEnv b ρ) (ren Nat.succ (σ k)) = eval ρ (σ k)
          rw [eval_ren]
          rfl
    rw [eval_sub _ (liftSub σ) (consEnv false ρ) hlift hB,
      eval_sub _ (liftSub σ) (consEnv true ρ) hlift hB,
      eval_ext (hcons false), eval_ext (hcons true)]
    rfl
  | _, σ, ρ, hσ, IsType.piType hA hB _ => by
    unfold sub eval
    rw [isSort_sub_of_nonSort hσ, isType_isSort_false hA]
    have hlift : ∀ n, isSort (liftSub σ n) = false := fun n => by
      cases n with
      | zero => rfl
      | succ k => rw [liftSub, isSort_ren]; exact hσ k
    have hcons : ∀ n, eval (consEnv true ρ) (liftSub σ n) = consEnv true (fun k => eval ρ (σ k)) n :=
      fun n => by
        cases n with
        | zero => rfl
        | succ k =>
          show eval (consEnv true ρ) (ren Nat.succ (σ k)) = eval ρ (σ k)
          rw [eval_ren]
          rfl
    rw [eval_sub _ σ ρ hσ hA, eval_sub _ (liftSub σ) (consEnv true ρ) hlift hB,
      eval_ext hcons]
    rfl

private lemma eval_subst0 {S : Type} {cls : S → Bool} {a B : Term S} (ρ : Nat → Bool)
    (ha : isSort a = false) (hB : IsType cls B) :
    eval ρ (subst0 a B) = eval (consEnv (eval ρ a) ρ) B := by
  unfold subst0
  rw [eval_sub B _ ρ (fun n => by cases n with | zero => exact ha | succ _ => rfl) hB]
  apply eval_ext
  intro n
  cases n <;> rfl

/-- Environment validity for a typing context `Γ`. -/
private def ValidEnv {S : Type} (Γ : List (Term S)) (ρ : Nat → Bool) : Prop :=
  ∀ (n : Nat) (A : Term S), ctxAt Γ n = some A →
    isSort A = false → ρ n = true ∧ eval ρ A = true

private lemma validEnv_tail {S : Type} {Γ : List (Term S)} {A : Term S} {ρ : Nat → Bool}
    (h : ValidEnv (A :: Γ) ρ) : ValidEnv Γ (fun n => ρ (n + 1)) := by
  intro n B hB hsB
  have h1 : ctxAt (A :: Γ) (n + 1) = some (ren Nat.succ B) := by
    show (ctxAt Γ n).map (ren Nat.succ) = some (ren Nat.succ B)
    rw [hB]; rfl
  have hs1 : isSort (ren Nat.succ B) = false := by rw [isSort_ren]; exact hsB
  rcases h (n + 1) (ren Nat.succ B) h1 hs1 with ⟨hρ, hev⟩
  rw [eval_ren] at hev
  exact ⟨hρ, hev⟩

private lemma validEnv_cons_sort {S : Type} {Γ : List (Term S)} {s : S} {ρ : Nat → Bool}
    (b : Bool) (h : ValidEnv Γ ρ) : ValidEnv (.sort s :: Γ) (consEnv b ρ) := by
  intro n B hB hsB
  cases n with
  | zero =>
    cases hB
    exact Bool.noConfusion hsB
  | succ k =>
    cases hck : ctxAt Γ k with
    | none =>
      change (ctxAt Γ k).map (ren Nat.succ) = some B at hB
      rw [hck] at hB
      exact nomatch hB
    | some D =>
      change (ctxAt Γ k).map (ren Nat.succ) = some B at hB
      rw [hck] at hB
      cases hB
      rw [isSort_ren] at hsB
      rcases h k D hck hsB with ⟨hρ, hev⟩
      refine ⟨hρ, ?_⟩
      rw [eval_ren]
      exact hev

private lemma validEnv_cons_true {S : Type} {Γ : List (Term S)} {A : Term S} {ρ : Nat → Bool}
    (h : ValidEnv Γ ρ) (hA : eval ρ A = true) : ValidEnv (A :: Γ) (consEnv true ρ) := by
  intro n B hB hsB
  cases n with
  | zero =>
    cases hB
    refine ⟨rfl, ?_⟩
    rw [eval_ren]
    exact hA
  | succ k =>
    cases hck : ctxAt Γ k with
    | none =>
      change (ctxAt Γ k).map (ren Nat.succ) = some B at hB
      rw [hck] at hB
      exact nomatch hB
    | some D =>
      change (ctxAt Γ k).map (ren Nat.succ) = some B at hB
      rw [hck] at hB
      cases hB
      rw [isSort_ren] at hsB
      rcases h k D hck hsB with ⟨hρ, hev⟩
      refine ⟨hρ, ?_⟩
      rw [eval_ren]
      exact hev

/-- Three-level soundness invariant for `HasTwoLevelCriterion`. -/
private def Sound (spec : PTSSpec) (cls : spec.S → Bool)
    (Γ : List (Term spec.S)) (t T : Term spec.S) : Prop :=
  (∃ s₂ : spec.S, T = .sort s₂ ∧ cls s₂ = true ∧ ∃ s₁ : spec.S, t = .sort s₁ ∧ cls s₁ = false) ∨
  (∃ s₁ : spec.S, T = .sort s₁ ∧ cls s₁ = false ∧ IsType cls t ∧ AllVarSort Γ t) ∨
  (IsType cls T ∧ AllVarSort Γ T ∧ isSort t = false ∧
    ∀ ρ : Nat → Bool, ValidEnv Γ ρ → eval ρ T = true ∧ eval ρ t = true)

private lemma sound_isNormalType_T {spec : PTSSpec} {cls : spec.S → Bool}
    {Γ : List (Term spec.S)} {t T : Term spec.S} (h : Sound spec cls Γ t T) :
    IsNormalType cls T := by
  rcases h with ⟨s₂, rfl, _, _⟩ | ⟨s₁, rfl, _, _, _⟩ | ⟨hT, _, _, _⟩
  · exact Or.inl ⟨s₂, rfl⟩
  · exact Or.inl ⟨s₁, rfl⟩
  · exact Or.inr hT

private lemma soundness {spec : PTSSpec} {cls : spec.S → Bool}
    (hcrit : HasTwoLevelCriterion spec cls)
    {Γ : List (Term spec.S)} {t T : Term spec.S} (hd : HasType spec Γ t T) :
    Sound spec cls Γ t T := by
  induction hd with
  | ax hA =>
    rcases hcrit.1 _ _ hA with ⟨h1, h2⟩
    exact Or.inl ⟨_, rfl, h2, _, rfl, h1⟩
  | @start Γ' A' _ _ ih =>
    rcases ih with ⟨s₂, hsort, hs₂, s₁, rfl, hs₁⟩ | ⟨s₁, hsort, hs₁, hAt, hAv⟩ | ⟨hT, _, _, _⟩
    · cases hsort
      refine Or.inr (Or.inl ⟨s₁, rfl, hs₁, IsType.var 0, ?_⟩)
      intro n hn
      cases hn
      exact ⟨.sort s₁, rfl, rfl⟩
    · cases hsort
      refine Or.inr (Or.inr ⟨isType_ren Nat.succ hAt, allVarSort_weak hAv, rfl, ?_⟩)
      intro ρ hρ
      have h0 : ctxAt (A' :: Γ') 0 = some (ren Nat.succ A') := rfl
      have hs0 : isSort (ren Nat.succ A') = false := by
        rw [isSort_ren]; exact isType_isSort_false hAt
      rcases hρ 0 (ren Nat.succ A') h0 hs0 with ⟨hρ0, hev⟩
      exact ⟨hev, hρ0⟩
    · exact False.elim (Bool.noConfusion (isType_isSort_false hT))
  | weak _ _ iht _ =>
    rcases iht with ⟨s₂, rfl, hs₂, s₁, rfl, hs₁⟩ | ⟨s₁, rfl, hs₁, hty, hav⟩ | ⟨hT, hAv, hst, hev⟩
    · exact Or.inl ⟨s₂, rfl, hs₂, s₁, rfl, hs₁⟩
    · exact Or.inr (Or.inl ⟨s₁, rfl, hs₁, isType_ren Nat.succ hty, allVarSort_weak hav⟩)
    · refine Or.inr (Or.inr ⟨isType_ren Nat.succ hT, allVarSort_weak hAv, ?_, ?_⟩)
      · rw [isSort_ren]; exact hst
      · intro ρ hρ
        rw [eval_ren, eval_ren]
        exact hev (fun n => ρ (n + 1)) (validEnv_tail hρ)
  | @prod Γ' A' B' s₁' s₂' s₃' _ _ hR ihA ihB =>
    rcases hcrit.2 s₁' s₂' s₃' hR with ⟨hs₂, hs₃⟩
    have hBty : IsType cls B' ∧ AllVarSort (A' :: Γ') B' := by
      rcases ihB with ⟨_, hsort, htrue, _⟩ | ⟨_, hsort, _, hBt, hBv⟩ | ⟨hT, _, _, _⟩
      · cases hsort; rw [hs₂] at htrue; exact Bool.noConfusion htrue
      · exact ⟨hBt, hBv⟩
      · exact False.elim (Bool.noConfusion (isType_isSort_false hT))
    rcases ihA with ⟨_, hsort, _, s₀, rfl, hs₀⟩ | ⟨_, hsort, _, hAt, hAv⟩ | ⟨hT, _, _, _⟩
    · cases hsort
      refine Or.inr (Or.inl ⟨s₃', rfl, hs₃, IsType.piSort hs₀ hBty.1, ?_⟩)
      intro n hn
      cases hn with
      | piL hL => cases hL
      | piR hR' =>
        rcases hBty.2 (n + 1) hR' with ⟨C, hC, hsC⟩
        cases hcn : ctxAt Γ' n with
        | none =>
          change (ctxAt Γ' n).map (ren Nat.succ) = some C at hC
          rw [hcn] at hC; exact nomatch hC
        | some D =>
          change (ctxAt Γ' n).map (ren Nat.succ) = some C at hC
          rw [hcn] at hC; cases hC; rw [isSort_ren] at hsC
          exact ⟨D, rfl, hsC⟩
    · cases hsort
      have h0 : ¬ FreeIn 0 B' := by
        intro hf0
        rcases hBty.2 0 hf0 with ⟨C, hC, hsC⟩
        cases hC
        rw [isSort_ren, isType_isSort_false hAt] at hsC
        exact Bool.noConfusion hsC
      refine Or.inr (Or.inl ⟨s₃', rfl, hs₃, IsType.piType hAt hBty.1 h0, ?_⟩)
      intro n hn
      cases hn with
      | piL hL => exact hAv n hL
      | piR hR' =>
        rcases hBty.2 (n + 1) hR' with ⟨C, hC, hsC⟩
        cases hcn : ctxAt Γ' n with
        | none =>
          change (ctxAt Γ' n).map (ren Nat.succ) = some C at hC
          rw [hcn] at hC; exact nomatch hC
        | some D =>
          change (ctxAt Γ' n).map (ren Nat.succ) = some C at hC
          rw [hcn] at hC; cases hC; rw [isSort_ren] at hsC
          exact ⟨D, rfl, hsC⟩
    · exact False.elim (Bool.noConfusion (isType_isSort_false hT))
  | @abs Γ' A' t' B' s' _ _ iht ihpi =>
    have hpi : IsType cls (.pi A' B') ∧ AllVarSort Γ' (.pi A' B') := by
      rcases ihpi with ⟨_, _, _, _, hEq, _⟩ | ⟨_, _, _, hty, hav⟩ | ⟨hT, _, _, _⟩
      · exact nomatch hEq
      · exact ⟨hty, hav⟩
      · exact False.elim (Bool.noConfusion (isType_isSort_false hT))
    cases hpi.1 with
    | @piSort s₀ _ hs₀ hBty =>
      have ht3 : ∀ ρ, ValidEnv (.sort s₀ :: Γ') ρ → eval ρ B' = true := by
        rcases iht with ⟨_, hEq, _, _⟩ | ⟨_, hEq, _, _, _⟩ | ⟨_, _, _, hev⟩
        · rw [hEq] at hBty; cases hBty
        · rw [hEq] at hBty; cases hBty
        · intro ρ hρ; exact (hev ρ hρ).1
      refine Or.inr (Or.inr ⟨IsType.piSort hs₀ hBty, hpi.2, rfl, ?_⟩)
      intro ρ hρ
      refine ⟨?_, rfl⟩
      unfold eval
      show (eval (consEnv false ρ) B' && eval (consEnv true ρ) B') = true
      rw [ht3 (consEnv false ρ) (validEnv_cons_sort false hρ),
        ht3 (consEnv true ρ) (validEnv_cons_sort true hρ)]
      rfl
    | piType hAty hBty h0 =>
      have ht3 : ∀ ρ, ValidEnv (A' :: Γ') ρ → eval ρ B' = true := by
        rcases iht with ⟨_, hEq, _, _⟩ | ⟨_, hEq, _, _, _⟩ | ⟨_, _, _, hev⟩
        · rw [hEq] at hBty; cases hBty
        · rw [hEq] at hBty; cases hBty
        · intro ρ hρ; exact (hev ρ hρ).1
      refine Or.inr (Or.inr ⟨IsType.piType hAty hBty h0, hpi.2, rfl, ?_⟩)
      intro ρ hρ
      refine ⟨?_, rfl⟩
      unfold eval
      rw [isType_isSort_false hAty]
      cases hAev : eval ρ A' with
      | false => rfl
      | true =>
        show (false || eval (consEnv true ρ) B') = true
        rw [ht3 (consEnv true ρ) (validEnv_cons_true hρ hAev)]
        rfl
  | @app Γ' f' a' A' B' _ _ ihf iha =>
    rcases ihf with ⟨_, hEq, _, _⟩ | ⟨_, hEq, _, _, _⟩ | ⟨hpiTy, hpiAv, _, hfev⟩
    · exact nomatch hEq
    · exact nomatch hEq
    · cases hpiTy with
      | @piSort s₀ _ hs₀ hBty =>
        have ha2 : IsType cls a' ∧ AllVarSort Γ' a' := by
          rcases iha with ⟨_, hsort, htrue, _⟩ | ⟨_, _, _, hty, hav⟩ | ⟨hT, _, _, _⟩
          · cases hsort; rw [hs₀] at htrue; exact Bool.noConfusion htrue
          · exact ⟨hty, hav⟩
          · exact False.elim (Bool.noConfusion (isType_isSort_false hT))
        have hBav : AllVarSort (.sort s₀ :: Γ') B' := by
          intro n hn
          cases n with
          | zero => exact ⟨.sort s₀, rfl, rfl⟩
          | succ k =>
            rcases hpiAv k (FreeIn.piR hn) with ⟨D, hD, hsD⟩
            refine ⟨ren Nat.succ D, ?_, ?_⟩
            · show (ctxAt Γ' k).map (ren Nat.succ) = some (ren Nat.succ D)
              rw [hD]; rfl
            · rw [isSort_ren]; exact hsD
        refine Or.inr (Or.inr ⟨isType_subst0_sort ha2.1 hBty,
          allVarSort_subst0_sort ha2.2 hBav, rfl, ?_⟩)
        intro ρ hρ
        refine ⟨?_, rfl⟩
        rw [eval_subst0 ρ (isType_isSort_false ha2.1) hBty]
        have hfe := (hfev ρ hρ).1
        unfold eval at hfe
        have hboth : eval (consEnv false ρ) B' = true ∧ eval (consEnv true ρ) B' = true := by
          cases hf1 : eval (consEnv false ρ) B' <;> cases hf2 : eval (consEnv true ρ) B' <;>
            simp [isSort, hf1, hf2] at hfe ⊢
        cases eval ρ a'
        · exact hboth.1
        · exact hboth.2
      | piType hAty hBty h0 =>
        rcases iha with ⟨_, hEq, _, _⟩ | ⟨_, hEq, _, _, _⟩ | ⟨_, _, hsa, haev⟩
        · rw [hEq] at hAty; cases hAty
        · rw [hEq] at hAty; cases hAty
        · refine Or.inr (Or.inr ⟨isType_subst0_unused h0 hBty,
            allVarSort_subst0_pi_unused h0 hpiAv, rfl, ?_⟩)
          intro ρ hρ
          refine ⟨?_, rfl⟩
          rw [eval_subst0 ρ hsa hBty]
          rcases haev ρ hρ with ⟨hAe, hae⟩
          rw [hae]
          have hfe := (hfev ρ hρ).1
          unfold eval at hfe
          rw [isType_isSort_false hAty, hAe] at hfe
          exact hfe
  | @conv Γ' t' A' B' s' _ _ hconv iht ihB =>
    have hnormA : IsNormalType cls A' := sound_isNormalType_T iht
    have hnormB : IsNormalType cls B' := by
      rcases ihB with ⟨_, _, _, s₁, rfl, _⟩ | ⟨_, _, _, hBt, _⟩ | ⟨hT, _, _, _⟩
      · exact Or.inl ⟨s₁, rfl⟩
      · exact Or.inr hBt
      · exact False.elim (Bool.noConfusion (isType_isSort_false hT))
    have hAB : A' = B' := isNormalType_betaConv_eq hnormA hnormB hconv
    rw [← hAB]
    exact iht

private lemma part2 (spec : PTSSpec) (cls : spec.S → Bool)
    (hcrit : HasTwoLevelCriterion spec cls) (s : spec.S) (_hs : cls s = false) :
    IsConsistentAt spec s := by
  rintro ⟨t, ht⟩
  rcases soundness hcrit ht with ⟨_, hEq, _, _⟩ | ⟨_, hEq, _, _, _⟩ | ⟨_, _, _, hev⟩
  · exact nomatch hEq
  · exact nomatch hEq
  · have hvalid : ValidEnv ([] : List (Term spec.S)) (fun _ => false) := by
      intro n A hA
      cases hA
    have htrue := (hev (fun _ => false) hvalid).1
    exact Bool.noConfusion htrue

/-! ### Part 3: Non-degenerate positive witness (System F / `λ2`) -/

private def sysFSpec : PTSSpec where
  S := Bool
  A s₁ s₂ := s₁ = false ∧ s₂ = true
  R _ s₂ s₃ := s₂ = false ∧ s₃ = false

private lemma sysF_crit : HasTwoLevelCriterion sysFSpec id :=
  ⟨fun _ _ h => h, fun _ _ _ h => h⟩

private lemma sysF_polyId :
    HasType sysFSpec []
      (.lam (.sort false) (.lam (.var 0) (.var 0)))
      (.pi (.sort false) (.pi (.var 0) (.var 1))) := by
  have hax : HasType sysFSpec [] (.sort false) (.sort true) :=
    HasType.ax ⟨rfl, rfl⟩
  have hX : HasType sysFSpec [.sort false] (.var 0) (.sort false) :=
    HasType.start hax
  have hx : HasType sysFSpec [.var 0, .sort false] (.var 0) (.var 1) :=
    HasType.start hX
  have hXweak : HasType sysFSpec [.var 0, .sort false] (.var 1) (.sort false) :=
    HasType.weak hX hX
  have hXtoX : HasType sysFSpec [.sort false] (.pi (.var 0) (.var 1)) (.sort false) :=
    HasType.prod hX hXweak ⟨rfl, rfl⟩
  have hlamx : HasType sysFSpec [.sort false] (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) :=
    HasType.abs hx hXtoX
  have hforall : HasType sysFSpec [] (.pi (.sort false) (.pi (.var 0) (.var 1))) (.sort false) :=
    HasType.prod hax hXtoX ⟨rfl, rfl⟩
  exact HasType.abs hlamx hforall

private lemma part3 :
    ∃ (specF : PTSSpec) (cls : specF.S → Bool) (s : specF.S) (t : Term specF.S),
      HasTwoLevelCriterion specF cls ∧
      cls s = false ∧
      IsConsistentAt specF s ∧
      HasType specF [] t (.pi (.sort s) (.pi (.var 0) (.var 1))) :=
  ⟨sysFSpec, id, false, .lam (.sort false) (.lam (.var 0) (.var 0)),
    sysF_crit, rfl, part2 sysFSpec id sysF_crit false rfl, sysF_polyId⟩

/-! ### Part 4: Negative separation witness (`Type : Type`) -/

private def typeInTypeSpec : PTSSpec where
  S := Unit
  A _ _ := True
  R _ _ _ := True

private lemma part4 :
    ∃ (specTT : PTSSpec) (s : specTT.S),
      HasType specTT [] (.sort s) (.sort s) ∧
      ∀ cls : specTT.S → Bool, ¬ HasTwoLevelCriterion specTT cls := by
  refine ⟨typeInTypeSpec, (), HasType.ax trivial, ?_⟩
  intro cls hcrit
  rcases hcrit.1 () () trivial with ⟨hf, ht⟩
  rw [hf] at ht
  exact Bool.noConfusion ht

end OMA.P_mo_394095

open OMA.S_mo_394095 OMA.P_mo_394095 in
theorem OMA.solution : type_of% @OMA.S_mo_394095.main := by
  refine ⟨part1, part2, part3, part4⟩
