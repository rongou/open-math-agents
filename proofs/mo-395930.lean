import OMAStatements.S_mo_395930
import Mathlib
-- Credit: @pankajarm
-- Strategy follows Joachimski-Matthes / Loader (inductive normalization) and the
-- Curry-Howard reading of cut elimination.

namespace OMA.S_mo_395930.Pf

/-! ## Lift and substitution lemmas -/

theorem lift_var (c d n : Nat) : lift c d (.var n) = if n < c then .var n else .var (n + d) := rfl

theorem subst_var (k : Nat) (r : Term) (n : Nat) :
    subst k r (.var n) = if n < k then .var n else if n = k then r else .var (n - 1) := rfl

theorem lift_lift (t : Term) : ∀ (c c' d d' : Nat), c' ≤ c →
    lift c' d' (lift c d t) = lift (c + d') d (lift c' d' t) := by
  induction t with
  | var n =>
    intro c c' d d' h
    simp only [lift_var]
    split_ifs <;> simp only [lift_var] <;> split_ifs <;> first | rfl | (simp only [Term.var.injEq]; omega) | omega
  | lam t ih =>
    intro c c' d d' h
    simp only [lift]
    rw [ih (c + 1) (c' + 1) d d' (by omega)]
    congr 2
    omega
  | app t u iht ihu =>
    intro c c' d d' h
    simp only [lift]
    rw [iht c c' d d' h, ihu c c' d d' h]

theorem subst_lift_cancel (t : Term) : ∀ (k : Nat) (r : Term), subst k r (lift k 1 t) = t := by
  induction t with
  | var n =>
    intro k r
    simp only [lift_var]
    split_ifs <;> simp only [subst_var] <;> split_ifs <;> first | rfl | (simp only [Term.var.injEq]; omega) | omega
  | lam t ih =>
    intro k r
    simp only [lift, subst]
    rw [ih]
  | app t u iht ihu =>
    intro k r
    simp only [lift, subst]
    rw [iht, ihu]

/-- lifting above the substitution point -/
theorem lift_subst_hi (t : Term) : ∀ (c d k : Nat) (r : Term), k ≤ c →
    lift c d (subst k r t) = subst k (lift c d r) (lift (c + 1) d t) := by
  induction t with
  | var n =>
    intro c d k r h
    simp only [subst_var]
    split_ifs <;> simp only [lift_var] <;> split_ifs <;> simp only [subst_var] <;> split_ifs <;>
      first | rfl | (simp only [Term.var.injEq]; omega) | omega
  | lam t ih =>
    intro c d k r h
    simp only [lift, subst]
    rw [ih (c + 1) d (k + 1) _ (by omega)]
    congr 2
    rw [lift_lift r c 0 d 1 (Nat.zero_le _)]
  | app t u iht ihu =>
    intro c d k r h
    simp only [lift, subst]
    rw [iht c d k r h, ihu c d k r h]

/-- lifting below the substitution point -/
theorem lift_subst_lo (t : Term) : ∀ (c d k : Nat) (r : Term), c ≤ k →
    lift c d (subst k r t) = subst (k + d) (lift c d r) (lift c d t) := by
  induction t with
  | var n =>
    intro c d k r h
    simp only [subst_var]
    split_ifs <;> simp only [lift_var] <;> split_ifs <;> simp only [subst_var] <;> split_ifs <;>
      first | rfl | (simp only [Term.var.injEq]; omega) | omega
  | lam t ih =>
    intro c d k r h
    simp only [lift, subst]
    rw [ih (c + 1) d (k + 1) _ (by omega)]
    congr 2
    · omega
    · rw [lift_lift r c 0 d 1 (Nat.zero_le _)]
  | app t u iht ihu =>
    intro c d k r h
    simp only [lift, subst]
    rw [iht c d k r h, ihu c d k r h]

theorem subst_subst (a : Term) : ∀ (j k : Nat) (r s : Term), j ≤ k →
    subst k r (subst j s a) = subst j (subst k r s) (subst (k + 1) (lift j 1 r) a) := by
  induction a with
  | var n =>
    intro j k r s h
    rcases Nat.lt_trichotomy n j with h1 | rfl | h1
    · have h2 : n < k + 1 := by omega
      simp [subst_var, h1, h2, show n < k by omega]
    · simp [subst_var, show n < k + 1 by omega]
    · rcases Nat.lt_trichotomy n (k + 1) with h2 | rfl | h2
      · simp [subst_var, h2, show ¬ n < j by omega, show n ≠ j by omega,
          show n - 1 < k by omega]
      · simp [subst_var, show ¬ k + 1 < j by omega, show k + 1 ≠ j by omega,
          subst_lift_cancel]
      · simp [subst_var, show ¬ n < j by omega, show n ≠ j by omega, show ¬ n < k + 1 by omega,
          show n ≠ k + 1 by omega, show ¬ n - 1 < k by omega, show n - 1 ≠ k by omega,
          show ¬ n - 1 < j by omega, show n - 1 ≠ j by omega]
  | lam t ih =>
    intro j k r s h
    simp only [subst]
    rw [ih (j + 1) (k + 1) _ _ (by omega)]
    congr 2
    · rw [lift_subst_lo s 0 1 k r (Nat.zero_le _)]
    · rw [lift_lift r j 0 1 1 (Nat.zero_le _)]
  | app t u iht ihu =>
    intro j k r s h
    simp only [subst]
    rw [iht j k r s h, ihu j k r s h]


/-! ## Reduction lemmas -/

theorem star_trans {a b c : Term} (h1 : BetaStar a b) (h2 : BetaStar b c) : BetaStar a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact BetaStar.step s (ih h2)

theorem star_of_step {a b : Term} (h : BetaStep a b) : BetaStar a b :=
  BetaStar.step h (BetaStar.refl _)

theorem star_map {f : Term → Term} (hf : ∀ a b, BetaStep a b → BetaStep (f a) (f b))
    {a b : Term} (h : BetaStar a b) : BetaStar (f a) (f b) := by
  induction h with
  | refl => exact BetaStar.refl _
  | step s _ ih => exact BetaStar.step (hf _ _ s) ih

theorem star_lam {a b : Term} (h : BetaStar a b) : BetaStar (.lam a) (.lam b) :=
  star_map (fun _ _ s => BetaStep.lam s) h

theorem star_appL {a b : Term} (r : Term) (h : BetaStar a b) : BetaStar (.app a r) (.app b r) :=
  star_map (f := fun x => .app x r) (fun _ _ s => BetaStep.appL s) h

theorem star_appR {a b : Term} (t : Term) (h : BetaStar a b) : BetaStar (.app t a) (.app t b) :=
  star_map (f := fun x => .app t x) (fun _ _ s => BetaStep.appR s) h

theorem appList_snoc (h : Term) (us : List Term) (r : Term) :
    appList h (us ++ [r]) = .app (appList h us) r := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => exact ih _

theorem lift_appList (c d : Nat) (h : Term) (us : List Term) :
    lift c d (appList h us) = appList (lift c d h) (us.map (lift c d)) := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => exact ih _

theorem subst_appList (k : Nat) (r : Term) (h : Term) (us : List Term) :
    subst k r (appList h us) = appList (subst k r h) (us.map (subst k r)) := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => exact ih _

theorem step_lift {t t' : Term} (h : BetaStep t t') : ∀ c d, BetaStep (lift c d t) (lift c d t') := by
  induction h with
  | beta t r =>
    intro c d
    simp only [lift]
    rw [lift_subst_hi t c d 0 r (Nat.zero_le _)]
    exact BetaStep.beta _ _
  | lam _ ih => intro c d; exact BetaStep.lam (ih _ _)
  | appL _ ih => intro c d; exact BetaStep.appL (ih _ _)
  | appR _ ih => intro c d; exact BetaStep.appR (ih _ _)

theorem step_subst {t t' : Term} (h : BetaStep t t') : ∀ k r, BetaStep (subst k r t) (subst k r t') := by
  induction h with
  | beta a s =>
    intro k r
    simp only [subst]
    rw [subst_subst a 0 k r s (Nat.zero_le _)]
    exact BetaStep.beta _ _
  | lam _ ih => intro k r; exact BetaStep.lam (ih _ _)
  | appL _ ih => intro k r; exact BetaStep.appL (ih _ _)
  | appR _ ih => intro k r; exact BetaStep.appR (ih _ _)

theorem subst_arg_step (t : Term) : ∀ (k : Nat) (r r' : Term), BetaStep r r' →
    BetaStar (subst k r t) (subst k r' t) := by
  induction t with
  | var n =>
    intro k r r' h
    simp only [subst_var]
    split_ifs
    · exact BetaStar.refl _
    · exact star_of_step h
    · exact BetaStar.refl _
  | lam t ih =>
    intro k r r' h
    exact star_lam (ih _ _ _ (step_lift h 0 1))
  | app t u iht ihu =>
    intro k r r' h
    exact star_trans (star_appL _ (iht k r r' h)) (star_appR _ (ihu k r r' h))

/-! ## Typing lemmas -/

theorem weaken {Γ : List Ty} {t : Term} {τ : Ty} (h : HasType Γ t τ) :
    ∀ (Γ₁ Γ₂ : List Ty) (A : Ty), Γ = Γ₁ ++ Γ₂ →
      HasType (Γ₁ ++ A :: Γ₂) (lift Γ₁.length 1 t) τ := by
  induction h with
  | @var Γ n σ hn =>
    intro Γ₁ Γ₂ A hΓ
    subst hΓ
    rw [lift_var]
    split_ifs with h1
    · apply HasType.var
      rw [List.getElem?_append_left h1] at hn ⊢
      exact hn
    · apply HasType.var
      rw [List.getElem?_append_right (by omega)] at hn ⊢
      rw [show n + 1 - Γ₁.length = (n - Γ₁.length) + 1 by omega]
      simpa using hn
  | @lam Γ t σ τ _ ih =>
    intro Γ₁ Γ₂ A hΓ
    apply HasType.lam
    have := ih (σ :: Γ₁) Γ₂ A (by rw [hΓ]; rfl)
    simpa using this
  | app _ _ ih1 ih2 =>
    intro Γ₁ Γ₂ A hΓ
    exact HasType.app (ih1 Γ₁ Γ₂ A hΓ) (ih2 Γ₁ Γ₂ A hΓ)

theorem weaken0 {Γ : List Ty} {t : Term} {τ : Ty} (h : HasType Γ t τ) (A : Ty) :
    HasType (A :: Γ) (lift 0 1 t) τ :=
  weaken h [] Γ A rfl

theorem subst_typed {Γ : List Ty} {t : Term} {τ : Ty} (h : HasType Γ t τ) :
    ∀ (Γ₁ Γ₂ : List Ty) (σ : Ty) (r : Term), Γ = Γ₁ ++ σ :: Γ₂ →
      HasType (Γ₁ ++ Γ₂) r σ → HasType (Γ₁ ++ Γ₂) (subst Γ₁.length r t) τ := by
  induction h with
  | @var Γ n ρ hn =>
    intro Γ₁ Γ₂ σ r hΓ hr
    subst hΓ
    rw [subst_var]
    split_ifs with h1 h2
    · apply HasType.var
      rw [List.getElem?_append_left h1] at hn ⊢
      exact hn
    · subst h2
      rw [List.getElem?_append_right (le_refl _)] at hn
      simp at hn
      rw [← hn]
      exact hr
    · apply HasType.var
      rw [List.getElem?_append_right (by omega)] at hn ⊢
      rw [show n - Γ₁.length = (n - 1 - Γ₁.length) + 1 by omega] at hn
      simpa using hn
  | @lam Γ t A B _ ih =>
    intro Γ₁ Γ₂ σ r hΓ hr
    apply HasType.lam
    have := ih (A :: Γ₁) Γ₂ σ (lift 0 1 r) (by rw [hΓ]; rfl) (weaken0 hr A)
    simpa using this
  | app _ _ ih1 ih2 =>
    intro Γ₁ Γ₂ σ r hΓ hr
    exact HasType.app (ih1 Γ₁ Γ₂ σ r hΓ hr) (ih2 Γ₁ Γ₂ σ r hΓ hr)

theorem subj_red {t t' : Term} (h : BetaStep t t') : ∀ {Γ : List Ty} {τ : Ty},
    HasType Γ t τ → HasType Γ t' τ := by
  induction h with
  | beta a s =>
    intro Γ τ ht
    cases ht with
    | app h1 h2 =>
      cases h1 with
      | lam h3 => exact subst_typed h3 [] Γ _ s rfl h2
  | lam _ ih =>
    intro Γ τ ht
    cases ht with
    | lam h1 => exact HasType.lam (ih h1)
  | appL _ ih =>
    intro Γ τ ht
    cases ht with
    | app h1 h2 => exact HasType.app (ih h1) h2
  | appR _ ih =>
    intro Γ τ ht
    cases ht with
    | app h1 h2 => exact HasType.app h1 (ih h2)

theorem subj_red_star {t t' : Term} (h : BetaStar t t') {Γ : List Ty} {τ : Ty}
    (ht : HasType Γ t τ) : HasType Γ t' τ := by
  induction h with
  | refl => exact ht
  | step s _ ih => exact ih (subj_red s ht)

theorem appList_inv {Γ : List Ty} (us : List Term) : ∀ (h : Term) (τ : Ty),
    HasType Γ (appList h us) τ →
      ∃ As : List Ty, HasType Γ h (Ty.mkArr As τ) ∧ List.Forall₂ (fun u A => HasType Γ u A) us As := by
  induction us with
  | nil => intro h τ ht; exact ⟨[], ht, List.Forall₂.nil⟩
  | cons u us ih =>
    intro h τ ht
    obtain ⟨As, h1, h2⟩ := ih (.app h u) τ ht
    cases h1 with
    | @app _ _ _ A _ h3 h4 => exact ⟨A :: As, h3, List.Forall₂.cons h4 h2⟩

end OMA.S_mo_395930.Pf

namespace OMA.S_mo_395930.Pf

/-! ## IN lemmas and Loader's rank induction -/

theorem step_appList_head {h h' : Term} (s : BetaStep h h') (us : List Term) :
    BetaStep (appList h us) (appList h' us) := by
  induction us generalizing h h' with
  | nil => exact s
  | cons u us ih => exact ih (BetaStep.appL s)

theorem IN_map {f : Term → Term} {us : List Term} (h : ∀ u ∈ us, IN (f u)) :
    ∀ u ∈ us.map f, IN u := by
  intro u hu
  obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
  exact h u0 hu0

theorem IN_lift {t : Term} (h : IN t) : ∀ c d, IN (lift c d t) := by
  induction h with
  | var n us _ ih =>
    intro c d
    rw [lift_appList, lift_var]
    split_ifs
    · exact IN.var _ _ (IN_map (fun u hu => ih u hu c d))
    · exact IN.var _ _ (IN_map (fun u hu => ih u hu c d))
  | lam _ ih => intro c d; exact IN.lam (ih _ _)
  | @beta t r us _ _ ih1 ih2 =>
    intro c d
    rw [lift_appList]
    simp only [lift]
    apply IN.beta
    · have := ih1 c d
      rw [lift_appList, lift_subst_hi t c d 0 r (Nat.zero_le _)] at this
      exact this
    · exact ih2 c d

theorem rank_mkArr (As : List Ty) (τ : Ty) : ∀ A ∈ As, A.rank < (Ty.mkArr As τ).rank := by
  induction As with
  | nil => intro A hA; simp at hA
  | cons B As ih =>
    intro A hA
    have e : ∀ a b : Nat, Nat.max a b = max a b := fun _ _ => rfl
    simp only [Ty.mkArr, Ty.rank, e]
    rcases List.mem_cons.mp hA with rfl | hA
    · omega
    · have := ih A hA
      omega

theorem forall2_mem {R : Term → Ty → Prop} {us : List Term} {As : List Ty}
    (h : List.Forall₂ R us As) : ∀ u ∈ us, ∃ A, R u A := by
  induction h with
  | nil => intro u hu; simp at hu
  | cons hab _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨_, hab⟩
    · exact ih u hu

theorem forall2_map {R R' : Term → Ty → Prop} {f : Term → Term} {us : List Term} {As : List Ty}
    (h : List.Forall₂ R us As) (hf : ∀ u A, R u A → R' (f u) A) :
    List.Forall₂ R' (us.map f) As := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hf _ _ hab) ih

theorem appl_of_subst (σ : Ty) (hs : IsSubstitutive σ) : IsApplicative σ := by
  intro Γ τ t r ht hr hIt hIr
  induction hIt generalizing τ with
  | var n us hus _ =>
    rw [← appList_snoc]
    apply IN.var
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hus u hu
    · simp at hu; rw [hu]; exact hIr
  | @lam b _ _ =>
    cases ht with
    | lam hb =>
      exact IN.beta (us := []) (hs [] Γ τ b r hb hr (by assumption) hIr) hIr
  | @beta a s us h1 h2 ih1 _ =>
    rw [← appList_snoc]
    apply IN.beta _ h2
    rw [appList_snoc]
    exact ih1 τ (subj_red (step_appList_head (BetaStep.beta a s) us) ht)

theorem appl_chain {Δ : List Ty} {τ : Ty} {us : List Term} {As : List Ty}
    (h2 : List.Forall₂ (fun u A => HasType Δ u A) us As) :
    ∀ r, HasType Δ r (Ty.mkArr As τ) → (∀ u ∈ us, IN u) → (∀ A ∈ As, IsApplicative A) →
      IN r → IN (appList r us) := by
  induction h2 with
  | nil => intro r _ _ _ hr; exact hr
  | @cons u A us As hab _ ih =>
    intro r hrt hus hA hr
    apply ih (.app r u) (HasType.app hrt hab) (fun v hv => hus v (List.mem_cons_of_mem _ hv))
      (fun B hB => hA B (List.mem_cons_of_mem _ hB))
    exact hA A List.mem_cons_self Δ _ r u hrt hab hr (hus u List.mem_cons_self)

theorem subst_of_appl (σ : Ty) (ha : ∀ τ : Ty, τ.rank < σ.rank → IsApplicative τ) :
    IsSubstitutive σ := by
  intro Γ₁ Γ₂ τ t r ht hr hIt hIr
  induction hIt generalizing Γ₁ τ r with
  | var n us _ ih =>
    obtain ⟨As, hv, h2⟩ := appList_inv us _ _ ht
    have hIus : ∀ u ∈ us.map (subst Γ₁.length r), IN u := by
      apply IN_map
      intro u hu
      obtain ⟨A, hA⟩ := forall2_mem h2 u hu
      exact ih u hu Γ₁ A r hA hr hIr
    rw [subst_appList, subst_var]
    split_ifs with h1 h3
    · exact IN.var _ _ hIus
    · subst h3
      cases hv with
      | var hn =>
        rw [List.getElem?_append_right (le_refl _)] at hn
        simp at hn
        apply appl_chain (τ := τ) (forall2_map h2 (fun u A hu => subst_typed hu Γ₁ Γ₂ σ r rfl hr)) r
          (by rw [← hn]; exact hr) hIus
        · intro A hA
          apply ha
          rw [hn]
          exact rank_mkArr As τ A hA
        · exact hIr
    · exact IN.var _ _ hIus
  | @lam b _ ih =>
    cases ht with
    | @lam _ _ A B hb =>
      simp only [subst]
      apply IN.lam
      exact ih (A :: Γ₁) B (lift 0 1 r) hb (weaken0 hr A) (IN_lift hIr 0 1)
  | @beta a s us _ _ ih1 ih2 =>
    obtain ⟨As, hv, _⟩ := appList_inv us _ _ ht
    cases hv with
    | @app _ _ _ A _ _ hs =>
      rw [subst_appList]
      simp only [subst]
      apply IN.beta
      · have := ih1 Γ₁ τ r (subj_red (step_appList_head (BetaStep.beta a s) us) ht) hr hIr
        rw [subst_appList, subst_subst a 0 Γ₁.length r s (Nat.zero_le _)] at this
        exact this
      · exact ih2 Γ₁ A r hs hr hIr

theorem both_all : ∀ σ : Ty, IsSubstitutive σ ∧ IsApplicative σ := by
  have key : ∀ n, ∀ σ : Ty, σ.rank < n → IsSubstitutive σ ∧ IsApplicative σ := by
    intro n
    induction n with
    | zero => intro σ h; omega
    | succ n ih =>
      intro σ hσ
      have hs : IsSubstitutive σ := subst_of_appl σ (fun τ hτ => (ih τ (by omega)).2)
      exact ⟨hs, appl_of_subst σ hs⟩
  exact fun σ => key _ σ (Nat.lt_succ_self _)

theorem typed_IN {Γ : List Ty} {t : Term} {σ : Ty} (h : HasType Γ t σ) : IN t := by
  induction h with
  | var _ => exact IN.var _ [] (by simp)
  | lam _ ih => exact IN.lam ih
  | @app Γ t r σ τ h1 h2 ih1 ih2 => exact (both_all σ).2 Γ τ t r h1 h2 ih1 ih2

end OMA.S_mo_395930.Pf

namespace OMA.S_mo_395930.Pf

/-! ## IN implies SN -/

inductive ListStep : List Term → List Term → Prop where
  | head {u u' : Term} (us : List Term) : BetaStep u u' → ListStep (u :: us) (u' :: us)
  | tail (u : Term) {us us' : List Term} : ListStep us us' → ListStep (u :: us) (u :: us')

theorem SN_star {t t' : Term} (h : BetaStar t t') (ht : SN t) : SN t' := by
  induction h with
  | refl => exact ht
  | step s _ ih => exact ih (ht.inv s)

theorem SN_preimage {f : Term → Term} (hf : ∀ a b, BetaStep a b → BetaStep (f a) (f b)) :
    ∀ a, SN (f a) → SN a := by
  intro a h
  generalize hx : f a = x at h
  induction h generalizing a with
  | intro x _ ih =>
    subst hx
    constructor
    intro y hy
    exact ih (f y) (hf _ _ hy) y rfl

theorem appList_append (h : Term) (us vs : List Term) :
    appList h (us ++ vs) = appList (appList h us) vs := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => exact ih _

theorem SN_head {h : Term} {us : List Term} (hs : SN (appList h us)) : SN h :=
  SN_preimage (f := fun x => appList x us) (fun _ _ s => step_appList_head s us) h hs

theorem SN_arg {h : Term} {us : List Term} (hs : SN (appList h us)) : ∀ u ∈ us, SN u := by
  intro u hu
  obtain ⟨us1, us2, rfl⟩ := List.append_of_mem hu
  rw [appList_append] at hs
  have := SN_head (us := us2) (h := .app (appList h us1) u) hs
  exact SN_preimage (f := fun x => .app (appList h us1) x) (fun _ _ s => BetaStep.appR s) u this

theorem step_appList_args {us us' : List Term} (s : ListStep us us') :
    ∀ h, BetaStep (appList h us) (appList h us') := by
  induction s with
  | head us s => intro h; exact step_appList_head (BetaStep.appR s) us
  | tail u _ ih => intro h; exact ih _

theorem step_inv (us : List Term) : ∀ (h s : Term), BetaStep (appList h us) s →
    (∃ h', BetaStep h h' ∧ s = appList h' us) ∨ (∃ us', ListStep us us' ∧ s = appList h us') ∨
    (∃ b u us', h = .lam b ∧ us = u :: us' ∧ s = appList (subst 0 u b) us') := by
  induction us with
  | nil => intro h s hs; exact Or.inl ⟨s, hs, rfl⟩
  | cons u us ih =>
    intro h s hs
    rcases ih (.app h u) s hs with ⟨h', hh, rfl⟩ | ⟨us', hl, rfl⟩ | ⟨b, u', us', hb, _, _⟩
    · cases hh with
      | beta b r => exact Or.inr (Or.inr ⟨b, u, us, rfl, rfl, rfl⟩)
      | appL hh => exact Or.inl ⟨_, hh, rfl⟩
      | appR hh => exact Or.inr (Or.inl ⟨_, ListStep.head us hh, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, ListStep.tail u hl, rfl⟩)
    · cases hb

theorem acc_cons {u : Term} (hu : SN u) : ∀ {us : List Term},
    Acc (fun a b => ListStep b a) us → Acc (fun a b => ListStep b a) (u :: us) := by
  induction hu with
  | intro u hu' ihu =>
    intro us hus
    induction hus with
    | intro us hus' ihus =>
      constructor
      intro y hy
      cases hy with
      | head _ s => exact ihu _ s (Acc.intro us hus')
      | tail _ s => exact ihus _ s

theorem acc_list : ∀ us : List Term, (∀ u ∈ us, SN u) → Acc (fun a b => ListStep b a) us := by
  intro us
  induction us with
  | nil =>
    intro _
    constructor
    intro y hy
    cases hy
  | cons u us ih =>
    intro h
    exact acc_cons (h u List.mem_cons_self) (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem SN_var (n : Nat) (us : List Term) (h : ∀ u ∈ us, SN u) : SN (appList (.var n) us) := by
  have hacc := acc_list us h
  clear h
  induction hacc with
  | intro us _ ih =>
    constructor
    intro s hs
    rcases step_inv us _ s hs with ⟨h', hh, _⟩ | ⟨us', hl, rfl⟩ | ⟨b, _, _, hb, _, _⟩
    · cases hh
    · exact ih us' hl
    · cases hb

theorem SN_lam {t : Term} (h : SN t) : SN (.lam t) := by
  induction h with
  | intro t _ ih =>
    constructor
    intro s hs
    cases hs with
    | lam hs => exact ih _ hs

theorem SN_beta_aux {t : Term} (ht : SN t) : ∀ {r : Term}, SN r → ∀ {us : List Term},
    Acc (fun a b => ListStep b a) us → SN (appList (subst 0 r t) us) →
      SN (appList (.app (.lam t) r) us) := by
  induction ht with
  | intro t _ iht =>
    intro r hr
    induction hr with
    | intro r hr' ihr =>
      intro us hus
      induction hus with
      | intro us hus' ihus =>
        intro hsn
        constructor
        intro s hs
        rcases step_inv us _ s hs with ⟨h', hh, rfl⟩ | ⟨us', hl, rfl⟩ | ⟨b, _, _, hb, _, _⟩
        · cases hh with
          | beta => exact hsn
          | appL hh =>
            cases hh with
            | lam hh =>
              exact iht _ hh (Acc.intro r hr') (Acc.intro us hus')
                (hsn.inv (step_appList_head (step_subst hh 0 r) us))
          | appR hh =>
            exact ihr _ hh (Acc.intro us hus')
              (SN_star (star_map (f := fun x => appList x us)
                (fun _ _ s => step_appList_head s us) (subst_arg_step t 0 r _ hh)) hsn)
        · exact ihus us' hl (hsn.inv (step_appList_args hl _))
        · cases hb

theorem IN_SN {t : Term} (h : IN t) : SN t := by
  induction h with
  | var n us _ ih => exact SN_var n us ih
  | lam _ ih => exact SN_lam ih
  | @beta t r us _ _ ih1 ih2 =>
    have hus := SN_arg ih1
    have ht : SN t := SN_preimage (f := subst 0 r) (fun _ _ s => step_subst s 0 r) t (SN_head ih1)
    exact SN_beta_aux ht ih2 (acc_list us hus) ih1

/-! ## SN implies IN -/

inductive Sub : Term → Term → Prop where
  | refl (t : Term) : Sub t t
  | lam {s t : Term} : Sub s t → Sub s (.lam t)
  | appL {s t : Term} (u : Term) : Sub s t → Sub s (.app t u)
  | appR {s u : Term} (t : Term) : Sub s u → Sub s (.app t u)

theorem sub_trans {a b c : Term} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := by
  induction h2 with
  | refl => exact h1
  | lam _ ih => exact Sub.lam ih
  | appL u _ ih => exact Sub.appL u ih
  | appR t _ ih => exact Sub.appR t ih

theorem sub_step {s t : Term} (h : Sub s t) : ∀ {s'}, BetaStep s s' → ∃ t', BetaStep t t' ∧ Sub s' t' := by
  induction h with
  | refl => intro s' hs; exact ⟨s', hs, Sub.refl _⟩
  | lam _ ih =>
    intro s' hs
    obtain ⟨t', h1, h2⟩ := ih hs
    exact ⟨_, BetaStep.lam h1, Sub.lam h2⟩
  | appL u _ ih =>
    intro s' hs
    obtain ⟨t', h1, h2⟩ := ih hs
    exact ⟨_, BetaStep.appL h1, Sub.appL u h2⟩
  | appR t _ ih =>
    intro s' hs
    obtain ⟨t', h1, h2⟩ := ih hs
    exact ⟨_, BetaStep.appR h1, Sub.appR t h2⟩

def tsize : Term → Nat
  | .var _ => 1
  | .lam t => tsize t + 1
  | .app t u => tsize t + tsize u + 1

theorem sub_appList_head {x h : Term} (hx : Sub x h) (us : List Term) : Sub x (appList h us) := by
  induction us generalizing h with
  | nil => exact hx
  | cons u us ih => exact ih (Sub.appL u hx)

theorem size_appList_head (h : Term) (us : List Term) : tsize h ≤ tsize (appList h us) := by
  induction us generalizing h with
  | nil => exact le_refl _
  | cons u us ih =>
    have := ih (.app h u)
    simp only [tsize] at this
    show tsize h ≤ tsize (appList (.app h u) us)
    omega

theorem arg_facts {h u : Term} {us : List Term} (hu : u ∈ us) :
    Sub u (appList h us) ∧ tsize u < tsize (appList h us) := by
  obtain ⟨us1, us2, rfl⟩ := List.append_of_mem hu
  rw [appList_append]
  refine ⟨sub_appList_head (Sub.appR _ (Sub.refl u)) us2, ?_⟩
  have := size_appList_head (.app (appList h us1) u) us2
  show tsize u < tsize (appList (.app (appList h us1) u) us2)
  simp only [tsize] at this
  omega

theorem decomp (s : Term) : (∃ b, s = .lam b) ∨ (∃ n us, s = appList (.var n) us) ∨
    (∃ b r us, s = appList (.app (.lam b) r) us) := by
  induction s with
  | var n => exact Or.inr (Or.inl ⟨n, [], rfl⟩)
  | lam b _ => exact Or.inl ⟨b, rfl⟩
  | app t u iht _ =>
    rcases iht with ⟨b, rfl⟩ | ⟨n, us, rfl⟩ | ⟨b, r, us, rfl⟩
    · exact Or.inr (Or.inr ⟨b, u, [], rfl⟩)
    · exact Or.inr (Or.inl ⟨n, us ++ [u], (appList_snoc _ _ _).symm⟩)
    · exact Or.inr (Or.inr ⟨b, r, us ++ [u], (appList_snoc _ _ _).symm⟩)

theorem SN_IN_aux {T : Term} (hT : SN T) : ∀ s, Sub s T → IN s := by
  induction hT with
  | intro T _ ihT =>
    have key : ∀ m, ∀ s, tsize s < m → Sub s T → IN s := by
      intro m
      induction m with
      | zero => intro s hs; omega
      | succ m ihm =>
        intro s hs hsub
        rcases decomp s with ⟨b, rfl⟩ | ⟨n, us, rfl⟩ | ⟨b, r, us, rfl⟩
        · apply IN.lam
          apply ihm b (by simp only [tsize] at hs; omega)
          exact sub_trans (Sub.lam (Sub.refl b)) hsub
        · apply IN.var
          intro u hu
          obtain ⟨h1, h2⟩ := arg_facts (h := .var n) hu
          exact ihm u (by omega) (sub_trans h1 hsub)
        · apply IN.beta
          · obtain ⟨T', h1, h2⟩ := sub_step hsub (step_appList_head (BetaStep.beta b r) us)
            exact ihT T' h1 _ h2
          · have h1 := size_appList_head (.app (.lam b) r) us
            simp only [tsize] at h1
            apply ihm r (by omega)
            exact sub_trans (sub_appList_head (Sub.appR _ (Sub.refl r)) us) hsub
    exact fun s hs => key _ s (Nat.lt_succ_self _) hs

theorem SN_IN {t : Term} (h : SN t) : IN t := SN_IN_aux h t (Sub.refl t)

theorem normal_form {t : Term} (h : SN t) : ∃ t₀, BetaStar t t₀ ∧ ∀ t', ¬ BetaStep t₀ t' := by
  induction h with
  | intro t _ ih =>
    by_cases hs : ∃ t', BetaStep t t'
    · obtain ⟨t', ht'⟩ := hs
      obtain ⟨t₀, h1, h2⟩ := ih t' ht'
      exact ⟨t₀, BetaStar.step ht' h1, h2⟩
    · push Not at hs
      exact ⟨t, BetaStar.refl t, hs⟩

end OMA.S_mo_395930.Pf

namespace OMA.S_mo_395930.Pf

/-! ## Sequent calculus via Curry-Howard -/

theorem cf_weaken {Γ : List Ty} {C : Ty} (h : CutFree Γ C) :
    ∀ Γ' : List Ty, (∀ x ∈ Γ, x ∈ Γ') → CutFree Γ' C := by
  induction h with
  | ax hC => intro Γ' hs; exact CutFree.ax (hs _ hC)
  | impR _ ih =>
    intro Γ' hs
    apply CutFree.impR
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs x hx)
  | impL hAB _ _ ih1 ih2 =>
    intro Γ' hs
    apply CutFree.impL (hs _ hAB) (ih1 Γ' hs)
    apply ih2
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs x hx)

theorem seq_of_cf {Γ : List Ty} {C : Ty} (h : CutFree Γ C) : SeqProof Γ C := by
  induction h with
  | ax hC => exact SeqProof.ax hC
  | impR _ ih => exact SeqProof.impR ih
  | impL hAB _ _ ih1 ih2 => exact SeqProof.impL hAB ih1 ih2

theorem seq_term {Γ : List Ty} {C : Ty} (h : SeqProof Γ C) : ∃ t, HasType Γ t C := by
  induction h with
  | ax hC =>
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hC
    exact ⟨_, HasType.var hn⟩
  | impR _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨_, HasType.lam ht⟩
  | impL hAB _ _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hAB
    obtain ⟨a, ha⟩ := ih1
    obtain ⟨c, hc⟩ := ih2
    exact ⟨_, HasType.app (HasType.lam hc) (HasType.app (HasType.var hn) ha)⟩
  | cut _ _ ih1 ih2 =>
    obtain ⟨a, ha⟩ := ih1
    obtain ⟨c, hc⟩ := ih2
    exact ⟨_, HasType.app (HasType.lam hc) ha⟩

theorem readback (t : Term) :
    (∀ Γ C, HasType Γ t C → (∀ t', ¬ BetaStep t t') → CutFree Γ C) ∧
    (∀ Γ D, HasType Γ t D → (∀ t', ¬ BetaStep t t') → (∀ b, t ≠ .lam b) →
      ∀ C, CutFree (D :: Γ) C → CutFree Γ C) := by
  induction t with
  | var n =>
    refine ⟨fun Γ C ht _ => ?_, fun Γ D ht _ _ C hc => ?_⟩
    · cases ht with
      | var hn => exact CutFree.ax (List.mem_of_getElem? hn)
    · cases ht with
      | var hn =>
        apply cf_weaken hc
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_of_getElem? hn
        · exact hx
  | lam b ihb =>
    refine ⟨fun Γ C ht hn => ?_, fun Γ D _ _ hb => absurd rfl (hb b)⟩
    cases ht with
    | lam hb =>
      exact CutFree.impR (ihb.1 _ _ hb (fun t' hs => hn _ (BetaStep.lam hs)))
  | app f u ihf ihu =>
    have hnf : ∀ {Γ D}, HasType Γ (.app f u) D → (∀ t', ¬ BetaStep (.app f u) t') →
        ∀ C, CutFree (D :: Γ) C → CutFree Γ C := by
      intro Γ D ht hn C hc
      cases ht with
      | @app _ _ _ A _ h1 h2 =>
        have hf : ∀ t', ¬ BetaStep f t' := fun t' hs => hn _ (BetaStep.appL hs)
        have hu : ∀ t', ¬ BetaStep u t' := fun t' hs => hn _ (BetaStep.appR hs)
        have hfl : ∀ b, f ≠ .lam b := by
          rintro b rfl
          exact hn _ (BetaStep.beta b u)
        have cu := ihu.1 Γ A h2 hu
        apply ihf.2 Γ _ h1 hf hfl C
        apply CutFree.impL List.mem_cons_self
        · exact cf_weaken cu _ (fun x hx => List.mem_cons_of_mem _ hx)
        · apply cf_weaken hc
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    refine ⟨fun Γ C ht hn => hnf ht hn C (CutFree.ax List.mem_cons_self),
      fun Γ D ht hn _ C hc => hnf ht hn C hc⟩

theorem typed_cf {Γ : List Ty} {t : Term} {C : Ty} (ht : HasType Γ t C) :
    ∃ t₀ : Term, BetaStar t t₀ ∧ HasType Γ t₀ C ∧ (∀ t', ¬ BetaStep t₀ t') ∧ CutFree Γ C := by
  obtain ⟨t₀, h1, h2⟩ := normal_form (IN_SN (typed_IN ht))
  have h3 := subj_red_star h1 ht
  exact ⟨t₀, h1, h3, h2, (readback t₀).1 Γ C h3 h2⟩

theorem cut_elim {Γ : List Ty} {C : Ty} (h : SeqProof Γ C) : CutFree Γ C := by
  obtain ⟨t, ht⟩ := seq_term h
  obtain ⟨_, _, _, _, h⟩ := typed_cf ht
  exact h

theorem mix_all (A : Ty) : MixAdmissible A := by
  intro Γ Δ C h1 h2
  apply cut_elim
  apply SeqProof.cut (A := A)
  · exact seq_of_cf (cf_weaken h1 _ (fun x hx => List.mem_append_left _ hx))
  · apply seq_of_cf
    apply cf_weaken h2
    intro x hx
    by_cases hxA : x = A
    · rw [hxA]; exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      apply List.mem_append_right
      simp [List.mem_filter, hx, hxA]

theorem spine_facts (σ : Ty) : Ty.mkArr σ.spine .base = σ ∧ ∀ τ ∈ σ.spine, τ.rank < σ.rank := by
  induction σ with
  | base => exact ⟨rfl, fun τ h => by simp [Ty.spine] at h⟩
  | arr A B _ ihB =>
    refine ⟨?_, ?_⟩
    · show Ty.arr A (Ty.mkArr B.spine .base) = Ty.arr A B
      rw [ihB.1]
    · intro τ hτ
      have e : ∀ a b : Nat, Nat.max a b = max a b := fun _ _ => rfl
      simp only [Ty.rank, e]
      rcases List.mem_cons.mp hτ with rfl | hτ
      · omega
      · have := ihB.2 τ hτ
        omega

theorem full : type_of% @OMA.S_mo_395930.main := by
  refine ⟨fun t => ⟨IN_SN, SN_IN⟩, ⟨spine_facts, appl_of_subst, subst_of_appl, both_all,
    fun Γ t σ h => ⟨typed_IN h, IN_SN (typed_IN h)⟩⟩, ⟨fun A _ => mix_all A, mix_all,
    fun Γ C h => cut_elim h⟩, ⟨fun Γ C h => ?_, fun Γ t C h => ?_⟩⟩
  · obtain ⟨t, ht⟩ := seq_term (seq_of_cf h)
    obtain ⟨t₀, _, h2, h3, _⟩ := typed_cf ht
    exact ⟨t₀, h2, h3⟩
  · obtain ⟨t₀, h1, h2, h3, h4⟩ := typed_cf h
    exact ⟨seq_of_cf h4, h4, t₀, h1, h2, h3⟩

end OMA.S_mo_395930.Pf

theorem OMA.solution : type_of% @OMA.S_mo_395930.main := OMA.S_mo_395930.Pf.full
