import OMAStatements.S_mo_296211

/-!
# Proof for Problem mo-296211: The Curry–Howard Isomorphism and models for an intuitionistic modal logic and its bimodal translation

Purely constructive proof (zero `Classical.choice`) of `OMA.S_mo_296211.main`.
-/

namespace OMA.P_mo_296211

open OMA.S_mo_296211

/-! ### Section 1: Equivalence of `LaxProv` and `BindProv` `(1a)` -/

private theorem bindProv_weak {Γ Δ : List LaxForm} {A : LaxForm}
    (h : BindProv Γ A) : (∀ x, x ∈ Γ → x ∈ Δ) → BindProv Δ A := by
  induction h generalizing Δ with
  | ax hmem => intro hsub; exact BindProv.ax (hsub _ hmem)
  | botE _ ih => intro hsub; exact BindProv.botE (ih hsub)
  | andI _ _ ih1 ih2 => intro hsub; exact BindProv.andI (ih1 hsub) (ih2 hsub)
  | andEL _ ih => intro hsub; exact BindProv.andEL (ih hsub)
  | andER _ ih => intro hsub; exact BindProv.andER (ih hsub)
  | orIL _ ih => intro hsub; exact BindProv.orIL (ih hsub)
  | orIR _ ih => intro hsub; exact BindProv.orIR (ih hsub)
  | orE _ _ _ ih0 ih1 ih2 =>
    intro hsub
    refine BindProv.orE (ih0 hsub) (ih1 ?_) (ih2 ?_)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub x htail)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub x htail)
  | impI _ ih =>
    intro hsub
    refine BindProv.impI (ih ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htail
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hsub x htail)
  | impE _ _ ih1 ih2 => intro hsub; exact BindProv.impE (ih1 hsub) (ih2 hsub)
  | ret _ ih => intro hsub; exact BindProv.ret (ih hsub)
  | bind _ _ ih1 ih2 =>
    intro hsub
    refine BindProv.bind (ih1 hsub) (ih2 ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htail
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hsub x htail)

private theorem lax_to_bind {Γ : List LaxForm} {A : LaxForm}
    (h : LaxProv Γ A) : BindProv Γ A := by
  induction h with
  | ax hmem => exact BindProv.ax hmem
  | botE _ ih => exact BindProv.botE ih
  | andI _ _ ih1 ih2 => exact BindProv.andI ih1 ih2
  | andEL _ ih => exact BindProv.andEL ih
  | andER _ ih => exact BindProv.andER ih
  | orIL _ ih => exact BindProv.orIL ih
  | orIR _ ih => exact BindProv.orIR ih
  | orE _ _ _ ih0 ih1 ih2 => exact BindProv.orE ih0 ih1 ih2
  | impI _ ih => exact BindProv.impI ih
  | impE _ _ ih1 ih2 => exact BindProv.impE ih1 ih2
  | laxR _ ih => exact BindProv.ret ih
  | laxM _ ih => exact BindProv.bind ih (BindProv.ax (List.mem_cons_self ..))
  | @laxS Γ0 A0 B0 _ ih =>
    refine BindProv.bind (BindProv.andEL ih) ?_
    have ih' : BindProv (A0 :: Γ0) (LaxForm.and (LaxForm.lax A0) (LaxForm.lax B0)) :=
      bindProv_weak ih (fun x hx => List.mem_cons_of_mem A0 hx)
    refine BindProv.bind (BindProv.andER ih') ?_
    exact BindProv.ret (BindProv.andI
      (BindProv.ax (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (BindProv.ax (List.mem_cons_self ..)))
  | laxMono _ _ ihAB ihA =>
    refine BindProv.bind ihA (BindProv.ret (bindProv_weak ihAB ?_))
    intro x hx
    rcases List.mem_singleton.mp hx with rfl
    exact List.mem_cons_self ..

private theorem bind_to_lax {Γ : List LaxForm} {A : LaxForm}
    (h : BindProv Γ A) : LaxProv Γ A := by
  induction h with
  | ax hmem => exact LaxProv.ax hmem
  | botE _ ih => exact LaxProv.botE ih
  | andI _ _ ih1 ih2 => exact LaxProv.andI ih1 ih2
  | andEL _ ih => exact LaxProv.andEL ih
  | andER _ ih => exact LaxProv.andER ih
  | orIL _ ih => exact LaxProv.orIL ih
  | orIR _ ih => exact LaxProv.orIR ih
  | orE _ _ _ ih0 ih1 ih2 => exact LaxProv.orE ih0 ih1 ih2
  | impI _ ih => exact LaxProv.impI ih
  | impE _ _ ih1 ih2 => exact LaxProv.impE ih1 ih2
  | ret _ ih => exact LaxProv.laxR ih
  | @bind Γ0 A0 B0 _ _ ihA ihB =>
    have h1 : LaxProv Γ0 (LaxForm.lax (LaxForm.imp A0 (LaxForm.lax B0))) :=
      LaxProv.laxR (LaxProv.impI ihB)
    have h2 := LaxProv.laxS (LaxProv.andI h1 ihA)
    have hMP : LaxProv [LaxForm.and (LaxForm.imp A0 (LaxForm.lax B0)) A0] (LaxForm.lax B0) :=
      LaxProv.impE
        (LaxProv.andEL (LaxProv.ax (List.mem_singleton.mpr rfl)))
        (LaxProv.andER (LaxProv.ax (List.mem_singleton.mpr rfl)))
    exact LaxProv.laxM (LaxProv.laxMono hMP h2)

private theorem part_1a (Γ : List LaxForm) (A : LaxForm) :
    LaxProv Γ A ↔ BindProv Γ A :=
  ⟨lax_to_bind, bind_to_lax⟩

/-! ### Section 2: Curry–Howard Computational Soundness `(1b)` -/

private def lookupCtx (M : StrongMonad) (ρ : Nat → Type 0) :
    ∀ {Γ : List LaxForm} {A : LaxForm}, A ∈ Γ → evalCtx M ρ Γ → evalForm M ρ A
  | [], _, h, _ => False.elim (List.not_mem_nil h)
  | B :: _, A, h, ⟨a, rest⟩ =>
    if heq : A = B then heq ▸ a
    else lookupCtx M ρ
      (by rcases List.mem_cons.mp h with rfl | htail
          · exact False.elim (heq rfl)
          · exact htail) rest

private theorem bind_sound_monad (M : StrongMonad) (ρ : Nat → Type 0)
    {Γ : List LaxForm} {A : LaxForm} (h : BindProv Γ A) :
    Nonempty (evalCtx M ρ Γ → evalForm M ρ A) := by
  induction h with
  | ax hmem => exact ⟨lookupCtx M ρ hmem⟩
  | botE _ ih =>
    rcases ih with ⟨f⟩
    exact ⟨fun γ => Empty.elim (f γ)⟩
  | andI _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1⟩
    rcases ih2 with ⟨f2⟩
    exact ⟨fun γ => (f1 γ, f2 γ)⟩
  | andEL _ ih =>
    rcases ih with ⟨f⟩
    exact ⟨fun γ => (f γ).1⟩
  | andER _ ih =>
    rcases ih with ⟨f⟩
    exact ⟨fun γ => (f γ).2⟩
  | orIL _ ih =>
    rcases ih with ⟨f⟩
    exact ⟨fun γ => Sum.inl (f γ)⟩
  | orIR _ ih =>
    rcases ih with ⟨f⟩
    exact ⟨fun γ => Sum.inr (f γ)⟩
  | orE _ _ _ ih0 ih1 ih2 =>
    rcases ih0 with ⟨f0⟩
    rcases ih1 with ⟨f1⟩
    rcases ih2 with ⟨f2⟩
    exact ⟨fun γ => match f0 γ with
      | Sum.inl a => f1 (a, γ)
      | Sum.inr b => f2 (b, γ)⟩
  | impI _ ih =>
    rcases ih with ⟨f⟩
    exact ⟨fun γ a => f (a, γ)⟩
  | impE _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1⟩
    rcases ih2 with ⟨f2⟩
    exact ⟨fun γ => f1 γ (f2 γ)⟩
  | ret _ ih =>
    rcases ih with ⟨f⟩
    exact ⟨fun γ => M.ret (f γ)⟩
  | bind _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1⟩
    rcases ih2 with ⟨f2⟩
    exact ⟨fun γ => M.bind (f1 γ) (fun a => f2 (a, γ))⟩

private theorem part_1b (M : StrongMonad) (ρ : Nat → Type 0)
    (Γ : List LaxForm) (A : LaxForm) (h : LaxProv Γ A) :
    Nonempty (evalCtx M ρ Γ → evalForm M ρ A) :=
  bind_sound_monad M ρ (lax_to_bind h)

/-! ### Section 3: Bimodal S4 Gödel Translation Soundness `(1c)` -/

private theorem bimodal_hered (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) :
    ∀ (A : LaxForm) {w u : Fr.W}, Fr.ri w u →
      bimodalEval Fr V A w → bimodalEval Fr V A u
  | LaxForm.bot, _, _, hwu, hw => fun w' huw' => hw w' (Fr.ri_trans _ _ _ hwu huw')
  | LaxForm.var _, _, _, hwu, hw => fun w' huw' => hw w' (Fr.ri_trans _ _ _ hwu huw')
  | LaxForm.and A B, _, _, hwu, ⟨hA, hB⟩ =>
    ⟨bimodal_hered Fr V A hwu hA, bimodal_hered Fr V B hwu hB⟩
  | LaxForm.or A B, _, _, hwu, hAB =>
    match hAB with
    | Or.inl hA => Or.inl (bimodal_hered Fr V A hwu hA)
    | Or.inr hB => Or.inr (bimodal_hered Fr V B hwu hB)
  | LaxForm.imp _ _, _, _, hwu, hw => fun w' huw' => hw w' (Fr.ri_trans _ _ _ hwu huw')
  | LaxForm.lax _, _, _, hwu, hw => fun w' huw' => hw w' (Fr.ri_trans _ _ _ hwu huw')

private theorem bimodal_fallible (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) :
    ∀ (A : LaxForm) {w : Fr.W}, Fr.fallible w → bimodalEval Fr V A w
  | LaxForm.bot, _, hw => fun w' hww' => Fr.fallible_hered _ w' hww' hw
  | LaxForm.var _, _, hw => fun w' hww' => Or.inr (Fr.fallible_hered _ w' hww' hw)
  | LaxForm.and A B, _, hw => ⟨bimodal_fallible Fr V A hw, bimodal_fallible Fr V B hw⟩
  | LaxForm.or A _, _, hw => Or.inl (bimodal_fallible Fr V A hw)
  | LaxForm.imp _ B, _, hw => fun w' hww' _ =>
    bimodal_fallible Fr V B (Fr.fallible_hered _ w' hww' hw)
  | LaxForm.lax A, _, hw => fun w' hww' =>
    ⟨w', Fr.rm_refl w', bimodal_fallible Fr V A (Fr.fallible_hered _ w' hww' hw)⟩

private theorem part_1c (Fr : BimodalFrame) (V : Nat → Fr.W → Prop)
    (Γ : List LaxForm) (A : LaxForm) (h : LaxProv Γ A) :
    ∀ w : Fr.W, (∀ B ∈ Γ, bimodalEval Fr V B w) → bimodalEval Fr V A w := by
  induction h with
  | ax hmem => intro w hΓ; exact hΓ _ hmem
  | botE _ ih =>
    intro w hΓ
    have hbot := ih w hΓ
    exact bimodal_fallible Fr V _ (hbot w (Fr.ri_refl w))
  | andI _ _ ih1 ih2 => intro w hΓ; exact ⟨ih1 w hΓ, ih2 w hΓ⟩
  | andEL _ ih => intro w hΓ; exact (ih w hΓ).1
  | andER _ ih => intro w hΓ; exact (ih w hΓ).2
  | orIL _ ih => intro w hΓ; exact Or.inl (ih w hΓ)
  | orIR _ ih => intro w hΓ; exact Or.inr (ih w hΓ)
  | orE _ _ _ ih0 ih1 ih2 =>
    intro w hΓ
    rcases ih0 w hΓ with hA | hB
    · refine ih1 w fun C hC => ?_
      rcases List.mem_cons.mp hC with rfl | htail
      · exact hA
      · exact hΓ C htail
    · refine ih2 w fun C hC => ?_
      rcases List.mem_cons.mp hC with rfl | htail
      · exact hB
      · exact hΓ C htail
  | impI _ ih =>
    intro w hΓ w' hww' hA
    refine ih w' fun C hC => ?_
    rcases List.mem_cons.mp hC with rfl | htail
    · exact hA
    · exact bimodal_hered Fr V C hww' (hΓ C htail)
  | impE _ _ ih1 ih2 =>
    intro w hΓ
    exact ih1 w hΓ w (Fr.ri_refl w) (ih2 w hΓ)
  | laxR _ ih =>
    intro w hΓ w' hww'
    exact ⟨w', Fr.rm_refl w', bimodal_hered Fr V _ hww' (ih w hΓ)⟩
  | laxM _ ih =>
    intro w hΓ w' hww'
    rcases ih w hΓ w' hww' with ⟨u, hw'u, hu⟩
    rcases hu u (Fr.ri_refl u) with ⟨z, huz, hz⟩
    exact ⟨z, Fr.rm_trans w' u z hw'u huz, hz⟩
  | laxS _ ih =>
    intro w hΓ w' hww'
    rcases ih w hΓ with ⟨hA, hB⟩
    rcases hA w' hww' with ⟨u1, hw'u1, hu1A⟩
    have hwu1 : Fr.ri w u1 := Fr.ri_trans w w' u1 hww' (Fr.rm_sub_ri w' u1 hw'u1)
    rcases hB u1 hwu1 with ⟨u2, hu1u2, hu2B⟩
    have hu2A := bimodal_hered Fr V _ (Fr.rm_sub_ri u1 u2 hu1u2) hu1A
    exact ⟨u2, Fr.rm_trans w' u1 u2 hw'u1 hu1u2, hu2A, hu2B⟩
  | laxMono _ _ ihAB ihA =>
    intro w hΓ w' hww'
    rcases ihA w hΓ w' hww' with ⟨u, hw'u, huA⟩
    refine ⟨u, hw'u, ihAB u ?_⟩
    intro C hC
    rcases List.mem_singleton.mp hC with rfl
    exact huA

/-! ### Section 4: Algebraic Heyting–Nucleus Soundness & Classical Collapse `(1d)` -/

private def ctxMeet (H : LaxHeyting) (ρ : Nat → H.Carrier) : List LaxForm → H.Carrier
  | [] => H.top
  | A :: Γ => H.meet (heytingEval H ρ A) (ctxMeet H ρ Γ)

private theorem ctxMeet_mem (H : LaxHeyting) (ρ : Nat → H.Carrier) :
    ∀ {Γ : List LaxForm} {A : LaxForm}, A ∈ Γ →
      H.le (ctxMeet H ρ Γ) (heytingEval H ρ A)
  | [], _, h => False.elim (List.not_mem_nil h)
  | B :: Γ, A, h => by
    rcases List.mem_cons.mp h with rfl | htail
    · exact H.meet_le_left _ _
    · exact H.le_trans _ _ _ (H.meet_le_right _ _) (ctxMeet_mem H ρ htail)

private theorem meet_comm_le (H : LaxHeyting) (a b : H.Carrier) :
    H.le (H.meet a b) (H.meet b a) :=
  H.le_meet _ _ _ (H.meet_le_right a b) (H.meet_le_left a b)

private theorem meet_mono (H : LaxHeyting) {a1 a2 b1 b2 : H.Carrier}
    (ha : H.le a1 a2) (hb : H.le b1 b2) :
    H.le (H.meet a1 b1) (H.meet a2 b2) :=
  H.le_meet _ _ _
    (H.le_trans _ _ _ (H.meet_le_left a1 b1) ha)
    (H.le_trans _ _ _ (H.meet_le_right a1 b1) hb)

private theorem heyting_dist (H : LaxHeyting) {c a b d : H.Carrier}
    (h1 : H.le (H.meet c a) d) (h2 : H.le (H.meet c b) d) :
    H.le (H.meet c (H.join a b)) d := by
  have h1' : H.le a (H.imp c d) :=
    (H.imp_adj a c d).mp (H.le_trans _ _ _ (meet_comm_le H a c) h1)
  have h2' : H.le b (H.imp c d) :=
    (H.imp_adj b c d).mp (H.le_trans _ _ _ (meet_comm_le H b c) h2)
  have hj : H.le (H.join a b) (H.imp c d) := H.join_le a b (H.imp c d) h1' h2'
  exact H.le_trans _ _ _ (meet_comm_le H c (H.join a b)) ((H.imp_adj (H.join a b) c d).mpr hj)

private theorem heyting_sound (H : LaxHeyting) (ρ : Nat → H.Carrier)
    {Γ : List LaxForm} {A : LaxForm} (h : LaxProv Γ A) :
    H.le (ctxMeet H ρ Γ) (heytingEval H ρ A) := by
  induction h with
  | ax hmem => exact ctxMeet_mem H ρ hmem
  | botE _ ih => exact H.le_trans _ _ _ ih (H.bot_le _)
  | andI _ _ ih1 ih2 => exact H.le_meet _ _ _ ih1 ih2
  | andEL _ ih => exact H.le_trans _ _ _ ih (H.meet_le_left _ _)
  | andER _ ih => exact H.le_trans _ _ _ ih (H.meet_le_right _ _)
  | orIL _ ih => exact H.le_trans _ _ _ ih (H.le_join_left _ _)
  | orIR _ ih => exact H.le_trans _ _ _ ih (H.le_join_right _ _)
  | orE _ _ _ ih0 ih1 ih2 =>
    have h1 : H.le (H.meet (ctxMeet H ρ _) (heytingEval H ρ _)) (heytingEval H ρ _) :=
      H.le_trans _ _ _ (meet_comm_le H _ _) ih1
    have h2 : H.le (H.meet (ctxMeet H ρ _) (heytingEval H ρ _)) (heytingEval H ρ _) :=
      H.le_trans _ _ _ (meet_comm_le H _ _) ih2
    have hdist := heyting_dist H h1 h2
    exact H.le_trans _ _ _ (H.le_meet _ _ _ (H.le_refl _) ih0) hdist
  | impI _ ih =>
    exact (H.imp_adj _ _ _).mp (H.le_trans _ _ _ (meet_comm_le H _ _) ih)
  | @impE _ A0 B0 _ _ ih1 ih2 =>
    have hmp : H.le (H.meet (H.imp (heytingEval H ρ A0) (heytingEval H ρ B0))
        (heytingEval H ρ A0)) (heytingEval H ρ B0) :=
      (H.imp_adj _ _ _).mpr (H.le_refl _)
    exact H.le_trans _ _ _ (H.le_meet _ _ _ ih1 ih2) hmp
  | laxR _ ih => exact H.le_trans _ _ _ ih (H.nuc_infl _)
  | laxM _ ih => exact H.le_trans _ _ _ ih (H.nuc_idem _)
  | laxS _ ih => exact H.le_trans _ _ _ ih (H.nuc_meet _ _)
  | laxMono _ _ ihAB ihA =>
    have hAB : H.le (heytingEval H ρ _) (heytingEval H ρ _) :=
      H.le_trans _ _ _ (H.le_meet _ _ _ (H.le_refl _) (H.le_top _)) ihAB
    exact H.le_trans _ _ _ ihA (H.nuc_mono _ _ hAB)

private theorem classical_collapse (H : LaxHeyting) (hB : IsBoolean H)
    (hbot : H.le (H.nuc H.bot) H.bot) (a : H.Carrier) : H.nuc a = a := by
  refine H.le_antisymm _ _ ?_ (H.nuc_infl a)
  have h1 : H.le (H.meet (H.nuc a) a) a := H.meet_le_right _ _
  have h2 : H.le (H.meet (H.nuc a) (H.imp a H.bot)) a := by
    have s1 : H.le (H.meet (H.nuc a) (H.imp a H.bot))
        (H.meet (H.nuc a) (H.nuc (H.imp a H.bot))) :=
      meet_mono H (H.le_refl _) (H.nuc_infl _)
    have s2 : H.le (H.meet (H.nuc a) (H.nuc (H.imp a H.bot)))
        (H.nuc (H.meet a (H.imp a H.bot))) := H.nuc_meet _ _
    have s3 : H.le (H.meet a (H.imp a H.bot)) H.bot :=
      H.le_trans _ _ _ (meet_comm_le H a (H.imp a H.bot))
        ((H.imp_adj (H.imp a H.bot) a H.bot).mpr (H.le_refl _))
    have s4 : H.le (H.nuc (H.meet a (H.imp a H.bot))) H.bot :=
      H.le_trans _ _ _ (H.nuc_mono _ _ s3) hbot
    exact H.le_trans _ _ _ s1 (H.le_trans _ _ _ s2 (H.le_trans _ _ _ s4 (H.bot_le a)))
  have hdist := heyting_dist H h1 h2
  have htop : H.le (H.nuc a) (H.meet (H.nuc a) (H.join a (H.imp a H.bot))) :=
    H.le_meet _ _ _ (H.le_refl _) (H.le_trans _ _ _ (H.le_top _) (hB a))
  exact H.le_trans _ _ _ htop hdist

private theorem part_1d :
    (∀ (H : LaxHeyting) (ρ : Nat → H.Carrier) (A : LaxForm),
      LaxProv [] A → H.le H.top (heytingEval H ρ A)) ∧
    (∀ H : LaxHeyting, IsBoolean H → H.le (H.nuc H.bot) H.bot →
      ∀ a : H.Carrier, H.nuc a = a) :=
  ⟨fun H ρ _ h => heyting_sound H ρ h, classical_collapse⟩

/-! ### Section 5: Concrete Witnesses `(2a)` and `(2b)` -/

private theorem part_2a :
    ¬ LaxProv [] (LaxForm.imp (LaxForm.lax (LaxForm.var 0)) (LaxForm.var 0)) ∧
    ¬ LaxProv [] (LaxForm.imp (LaxForm.lax LaxForm.bot) LaxForm.bot) := by
  let V : Nat → twoWorldFrame.W → Prop := fun _ _ => False
  constructor
  · intro h
    have hev := part_1c twoWorldFrame V [] _ h false (fun _ hmem => False.elim (List.not_mem_nil hmem))
    have hlax : bimodalEval twoWorldFrame V (LaxForm.lax (LaxForm.var 0)) false := by
      intro w' _
      refine ⟨true, Or.inr rfl, ?_⟩
      intro u hu
      rcases hu with hfalse | htrue
      · exact False.elim (Bool.noConfusion hfalse)
      · exact Or.inr htrue
    have hvar := hev false (Or.inl rfl) hlax
    rcases hvar false (Or.inl rfl) with hf | htrue
    · exact hf
    · exact Bool.noConfusion htrue
  · intro h
    have hev := part_1c twoWorldFrame V [] _ h false (fun _ hmem => False.elim (List.not_mem_nil hmem))
    have hlax : bimodalEval twoWorldFrame V (LaxForm.lax LaxForm.bot) false := by
      intro w' _
      refine ⟨true, Or.inr rfl, ?_⟩
      intro u hu
      rcases hu with hfalse | htrue
      · exact False.elim (Bool.noConfusion hfalse)
      · exact htrue
    have hbot := hev false (Or.inl rfl) hlax
    exact Bool.noConfusion (hbot false (Or.inl rfl))

private theorem part_2b :
    threeChainHeyting.le (threeChainHeyting.nuc threeChainHeyting.bot) threeChainHeyting.bot ∧
    (∃ a : threeChainHeyting.Carrier, threeChainHeyting.nuc a ≠ a) ∧
    ¬ LaxProv [LaxForm.imp (LaxForm.lax LaxForm.bot) LaxForm.bot]
        (LaxForm.imp (LaxForm.lax (LaxForm.var 0)) (LaxForm.var 0)) := by
  refine ⟨trivial, ⟨Three.mid, fun h => Three.noConfusion h⟩, ?_⟩
  intro h
  have hs := heyting_sound threeChainHeyting (fun _ => Three.mid) h
  exact hs

theorem main_proof : type_of% @OMA.S_mo_296211.main :=
  ⟨part_1a, part_1b, part_1c, part_1d, part_2a, part_2b⟩

end OMA.P_mo_296211

/-- Complete constructive proof of `OMA.S_mo_296211.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_296211.main :=
  OMA.P_mo_296211.main_proof
