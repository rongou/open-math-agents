import OMAStatements.S_mo_405055

open OMA.S_mo_405055

namespace OMA.P_mo_405055

/-! ### Section 1: De Bruijn Renaming, Free Variable Bounds & Structural Rules -/

private lemma liftRen_id : liftRen id = id := by
  funext n; cases n <;> rfl

private lemma liftRen_comp (f g : ℕ → ℕ) : liftRen (f ∘ g) = liftRen f ∘ liftRen g := by
  funext n; cases n <;> rfl

private lemma rename_id (φ : Formula) : rename id φ = φ := by
  induction φ with
  | bot => rfl
  | pred p args => simp [rename]
  | and φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | all φ ih => simp [rename, liftRen_id, ih]
  | ex φ ih => simp [rename, liftRen_id, ih]

private lemma rename_comp (f g : ℕ → ℕ) (φ : Formula) :
    rename f (rename g φ) = rename (f ∘ g) φ := by
  induction φ generalizing f g with
  | bot => rfl
  | pred p args => simp [rename, List.map_map]
  | and φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | all φ ih => simp [rename, ih, liftRen_comp]
  | ex φ ih => simp [rename, ih, liftRen_comp]

private lemma shift_rename (f : ℕ → ℕ) (φ : Formula) :
    shift (rename f φ) = rename (liftRen f) (shift φ) := by
  simp only [shift, rename_comp]
  congr 1

private lemma inst0_rename_lift (f : ℕ → ℕ) (t : ℕ) (φ : Formula) :
    inst0 (f t) (rename (liftRen f) φ) = rename f (inst0 t φ) := by
  simp only [inst0, rename_comp]
  congr 1
  funext n
  cases n <;> rfl

private lemma envCons_comp_liftRen {D : Type} (d : D) (ρ : ℕ → D) (f : ℕ → ℕ) :
    envCons d ρ ∘ liftRen f = envCons d (ρ ∘ f) := by
  funext n; cases n <;> rfl

private lemma envCons_comp_inst0 {D : Type} (ρ : ℕ → D) (t : ℕ) :
    ρ ∘ (fun n => match n with | 0 => t | k + 1 => k) = envCons (ρ t) ρ := by
  funext n; cases n <;> rfl

private lemma prov_weaken {Γ Δ : List Formula} {φ : Formula}
    (hsub : ∀ χ ∈ Γ, χ ∈ Δ) (h : Provable Γ φ) : Provable Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact .ax (hsub _ hm)
  | botE _ ih => exact .botE (ih hsub)
  | andI _ _ ih₁ ih₂ => exact .andI (ih₁ hsub) (ih₂ hsub)
  | andEL _ ih => exact .andEL (ih hsub)
  | andER _ ih => exact .andER (ih hsub)
  | orIL _ ih => exact .orIL (ih hsub)
  | orIR _ ih => exact .orIR (ih hsub)
  | orE _ _ _ ih₁ ih₂ ih₃ =>
    exact .orE (ih₁ hsub)
      (ih₂ (fun χ hχ => by cases hχ with | head => exact .head _ | tail _ hm => exact .tail _ (hsub _ hm)))
      (ih₃ (fun χ hχ => by cases hχ with | head => exact .head _ | tail _ hm => exact .tail _ (hsub _ hm)))
  | impI _ ih =>
    exact .impI (ih (fun χ hχ => by cases hχ with | head => exact .head _ | tail _ hm => exact .tail _ (hsub _ hm)))
  | impE _ _ ih₁ ih₂ => exact .impE (ih₁ hsub) (ih₂ hsub)
  | allI _ ih =>
    apply Provable.allI
    apply ih
    intro χ hχ
    rw [List.mem_map] at hχ ⊢
    obtain ⟨γ, hγ, rfl⟩ := hχ
    exact ⟨γ, hsub γ hγ, rfl⟩
  | allE t _ ih => exact .allE t (ih hsub)
  | exI t _ ih => exact .exI t (ih hsub)
  | exE _ _ ih₁ ih₂ =>
    apply Provable.exE (ih₁ hsub)
    apply ih₂
    intro χ hχ
    cases hχ with
    | head => exact .head _
    | tail _ hm =>
      apply List.Mem.tail
      change χ ∈ List.map shift _ at hm ⊢
      rw [List.mem_map] at hm ⊢
      obtain ⟨γ, hγ, rfl⟩ := hm
      exact ⟨γ, hsub γ hγ, rfl⟩

private lemma prov_rename {Γ : List Formula} {φ : Formula} (f : ℕ → ℕ)
    (h : Provable Γ φ) : Provable (Γ.map (rename f)) (rename f φ) := by
  induction h generalizing f with
  | ax hm => exact .ax (List.mem_map_of_mem hm)
  | botE _ ih => exact .botE (ih f)
  | andI _ _ ih₁ ih₂ => exact .andI (ih₁ f) (ih₂ f)
  | andEL _ ih => exact .andEL (ih f)
  | andER _ ih => exact .andER (ih f)
  | orIL _ ih => exact .orIL (ih f)
  | orIR _ ih => exact .orIR (ih f)
  | orE _ _ _ ih₁ ih₂ ih₃ => exact .orE (ih₁ f) (ih₂ f) (ih₃ f)
  | impI _ ih => exact .impI (ih f)
  | impE _ _ ih₁ ih₂ => exact .impE (ih₁ f) (ih₂ f)
  | allI _ ih =>
    apply Provable.allI
    have hmap : ∀ L : List Formula,
        (L.map (rename f)).map shift = (L.map shift).map (rename (liftRen f)) := by
      intro L
      simp only [List.map_map]
      apply List.map_congr_left
      intro γ _
      exact shift_rename f γ
    rw [hmap]
    exact ih (liftRen f)
  | allE t _ ih =>
    rw [← inst0_rename_lift]
    exact .allE (f t) (ih f)
  | exI t _ ih =>
    apply Provable.exI (f t)
    rw [inst0_rename_lift]
    exact ih f
  | exE _ _ ih₁ ih₂ =>
    apply Provable.exE (ih₁ f)
    have hmap : ∀ L : List Formula,
        (L.map (rename f)).map shift = (L.map shift).map (rename (liftRen f)) := by
      intro L
      simp only [List.map_map]
      apply List.map_congr_left
      intro γ _
      exact shift_rename f γ
    rw [hmap, shift_rename]
    exact ih₂ (liftRen f)

private lemma prov_cut {Γ : List Formula} {φ ψ : Formula}
    (h₁ : Provable Γ φ) (h₂ : Provable (φ :: Γ) ψ) : Provable Γ ψ :=
  .impE (.impI h₂) h₁

private lemma prov_trans {φ ψ χ : Formula}
    (h₁ : Provable [φ] ψ) (h₂ : Provable [ψ] χ) : Provable [φ] χ :=
  prov_cut h₁ (prov_weaken (fun _ hx => by cases hx with | head => exact .head _ | tail _ h => cases h) h₂)

/-! ### Section 2: Constructive Heyting Algebra Soundness & Completeness -/

private lemma heyting_val_rename (M : HeytingModel) (f : ℕ → ℕ) (φ : Formula) (ρ : ℕ → M.D) :
    M.val (rename f φ) ρ = M.val φ (ρ ∘ f) := by
  let _ : HeytingAlgebra M.H := M.instHA
  induction φ generalizing f ρ with
  | bot => rw [rename, M.val_bot, M.val_bot]
  | pred p args => simp [rename, M.val_pred, List.map_map]
  | and φ ψ ih₁ ih₂ => rw [rename, M.val_and, M.val_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => rw [rename, M.val_or, M.val_or, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => rw [rename, M.val_imp, M.val_imp, ih₁, ih₂]
  | all φ ih =>
    rw [rename]
    apply le_antisymm
    · apply (M.val_all φ (ρ ∘ f)).2
      intro d
      have h1 := (M.val_all (rename (liftRen f) φ) ρ).1 d
      rw [ih, envCons_comp_liftRen] at h1
      exact h1
    · apply (M.val_all (rename (liftRen f) φ) ρ).2
      intro d
      rw [ih, envCons_comp_liftRen]
      exact (M.val_all φ (ρ ∘ f)).1 d
  | ex φ ih =>
    rw [rename]
    apply le_antisymm
    · apply (M.val_ex (rename (liftRen f) φ) ρ).2
      intro d
      rw [ih, envCons_comp_liftRen]
      exact (M.val_ex φ (ρ ∘ f)).1 d
    · apply (M.val_ex φ (ρ ∘ f)).2
      intro d
      have h1 := (M.val_ex (rename (liftRen f) φ) ρ).1 d
      rw [ih, envCons_comp_liftRen] at h1
      exact h1

private lemma heyting_sound_aux {Γ : List Formula} {φ : Formula} (h : Provable Γ φ) :
    ∀ (M : HeytingModel) (ρ : ℕ → M.D) (x : M.H),
      (∀ γ ∈ Γ, @LE.le M.H M.instHA.toLE x (M.val γ ρ)) →
      @LE.le M.H M.instHA.toLE x (M.val φ ρ) := by
  induction h with
  | ax hm => intro M ρ x hx; exact hx _ hm
  | botE _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    have h1 : x ≤ M.val .bot ρ := ih M ρ x hx
    rw [M.val_bot] at h1
    exact le_trans h1 bot_le
  | andI _ _ ih₁ ih₂ =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    rw [M.val_and]
    exact le_inf (ih₁ M ρ x hx) (ih₂ M ρ x hx)
  | andEL _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    have h1 := ih M ρ x hx
    rw [M.val_and] at h1
    exact le_trans h1 inf_le_left
  | andER _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    have h1 := ih M ρ x hx
    rw [M.val_and] at h1
    exact le_trans h1 inf_le_right
  | orIL _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    rw [M.val_or]
    exact le_trans (ih M ρ x hx) le_sup_left
  | orIR _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    rw [M.val_or]
    exact le_trans (ih M ρ x hx) le_sup_right
  | orE _ _ _ ih₁ ih₂ ih₃ =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    have h1 := ih₁ M ρ x hx
    rw [M.val_or] at h1
    have h2 : x ⊓ M.val _ ρ ≤ M.val _ ρ :=
      ih₂ M ρ (x ⊓ M.val _ ρ) (fun γ hγ => by
        cases hγ with
        | head => exact inf_le_right
        | tail _ hm => exact le_trans inf_le_left (hx γ hm))
    have h3 : x ⊓ M.val _ ρ ≤ M.val _ ρ :=
      ih₃ M ρ (x ⊓ M.val _ ρ) (fun γ hγ => by
        cases hγ with
        | head => exact inf_le_right
        | tail _ hm => exact le_trans inf_le_left (hx γ hm))
    have h4 : x ≤ x ⊓ (M.val _ ρ ⊔ M.val _ ρ) := le_inf le_rfl h1
    rw [inf_sup_left] at h4
    exact le_trans h4 (sup_le h2 h3)
  | impI _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    rw [M.val_imp, le_himp_iff]
    exact ih M ρ (x ⊓ M.val _ ρ) (fun γ hγ => by
      cases hγ with
      | head => exact inf_le_right
      | tail _ hm => exact le_trans inf_le_left (hx γ hm))
  | impE _ _ ih₁ ih₂ =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    have h1 := ih₁ M ρ x hx
    rw [M.val_imp, le_himp_iff] at h1
    exact le_trans (le_inf le_rfl (ih₂ M ρ x hx)) h1
  | allI _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    apply (M.val_all _ ρ).2
    intro d
    apply ih M (envCons d ρ) x
    intro γ hγ
    rw [List.mem_map] at hγ
    obtain ⟨γ₀, hγ₀, rfl⟩ := hγ
    rw [shift, heyting_val_rename]
    exact hx γ₀ hγ₀
  | @allE _ φ₀ t _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    have hinst : M.val (inst0 t φ₀) ρ = M.val φ₀ (envCons (ρ t) ρ) := by
      rw [inst0, heyting_val_rename]; congr 1; funext n; cases n <;> rfl
    rw [hinst]
    exact le_trans (ih M ρ x hx) ((M.val_all φ₀ ρ).1 (ρ t))
  | @exI _ φ₀ t _ ih =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    have h1 := ih M ρ x hx
    have hinst : M.val (inst0 t φ₀) ρ = M.val φ₀ (envCons (ρ t) ρ) := by
      rw [inst0, heyting_val_rename]; congr 1; funext n; cases n <;> rfl
    rw [hinst] at h1
    exact le_trans h1 ((M.val_ex φ₀ ρ).1 (ρ t))
  | @exE _ φ₀ ψ₀ _ _ ih₁ ih₂ =>
    intro M ρ x hx
    let _ : HeytingAlgebra M.H := M.instHA
    have h1 := ih₁ M ρ x hx
    have h2 : M.val (.ex φ₀) ρ ≤ x ⇨ M.val ψ₀ ρ := by
      apply (M.val_ex φ₀ ρ).2
      intro d
      rw [le_himp_iff]
      have h3 : M.val φ₀ (envCons d ρ) ⊓ x ≤ M.val (shift ψ₀) (envCons d ρ) :=
        ih₂ M (envCons d ρ) (M.val φ₀ (envCons d ρ) ⊓ x) (fun γ hγ => by
          cases hγ with
          | head => exact inf_le_left
          | tail _ hm =>
            change γ ∈ List.map shift _ at hm
            rw [List.mem_map] at hm
            obtain ⟨γ₀, hγ₀, rfl⟩ := hm
            rw [shift, heyting_val_rename]
            exact le_trans inf_le_right (hx γ₀ hγ₀))
      rw [shift, heyting_val_rename] at h3
      exact h3
    have h3 : x ≤ x ⇨ M.val ψ₀ ρ := le_trans h1 h2
    rw [le_himp_iff, inf_idem] at h3
    exact h3

-- Lindenbaum-Tarski Heyting algebra (100% constructive)
private def provEquiv (φ ψ : Formula) : Prop :=
  Provable [φ] ψ ∧ Provable [ψ] φ

private def provSetoid : Setoid Formula where
  r := provEquiv
  iseqv :=
    { refl := fun _ => ⟨.ax (.head _), .ax (.head _)⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h₁ h₂ => ⟨prov_trans h₁.1 h₂.1, prov_trans h₂.2 h₁.2⟩ }

private def LT : Type := Quotient provSetoid

private def ltLE : LT → LT → Prop :=
  Quotient.lift₂ (fun φ ψ => Provable [φ] ψ) (fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => prov_trans h₁.2 (prov_trans h h₂.1),
             fun h => prov_trans h₁.1 (prov_trans h h₂.2)⟩)

private def ltInf : LT → LT → LT :=
  Quotient.lift₂ (fun φ ψ => Quotient.mk provSetoid (.and φ ψ)) (fun _ _ _ _ h₁ h₂ =>
    Quotient.sound
      ⟨.andI (prov_trans (.andEL (.ax (.head _))) h₁.1) (prov_trans (.andER (.ax (.head _))) h₂.1),
       .andI (prov_trans (.andEL (.ax (.head _))) h₁.2) (prov_trans (.andER (.ax (.head _))) h₂.2)⟩)

private def ltSup : LT → LT → LT :=
  Quotient.lift₂ (fun φ ψ => Quotient.mk provSetoid (.or φ ψ)) (fun _ _ _ _ h₁ h₂ =>
    Quotient.sound
      ⟨.orE (.ax (.head _))
          (.orIL (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₁.1))
          (.orIR (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₂.1)),
       .orE (.ax (.head _))
          (.orIL (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₁.2))
          (.orIR (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₂.2))⟩)

private def ltHImp : LT → LT → LT :=
  Quotient.lift₂ (fun φ ψ => Quotient.mk provSetoid (.imp φ ψ)) (fun _ _ _ _ h₁ h₂ =>
    Quotient.sound
      ⟨.impI (prov_cut (.impE (.ax (.tail _ (.head _)))
          (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₁.2))
          (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₂.1)),
       .impI (prov_cut (.impE (.ax (.tail _ (.head _)))
          (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₁.1))
          (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₂.2))⟩)

private def ltCompl : LT → LT :=
  Quotient.lift (fun φ => Quotient.mk provSetoid (.imp φ .bot)) (fun _ _ h =>
    Quotient.sound
      ⟨.impI (.impE (.ax (.tail _ (.head _)))
          (prov_weaken (fun _ hx => by cases hx with | head => exact .head _ | tail _ hx => cases hx) h.2)),
       .impI (.impE (.ax (.tail _ (.head _)))
          (prov_weaken (fun _ hx => by cases hx with | head => exact .head _ | tail _ hx => cases hx) h.1))⟩)

private instance ltHeytingAlgebra : HeytingAlgebra LT where
  le := ltLE
  le_refl a := Quotient.inductionOn a (fun _ => .ax (.head _))
  le_trans a b c := Quotient.inductionOn₃ a b c (fun _ _ _ h₁ h₂ => prov_trans h₁ h₂)
  le_antisymm a b := Quotient.inductionOn₂ a b (fun _ _ h₁ h₂ => Quotient.sound ⟨h₁, h₂⟩)
  inf := ltInf
  inf_le_left a b := Quotient.inductionOn₂ a b (fun _ _ => .andEL (.ax (.head _)))
  inf_le_right a b := Quotient.inductionOn₂ a b (fun _ _ => .andER (.ax (.head _)))
  le_inf a b c := Quotient.inductionOn₃ a b c (fun _ _ _ h₁ h₂ => .andI h₁ h₂)
  sup := ltSup
  le_sup_left a b := Quotient.inductionOn₂ a b (fun _ _ => .orIL (.ax (.head _)))
  le_sup_right a b := Quotient.inductionOn₂ a b (fun _ _ => .orIR (.ax (.head _)))
  sup_le a b c := Quotient.inductionOn₃ a b c (fun _ _ _ h₁ h₂ =>
    .orE (.ax (.head _))
      (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₁)
      (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) h₂))
  top := Quotient.mk provSetoid (.imp .bot .bot)
  le_top a := Quotient.inductionOn a (fun _ => .impI (.ax (.head _)))
  bot := Quotient.mk provSetoid .bot
  bot_le a := Quotient.inductionOn a (fun _ => .botE (.ax (.head _)))
  himp := ltHImp
  le_himp_iff a b c := Quotient.inductionOn₃ a b c (fun φ ψ χ =>
    ⟨fun h =>
      .impE (prov_trans (.andEL (.ax (.head _))) h) (.andER (.ax (.head _))),
     fun h =>
      .impI (prov_cut (.andI (.ax (.tail _ (.head _))) (.ax (.head _)))
        (prov_weaken (fun _ hx => by cases hx with | head => exact .head _ | tail _ hx => cases hx) h))⟩)
  compl := ltCompl
  himp_bot a := Quotient.inductionOn a (fun _ => rfl)

-- Fresh-variable witness for de Bruijn formulas: exact list of free variables
private def freeVars : Formula → List ℕ
  | .bot => []
  | .pred _ args => args
  | .and φ ψ => freeVars φ ++ freeVars ψ
  | .or φ ψ => freeVars φ ++ freeVars ψ
  | .imp φ ψ => freeVars φ ++ freeVars ψ
  | .all φ => (freeVars φ).filterMap (fun n => match n with | 0 => none | k + 1 => some k)
  | .ex φ => (freeVars φ).filterMap (fun n => match n with | 0 => none | k + 1 => some k)

private lemma rename_congr_fv {f g : ℕ → ℕ} {φ : Formula}
    (h : ∀ n ∈ freeVars φ, f n = g n) : rename f φ = rename g φ := by
  induction φ generalizing f g with
  | bot => rfl
  | pred p args =>
    simp only [rename]
    congr 1
    exact List.map_congr_left h
  | and φ ψ ih₁ ih₂ =>
    simp only [rename]
    congr 1
    · exact ih₁ (fun n hn => h n (List.mem_append_left _ hn))
    · exact ih₂ (fun n hn => h n (List.mem_append_right _ hn))
  | or φ ψ ih₁ ih₂ =>
    simp only [rename]
    congr 1
    · exact ih₁ (fun n hn => h n (List.mem_append_left _ hn))
    · exact ih₂ (fun n hn => h n (List.mem_append_right _ hn))
  | imp φ ψ ih₁ ih₂ =>
    simp only [rename]
    congr 1
    · exact ih₁ (fun n hn => h n (List.mem_append_left _ hn))
    · exact ih₂ (fun n hn => h n (List.mem_append_right _ hn))
  | all φ ih =>
    simp only [rename]
    congr 1
    apply ih
    intro n hn
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftRen]
      have hk : k ∈ freeVars (.all φ) := by
        simp only [freeVars, List.mem_filterMap]
        exact ⟨k + 1, hn, rfl⟩
      rw [h k hk]
  | ex φ ih =>
    simp only [rename]
    congr 1
    apply ih
    intro n hn
    cases n with
    | zero => rfl
    | succ k =>
      simp only [liftRen]
      have hk : k ∈ freeVars (.ex φ) := by
        simp only [freeVars, List.mem_filterMap]
        exact ⟨k + 1, hn, rfl⟩
      rw [h k hk]

private def freshFor (l : List ℕ) : ℕ :=
  l.foldr (fun a m => max (a + 1) m) 0

private lemma not_mem_freshFor (l : List ℕ) : ∀ a ∈ l, a < freshFor l := by
  induction l with
  | nil => intro a ha; cases ha
  | cons b l ih =>
    intro a ha
    simp only [freshFor, List.foldr_cons]
    cases ha with
    | head => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_max_left _ _)
    | tail _ hm => exact Nat.lt_of_lt_of_le (ih a hm) (Nat.le_max_right _ _)

private def ltModel : HeytingModel where
  H := LT
  instHA := ltHeytingAlgebra
  D := ℕ
  d0 := 0
  interp p args := Quotient.mk provSetoid (.pred p args)
  val φ ρ := Quotient.mk provSetoid (rename ρ φ)
  val_bot _ := rfl
  val_pred _ _ _ := rfl
  val_and _ _ _ := rfl
  val_or _ _ _ := rfl
  val_imp _ _ _ := rfl
  val_all φ ρ := by
    constructor
    · intro d
      change Provable [.all (rename (liftRen ρ) φ)] (rename (envCons d ρ) φ)
      have hinst : inst0 d (rename (liftRen ρ) φ) = rename (envCons d ρ) φ := by
        simp only [inst0, rename_comp]
        congr 1; funext n; cases n <;> rfl
      rw [← hinst]
      exact .allE d (.ax (.head _))
    · intro x hx
      refine Quotient.inductionOn x (fun ψ hψ => ?_) hx
      change Provable [ψ] (.all (rename (liftRen ρ) φ))
      let avoid : List ℕ := freeVars ψ ++ (freeVars (.all φ)).map ρ
      let d : ℕ := freshFor avoid
      have hd_ψ : ∀ n ∈ freeVars ψ, n ≠ d := fun n hn =>
        Nat.ne_of_lt (not_mem_freshFor avoid n (List.mem_append_left _ hn))
      have hd_φ : ∀ k ∈ freeVars (.all φ), ρ k ≠ d := fun k hk =>
        Nat.ne_of_lt (not_mem_freshFor avoid (ρ k) (List.mem_append_right _ (List.mem_map_of_mem hk)))
      let f : ℕ → ℕ := fun k => if k = d then 0 else k + 1
      have hstep : Provable [ψ] (rename (envCons d ρ) φ) := hψ d
      have hren := prov_rename f hstep
      have hψ_eq : rename f ψ = shift ψ :=
        rename_congr_fv (fun n hn => by simp [f, hd_ψ n hn])
      have hφ_eq : rename f (rename (envCons d ρ) φ) = rename (liftRen ρ) φ := by
        rw [rename_comp]
        apply rename_congr_fv
        intro n hn
        cases n with
        | zero => simp [f, envCons, liftRen]
        | succ k =>
          have hk : k ∈ freeVars (.all φ) := by
            simp only [freeVars, List.mem_filterMap]; exact ⟨k + 1, hn, rfl⟩
          simp [f, envCons, liftRen, hd_φ k hk]
      simp only [List.map_cons, List.map_nil, hψ_eq, hφ_eq] at hren
      exact .allI hren
  val_ex φ ρ := by
    constructor
    · intro d
      change Provable [rename (envCons d ρ) φ] (.ex (rename (liftRen ρ) φ))
      have hinst : inst0 d (rename (liftRen ρ) φ) = rename (envCons d ρ) φ := by
        simp only [inst0, rename_comp]
        congr 1; funext n; cases n <;> rfl
      apply Provable.exI d
      rw [hinst]
      exact .ax (.head _)
    · intro x hx
      refine Quotient.inductionOn x (fun ψ hψ => ?_) hx
      change Provable [.ex (rename (liftRen ρ) φ)] ψ
      let avoid : List ℕ := freeVars ψ ++ (freeVars (.ex φ)).map ρ
      let d : ℕ := freshFor avoid
      have hd_ψ : ∀ n ∈ freeVars ψ, n ≠ d := fun n hn =>
        Nat.ne_of_lt (not_mem_freshFor avoid n (List.mem_append_left _ hn))
      have hd_φ : ∀ k ∈ freeVars (.ex φ), ρ k ≠ d := fun k hk =>
        Nat.ne_of_lt (not_mem_freshFor avoid (ρ k) (List.mem_append_right _ (List.mem_map_of_mem hk)))
      let f : ℕ → ℕ := fun k => if k = d then 0 else k + 1
      have hstep : Provable [rename (envCons d ρ) φ] ψ := hψ d
      have hren := prov_rename f hstep
      have hψ_eq : rename f ψ = shift ψ :=
        rename_congr_fv (fun n hn => by simp [f, hd_ψ n hn])
      have hφ_eq : rename f (rename (envCons d ρ) φ) = rename (liftRen ρ) φ := by
        rw [rename_comp]
        apply rename_congr_fv
        intro n hn
        cases n with
        | zero => simp [f, envCons, liftRen]
        | succ k =>
          have hk : k ∈ freeVars (.ex φ) := by
            simp only [freeVars, List.mem_filterMap]; exact ⟨k + 1, hn, rfl⟩
          simp [f, envCons, liftRen, hd_φ k hk]
      simp only [List.map_cons, List.map_nil, hψ_eq, hφ_eq] at hren
      exact .exE (.ax (.head _))
        (prov_weaken (fun _ h => by cases h with | head => exact .head _ | tail _ h => cases h) hren)

private theorem heyting_sound_complete :
    ∀ φ : Formula, Provable [] φ ↔ ValidInHeyting φ := by
  intro φ
  constructor
  · intro h M ρ
    let _ : HeytingAlgebra M.H := M.instHA
    exact top_le_iff.mp (heyting_sound_aux h M ρ ⊤ (fun _ hm => nomatch hm))
  · intro hval
    have h1 : ltModel.val φ id = @Top.top LT ltHeytingAlgebra.toTop := hval ltModel id
    have h2 : provEquiv (rename id φ) (.imp .bot .bot) := Quotient.exact h1
    rw [rename_id] at h2
    exact prov_cut (.impI (.ax (.head _))) h2.2

/-! ### Section 3: Kripke Soundness -/

private lemma forces_mono (M : KripkeModel) {w w' : M.World} (h : M.le w w')
    (φ : Formula) (ρ : ℕ → M.Dom w) :
    Forces M w ρ φ → Forces M w' (fun n => M.trans h (ρ n)) φ := by
  induction φ generalizing w w' ρ with
  | bot => intro hf; exact hf
  | pred p args =>
    intro hf
    have h1 := M.forcesPred_mono h p (args.map ρ) hf
    rw [List.map_map] at h1
    exact h1
  | and φ ψ ih₁ ih₂ => intro ⟨h₁, h₂⟩; exact ⟨ih₁ h ρ h₁, ih₂ h ρ h₂⟩
  | or φ ψ ih₁ ih₂ =>
    intro h₀; cases h₀ with
    | inl h₁ => exact Or.inl (ih₁ h ρ h₁)
    | inr h₂ => exact Or.inr (ih₂ h ρ h₂)
  | imp φ ψ _ _ =>
    intro hf w'' h' hφ
    have hcomp : (fun n => M.trans h' (M.trans h (ρ n))) =
        (fun n => M.trans (M.le_trans h h') (ρ n)) := by
      funext n; exact M.trans_comp h h' (ρ n)
    rw [hcomp] at hφ ⊢
    exact hf w'' (M.le_trans h h') hφ
  | all φ _ =>
    intro hf w'' h' d
    have hcomp : (fun n => M.trans h' (M.trans h (ρ n))) =
        (fun n => M.trans (M.le_trans h h') (ρ n)) := by
      funext n; exact M.trans_comp h h' (ρ n)
    rw [hcomp]
    exact hf w'' (M.le_trans h h') d
  | ex φ ih =>
    intro ⟨d, hd⟩
    refine ⟨M.trans h d, ?_⟩
    have h1 := ih h (envCons d ρ) hd
    have heq : (fun n => M.trans h (envCons d ρ n)) =
        envCons (M.trans h d) (fun n => M.trans h (ρ n)) := by
      funext n; cases n <;> rfl
    rwa [heq] at h1

private lemma forces_rename (M : KripkeModel) (w : M.World) (f : ℕ → ℕ)
    (φ : Formula) (ρ : ℕ → M.Dom w) :
    Forces M w ρ (rename f φ) ↔ Forces M w (ρ ∘ f) φ := by
  induction φ generalizing w f ρ with
  | bot => exact Iff.rfl
  | pred p args => simp [rename, Forces, List.map_map]
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ w f ρ) (ih₂ w f ρ)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ w f ρ) (ih₂ w f ρ)
  | imp φ ψ ih₁ ih₂ =>
    constructor
    · intro h w' hle hφ
      exact (ih₂ w' f _).mp (h w' hle ((ih₁ w' f _).mpr hφ))
    · intro h w' hle hφ
      exact (ih₂ w' f _).mpr (h w' hle ((ih₁ w' f _).mp hφ))
  | all φ ih =>
    constructor
    · intro h w' hle d
      have h1 := (ih w' (liftRen f) (envCons d (fun n => M.trans hle (ρ n)))).mp (h w' hle d)
      rwa [envCons_comp_liftRen] at h1
    · intro h w' hle d
      have h1 := h w' hle d
      have heq : envCons d (fun n => M.trans hle ((ρ ∘ f) n)) =
          envCons d (fun n => M.trans hle (ρ n)) ∘ liftRen f := by
        funext n; cases n <;> rfl
      rw [heq] at h1
      exact (ih w' (liftRen f) _).mpr h1
  | ex φ ih =>
    constructor
    · intro ⟨d, hd⟩
      refine ⟨d, ?_⟩
      have h1 := (ih w (liftRen f) (envCons d ρ)).mp hd
      rwa [envCons_comp_liftRen] at h1
    · intro ⟨d, hd⟩
      refine ⟨d, ?_⟩
      rw [← envCons_comp_liftRen] at hd
      exact (ih w (liftRen f) (envCons d ρ)).mpr hd

private lemma kripke_sound_aux {Γ : List Formula} {φ : Formula} (h : Provable Γ φ) :
    ∀ (M : KripkeModel) (w : M.World) (ρ : ℕ → M.Dom w),
      (∀ γ ∈ Γ, Forces M w ρ γ) → Forces M w ρ φ := by
  induction h with
  | ax hm => intro M w ρ hΓ; exact hΓ _ hm
  | botE _ ih => intro M w ρ hΓ; exact False.elim (ih M w ρ hΓ)
  | andI _ _ ih₁ ih₂ => intro M w ρ hΓ; exact ⟨ih₁ M w ρ hΓ, ih₂ M w ρ hΓ⟩
  | andEL _ ih => intro M w ρ hΓ; exact (ih M w ρ hΓ).1
  | andER _ ih => intro M w ρ hΓ; exact (ih M w ρ hΓ).2
  | orIL _ ih => intro M w ρ hΓ; exact Or.inl (ih M w ρ hΓ)
  | orIR _ ih => intro M w ρ hΓ; exact Or.inr (ih M w ρ hΓ)
  | orE _ _ _ ih₁ ih₂ ih₃ =>
    intro M w ρ hΓ
    cases ih₁ M w ρ hΓ with
    | inl hφ => exact ih₂ M w ρ (fun γ hγ => by cases hγ with | head => exact hφ | tail _ hm => exact hΓ γ hm)
    | inr hψ => exact ih₃ M w ρ (fun γ hγ => by cases hγ with | head => exact hψ | tail _ hm => exact hΓ γ hm)
  | impI _ ih =>
    intro M w ρ hΓ w' hle hφ
    exact ih M w' (fun n => M.trans hle (ρ n)) (fun γ hγ => by
      cases hγ with
      | head => exact hφ
      | tail _ hm => exact forces_mono M hle γ ρ (hΓ γ hm))
  | impE _ _ ih₁ ih₂ =>
    intro M w ρ hΓ
    have h1 := ih₁ M w ρ hΓ w (M.le_refl w)
    have htr : (fun n => M.trans (M.le_refl w) (ρ n)) = ρ := by
      funext n; exact M.trans_refl w (ρ n)
    rw [htr] at h1
    exact h1 (ih₂ M w ρ hΓ)
  | allI _ ih =>
    intro M w ρ hΓ w' hle d
    apply ih M w' (envCons d (fun n => M.trans hle (ρ n)))
    intro γ hγ
    rw [List.mem_map] at hγ
    obtain ⟨γ₀, hγ₀, rfl⟩ := hγ
    rw [shift, forces_rename]
    exact forces_mono M hle γ₀ ρ (hΓ γ₀ hγ₀)
  | @allE _ φ₀ t _ ih =>
    intro M w ρ hΓ
    have hinst : Forces M w ρ (inst0 t φ₀) ↔ Forces M w (envCons (ρ t) ρ) φ₀ := by
      rw [inst0, forces_rename]
      exact Iff.of_eq (congrArg (fun env => Forces M w env φ₀) (by funext n; cases n <;> rfl))
    rw [hinst]
    have h1 := ih M w ρ hΓ w (M.le_refl w) (ρ t)
    have htr : (fun n => M.trans (M.le_refl w) (ρ n)) = ρ := by
      funext n; exact M.trans_refl w (ρ n)
    rwa [htr] at h1
  | @exI _ φ₀ t _ ih =>
    intro M w ρ hΓ
    have h1 := ih M w ρ hΓ
    have hinst : Forces M w ρ (inst0 t φ₀) ↔ Forces M w (envCons (ρ t) ρ) φ₀ := by
      rw [inst0, forces_rename]
      exact Iff.of_eq (congrArg (fun env => Forces M w env φ₀) (by funext n; cases n <;> rfl))
    rw [hinst] at h1
    exact ⟨ρ t, h1⟩
  | exE _ _ ih₁ ih₂ =>
    intro M w ρ hΓ
    obtain ⟨d, hd⟩ := ih₁ M w ρ hΓ
    have h1 := ih₂ M w (envCons d ρ) (fun γ hγ => by
      cases hγ with
      | head => exact hd
      | tail _ hm =>
        change γ ∈ List.map shift _ at hm
        rw [List.mem_map] at hm
        obtain ⟨γ₀, hγ₀, rfl⟩ := hm
        rw [shift, forces_rename]
        exact hΓ γ₀ hγ₀)
    rwa [shift, forces_rename] at h1

private theorem kripke_sound :
    ∀ φ : Formula, Provable [] φ → ValidInKripke φ :=
  fun _ h M w ρ => kripke_sound_aux h M w ρ (fun _ hm => nomatch hm)

/-! ### Section 4: Finite-Kripke Validity of `DNS` and Unprovability in Full IQC -/

private lemma length_filter_lt {α : Type} (l : List α) (p q : α → Bool)
    (himp : ∀ x ∈ l, p x = true → q x = true)
    (a : α) (ha : a ∈ l) (hp : p a = false) (hq : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    have himp_tl : ∀ x ∈ l, p x = true → q x = true :=
      fun x hx => himp x (List.Mem.tail b hx)
    have hle_tl : ∀ (l' : List α), (∀ x ∈ l', p x = true → q x = true) →
        (l'.filter p).length ≤ (l'.filter q).length := by
      intro l'
      induction l' with
      | nil => intro _; exact Nat.le_refl 0
      | cons c l' ih' =>
        intro hi
        have h1 := ih' (fun x hx => hi x (List.Mem.tail c hx))
        simp only [List.filter_cons]
        cases hpc : p c with
        | false =>
          cases hqc : q c with
          | false => exact h1
          | true => simp; omega
        | true =>
          have hqc := hi c (List.Mem.head l') hpc
          rw [hqc]; simp; omega
    cases ha with
    | head =>
      simp only [List.filter_cons, hp, hq]
      have h1 := hle_tl l himp_tl
      simp; omega
    | tail _ hm =>
      have h1 := ih himp_tl hm
      simp only [List.filter_cons]
      cases hpb : p b with
      | false =>
        cases hqb : q b with
        | false => exact h1
        | true => simp; omega
      | true =>
        have hqb := himp b (List.Mem.head l) hpb
        rw [hqb]; simp; omega

private lemma exists_maximal_world (M : KripkeModel) (ws : List M.World)
    (hws : ∀ w : M.World, w ∈ ws)
    (hdec : ∀ w₁ w₂ : M.World, Decidable (M.le w₁ w₂)) (w₀ : M.World) :
    ∃ m : M.World, M.le w₀ m ∧ ∀ u : M.World, M.le m u → u = m := by
  have haux : ∀ (k : ℕ) (w : M.World),
      (ws.filter (fun u => @decide (M.le w u) (hdec w u))).length ≤ k →
      ∃ m : M.World, M.le w m ∧ ∀ u : M.World, M.le m u → u = m := by
    intro k
    induction k with
    | zero =>
      intro w hk
      have hpos : 0 < (ws.filter (fun u => @decide (M.le w u) (hdec w u))).length := by
        have hmem : w ∈ ws.filter (fun u => @decide (M.le w u) (hdec w u)) := by
          rw [List.mem_filter]
          refine ⟨hws w, ?_⟩
          simp [M.le_refl w]
        exact List.length_pos_of_mem hmem
      omega
    | succ k ih =>
      intro w hk
      let strictAbove := ws.filter (fun u =>
        @decide (M.le w u) (hdec w u) && !(@decide (M.le u w) (hdec u w)))
      cases hlist : strictAbove with
      | nil =>
        refine ⟨w, M.le_refl w, fun u hu => ?_⟩
        have hnot : u ∉ strictAbove := by rw [hlist]; exact List.not_mem_nil
        have huw : M.le u w := by
          cases hdec u w with
          | isTrue h => exact h
          | isFalse h =>
            exfalso
            apply hnot
            rw [List.mem_filter]
            exact ⟨hws u, by simp [hu, h]⟩
        exact M.le_antisymm huw hu
      | cons u _ =>
        have hu_mem : u ∈ strictAbove := by rw [hlist]; exact List.Mem.head _
        rw [List.mem_filter] at hu_mem
        have hwu : M.le w u := by
          have h1 := Bool.and_eq_true_iff.mp hu_mem.2
          exact of_decide_eq_true h1.1
        have hnuw : ¬ M.le u w := by
          have h1 := Bool.and_eq_true_iff.mp hu_mem.2
          have h2 : @decide (M.le u w) (hdec u w) = false := by
            cases h : @decide (M.le u w) (hdec u w) with
            | false => rfl
            | true => simp [h] at h1
          exact of_decide_eq_false h2
        have hlt : (ws.filter (fun x => @decide (M.le u x) (hdec u x))).length <
            (ws.filter (fun x => @decide (M.le w x) (hdec w x))).length := by
          apply length_filter_lt ws
            (fun x => @decide (M.le u x) (hdec u x))
            (fun x => @decide (M.le w x) (hdec w x))
          · intro x _ hx
            exact decide_eq_true (M.le_trans hwu (of_decide_eq_true hx))
          · exact hws w
          · exact decide_eq_false hnuw
          · exact decide_eq_true (M.le_refl w)
        obtain ⟨m, hum, hmax⟩ := ih u (by omega)
        exact ⟨m, M.le_trans hwu hum, hmax⟩
  exact haux ws.length w₀ (List.length_filter_le _ _)

private lemma not_not_forall_list {α : Type} {P : α → Prop} (l : List α)
    (h : ∀ x ∈ l, ¬¬ P x) : ¬¬ (∀ x ∈ l, P x) := by
  induction l with
  | nil => intro hbot; exact hbot (fun _ hm => nomatch hm)
  | cons a l ih =>
    intro hbot
    have ha : ¬¬ P a := h a (List.Mem.head l)
    have hl : ¬¬ (∀ x ∈ l, P x) := ih (fun x hx => h x (List.Mem.tail a hx))
    exact ha (fun pa => hl (fun pl => hbot (fun x hx => by
      cases hx with
      | head => exact pa
      | tail _ hm => exact pl x hm)))

private abbrev natKripkeModel : KripkeModel where
  World := ℕ
  le := (· ≤ ·)
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  le_antisymm := Nat.le_antisymm
  Dom _ := ℕ
  dom0 _ := 0
  trans _ d := d
  trans_refl _ _ := rfl
  trans_comp _ _ _ := rfl
  forcesPred n p args := p = 0 ∧ match args with | [k] => k ≤ n | _ => False
  forcesPred_mono h p args hf := by
    refine ⟨hf.1, ?_⟩
    cases args with
    | nil => exact hf.2
    | cons k tl =>
      cases tl with
      | nil => exact Nat.le_trans hf.2 h
      | cons _ _ => exact hf.2

private theorem dns_finite_valid_and_unprovable :
    (∀ (M : KripkeModel),
        (∃ ws : List M.World, ∀ w : M.World, w ∈ ws) →
        (∀ w₁ w₂ : M.World, Decidable (M.le w₁ w₂)) →
        (∀ w : M.World, ∃ ds : List (M.Dom w), ∀ d : M.Dom w, d ∈ ds) →
        ∀ w ρ, Forces M w ρ dnsFormula) ∧
      ¬ Provable [] dnsFormula := by
  constructor
  · intro M ⟨ws, hws⟩ hdec hdom w ρ w₁ h₁ hprem w₂ h₂ hnegAll
    obtain ⟨m, h2m, hmax⟩ := exists_maximal_world M ws hws hdec w₂
    obtain ⟨ds, hds⟩ := hdom m
    have hnn_each : ∀ d ∈ ds, ¬¬ M.forcesPred m 0 [d] := by
      intro d _ hnd
      have hprem_m := hprem m (M.le_trans h₂ h2m) d m (M.le_refl m)
      apply hprem_m
      intro w₃ h3 hP
      have heq : w₃ = m := hmax w₃ h3
      subst heq
      simp only [Forces, List.map_cons, List.map_nil, envCons] at hP
      have htr : M.trans h3 (M.trans (M.le_refl w₃) d) = d := by
        rw [M.trans_refl, M.trans_refl]
      rw [htr] at hP
      exact hnd hP
    have hnn_all : ¬¬ (∀ d ∈ ds, M.forcesPred m 0 [d]) := not_not_forall_list ds hnn_each
    apply hnn_all
    intro hall
    apply hnegAll m h2m
    intro w₃ h3 d
    have heq : w₃ = m := hmax w₃ h3
    subst heq
    exact hall d (hds d)
  · intro hprov
    have hval := kripke_sound dnsFormula hprov natKripkeModel 0 (fun _ => 0)
    have hprem : Forces natKripkeModel 0 (fun _ => 0)
        (.all (.imp (.imp (.pred 0 [0]) .bot) .bot)) := by
      intro n _ k m hnm hneg
      exact hneg (max m k) (Nat.le_max_left m k) ⟨rfl, Nat.le_max_right m k⟩
    have hconcl := hval 0 (Nat.le_refl 0) hprem 0 (Nat.le_refl 0)
    apply hconcl
    intro n _ hall
    have hbad := hall n (Nat.le_refl n) (n + 1)
    exact Nat.not_succ_le_self n hbad.2

/-! ### Section 5: Constant-Domain (`CD`) and Boolean (`LEM`) Separation -/

private abbrev twoWorldExpand : KripkeModel where
  World := Bool
  le a b := (!a || b) = true
  le_refl a := by cases a <;> rfl
  le_trans {a b c} h₁ h₂ := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm {a b} h₁ h₂ := by cases a <;> cases b <;> simp_all
  Dom w := match w with | false => Unit | true => Bool
  dom0 w := match w with | false => () | true => false
  trans {w₁ w₂} h d :=
    match w₁, w₂, h, d with
    | false, false, _, _ => ()
    | false, true, _, _ => false
    | true, true, _, d => d
  trans_refl w d := by cases w <;> rfl
  trans_comp {w₁ w₂ w₃} h₁ h₂ d := by
    cases w₁ <;> cases w₂ <;> cases w₃ <;> first | rfl | cases h₁
  forcesPred w p args :=
    match w, p, args with
    | false, 0, [()] => True
    | true, 0, [false] => True
    | true, 1, [] => True
    | _, _, _ => False
  forcesPred_mono {w₁ w₂} h p args hf := by
    cases w₁ <;> cases w₂
    · have hmap : List.map (fun (_ : Unit) => ()) args = args := by
        induction args with
        | nil => rfl
        | cons a tl _ => cases a; simp
      simpa [hmap] using hf
    · cases p with
      | zero =>
        cases args with
        | nil => exact False.elim hf
        | cons a tl =>
          cases tl with
          | nil => exact True.intro
          | cons _ _ => exact False.elim hf
      | succ _ => exact False.elim hf
    · cases h
    · simpa [List.map_id] using hf

private theorem cd_lem_separation :
    (∀ (M : KripkeModel),
        (∀ w₁ w₂ (h : M.le w₁ w₂) (d : M.Dom w₂), ∃ d₀ : M.Dom w₁, M.trans h d₀ = d) →
        (∀ w p args, Decidable (M.forcesPred w p args)) →
        ∀ w ρ, Forces M w ρ cdFormula) ∧
      ¬ Provable [] cdFormula ∧
      (∀ (M : KripkeModel),
        (∀ w₁ w₂ : M.World, w₁ = w₂) →
        (∀ w p args, Decidable (M.forcesPred w p args)) →
        ∀ w ρ, Forces M w ρ lemFormula) ∧
      ¬ Provable [] lemFormula := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hconst hdec w ρ w₁ h₁ hprem
    cases hdec w₁ 1 [] with
    | isTrue hQ => exact Or.inr hQ
    | isFalse hnQ =>
      apply Or.inl
      intro w₂ h₂ d
      obtain ⟨d₀, hd₀⟩ := hconst w₁ w₂ h₂ d
      have h0 := hprem w₁ (M.le_refl w₁) d₀
      cases h0 with
      | inl hP =>
        have hmono := M.forcesPred_mono h₂ 0 [d₀] hP
        simpa [Forces, envCons, hd₀] using hmono
      | inr hQ => exact absurd hQ hnQ
  · intro hprov
    have hval := kripke_sound cdFormula hprov twoWorldExpand false (fun _ => ())
    have hprem : Forces twoWorldExpand false (fun _ => ())
        (.all (.or (.pred 0 [0]) (.pred 1 []))) := by
      intro w _ d
      cases w with
      | false => exact Or.inl True.intro
      | true => exact Or.inr True.intro
    have hconcl := hval false rfl hprem
    cases hconcl with
    | inl hall => exact hall true rfl true
    | inr hQ => exact hQ
  · intro M hsingle hdec w ρ
    cases hdec w 1 [] with
    | isTrue hQ => exact Or.inl hQ
    | isFalse hnQ =>
      apply Or.inr
      intro w' _ hQ
      have heq : w' = w := hsingle w' w
      subst heq
      exact hnQ hQ
  · intro hprov
    have hval := kripke_sound lemFormula hprov twoWorldExpand false (fun _ => ())
    cases hval with
    | inl hQ => exact hQ
    | inr hneg => exact hneg true rfl True.intro

end OMA.P_mo_405055

theorem OMA.solution : type_of% @OMA.S_mo_405055.main :=
  ⟨OMA.P_mo_405055.heyting_sound_complete,
   OMA.P_mo_405055.kripke_sound,
   OMA.P_mo_405055.dns_finite_valid_and_unprovable,
   OMA.P_mo_405055.cd_lem_separation⟩
