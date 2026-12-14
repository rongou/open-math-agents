import OMAStatements.S_mo_355859

open OMA.S_mo_355859

namespace OMA.P_mo_355859

private lemma evalTerm_numeral {n : ℕ} (env : Fin n → ℕ) (k : ℕ) :
    evalTerm env (numeral k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeral, evalTerm, ih]

private lemma evalTerm_rename {m n : ℕ} (f : Fin m → Fin n) (env : Fin n → ℕ) (t : ArithTerm m) :
    evalTerm env (renameTerm f t) = evalTerm (fun i => env (f i)) t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => simp [renameTerm, evalTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [renameTerm, evalTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [renameTerm, evalTerm, ih₁, ih₂]

private lemma evalTerm_subst {m n : ℕ} (σ : Fin m → ArithTerm n) (env : Fin n → ℕ)
    (t : ArithTerm m) :
    evalTerm env (substTerm σ t) = evalTerm (fun i => evalTerm env (σ i)) t := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => simp [substTerm, evalTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [substTerm, evalTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [substTerm, evalTerm, ih₁, ih₂]

private lemma evalForm_ext {n : ℕ} {env₁ env₂ : Fin n → ℕ} (h : ∀ i, env₁ i = env₂ i)
    (φ : ArithForm n) :
    evalForm env₁ φ ↔ evalForm env₂ φ := by
  have heq : env₁ = env₂ := funext h
  rw [heq]

private lemma evalForm_subst {m n : ℕ} (σ : Fin m → ArithTerm n) (env : Fin n → ℕ)
    (φ : ArithForm m) :
    evalForm env (substForm σ φ) ↔ evalForm (fun i => evalTerm env (σ i)) φ := by
  induction φ generalizing n with
  | eq t₁ t₂ => simp [substForm, evalForm, evalTerm_subst]
  | neq t₁ t₂ => simp [substForm, evalForm, evalTerm_subst]
  | and φ ψ ih₁ ih₂ => simp [substForm, evalForm, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [substForm, evalForm, ih₁, ih₂]
  | all φ ih =>
    simp only [substForm, evalForm]
    constructor
    · intro h k
      have hk := (ih (liftSubst σ) (Fin.cases k env)).1 (h k)
      refine (evalForm_ext ?_ φ).1 hk
      intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp [liftSubst, evalTerm_rename]
    · intro h k
      apply (ih (liftSubst σ) (Fin.cases k env)).2
      refine (evalForm_ext ?_ φ).2 (h k)
      intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp [liftSubst, evalTerm_rename]
  | ex φ ih =>
    simp only [substForm, evalForm]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, (evalForm_ext ?_ φ).1 ((ih (liftSubst σ) (Fin.cases k env)).1 hk)⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp [liftSubst, evalTerm_rename]
    · rintro ⟨k, hk⟩
      refine ⟨k, (ih (liftSubst σ) (Fin.cases k env)).2 ((evalForm_ext ?_ φ).2 hk)⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        simp [liftSubst, evalTerm_rename]

private lemma evalForm_inst0 (k : ℕ) (φ : ArithForm 1) :
    evalForm Fin.elim0 (inst0 k φ) ↔ evalForm (Fin.cases k Fin.elim0) φ := by
  rw [inst0, evalForm_subst]
  refine evalForm_ext ?_ φ
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [evalTerm_numeral]
  · intro j
    exact Fin.elim0 j

private def formSize : {n : ℕ} → ArithForm n → ℕ
  | _, .eq _ _ => 0
  | _, .neq _ _ => 0
  | _, .and φ ψ => formSize φ + formSize ψ + 1
  | _, .or φ ψ => formSize φ + formSize ψ + 1
  | _, .all φ => formSize φ + 1
  | _, .ex φ => formSize φ + 1

private lemma formSize_subst {m n : ℕ} (σ : Fin m → ArithTerm n) (φ : ArithForm m) :
    formSize (substForm σ φ) = formSize φ := by
  induction φ generalizing n with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | and φ ψ ih₁ ih₂ => simp [substForm, formSize, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [substForm, formSize, ih₁, ih₂]
  | all φ ih => simp [substForm, formSize, ih]
  | ex φ ih => simp [substForm, formSize, ih]

private lemma sound {φ : ArithForm 0} (h : OmegaProof φ) : evalForm Fin.elim0 φ := by
  induction h with
  | eq_true _ _ h => exact h
  | neq_true _ _ h => exact h
  | and_intro _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or_left _ ih => exact Or.inl ih
  | or_right _ ih => exact Or.inr ih
  | ex_intro k _ ih => exact ⟨k, (evalForm_inst0 k _).1 ih⟩
  | omega_rule _ ih => exact fun k => (evalForm_inst0 k _).1 (ih k)

private lemma complete_aux : ∀ s : ℕ, ∀ φ : ArithForm 0,
    formSize φ ≤ s → evalForm Fin.elim0 φ → OmegaProof φ := by
  intro s
  induction s with
  | zero =>
    intro φ hs hval
    cases φ with
    | eq t₁ t₂ => exact OmegaProof.eq_true t₁ t₂ hval
    | neq t₁ t₂ => exact OmegaProof.neq_true t₁ t₂ hval
    | and _ _ => simp [formSize] at hs
    | or _ _ => simp [formSize] at hs
    | all _ => simp [formSize] at hs
    | ex _ => simp [formSize] at hs
  | succ s ih =>
    intro φ hs hval
    cases φ with
    | eq t₁ t₂ => exact OmegaProof.eq_true t₁ t₂ hval
    | neq t₁ t₂ => exact OmegaProof.neq_true t₁ t₂ hval
    | and φ₁ φ₂ =>
      simp only [formSize] at hs
      exact OmegaProof.and_intro
        (ih φ₁ (by omega) hval.1)
        (ih φ₂ (by omega) hval.2)
    | or φ₁ φ₂ =>
      simp only [formSize] at hs
      rcases hval with h₁ | h₂
      · exact OmegaProof.or_left (ih φ₁ (by omega) h₁)
      · exact OmegaProof.or_right (ih φ₂ (by omega) h₂)
    | all ψ =>
      simp only [formSize] at hs
      apply OmegaProof.omega_rule
      intro k
      apply ih (inst0 k ψ)
      · rw [inst0, formSize_subst]; omega
      · exact (evalForm_inst0 k ψ).2 (hval k)
    | ex ψ =>
      simp only [formSize] at hs
      rcases hval with ⟨k, hk⟩
      apply OmegaProof.ex_intro k
      apply ih (inst0 k ψ)
      · rw [inst0, formSize_subst]; omega
      · exact (evalForm_inst0 k ψ).2 hk

end OMA.P_mo_355859

open OMA.S_mo_355859 OMA.P_mo_355859 in
theorem OMA.solution : type_of% @OMA.S_mo_355859.main := by
  intro φ
  exact ⟨sound, complete_aux (formSize φ) φ le_rfl⟩
