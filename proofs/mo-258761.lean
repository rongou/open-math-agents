import OMAStatements.S_mo_258761

-- Upstream: statements/mo-258761.lean (declaration OMA.S_mo_258761.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mo_258761

private lemma iter_zero_inl (n : Nat) : stdPlusLoop.iter n stdPlusLoop.zero = Sum.inl n := by
  induction n with
  | zero => rfl
  | succ n ih => show stdPlusLoop.succ (stdPlusLoop.iter n stdPlusLoop.zero) = _; rw [ih]; rfl

private lemma psi_std_DI : DirectlyInductive stdPlusLoop ψ_std := by
  refine ⟨trivial, ?_⟩
  rintro (n | b) h
  · trivial
  · exact h.elim

private lemma iter_of_DI (M : PeanoModel) (ψ : M.U → Prop) (h : DirectlyInductive M ψ) :
    ∀ n, ψ (M.iter n M.zero) := by
  intro n
  induction n with
  | zero => exact h.1
  | succ n ih => exact h.2 _ ih

private lemma req_not_DI : ¬ DirectlyInductive stdPlusLoop φ_req := by
  rintro ⟨_, h⟩
  have := h (Sum.inr ⟨0, by decide⟩) rfl
  have h2 : (1 : Nat) = 0 := this
  exact absurd h2 (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_258761.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro M φ
    constructor
    · rintro ⟨ψ, hψ, himp⟩ n
      exact himp _ (iter_of_DI M ψ hψ n)
    · intro h
      refine ⟨Reach M, ⟨⟨0, rfl⟩, ?_⟩, ?_⟩
      · rintro x ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
      · rintro x ⟨n, rfl⟩; exact h n
  · intro M φ h
    refine ⟨⟨⟨0, rfl⟩, ?_⟩, ?_⟩
    · rintro x ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
    · rintro x ⟨n, rfl⟩; exact h n
  · intro M φ
    constructor
    · rintro ⟨⟨ψ, hψ, himp⟩, hnd⟩
      have hall : ∀ n, φ (M.iter n M.zero) := fun n => himp _ (iter_of_DI M ψ hψ n)
      exact ⟨hall, fun hs => hnd ⟨hall 0, hs⟩⟩
    · rintro ⟨hall, hns⟩
      refine ⟨⟨Reach M, ⟨⟨0, rfl⟩, ?_⟩, ?_⟩, fun hd => hns hd.2⟩
      · rintro x ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
      · rintro x ⟨n, rfl⟩; exact hall n
  · intro M φ hall ⟨x, hx, hnx⟩
    refine ⟨⟨Reach M, ⟨⟨0, rfl⟩, ?_⟩, ?_⟩, fun hd => hnx (hd.2 x hx)⟩
    · rintro y ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
    · rintro y ⟨n, rfl⟩; exact hall n
  · intro T φ ψ hind hmp ⟨hdi, himp⟩
    exact hmp ψ φ (hind ψ hdi) himp
  · intro T φ ψ ψ' htr hdi' himp' ⟨_, himp⟩
    exact ⟨hdi', htr ψ' ψ φ himp' himp⟩
  · intro T M eval φ hsound ⟨x, hx, hnx⟩ ⟨_, hstep⟩
    exact hnx (hsound φ hstep x hx)
  · refine ⟨⟨ψ_std, psi_std_DI, ?_⟩, req_not_DI⟩
    rintro (n | b) h
    · trivial
    · exact h.elim
  · refine ⟨psi_std_DI, ?_⟩
    rintro (n | b) h
    · trivial
    · exact h.elim
  · exact psi_std_DI
  · rintro ⟨_, h⟩
    exact h psi_std_DI
  · rintro ⟨ψ, ⟨h0, hs⟩, himp⟩
    have h1 := hs _ h0
    have h2 := himp _ h1
    exact h2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ψ ⟨hb, hs⟩ n
      induction n with
      | zero => exact hb
      | succ n ih => exact hs _ ih
    · intro ψ φ hall himp n
      exact himp _ (hall n)
    · intro α β γ h1 h2 x hx
      exact h2 x (h1 x hx)
    · intro φ hs x hx
      exact hs x hx
    · exact psi_std_DI
    · refine ⟨⟨⟨0, by decide⟩, psi_std_DI, ?_⟩, ?_⟩
      · rintro (n | b) h
        · trivial
        · exact h.elim
      · rintro ⟨_, h⟩
        exact req_not_DI ⟨trivial, h⟩
    · refine ⟨psi_std_DI, ?_⟩
      rintro (n | b) h
      · trivial
      · exact h.elim
    · intro n
      show φ_req (stdPlusLoop.iter n stdPlusLoop.zero)
      rw [iter_zero_inl]; trivial
    · rintro ⟨ψ, ⟨h0, hs⟩, himp⟩
      exact himp _ (hs _ h0)
