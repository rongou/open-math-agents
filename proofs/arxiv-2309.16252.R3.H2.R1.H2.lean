import OMAReductions.R_arxiv_2309_16252_R3_H2_R1

-- Step arxiv-2309.16252.R3.H2.R1.H2: hypothesis H2 of reduction arxiv-2309.16252.R3.H2.R1
-- Credit: @MatEE404
-- H2 := a finite menu of words that succeeds in every finite quotient admits one consistent selection.
-- Proof: a selection is a function Fin n → W, so there are finitely many. Success of a selection
-- passes from U to any larger V (push the tuple through P/U → P/V). If every selection failed at
-- some U_s, the meet of the finitely many U_s would admit no successful selection, a contradiction.

open OMA.R_arxiv_2309_16252_R3_H2_R1

theorem OMA.solution : OMA.R_arxiv_2309_16252_R3_H2_R1.H2 := by
  intro P n W hW
  classical
  let Good : OpenNormalSubgroup P → (Fin n → W) → Prop := fun U σ =>
    ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, FreeGroup.lift q (σ i).1.val = q i
  have hne : ∀ U, ∃ σ, Good U σ := by
    intro U
    obtain ⟨q, hs, hq⟩ := hW U
    choose w hwW hw using hq
    exact ⟨fun i => ⟨w i, hwW i⟩, q, hs, hw⟩
  have hmono : ∀ U V : OpenNormalSubgroup P, U ≤ V → ∀ σ, Good U σ → Good V σ := by
    intro U V hUV σ hσ
    obtain ⟨q, hs, hq⟩ := hσ
    have hle : U.toSubgroup ≤ V.toSubgroup.comap (MonoidHom.id P) := fun x hx => hUV hx
    let φ : P ⧸ U.toSubgroup →* P ⧸ V.toSubgroup :=
      QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id P) hle
    have hlift : FreeGroup.lift (fun i => φ (q i)) = φ.comp (FreeGroup.lift q) := by
      ext i
      simp
    refine ⟨fun i => φ (q i), ?_, ?_⟩
    · rw [hlift]
      intro y
      induction y using QuotientGroup.induction_on with
      | H p =>
        obtain ⟨x, hx⟩ := hs (QuotientGroup.mk p)
        refine ⟨x, ?_⟩
        rw [MonoidHom.comp_apply, hx]
        rfl
    · intro i
      rw [hlift, MonoidHom.comp_apply, hq i]
  by_contra hcon
  have hbad : ∀ σ : Fin n → W, ∃ U, ¬ Good U σ := by
    intro σ
    by_contra hall
    push_neg at hall
    exact hcon ⟨fun i => (σ i).1, hall⟩
  choose Uf hUf using hbad
  haveI : Nonempty (OpenNormalSubgroup P) :=
    ⟨{ toOpenSubgroup := ⊤, isNormal' := ⟨fun _ _ _ => trivial⟩ }⟩
  obtain ⟨M, hM⟩ := Finite.exists_ge Uf
  obtain ⟨σ, hσ⟩ := hne M
  exact hUf σ (hmono M (Uf σ) (hM σ) σ hσ)
