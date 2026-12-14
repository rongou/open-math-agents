import OMAStatements.S_mo_267193

theorem OMA.solution : type_of% @OMA.S_mo_267193.main := by
  classical
  intro G P F _ _ _ _ hfree
  dsimp only
  let B := MulAction.orbitRel.Quotient G P
  let E := MulAction.orbitRel.Quotient G (P × F)
  let πP : P → B := Quotient.mk''
  let πE : E → B := Quotient.lift (fun pf : P × F => πP pf.1) (by
    intro a b hab
    rcases hab with ⟨g, rfl⟩
    exact Quotient.sound ⟨g, rfl⟩)
  have huniq : ∀ (g₁ g₂ : G) (p : P), g₁ • p = g₂ • p → g₁ = g₂ := by
    intro g₁ g₂ p h
    have h1 : (g₂⁻¹ * g₁) • p = p := by
      rw [mul_smul, h, inv_smul_smul]
    have h2 : g₂⁻¹ * g₁ = 1 := hfree (g₂⁻¹ * g₁) p h1
    calc
      g₁ = g₂ * (g₂⁻¹ * g₁) := by rw [mul_inv_cancel_left]
      _ = g₂ * 1 := by rw [h2]
      _ = g₂ := mul_one g₂
  have hex : ∀ (x : { x : P × E // πP x.1 = πE x.2 }),
      ∃ f : F, (Quotient.mk'' (x.1.1, f) : E) = x.1.2 := by
    rintro ⟨⟨p, e⟩, h⟩
    rcases Quotient.exists_rep e with ⟨⟨p', f'⟩, rfl⟩
    have hrel : MulAction.orbitRel G P p p' := Quotient.exact h
    rcases hrel with ⟨g, hg⟩
    refine ⟨g • f', ?_⟩
    exact Quotient.sound ⟨g, Prod.ext hg rfl⟩
  let invFun : { x : P × E // πP x.1 = πE x.2 } → P × F :=
    fun x => (x.1.1, Classical.choose (hex x))
  refine ⟨{
    toFun := fun pf => ⟨(pf.1, Quotient.mk'' pf), rfl⟩
    invFun := invFun
    left_inv := by
      rintro ⟨p, f⟩
      have hspec : (Quotient.mk'' (p, Classical.choose (hex ⟨(p, Quotient.mk'' (p, f)), rfl⟩)) : E) =
          Quotient.mk'' (p, f) := Classical.choose_spec (hex ⟨(p, Quotient.mk'' (p, f)), rfl⟩)
      have hrel : MulAction.orbitRel G (P × F)
          (p, Classical.choose (hex ⟨(p, Quotient.mk'' (p, f)), rfl⟩)) (p, f) :=
        Quotient.exact hspec
      rcases hrel with ⟨g, hg⟩
      have hp : g • p = p := congrArg Prod.fst hg
      have hf : g • f = Classical.choose (hex ⟨(p, Quotient.mk'' (p, f)), rfl⟩) :=
        congrArg Prod.snd hg
      have hg1 : g = 1 := hfree g p hp
      subst hg1
      simp only [one_smul] at hf
      exact Prod.ext rfl hf.symm
    right_inv := by
      rintro ⟨⟨p, e⟩, h⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Classical.choose_spec (hex ⟨(p, e), h⟩)
  }, fun _ => rfl⟩
