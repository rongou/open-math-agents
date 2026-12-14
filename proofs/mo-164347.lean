import OMAStatements.S_mo_164347

namespace OMA.S_mo_164347

/-! ### Part 1: Transfinite Cut-Elimination, Consistency, Class Soundness & Omega-Consistency -/

private theorem cut_elim_acc (S : GentzenSys) (hRed : HasReduction S) :
    ∀ (α : S.Ord), Acc S.ordLt α →
      ∀ π : S.Proof, S.ord π = α →
        ∃ π' : S.Proof, S.endForm π' = S.endForm π ∧ S.IsCutFree π'
  | α, Acc.intro _ hacc, π, hord => by
    cases hRed π with
    | inl hcf => exact ⟨π, rfl, hcf⟩
    | inr hstep =>
      have hlt : S.ordLt (S.ord (S.reduce π)) α := hord ▸ hstep.2
      obtain ⟨π', hend', hcf'⟩ :=
        cut_elim_acc S hRed (S.ord (S.reduce π)) (hacc _ hlt) (S.reduce π) rfl
      exact ⟨π', hend'.trans hstep.1, hcf'⟩

private theorem cut_elimination (S : GentzenSys) (hWF : WellFounded S.ordLt)
    (hRed : HasReduction S) (π : S.Proof) :
    ∃ π' : S.Proof, S.endForm π' = S.endForm π ∧ S.IsCutFree π' :=
  cut_elim_acc S hRed (S.ord π) (hWF.apply (S.ord π)) π rfl

private theorem gentzen_consistent (S : GentzenSys) (hWF : WellFounded S.ordLt)
    (hRed : HasReduction S)
    (hNoBot : ∀ π : S.Proof, S.IsCutFree π → S.endForm π ≠ S.bot) :
    IsConsistent S := by
  rintro ⟨π, hπ⟩
  obtain ⟨π', hend', hcf'⟩ := cut_elimination S hWF hRed π
  exact hNoBot π' hcf' (hend'.trans hπ)

private theorem gentzen_classSound (S : GentzenSys) (C : S.Form → Prop)
    (hWF : WellFounded S.ordLt) (hRed : HasReduction S)
    (hCFSound : ∀ π : S.Proof, S.IsCutFree π → C (S.endForm π) → S.TrueF (S.endForm π)) :
    ClassSound S C := by
  intro φ hC ⟨π, hπ⟩
  obtain ⟨π', hend', hcf'⟩ := cut_elimination S hWF hRed π
  have heq : S.endForm π' = φ := hend'.trans hπ
  have hC' : C (S.endForm π') := heq.symm ▸ hC
  exact heq ▸ hCFSound π' hcf' hC'

private theorem gentzen_omegaConsistent (S : GentzenSys) (hWF : WellFounded S.ordLt)
    (hRed : HasReduction S)
    (hCFEx : ∀ (π : S.Proof) (ψ : S.Form1), S.IsCutFree π → S.endForm π = S.exF ψ →
      ∃ n : Nat, S.TrueF (S.subst ψ n))
    (hCFNeg : ∀ (π : S.Proof) (ψ : S.Form1) (n : Nat), S.IsCutFree π →
      S.endForm π = S.negSubst ψ n → ¬ S.TrueF (S.subst ψ n)) :
    IsOmegaConsistent S := by
  intro ψ ⟨π, hπ⟩ hAllNeg
  obtain ⟨π', hend', hcf'⟩ := cut_elimination S hWF hRed π
  obtain ⟨n, hnTrue⟩ := hCFEx π' ψ hcf' (hend'.trans hπ)
  obtain ⟨ρ, hρ⟩ := hAllNeg n
  obtain ⟨ρ', hρend', hρcf'⟩ := cut_elimination S hWF hRed ρ
  exact hCFNeg ρ' ψ n hρcf' (hρend'.trans hρ) hnTrue

/-! ### Part 2: Concrete Positive Witness `gentzenSys` -/

private theorem gentzenSys_hasReduction : HasReduction gentzenSys := by
  intro π
  cases π with
  | cutStep sub => exact Or.inr ⟨rfl, Nat.lt_succ_self sub.height⟩
  | cfEq _ => exact Or.inl trivial
  | cfNegSuccZero _ => exact Or.inl trivial
  | cfExConst _ => exact Or.inl trivial
  | cfAllEqSelf => exact Or.inl trivial
  | cfAllExSucc => exact Or.inl trivial

private theorem gentzenSys_part :
    WellFounded gentzenSys.ordLt ∧ HasReduction gentzenSys ∧
    IsConsistent gentzenSys ∧
    ClassSound gentzenSys IsSigma1 ∧
    ClassSound gentzenSys IsPi1 ∧
    ClassSound gentzenSys IsPi2 ∧
    IsOmegaConsistent gentzenSys ∧
    ∃ π : ToyProof, ¬ gentzenSys.IsCutFree π ∧ gentzenSys.endForm π = ToyArith.allExSucc := by
  have hWF : WellFounded gentzenSys.ordLt := Nat.lt_wfRel.wf
  have hRed : HasReduction gentzenSys := gentzenSys_hasReduction
  have hCon : IsConsistent gentzenSys := by
    apply gentzen_consistent gentzenSys hWF hRed
    intro π hcf hbot
    cases π with
    | cutStep _ => exact False.elim hcf
    | cfEq _ => cases hbot
    | cfNegSuccZero _ => cases hbot
    | cfExConst _ => cases hbot
    | cfAllEqSelf => cases hbot
    | cfAllExSucc => cases hbot
  have hS1 : ClassSound gentzenSys IsSigma1 := by
    apply gentzen_classSound gentzenSys IsSigma1 hWF hRed
    intro π hcf hC
    cases π with
    | cutStep _ => exact False.elim hcf
    | cfEq _ => exact False.elim hC
    | cfNegSuccZero _ => exact False.elim hC
    | cfExConst a => exact ⟨a, rfl⟩
    | cfAllEqSelf => exact False.elim hC
    | cfAllExSucc => exact False.elim hC
  have hP1 : ClassSound gentzenSys IsPi1 := by
    apply gentzen_classSound gentzenSys IsPi1 hWF hRed
    intro π hcf hC
    cases π with
    | cutStep _ => exact False.elim hcf
    | cfEq _ => exact False.elim hC
    | cfNegSuccZero n => exact fun h => Nat.succ_ne_zero n h
    | cfExConst _ => exact False.elim hC
    | cfAllEqSelf => exact fun _ => rfl
    | cfAllExSucc => exact False.elim hC
  have hP2 : ClassSound gentzenSys IsPi2 := by
    apply gentzen_classSound gentzenSys IsPi2 hWF hRed
    intro π hcf hC
    cases π with
    | cutStep _ => exact False.elim hcf
    | cfEq _ => exact False.elim hC
    | cfNegSuccZero _ => exact False.elim hC
    | cfExConst _ => exact False.elim hC
    | cfAllEqSelf => exact False.elim hC
    | cfAllExSucc => exact fun n => ⟨n + 1, rfl⟩
  have hOmega : IsOmegaConsistent gentzenSys := by
    apply gentzen_omegaConsistent gentzenSys hWF hRed
    · intro π ψ hcf hend
      cases π with
      | cutStep _ => exact False.elim hcf
      | cfEq _ => cases hend
      | cfNegSuccZero _ => cases hend
      | cfExConst a =>
        cases hend
        exact ⟨a, rfl⟩
      | cfAllEqSelf => cases hend
      | cfAllExSucc => cases hend
    · intro π ψ n hcf hend htrue
      cases ψ with
      | eqConst a =>
        cases π with
        | cutStep _ => exact False.elim hcf
        | cfEq _ => cases hend
        | cfNegSuccZero m =>
          cases hend
          exact Nat.succ_ne_zero _ htrue
        | cfExConst _ => cases hend
        | cfAllEqSelf => cases hend
        | cfAllExSucc => cases hend
      | succEqZero =>
        cases π with
        | cutStep _ => exact False.elim hcf
        | cfEq _ => cases hend
        | cfNegSuccZero m =>
          cases hend
          exact Nat.succ_ne_zero _ htrue
        | cfExConst _ => cases hend
        | cfAllEqSelf => cases hend
        | cfAllExSucc => cases hend
  have hNonCF : ∃ π : ToyProof, ¬ gentzenSys.IsCutFree π ∧ gentzenSys.endForm π = ToyArith.allExSucc :=
    ⟨ToyProof.cutStep ToyProof.cfAllExSucc, fun h => h, rfl⟩
  exact ⟨hWF, hRed, hCon, hS1, hP1, hP2, hOmega, hNonCF⟩

/-! ### Part 3: Concrete Separation Witness `conNotOmegaConSys` -/

private theorem toyProof_ne_bot : ∀ p : ToyProof, p.endF ≠ ToyArith.bot
  | ToyProof.cfEq _ => fun h => by cases h
  | ToyProof.cfNegSuccZero _ => fun h => by cases h
  | ToyProof.cfExConst _ => fun h => by cases h
  | ToyProof.cfAllEqSelf => fun h => by cases h
  | ToyProof.cfAllExSucc => fun h => by cases h
  | ToyProof.cutStep sub => toyProof_ne_bot sub

private theorem conNotOmegaConSys_part :
    IsConsistent conNotOmegaConSys ∧
    ¬ ClassSound conNotOmegaConSys IsSigma1 ∧
    ¬ IsOmegaConsistent conNotOmegaConSys := by
  have hCon : IsConsistent conNotOmegaConSys := by
    rintro ⟨π, hπ⟩
    cases π with
    | ofGood p => exact toyProof_ne_bot p hπ
    | axExSuccZero => cases hπ
  have hNotS1 : ¬ ClassSound conNotOmegaConSys IsSigma1 := by
    intro hS1
    have hTrue : toyTrue (ToyArith.exF ToyForm1.succEqZero) :=
      hS1 (ToyArith.exF ToyForm1.succEqZero) trivial ⟨BadProof.axExSuccZero, rfl⟩
    obtain ⟨n, hn⟩ := hTrue
    exact Nat.succ_ne_zero n hn
  have hNotOmega : ¬ IsOmegaConsistent conNotOmegaConSys := by
    intro hOm
    apply hOm ToyForm1.succEqZero ⟨BadProof.axExSuccZero, rfl⟩
    intro n
    exact ⟨BadProof.ofGood (ToyProof.cfNegSuccZero n), rfl⟩
  exact ⟨hCon, hNotS1, hNotOmega⟩

end OMA.S_mo_164347

theorem OMA.solution : type_of% @OMA.S_mo_164347.main :=
  ⟨⟨OMA.S_mo_164347.cut_elimination,
    OMA.S_mo_164347.gentzen_consistent,
    OMA.S_mo_164347.gentzen_classSound,
    OMA.S_mo_164347.gentzen_omegaConsistent⟩,
   OMA.S_mo_164347.gentzenSys_part,
   OMA.S_mo_164347.conNotOmegaConSys_part⟩
