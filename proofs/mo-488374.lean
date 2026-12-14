import OMAStatements.S_mo_488374
import Mathlib

open OMA.S_mo_488374

namespace OMA.S_mo_488374

lemma isBase_elimDef {φ₀ : ExtForm} (hφ : IsBase φ₀) :
    ∀ ψ : ExtForm, IsBase (elimDef φ₀ ψ)
  | ExtForm.atom n => by
      change True
      exact True.intro
  | ExtForm.defRel => by
      change IsBase φ₀
      exact hφ
  | ExtForm.neg α => by
      change IsBase (elimDef φ₀ α)
      exact isBase_elimDef (φ₀ := φ₀) hφ α
  | ExtForm.imp α β => by
      change IsBase (elimDef φ₀ α) ∧ IsBase (elimDef φ₀ β)
      exact ⟨isBase_elimDef (φ₀ := φ₀) hφ α,
        isBase_elimDef (φ₀ := φ₀) hφ β⟩
  | ExtForm.quant α => by
      change IsBase (elimDef φ₀ α)
      exact isBase_elimDef (φ₀ := φ₀) hφ α

lemma elimDef_eq_of_isBase {φ₀ : ExtForm} :
    ∀ {ψ : ExtForm}, IsBase ψ → elimDef φ₀ ψ = ψ
  | ExtForm.atom n, _ => rfl
  | ExtForm.defRel, h => by
      change False at h
      cases h
  | ExtForm.neg α, h => by
      change IsBase α at h
      change ExtForm.neg (elimDef φ₀ α) = ExtForm.neg α
      rw [elimDef_eq_of_isBase (φ₀ := φ₀) h]
  | ExtForm.imp α β, h => by
      change IsBase α ∧ IsBase β at h
      rcases h with ⟨hα, hβ⟩
      change ExtForm.imp (elimDef φ₀ α) (elimDef φ₀ β) =
        ExtForm.imp α β
      rw [elimDef_eq_of_isBase (φ₀ := φ₀) hα,
        elimDef_eq_of_isBase (φ₀ := φ₀) hβ]
  | ExtForm.quant α, h => by
      change IsBase α at h
      change ExtForm.quant (elimDef φ₀ α) = ExtForm.quant α
      rw [elimDef_eq_of_isBase (φ₀ := φ₀) h]

lemma elimDef_idem {φ₀ ψ : ExtForm} (hφ : IsBase φ₀) :
    elimDef φ₀ (elimDef φ₀ ψ) = elimDef φ₀ ψ := by
  exact elimDef_eq_of_isBase (φ₀ := φ₀) (ψ := elimDef φ₀ ψ)
    (isBase_elimDef (φ₀ := φ₀) hφ ψ)

lemma qRank_elimDef_le (φ₀ : ExtForm) :
    ∀ ψ : ExtForm, qRank (elimDef φ₀ ψ) ≤ qRank ψ + qRank φ₀
  | ExtForm.atom n => by
      simp [elimDef, qRank]
  | ExtForm.defRel => by
      simp [elimDef, qRank]
  | ExtForm.neg α => by
      simpa [elimDef, qRank] using qRank_elimDef_le φ₀ α
  | ExtForm.imp α β => by
      have ihα := qRank_elimDef_le φ₀ α
      have ihβ := qRank_elimDef_le φ₀ β
      have hA : qRank (elimDef φ₀ α) ≤
          max (qRank α) (qRank β) + qRank φ₀ := by
        exact le_trans ihα
          (Nat.add_le_add_right (Nat.le_max_left _ _) _)
      have hB : qRank (elimDef φ₀ β) ≤
          max (qRank α) (qRank β) + qRank φ₀ := by
        exact le_trans ihβ
          (Nat.add_le_add_right (Nat.le_max_right _ _) _)
      simpa [elimDef, qRank] using max_le hA hB
  | ExtForm.quant α => by
      have ih := qRank_elimDef_le φ₀ α
      calc
        qRank (elimDef φ₀ (ExtForm.quant α)) =
            qRank (elimDef φ₀ α) + 1 := by
          simp [elimDef, qRank]
        _ ≤ (qRank α + qRank φ₀) + 1 := Nat.add_le_add_right ih 1
        _ = (qRank α + 1) + qRank φ₀ := by omega

lemma qRank_iterQuant_atom (n : Nat) :
    qRank (iterQuant n (ExtForm.atom 0)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [iterQuant, qRank, ih]

lemma isBase_iterQuant_atom (n : Nat) :
    IsBase (iterQuant n (ExtForm.atom 0)) := by
  induction n with
  | zero => simp [iterQuant, IsBase]
  | succ n ih =>
      simp [iterQuant, IsBase, ih]

lemma extProv_comp_admissible {Admissible : ExtForm → Prop} {φ₀ : ExtForm}
    (hAmb : IsAmbivalent Admissible) (hφ₀ : IsBase φ₀) :
    ∀ {ψ : ExtForm}, ExtProv Admissible φ₀ (MetaSent.comp ψ) → Admissible ψ := by
  intro ψ h
  have aux : ∀ (s : MetaSent), ExtProv Admissible φ₀ s →
      (∀ {ψ : ExtForm}, s = MetaSent.comp ψ → Admissible ψ) := by
    intro s hs
    induction hs with
    | ofTaut =>
        intro ψ hEq
        cases hEq
    | ofComp hAdm =>
        intro ψ hEq
        cases hEq
        exact hAdm
    | ofElim h ih =>
        intro ψ hEq
        cases hEq
        exact hAmb φ₀ _ hφ₀ (ih rfl)
  exact aux (MetaSent.comp ψ) h rfl

lemma isConservativeExt_of_ambivalent {Admissible : ExtForm → Prop} {φ₀ : ExtForm}
    (hAmb : IsAmbivalent Admissible) (hφ₀ : IsBase φ₀) :
    IsConservativeExt Admissible φ₀ := by
  intro s hs hExt
  cases s with
  | comp ψ =>
      have hAdm : Admissible ψ :=
        extProv_comp_admissible hAmb hφ₀ hExt
      have hBase : IsBase ψ := by simpa [IsBaseSent] using hs
      exact BaseProv.ofComp hBase hAdm
  | taut =>
      exact BaseProv.ofTaut
  | bot =>
      cases hExt

lemma fullComp_ambivalent : IsAmbivalent FullComp := by
  intro φ₀ ψ hφ hAdm
  exact True.intro

lemma boundedComp_not_ambivalent (k : Nat) :
    ¬ IsAmbivalent (BoundedComp k) := by
  intro hAmb
  let φ₀ : ExtForm := iterQuant (k + 1) (ExtForm.atom 0)
  have hφ₀ : IsBase φ₀ := by
    dsimp [φ₀]
    exact isBase_iterQuant_atom (k + 1)
  have hAdm : BoundedComp k ExtForm.defRel := by
    simpa [BoundedComp, qRank] using (Nat.zero_le k)
  have hbad := hAmb φ₀ ExtForm.defRel hφ₀ hAdm
  have hrank : qRank (elimDef φ₀ ExtForm.defRel) = k + 1 := by
    dsimp [φ₀]
    simp [elimDef, qRank_iterQuant_atom]
  have hle : qRank (elimDef φ₀ ExtForm.defRel) ≤ k := by
    simpa [BoundedComp] using hbad
  rw [hrank] at hle
  omega

end OMA.S_mo_488374

theorem OMA.solution : type_of% @OMA.S_mo_488374.main := by
  have hStructural :
      (∀ φ₀ ψ : ExtForm, IsBase φ₀ → IsBase (elimDef φ₀ ψ)) ∧
      (∀ φ₀ ψ : ExtForm, IsBase ψ → elimDef φ₀ ψ = ψ) ∧
      (∀ φ₀ ψ : ExtForm, IsBase φ₀ →
        elimDef φ₀ (elimDef φ₀ ψ) = elimDef φ₀ ψ) ∧
      (∀ φ₀ ψ : ExtForm, qRank (elimDef φ₀ ψ) ≤ qRank ψ + qRank φ₀) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro φ₀ ψ hφ
      exact isBase_elimDef hφ ψ
    · intro φ₀ ψ hψ
      exact elimDef_eq_of_isBase (φ₀ := φ₀) hψ
    · intro φ₀ ψ hφ
      exact elimDef_idem (φ₀ := φ₀) (ψ := ψ) hφ
    · intro φ₀ ψ
      exact qRank_elimDef_le φ₀ ψ

  have hDichotomy :
      IsAmbivalent FullComp ∧
        ∀ k : Nat, ¬ IsAmbivalent (BoundedComp k) := by
    refine ⟨fullComp_ambivalent, ?_⟩
    intro k
    exact boundedComp_not_ambivalent k

  have hConserv :
      (∀ (Admissible : ExtForm → Prop) (φ₀ : ExtForm),
        IsAmbivalent Admissible → IsBase φ₀ →
        IsConservativeExt Admissible φ₀) := by
    intro Admissible φ₀ hAmb hBase
    exact isConservativeExt_of_ambivalent hAmb hBase

  have hFull :
      BaseProv FullComp MetaSent.taut ∧
      ¬ BaseProv FullComp MetaSent.bot ∧
      ¬ ExtProv FullComp (iterQuant 1 (ExtForm.atom 0)) MetaSent.bot ∧
      IsConservativeExt FullComp (iterQuant 1 (ExtForm.atom 0)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact BaseProv.ofTaut
    · intro h
      cases h
    · intro h
      cases h
    · exact isConservativeExt_of_ambivalent fullComp_ambivalent
        (isBase_iterQuant_atom 1)

  have hBounded :
      ∀ k : Nat,
        BaseProv (BoundedComp k) MetaSent.taut ∧
        ¬ BaseProv (BoundedComp k) MetaSent.bot ∧
        IsBaseSent (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ExtProv (BoundedComp k) (iterQuant (k + 1) (ExtForm.atom 0))
          (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ¬ BaseProv (BoundedComp k)
          (MetaSent.comp (iterQuant (k + 1) (ExtForm.atom 0))) ∧
        ¬ IsConservativeExt (BoundedComp k)
          (iterQuant (k + 1) (ExtForm.atom 0)) := by
    intro k
    let φ₀ : ExtForm := iterQuant (k + 1) (ExtForm.atom 0)
    change
      BaseProv (BoundedComp k) MetaSent.taut ∧
      ¬ BaseProv (BoundedComp k) MetaSent.bot ∧
      IsBaseSent (MetaSent.comp φ₀) ∧
      ExtProv (BoundedComp k) φ₀ (MetaSent.comp φ₀) ∧
      ¬ BaseProv (BoundedComp k) (MetaSent.comp φ₀) ∧
      ¬ IsConservativeExt (BoundedComp k) φ₀
    have hφBase : IsBase φ₀ := by
      dsimp [φ₀]
      exact isBase_iterQuant_atom (k + 1)
    have hrank : qRank φ₀ = k + 1 := by
      dsimp [φ₀]
      exact qRank_iterQuant_atom (k + 1)
    have hAdmDef : BoundedComp k ExtForm.defRel := by
      simpa [BoundedComp, qRank] using (Nat.zero_le k)
    have hExt : ExtProv (BoundedComp k) φ₀ (MetaSent.comp φ₀) := by
      have h1 : ExtProv (BoundedComp k) φ₀ (MetaSent.comp ExtForm.defRel) :=
        ExtProv.ofComp hAdmDef
      have h2 : ExtProv (BoundedComp k) φ₀
          (MetaSent.comp (elimDef φ₀ ExtForm.defRel)) :=
        ExtProv.ofElim h1
      simpa [elimDef] using h2
    have hNotBase : ¬ BaseProv (BoundedComp k) (MetaSent.comp φ₀) := by
      intro h
      cases h with
      | ofComp hBase hAdm =>
          have hle : qRank φ₀ ≤ k := by
            simpa [BoundedComp] using hAdm
          rw [hrank] at hle
          omega
    have hNotCons : ¬ IsConservativeExt (BoundedComp k) φ₀ := by
      intro hcons
      have hs : IsBaseSent (MetaSent.comp φ₀) := by
        simpa [IsBaseSent] using hφBase
      exact hNotBase (hcons (MetaSent.comp φ₀) hs hExt)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact BaseProv.ofTaut
    · intro h
      cases h
    · simpa [IsBaseSent] using hφBase
    · exact hExt
    · exact hNotBase
    · exact hNotCons

  refine ⟨hStructural, ?_⟩
  refine ⟨hDichotomy, ?_⟩
  refine ⟨hConserv, ?_⟩
  exact ⟨hFull, hBounded⟩
