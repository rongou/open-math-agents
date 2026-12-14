/-
Reduction of Shelah's omitting-types cardinality transfer problem (`wp-types`) into:
- `H1`: the ZFC-provable special cases where either `𝔠 ≤ ℵ_{ω_1}` (Downward Löwenheim–Skolem
  yields an elementary submodel of size `𝔠` preserving satisfaction of `T` and omission of every
  type in `Γ`) or every partial type in `Γ` is finite (omission of each finite partial type is
  first-order definable, so Löwenheim–Skolem produces a model of size `𝔠` unconditionally in ZFC);
- `H2`: the complementary open core where `ℵ_{ω_1} < 𝔠` and `Γ` contains an infinite partial type.

Because `FirstOrder.Language` is universe-polymorphic while `[Countable L.Symbols]` holds, we also
prove a universe-reduction along a `FirstOrder.Language.LEquiv` onto a small language
`L₀ : FirstOrder.Language.{0, 0}`, so both `H1` and `H2` are stated cleanly in universe `0`.

Credit: @bigdegenenergy
-/
import OMAStatements.S_wp_types

namespace OMA.R_wp_types_R1

def H1 : Prop :=
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (Γ : Set (OMA.S_wp_types.PartialType L)),
    Γ.Countable →
    (Cardinal.continuum.{0} ≤ Cardinal.aleph (Ordinal.omega 1) ∨ ∀ p ∈ Γ, p.2.Finite) →
    OMA.S_wp_types.HasOmittingModel L T Γ (Cardinal.aleph (Ordinal.omega 1)) →
    OMA.S_wp_types.HasOmittingModel L T Γ Cardinal.continuum

def H2 : Prop :=
  Cardinal.aleph (Ordinal.omega 1) < Cardinal.continuum.{0} →
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (Γ : Set (OMA.S_wp_types.PartialType L)),
    Γ.Countable →
    (∃ p ∈ Γ, p.2.Infinite) →
    OMA.S_wp_types.HasOmittingModel L T Γ (Cardinal.aleph (Ordinal.omega 1)) →
    OMA.S_wp_types.HasOmittingModel L T Γ Cardinal.continuum

open FirstOrder FirstOrder.Language
open scoped FirstOrder

lemma invLHom_onFormula_onFormula {L : FirstOrder.Language} {L' : FirstOrder.Language}
    (e : L ≃ᴸ L') {α : Type*} (φ : L.Formula α) :
    e.invLHom.onFormula (e.onFormula φ) = φ := by
  have hsymm : (e.onFormula.symm : L'.Formula α → L.Formula α) = e.invLHom.onFormula := by
    rw [show (e.onFormula.symm : L'.Formula α ≃ L.Formula α) = e.symm.onFormula from
      LEquiv.onFormula_symm e, LEquiv.onFormula_apply]
    rfl
  rw [← hsymm]
  exact e.onFormula.symm_apply_apply φ

lemma hasOmittingModel_map {L : FirstOrder.Language} {L' : FirstOrder.Language}
    (e : L ≃ᴸ L') (T : L.Theory) (Γ : Set (OMA.S_wp_types.PartialType L)) (κ : Cardinal.{0}) :
    OMA.S_wp_types.HasOmittingModel L T Γ κ →
    OMA.S_wp_types.HasOmittingModel L' (e.toLHom.onTheory T)
      ((fun p : OMA.S_wp_types.PartialType L => ⟨p.1, e.onFormula '' p.2⟩) '' Γ) κ := by
  rintro ⟨M, s, hcard, hT, homit⟩
  let _ : L.Structure M := s
  let s' : L'.Structure M := e.invLHom.reduct M
  let _ : L'.Structure M := s'
  have _ : e.invLHom.IsExpansionOn M := LHom.isExpansionOn_reduct e.invLHom M
  refine ⟨M, s', hcard, ?_, ?_⟩
  · rw [Theory.model_iff] at hT ⊢
    rintro ψ ⟨φ, hφ, rfl⟩
    have hinv : e.invLHom.onSentence (e.toLHom.onSentence φ) = φ := by
      change e.invLHom.onFormula (e.toLHom.onFormula φ) = φ
      rw [← LEquiv.onFormula_apply]
      exact invLHom_onFormula_onFormula e φ
    exact (e.invLHom.realize_onSentence M (e.toLHom.onSentence φ)).mp (hinv.symm ▸ hT φ hφ)
  · rintro _ ⟨p, hp, rfl⟩ v
    obtain ⟨φ, hφ, hnot⟩ := homit p hp v
    refine ⟨e.onFormula φ, ⟨φ, hφ, rfl⟩, ?_⟩
    intro hreal
    apply hnot
    have hinv : e.invLHom.onFormula (e.onFormula φ) = φ :=
      invLHom_onFormula_onFormula e φ
    exact hinv ▸ (e.invLHom.realize_onFormula (e.onFormula φ)).mpr hreal

lemma hasOmittingModel_unmap {L : FirstOrder.Language} {L' : FirstOrder.Language}
    (e : L ≃ᴸ L') (T : L.Theory) (Γ : Set (OMA.S_wp_types.PartialType L)) (κ : Cardinal.{0}) :
    OMA.S_wp_types.HasOmittingModel L' (e.toLHom.onTheory T)
      ((fun p : OMA.S_wp_types.PartialType L => ⟨p.1, e.onFormula '' p.2⟩) '' Γ) κ →
    OMA.S_wp_types.HasOmittingModel L T Γ κ := by
  rintro ⟨M, s', hcard, hT', homit'⟩
  let _ : L'.Structure M := s'
  let s : L.Structure M := e.toLHom.reduct M
  let _ : L.Structure M := s
  have _ : e.toLHom.IsExpansionOn M := LHom.isExpansionOn_reduct e.toLHom M
  refine ⟨M, s, hcard, ?_, ?_⟩
  · exact (e.toLHom.onTheory_model T).mp hT'
  · intro p hp v
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hnot⟩ := homit' ⟨p.1, e.onFormula '' p.2⟩ ⟨p, hp, rfl⟩ v
    refine ⟨φ, hφ, ?_⟩
    intro hreal
    apply hnot
    rw [LEquiv.onFormula_apply]
    exact (e.toLHom.realize_onFormula φ).mpr hreal

lemma exists_small_lEquiv (L : FirstOrder.Language) [Countable L.Symbols] :
    ∃ (L₀ : FirstOrder.Language.{0, 0}), Countable L₀.Symbols ∧ Nonempty (L ≃ᴸ L₀) := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat L.Symbols
  let fFun : ∀ n : ℕ, L.Functions n → ℕ := fun n f => g (Sum.inl ⟨n, f⟩)
  let fRel : ∀ n : ℕ, L.Relations n → ℕ := fun n r => g (Sum.inr ⟨n, r⟩)
  have hfFun : ∀ n : ℕ, Function.Injective (fFun n) := by
    intro n a b hab
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (hg hab))).2
  have hfRel : ∀ n : ℕ, Function.Injective (fRel n) := by
    intro n a b hab
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (hg hab))).2
  let L₀ : FirstOrder.Language.{0, 0} :=
    { Functions := fun n => Set.range (fFun n)
      Relations := fun n => Set.range (fRel n) }
  have hCount : Countable L₀.Symbols := by
    change Countable ((Σ l : ℕ, Set.range (fFun l)) ⊕ (Σ l : ℕ, Set.range (fRel l)))
    infer_instance
  refine ⟨L₀, hCount, ⟨{
    toLHom :=
      { onFunction := fun {n} => Equiv.ofInjective (fFun n) (hfFun n)
        onRelation := fun {n} => Equiv.ofInjective (fRel n) (hfRel n) }
    invLHom :=
      { onFunction := fun {n} => (Equiv.ofInjective (fFun n) (hfFun n)).symm
        onRelation := fun {n} => (Equiv.ofInjective (fRel n) (hfRel n)).symm }
    left_inv := by
      apply LHom.funext <;> ext n x <;> simp
    right_inv := by
      apply LHom.funext <;> ext n x <;> simp
  }⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_types.main := by
  intro h1 h2 L _ T Γ hΓ homit
  obtain ⟨L₀, hL₀, ⟨e⟩⟩ := exists_small_lEquiv L
  let T₀ : L₀.Theory := e.toLHom.onTheory T
  let Γ₀ : Set (OMA.S_wp_types.PartialType L₀) :=
    (fun p : OMA.S_wp_types.PartialType L => ⟨p.1, e.onFormula '' p.2⟩) '' Γ
  have hΓ₀ : Γ₀.Countable := hΓ.image _
  have homit₀ : OMA.S_wp_types.HasOmittingModel L₀ T₀ Γ₀ (Cardinal.aleph (Ordinal.omega 1)) :=
    hasOmittingModel_map e T Γ (Cardinal.aleph (Ordinal.omega 1)) homit
  apply hasOmittingModel_unmap e T Γ Cardinal.continuum
  by_cases hc : Cardinal.continuum.{0} ≤ Cardinal.aleph (Ordinal.omega 1)
  · exact @h1 L₀ hL₀ T₀ Γ₀ hΓ₀ (Or.inl hc) homit₀
  · by_cases hfin : ∀ p ∈ Γ₀, p.2.Finite
    · exact @h1 L₀ hL₀ T₀ Γ₀ hΓ₀ (Or.inr hfin) homit₀
    · have hlt : Cardinal.aleph (Ordinal.omega 1) < Cardinal.continuum.{0} := lt_of_not_ge hc
      have hinf : ∃ p ∈ Γ₀, p.2.Infinite := by
        obtain ⟨p, hp⟩ := Classical.not_forall.mp hfin
        obtain ⟨hpΓ, hpnfin⟩ := Classical.not_imp.mp hp
        exact ⟨p, hpΓ, hpnfin⟩
      exact @h2 hlt L₀ hL₀ T₀ Γ₀ hΓ₀ hinf homit₀

end OMA.R_wp_types_R1
