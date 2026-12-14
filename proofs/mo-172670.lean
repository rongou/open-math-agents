import OMAStatements.S_mo_172670

/-!
Proof for MathOverflow 172670. The ideals of a Boolean algebra form a frame, and the algebra is
isomorphic to the complemented ideals.

* Frame law: for the hard inclusion, `sSup S` lies below the ideal of all `x` with `x ⊓ i` in the
  target join for every `i ∈ I`. This is an ideal by distributivity, and it contains every member
  of `S`. Meeting with `I` then gives the inclusion.
* The principal ideal of `b` is complemented, with complement the principal ideal of `bᶜ`.
  Conversely, if `I` has a complement `J`, write `⊤ ≤ i ⊔ j` with `i ∈ I` and `j ∈ J`. Then every
  `x ∈ I` has `x ⊓ j = ⊥`, so `x = x ⊓ i ≤ i`, and `I` is principal. So `b ↦ principal b` is a
  surjective order embedding onto the complemented ideals.
-/

namespace OMA.Helpers
open Order

variable {B : Type*} [BooleanAlgebra B]

/-- The ideal of all `x` with `x ⊓ i ∈ T` for every `i ∈ I`. -/
def mo172670Imp (I T : Ideal B) : Ideal B where
  carrier := {x | ∀ i ∈ I, x ⊓ i ∈ T}
  lower' := by
    intro x y hyx hx i hi
    exact T.lower (inf_le_inf_right i hyx) (hx i hi)
  nonempty' := ⟨⊥, fun i _ => by simpa using T.bot_mem⟩
  directed' := by
    intro x hx y hy
    refine ⟨x ⊔ y, fun i hi => ?_, le_sup_left, le_sup_right⟩
    rw [inf_sup_right]
    exact T.sup_mem (hx i hi) (hy i hi)

theorem mo172670_frame (I : Ideal B) (S : Set (Ideal B)) :
    I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J := by
  apply le_antisymm
  · set T := ⨆ J ∈ S, I ⊓ J
    have hS : sSup S ≤ mo172670Imp I T := by
      refine sSup_le fun J hJ x hx i hi => ?_
      have h1 : x ⊓ i ∈ I ⊓ J :=
        show x ⊓ i ∈ I ∧ x ⊓ i ∈ J from ⟨I.lower inf_le_right hi, J.lower inf_le_left hx⟩
      exact (le_iSup₂ (f := fun J (_ : J ∈ S) => I ⊓ J) J hJ) h1
    intro x hx
    obtain ⟨hxI, hxS⟩ := (show x ∈ I ∧ x ∈ sSup S from hx)
    have := hS hxS x hxI
    simp at this
    exact this
  · exact iSup₂_le fun J hJ => inf_le_inf_left I (le_sSup hJ)

theorem mo172670_principal_compl (b : B) :
    IsCompl (Ideal.principal b) (Ideal.principal bᶜ) := by
  constructor
  · rw [disjoint_iff]
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨h1, h2⟩ := (show x ∈ Ideal.principal b ∧ x ∈ Ideal.principal bᶜ from hx)
    rw [Ideal.mem_principal] at h1 h2
    rw [← Ideal.principal_bot, Ideal.mem_principal]
    have := le_inf h1 h2
    simpa using this
  · rw [codisjoint_iff, ← Ideal.top_mem_iff_eq_top, Ideal.mem_sup]
    exact ⟨b, Ideal.mem_principal_self, bᶜ, Ideal.mem_principal_self, by simp⟩

theorem mo172670_eq_principal (I J : Ideal B) (h : IsCompl I J) :
    ∃ i : B, I = Ideal.principal i := by
  have htop : (⊤ : B) ∈ I ⊔ J := by
    rw [h.codisjoint.eq_top]
    exact Ideal.top_mem_iff_eq_top.mpr rfl
  obtain ⟨i, hi, j, hj, hle⟩ := Ideal.mem_sup.mp htop
  refine ⟨i, ?_⟩
  ext x
  simp only [SetLike.mem_coe]
  constructor
  · intro hx
    rw [Ideal.mem_principal]
    have hxj : x ⊓ j ∈ I ⊓ J :=
      show x ⊓ j ∈ I ∧ x ⊓ j ∈ J from ⟨I.lower inf_le_left hx, J.lower inf_le_right hj⟩
    rw [h.disjoint.eq_bot, ← Ideal.principal_bot, Ideal.mem_principal] at hxj
    have hx1 : x = x ⊓ i ⊔ x ⊓ j := by
      rw [← inf_sup_left, top_le_iff.mp hle, inf_top_eq]
    rw [hx1, le_bot_iff.mp hxj, sup_bot_eq]
    exact inf_le_right
  · intro hx
    rw [Ideal.mem_principal] at hx
    exact I.lower hx hi

noncomputable def mo172670_embed : B ↪o {I : Ideal B // ∃ J : Ideal B, IsCompl I J} where
  toFun b := ⟨Ideal.principal b, Ideal.principal bᶜ, mo172670_principal_compl b⟩
  inj' := by
    intro a b h
    have h' : Ideal.principal a = Ideal.principal b := congrArg Subtype.val h
    apply le_antisymm
    · rw [← Ideal.mem_principal, ← h']; exact Ideal.mem_principal_self
    · rw [← Ideal.mem_principal, h']; exact Ideal.mem_principal_self
  map_rel_iff' := by
    intro a b
    change Ideal.principal a ≤ Ideal.principal b ↔ a ≤ b
    rw [Ideal.principal_le_iff, Ideal.mem_principal]

theorem mo172670_surj : Function.Surjective (mo172670_embed (B := B)) := by
  rintro ⟨I, J, h⟩
  obtain ⟨i, rfl⟩ := mo172670_eq_principal I J h
  exact ⟨i, rfl⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_172670.main :=
  fun _ _ => ⟨OMA.Helpers.mo172670_frame,
    ⟨OrderIso.ofSurjective OMA.Helpers.mo172670_embed OMA.Helpers.mo172670_surj⟩⟩
