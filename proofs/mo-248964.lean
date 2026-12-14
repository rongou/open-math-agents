import OMAStatements.S_mo_248964
import Mathlib

/-!
The residual is killed by every homomorphism to a finite group. Each separating finite quotient descends through it.
-/

open OMA.S_mo_248964 in
theorem OMA.solution : type_of% @OMA.S_mo_248964.main := by
  intro G _
  have small {H F : Type} [Group H] [Group F] [Finite F] (f : H →* F) :
      Finite (H ⧸ f.ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective
  have lower (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] : finiteResidual G ≤ N :=
    iInf_le_of_le N (iInf_le_of_le ‹N.Normal› (iInf_le _ ‹Finite (G ⧸ N)›))
  have stable (φ : MulAut G) {x : G} (hx : x ∈ finiteResidual G) :
      φ x ∈ finiteResidual G := by
    simp only [finiteResidual, Subgroup.mem_iInf]
    intro N hn hf
    let f := (QuotientGroup.mk' N).comp φ.toMonoidHom
    have : Finite (G ⧸ f.ker) := small f
    exact (QuotientGroup.eq_one_iff _).mp (lower f.ker hx)
  have hn : (finiteResidual G).Normal :=
    Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h =>
      Subgroup.normal_iInf_normal fun _ => h
  refine ⟨?_, hn, ?_⟩
  · intro φ
    ext x
    change φ x ∈ finiteResidual G ↔ x ∈ finiteResidual G
    exact ⟨fun hx => by simpa using stable φ.symm hx, stable φ⟩
  · intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (finiteResidual G) x
    by_contra h
    apply hx
    apply (QuotientGroup.eq_one_iff g).mpr
    simp only [finiteResidual, Subgroup.mem_iInf]
    intro N hN hf
    let f := QuotientGroup.lift (finiteResidual G) (QuotientGroup.mk' N)
      (by rw [QuotientGroup.ker_mk']; exact lower N)
    by_contra hg
    exact h ⟨f.ker, inferInstance, small f, fun hk => hg ((QuotientGroup.eq_one_iff g).mp hk)⟩
