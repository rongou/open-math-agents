import OMAStatements.S_mo_252219

open OMA.S_mo_252219
open Set
open scoped Manifold ContDiff

namespace OMA.P_mo_252219

universe u v

abbrev V := Coord 1
abbrev M := ULift.{u} V
abbrev G := ULift.{v} (Multiplicative V)

def eM : M ≃ₜ V := Homeomorph.ulift
def eG : G ≃ₜ V := Homeomorph.ulift

noncomputable instance : ChartedSpace V M := eM.isOpenEmbedding.singletonChartedSpace
noncomputable instance : ChartedSpace V G := eG.isOpenEmbedding.singletonChartedSpace
instance : SecondCountableTopology M := eM.secondCountableTopology
instance : SecondCountableTopology G := eG.secondCountableTopology
instance : T2Space G := eG.symm.t2Space
instance : IsManifold 𝓘(ℝ, V) ∞ M := eM.isOpenEmbedding.isManifold_singleton

lemma eG_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (eG : G → V) :=
  contMDiff_isOpenEmbedding eG.isOpenEmbedding

instance : LieGroup 𝓘(ℝ, V) ∞ G where
  toContMDiffMul :=
    { toIsManifold := eG.isOpenEmbedding.isManifold_singleton
      contMDiff_mul := by
        apply ContMDiff.of_comp_isOpenEmbedding eG.isOpenEmbedding
        change ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
          (fun x : G × G => eG x.1 + eG x.2)
        exact (eG_smooth.comp contMDiff_fst).add (eG_smooth.comp contMDiff_snd) }
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding eG.isOpenEmbedding
    change ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun x : G => -eG x)
    exact eG_smooth.neg

def P : BundleCocycle (M := M.{u}) (G := G.{v}) 𝓘(ℝ, V) 𝓘(ℝ, V) where
  Index := ULift.{u} Unit
  U := fun _ => univ
  isOpen_U := fun _ => isOpen_univ
  covers := fun _ => ⟨⟨()⟩, mem_univ _⟩
  transition := fun _ _ =>
    { val := fun _ => 1
      smooth := contMDiff_const.contMDiffOn
      off_domain := by simp }
  identity := by intros; rfl
  cocycle := by intros; exact one_mul _

lemma hf : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ (Prod.fst : M × ℝ → M) :=
  contMDiff_fst

def w : V := PiLp.single 2 (0 : Fin 1) (1 : ℝ)

lemma w_ne : w ≠ 0 := by
  intro h
  have h' := congrArg (fun v : V => v 0) h
  simpa [w, PiLp.single_apply] using h'

noncomputable def a : BundleIso (P.{u,v}.pullback hf) (P.{u,v}.pullback hf) where
  change := fun _ _ =>
    { val := fun x => eG.symm (x.2 • w)
      smooth := by
        apply ContMDiff.contMDiffOn
        apply ContMDiff.of_comp_isOpenEmbedding eG.isOpenEmbedding
        have h : ContDiff ℝ ∞ (fun t : ℝ => t • w) := contDiff_id.smul contDiff_const
        simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using
          h.contMDiff.comp (contMDiff_snd : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (Prod.snd : M.{u} × ℝ → ℝ))
      off_domain := by simp [BundleCocycle.pullback, P] }
  compatible := by
    intros
    change _ = (1 : G) * _ * 1
    simp

end OMA.P_mo_252219

open OMA.P_mo_252219

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252219.main) := by
  intro h
  have he := h 1 1 M G
  have hs := he.1 P P |>.2
  obtain ⟨b, hb⟩ := hs a
  have h0 := congrArg (fun c : BundleIso (P.pullback hf) (P.pullback hf) =>
    (c.change ⟨()⟩ ⟨()⟩).val (⟨0⟩, 0)) hb
  have h1 := congrArg (fun c : BundleIso (P.pullback hf) (P.pullback hf) =>
    (c.change ⟨()⟩ ⟨()⟩).val (⟨0⟩, 1)) hb
  change (b.change ⟨()⟩ ⟨()⟩).val ⟨0⟩ = eG.symm ((0 : ℝ) • w) at h0
  change (b.change ⟨()⟩ ⟨()⟩).val ⟨0⟩ = eG.symm ((1 : ℝ) • w) at h1
  have hh := eG.symm.injective (h0.symm.trans h1)
  exact w_ne (by simpa using hh.symm)
