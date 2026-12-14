import OMAStatements.S_mo_514910
import Mathlib
open MeasureTheory Filter OMA.S_mo_514910

theorem OMA.solution : type_of% @OMA.S_mo_514910.main := by
  intro X H _ _ _ μ N hN V W hVW G _ A B hAB E F _ _ _ _ _ _ i j hi hj ρ σ hρ hσ
  classical
  have hn : ∀ᵐ x ∂μ, x ∉ N := ae_iff.mpr (by simpa using hN)
  have hr : Set.range i = Set.range j := by
    rw [hi, hj]
    ext f
    change (∀ᵐ x ∂μ, f x ∈ V x) ↔ ∀ᵐ x ∂μ, f x ∈ W x
    apply eventually_congr
    filter_upwards [hn] with x hx
    rw [hVW x hx]
  have ex (e : E) : ∃ f, j f = i e := by
    change i e ∈ Set.range j
    rw [← hr]
    exact ⟨e,rfl⟩
  choose u hu using ex
  let L : E →ₗᵢ[ℂ] F := {
    toFun := u
    map_add' := by intro a b; apply j.injective; simp [hu]
    map_smul' := by intro c a; apply j.injective; simp [hu]
    norm_map' := by
      intro a
      change ‖u a‖ = ‖a‖
      rw [← j.norm_map, hu, i.norm_map] }
  have hs : Function.Surjective L := by
    intro f
    have hh : j f ∈ Set.range i := by rw [hr]; exact ⟨f,rfl⟩
    obtain ⟨e,he⟩ := hh
    exact ⟨e,j.injective ((hu e).trans he)⟩
  let U := LinearIsometryEquiv.ofSurjective L hs
  refine ⟨U,hu,?_⟩
  intro g e
  apply j.injective
  change j (u (ρ g e)) = j (σ g (u e))
  rw [hu]
  apply Lp.ext
  have hv : ∀ᵐ x ∂μ, i e x ∈ V x := by change i e ∈ sections μ V; rw [← hi]; exact ⟨e,rfl⟩
  have hb := hσ g (u e)
  rw [hu] at hb
  filter_upwards [hn,hv,hρ g e,hb] with x hx hmem ha hb'
  exact ha.trans ((hAB g x hx _ hmem).trans hb'.symm)
