import OMAStatements.S_mo_472025
open scoped ContDiff Manifold Topology
open OMA.S_mo_472025

theorem OMA.solution : type_of% @OMA.S_mo_472025.main := by
  constructor
  · intro B
    exact ⟨⟨B, id, contMDiff_id, fun _ _ h => h, fun b => ⟨Set.univ, isOpen_univ, True.intro, id, contMDiff_id.contMDiffOn, fun _ _ => rfl⟩⟩⟩
  have hd (B : Mfd) (P : PointBundle B) : ∃ d : Diffeomorph 𝓘(ℝ,P.E.V) 𝓘(ℝ,B.V) P.E.X B.X ∞, ⇑d = P.p := by
    have sur : Function.Surjective P.p := by
      intro b
      obtain ⟨U, _, hb, s, _, h⟩ := P.localSec b
      exact ⟨s b, h b hb⟩
    let e := Equiv.ofBijective P.p ⟨P.inj, sur⟩
    refine ⟨{ toEquiv := e, contMDiff_toFun := P.sm, contMDiff_invFun := ?_ }, rfl⟩
    intro b
    obtain ⟨U, hU, hb, s, hs, h⟩ := P.localSec b
    apply (hs.contMDiffAt (hU.mem_nhds hb)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hb] with x hx
    exact P.inj ((e.apply_symm_apply x).trans (h x hx).symm)
  refine ⟨hd, ?_⟩
  intro A B P Q f hf
  obtain ⟨d, hdq⟩ := hd B Q
  refine ⟨d.symm ∘ f ∘ P.p, ⟨d.symm.contMDiff.comp (hf.comp P.sm), ?_⟩, ?_⟩
  · funext x
    exact hdq ▸ d.apply_symm_apply _
  · intro g hg
    exact funext fun x => Q.inj ((congrFun hg.2 x).trans (hdq ▸ (d.apply_symm_apply _).symm))

