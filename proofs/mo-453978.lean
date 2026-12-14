import OMAStatements.S_mo_453978
import Mathlib
open OMA.S_mo_453978 Filter
theorem conv {G : Type*} [Group G] {F : Filter G} {hn : F.NeBot} {hc : CauchyRes F} {g : G} (e : canon g = limits F hn hc) : ConvergesRes F g :=
  fun N => (hc N).choose_spec.mono fun _ hk => hk.trans (congrArg (·.val N) e).symm
theorem OMA.solution : type_of% @OMA.S_mo_453978.main := fun {G} _ => by
  classical
  refine ⟨⟨fun ⟨hi, hs⟩ => ⟨fun g hg => by_contra fun hh => hg (hi (Subtype.ext (funext fun N => ?_))), fun F hn hc => let ⟨g, e⟩ := hs (limits F hn hc); ⟨g, conv e⟩⟩, fun ⟨hr, hc⟩ => ⟨fun a b e => by_contra fun h => ?_, fun x => ?_⟩⟩, fun F hn hc h ⟨g, e⟩ => h ⟨g, conv e⟩⟩
  · push Not at hh; exact (QuotientGroup.eq_one_iff g).2 (hh N) |>.trans (map_one (residue N)).symm
  · obtain ⟨N, hn⟩ := hr (a⁻¹ * b) fun he => h (inv_mul_eq_one.1 he)
    exact hn (QuotientGroup.eq.1 (congrArg (·.val N) e))
  have hf N := (QuotientGroup.mk_surjective (x.val N)).choose_spec
  let f N := (QuotientGroup.mk_surjective (x.val N)).choose
  have : Nonempty (Idx G) := ⟨⟨⊤, inferInstance, inferInstance⟩⟩
  have ev N : ∀ᶠ k in map f atBot, residue N k = x.val N := (eventually_le_atBot N).mono fun M hM => x.2 M N hM _ (hf M)
  obtain ⟨g, hg⟩ := hc _ (atBot_neBot.map f) fun N => ⟨_, ev N⟩
  exact ⟨g, Subtype.ext (funext fun N => let ⟨k, hk, hk'⟩ := ((hg N).and (ev N)).exists; hk.symm.trans hk')⟩
