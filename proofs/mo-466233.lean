import OMAStatements.S_mo_466233

open Set Topology
open OMA.S_mo_466233

theorem OMA.solution : type_of% @OMA.S_mo_466233.main := by
  intro V ι _ _ _ _ _ _ W X hW hX e
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let s : Set X := {x | (x : V) ∈ W}
  have hs : IsClosed s := hW.preimage continuous_subtype_val
  let f : C(s, W) :=
    ⟨fun x => ⟨(x.1 : V), x.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let k : C(s, ι → ℝ) := (e : C(W, ι → ℝ)).comp f
  obtain ⟨g, hg⟩ := k.exists_restrict_eq hs
  refine ⟨(e.symm : C((ι → ℝ), W)).comp g, ?_⟩
  intro x hx
  have heq := congrArg (fun h : C(s, ι → ℝ) => h ⟨x, hx⟩) hg
  change g x = e ⟨x, hx⟩ at heq
  change e.symm (g x) = ⟨x, hx⟩
  rw [heq, e.symm_apply_apply]
