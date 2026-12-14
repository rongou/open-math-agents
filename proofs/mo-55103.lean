import OMAStatements.S_mo_55103
import Mathlib
open OMA.S_mo_55103

theorem OMA.solution : type_of% @OMA.S_mo_55103.main := by
  intro G _ _ hG H hr
  obtain ⟨r, hr⟩ := hr
  intro V _ _ _ _ ρ irr
  let σ : Representation ℂ G V := ρ.comp r
  have hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, σ g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hw
    apply irr W
    intro h v hv
    have hh := hw (h : G) v hv
    change ρ (r (h : G)) v ∈ W at hh
    rwa [hr] at hh
  obtain ⟨ι, f, b, perm, trans⟩ := hG V σ hirr
  refine ⟨ι, f, b, ?_, ?_⟩
  · intro h i
    obtain ⟨j,c,hc⟩ := perm (h : G) i
    refine ⟨j,c,?_⟩
    change ρ (r (h : G)) (b i) = _ at hc
    rwa [hr] at hc
  · intro i j
    obtain ⟨g,c,hc⟩ := trans i j
    exact ⟨r g,c,hc⟩
