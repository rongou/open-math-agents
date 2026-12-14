import OMAStatements.S_mo_460020
import Mathlib
open Set
 theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f
  letI : TopologicalSpace (Option Y) := OMA.S_mo_460020.partialTarget Y
  constructor
  · constructor
    · intro hc
      have ho : IsOpen (Option.some '' (Set.univ : Set Y)) := by
        refine ⟨by simp, by intro h; simp at h⟩
      have he : OMA.S_mo_460020.totalize D f ⁻¹' (Option.some '' (Set.univ : Set Y)) = D := by
        ext x; by_cases h : x ∈ D <;> simp [OMA.S_mo_460020.totalize, h]
      have hd := hc.isOpen_preimage _ ho
      refine ⟨?_, ?_⟩
      · rw [he] at hd; exact hd
      · rw [continuous_def]; intro s hs
        let A : Set X := OMA.S_mo_460020.totalize D f ⁻¹' (Option.some '' s)
        have ha : IsOpen A := hc.isOpen_preimage _ (by
          refine ⟨?_, by intro h; simp at h⟩
          have e : Option.some ⁻¹' (Option.some '' s) = s := by ext y; simp
          rw [e]; exact hs)
        apply isOpen_induced_iff.mpr
        refine ⟨A, ha, ?_⟩
        ext z; rcases z with ⟨x,hx⟩
        simp [A, OMA.S_mo_460020.totalize, hx]
    · rintro ⟨hD,hf⟩
      rw [continuous_def]; intro U hU
      by_cases hu : U = univ
      · simp [hu]
      · have hn : none ∉ U := fun h => hu (hU.2 h)
        have hp : IsOpen (f ⁻¹' (Option.some ⁻¹' U)) :=
          (continuous_def.mp hf) _ hU.1
        obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp hp
        have ho := hD.inter hV
        have he : OMA.S_mo_460020.totalize D f ⁻¹' U = D ∩ V := by
          ext x; by_cases hx : x ∈ D
          · have hv := congrArg (fun q => (⟨x,hx⟩ : D) ∈ q) hVe
            simp [OMA.S_mo_460020.totalize, hx, hn] at hv ⊢
            simpa using hv.symm
          · simp [OMA.S_mo_460020.totalize, hx, hn]
        rw [he]; exact ho
  · intro K hK U hU
    by_cases hu : U = univ
    · simp [hu]
    · have hn : none ∉ U := fun h => hu (hU.2 h)
      constructor
      · intro hi
        right; intro x hx
        by_cases hd : x ∈ D
        · exact ⟨hd, by simpa [OMA.S_mo_460020.totalize, hd] using hi ⟨x, hx, rfl⟩⟩
        · exfalso
          have := hi ⟨x, hx, rfl⟩
          simp [OMA.S_mo_460020.totalize, hd, hn] at this
      · intro hr z hz
        rcases hr with hr | hr
        · exact (hu hr).elim
        · rcases hz with ⟨x, hx, hxz⟩
          rw [← hxz]
          obtain ⟨hd,hm⟩ := hr x hx
          simpa [OMA.S_mo_460020.totalize, hd] using hm
