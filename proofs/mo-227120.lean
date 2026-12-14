import OMAStatements.S_mo_227120

/-! Singleton rectangles give a feasible partition. Conversely, coverage forces the
two axes of every nonempty rectangle in a feasible family into the observed axes. -/

namespace RectangleCover
open OMA.S_mo_227120

private theorem rectangle_mem {A B : Type*} [DecidableEq A] [DecidableEq B]
    {P : Finset (A × B)} {a : Finset A} {b : Finset B}
    (hne : (a ×ˢ b).Nonempty) (hsub : a ×ˢ b ⊆ P) : a ×ˢ b ∈ rectangles P := by
  obtain ⟨⟨x,y⟩, hxy⟩ := hne
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨?_,?_⟩, rfl⟩,
    ⟨(x,y),hxy⟩, hsub⟩
  · apply Finset.mem_powerset.mpr
    exact fun i hi => Finset.mem_image.mpr ⟨(i,y), hsub (Finset.mem_product.mpr ⟨hi,hy⟩), rfl⟩
  · apply Finset.mem_powerset.mpr
    exact fun j hj => Finset.mem_image.mpr ⟨(x,j), hsub (Finset.mem_product.mpr ⟨hx,hj⟩), rfl⟩

end RectangleCover

open OMA.S_mo_227120 RectangleCover in
theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  intro A B _ _ P part
  let F : Finset (Finset (A × B)) := P.image fun t => {t}
  have hsub : F ⊆ rectangles P := by
    intro r hr
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hr
    have hprod : ({x} : Finset A) ×ˢ ({y} : Finset B) = {(x,y)} := by simp
    rw [← hprod]
    apply rectangle_mem
    · simp [hprod]
    · simpa [hprod] using hxy
  have hcov : feasible P part F := by
    constructor
    · ext v
      simp [F]
      exact ⟨fun ⟨a,b,h,e⟩ => e ▸ h, fun h => ⟨v.1,v.2,h,rfl⟩⟩
    · intro _ r hr s hs h
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
      simpa using h
  have hsize {G : Finset (Finset (A × B))} (h1 : G ⊆ rectangles P)
      (h2 : feasible P part G) : G.card ∈ sizes P part :=
    Finset.mem_image.mpr ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1,h2⟩, rfl⟩
  have hn : (sizes P part).Nonempty := ⟨_, hsize hsub hcov⟩
  rw [minimum, dif_pos hn]
  constructor
  · obtain ⟨G,hG,he⟩ := Finset.mem_image.mp ((sizes P part).min'_mem hn)
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hG
    exact ⟨G, Finset.mem_powerset.mp h1, h2, he⟩
  · intro G hG hf
    apply Finset.min'_le
    apply hsize _ hf
    intro r hr
    obtain ⟨hne,a,b,rfl⟩ := hG r hr
    apply rectangle_mem hne
    intro v hv
    rw [← hf.1]
    exact Finset.mem_biUnion.mpr ⟨_, hr,hv⟩
