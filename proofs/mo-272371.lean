import OMAStatements.S_mo_272371

open OMA.S_mo_272371
open Set

theorem OMA.solution : type_of% @OMA.S_mo_272371.main := by
  intro X _ _ _ C hC hne
  classical
  let U := {x : X // x ∉ C}
  let f (x : X) : OnePoint U :=
    if hx : x ∈ C then OnePoint.infty else OnePoint.some ⟨x, hx⟩
  have hpre (s : Set (OnePoint U)) (hs : OnePoint.infty ∉ s) :
      f ⁻¹' s = Subtype.val '' (OnePoint.some ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      change f x ∈ s at hx
      by_cases h : x ∈ C
      · exact (hs (by simpa [f, h] using hx)).elim
      · exact ⟨⟨x, h⟩, by simpa [f, h] using hx, rfl⟩
    · rintro ⟨⟨x, hx⟩, hxs, rfl⟩
      change OnePoint.some (⟨x, hx⟩ : U) ∈ s at hxs
      simpa [Set.mem_preimage, f, hx] using hxs
  have hcf : Continuous f := by
    constructor
    intro s hs
    by_cases h : OnePoint.infty ∈ s
    · have hk := (OnePoint.isOpen_iff_of_mem h).1 hs
      have he := hpre sᶜ (show OnePoint.infty ∉ sᶜ from not_not_intro h)
      rw [← isClosed_compl_iff, ← preimage_compl, he]
      exact ((show IsCompact (OnePoint.some ⁻¹' sᶜ) by
        rw [preimage_compl]
        exact hk.2).image continuous_subtype_val).isClosed
    · rw [hpre s h]
      exact hC.isOpen_compl.isOpenMap_subtype_val _ ((OnePoint.isOpen_iff_of_notMem h).1 hs)
  have hf (x y : X) : (collapseSetoid C).r x y ↔ f x = f y := by
    change (x = y ∨ (x ∈ C ∧ y ∈ C)) ↔ _
    constructor
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · simp [f, hx, hy]
    · intro he
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · exact Or.inr ⟨hx, hy⟩
      · exact (OnePoint.infty_ne_coe (⟨y, hy⟩ : U) (by simpa [f, hx, hy] using he)).elim
      · exact (OnePoint.coe_ne_infty (⟨x, hx⟩ : U) (by simpa [f, hx, hy] using he)).elim
      · have he' : (⟨x, hx⟩ : U) = ⟨y, hy⟩ := OnePoint.some_eq_iff _ _ |>.mp
          (by simpa only [f, dif_neg hx, dif_neg hy] using he)
        exact Or.inl (congrArg Subtype.val he')
  let g : Quotient (collapseSetoid C) → OnePoint U :=
    Quotient.lift f (fun x y h => (hf x y).mp h)
  have hcg : Continuous g := hcf.quotient_lift _
  have hbg : Function.Bijective g := by
    constructor
    · intro q r
      refine Quotient.inductionOn₂ q r ?_
      intro x y h
      exact Quotient.sound ((hf x y).mpr h)
    · intro z
      induction z using OnePoint.rec with
      | infty =>
        obtain ⟨x, hx⟩ := hne
        exact ⟨Quotient.mk _ x, by change f x = _; simp [f, hx]⟩
      | coe x =>
        exact ⟨Quotient.mk _ x.val, by change f x.val = _; simp [f, x.property]⟩
  letI : LocallyCompactSpace U := hC.isOpen_compl.locallyCompactSpace
  let e := Equiv.ofBijective g hbg
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := e) hcg).symm⟩
