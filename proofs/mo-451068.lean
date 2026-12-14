import OMAStatements.S_mo_451068

open CategoryTheory
open OMA.S_mo_451068

theorem OMA.solution : type_of% @OMA.S_mo_451068.main := by
  classical
  intro C _ F h
  constructor
  · intro s
    letI (X : s) : FiniteDimensional ℂ (F.obj X) := h X
    unfold image
    infer_instance
  · let p : natural F →ₐ[ℂ] limit F :=
      { toFun := fun a => ⟨fun s => ⟨evaluate F s a.val, ⟨a.val, a.property, rfl⟩⟩,
          by
            intro s t hst X
            rfl⟩
        map_zero' := by
          apply Subtype.ext
          funext s
          apply Subtype.ext
          rfl
        map_one' := by
          apply Subtype.ext
          funext s
          apply Subtype.ext
          rfl
        map_add' := by
          intro a b
          apply Subtype.ext
          funext s
          apply Subtype.ext
          rfl
        map_mul' := by
          intro a b
          apply Subtype.ext
          funext s
          apply Subtype.ext
          rfl
        commutes' := by
          intro r
          apply Subtype.ext
          funext s
          apply Subtype.ext
          rfl }
    have hp (a : natural F) (s : Finset C) (X : s) :
        ((p a).val s).val X = a.val X := rfl
    have hinj : Function.Injective p := by
      intro a b hab
      apply Subtype.ext
      funext X
      exact (hp a {X} ⟨X, Finset.mem_singleton_self X⟩).symm.trans
        ((congrArg (fun z : limit F => (z.val {X}).val ⟨X, Finset.mem_singleton_self X⟩) hab).trans
          (hp b {X} ⟨X, Finset.mem_singleton_self X⟩))
    have hsurj : Function.Surjective p := by
      intro b
      let a : Components F := fun X => (b.val {X}).val ⟨X, Finset.mem_singleton_self X⟩
      have hc (s : Finset C) (X : s) : (b.val s).val X = a X := by
        have hs : ({X.val} : Finset C) ⊆ s := Finset.singleton_subset_iff.mpr X.property
        exact b.property s {X.val} hs ⟨X.val, Finset.mem_singleton_self X.val⟩
      have ha : a ∈ natural F := by
        intro X Y f x
        let s : Finset C := {X, Y}
        have hx : X ∈ s := by simp [s]
        have hy : Y ∈ s := by simp [s]
        obtain ⟨c, hcn, he⟩ := (b.val s).property
        have he' (Z : s) : c Z = a Z := by
          have hz := congrFun he Z
          exact hz.trans (hc s Z)
        have hx' := he' ⟨X, hx⟩
        have hy' := he' ⟨Y, hy⟩
        change c X = a X at hx'
        change c Y = a Y at hy'
        rw [← hx', ← hy']
        exact hcn f x
      refine ⟨⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      funext s
      apply Subtype.ext
      funext X
      exact (hc s X).symm
    exact ⟨AlgEquiv.ofBijective p ⟨hinj, hsurj⟩, hp⟩
