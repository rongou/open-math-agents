import OMAStatements.S_mo_248550
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_248550.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C _ _
    constructor
    · intro h
      refine ⟨Shrink (Skeleton C),
        fun i => (fromSkeleton C).obj ((equivShrink (Skeleton C)).symm i),
        fun Y => ⟨equivShrink (Skeleton C) (toSkeleton Y), ?_⟩⟩
      beta_reduce
      rw [Equiv.symm_apply_apply]
      exact ⟨fromSkeletonToSkeletonIso Y⟩
    · rintro ⟨ι, X, h⟩
      refine small_of_surjective (f := fun i => toSkeleton (X i)) ?_
      intro s
      obtain ⟨i, ⟨e⟩⟩ := h ((fromSkeleton C).obj s)
      exact ⟨i, toSkeleton_eq_iff.2 ⟨e⟩⟩
  · intro C _
    constructor
    · intro h
      exact ⟨small_of_surjective (f := toSkeleton)
        (fun s => ⟨(fromSkeleton C).obj s, toSkeleton_fromSkeleton_obj s⟩),
        fun Y => inferInstance⟩
    · rintro ⟨h1, h2⟩
      have : ∀ s : Skeleton C, Small.{_} {X : C // Nonempty (X ≅ (fromSkeleton C).obj s)} :=
        fun s => h2 _
      refine small_of_surjective
        (α := Σ s : Skeleton C, {X : C // Nonempty (X ≅ (fromSkeleton C).obj s)})
        (f := fun p => p.2.1) ?_
      intro X
      exact ⟨⟨toSkeleton X, X, ⟨(fromSkeletonToSkeletonIso X).symm⟩⟩, rfl⟩
  · infer_instance
  · have : ∀ {X Y Z : Ordinal} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := by
      intro X Y Z f g
      exact HasLimit.mk ⟨_, PullbackCone.IsLimit.mk (fst := homOfLE (inf_le_left : X ⊓ Y ≤ X))
        (snd := homOfLE inf_le_right) (Subsingleton.elim _ _)
        (fun s => homOfLE (le_inf (leOfHom s.fst) (leOfHom s.snd)))
        (fun s => Subsingleton.elim _ _) (fun s => Subsingleton.elim _ _)
        (fun s m _ _ => Subsingleton.elim _ _)⟩
    exact hasPullbacks_of_hasLimit_cospan _
  · intro h
    refine not_small_ordinal ?_
    exact small_of_injective (f := toSkeleton)
      (fun a b hab => (toSkeleton_eq_toSkeleton_iff.1 hab).some.to_eq)
