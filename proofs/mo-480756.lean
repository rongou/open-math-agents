import OMAStatements.S_mo_480756

open OMA.S_mo_480756

open CategoryTheory Limits

namespace OMA.P_mo_480756

theorem part1 (C : Type u) [Category.{v} C] (A B D E : C)
    (p : A ⟶ B) (q : A ⟶ D) (f : B ⟶ E) (g : D ⟶ E) (w : CommSq p q f g) :
    IsPullback p q f g ↔ ∀ (T : C) (b : T ⟶ D), Function.Bijective (fiberMap w b) := by
  constructor
  · intro h T b
    constructor
    · intro a a' e
      apply Subtype.ext
      apply h.hom_ext
      · exact congrArg Subtype.val e
      · rw [a.property, a'.property]
    · intro x
      exact ⟨⟨h.lift x.1 b x.2, h.lift_snd _ _ _⟩, Subtype.ext (h.lift_fst _ _ _)⟩
  · intro H
    have key : ∀ s : PullbackCone f g,
        ∃ a : {a : s.pt ⟶ A // a ≫ q = s.snd}, fiberMap w s.snd a = ⟨s.fst, s.condition⟩ :=
      fun s => (H s.pt s.snd).2 ⟨s.fst, s.condition⟩
    refine IsPullback.of_isLimit' w
      (PullbackCone.IsLimit.mk w.w (fun s => (key s).choose.1) ?_ ?_ ?_)
    · intro s
      exact congrArg Subtype.val (key s).choose_spec
    · intro s
      exact (key s).choose.property
    · intro s m h1 h2
      have := (H s.pt s.snd).1 (a₁ := ⟨m, h2⟩) (a₂ := (key s).choose)
        (by rw [(key s).choose_spec]; exact Subtype.ext h1)
      exact congrArg Subtype.val this

end OMA.P_mo_480756

theorem OMA.solution : type_of% @OMA.S_mo_480756.main := by
  refine ⟨fun C _ A B D E p q f g w => OMA.P_mo_480756.part1 C A B D E p q f g w, ?_⟩
  refine ⟨⟨rfl⟩, ?_, ?_⟩
  · intro b
    constructor
    · intro a a' e
      apply Subtype.ext
      ext x
      have h1 := congrArg (fun m => (ConcreteCategory.hom m) x) a.property
      have h2 := congrArg (fun m => (ConcreteCategory.hom m) x) a'.property
      exact h1.trans h2.symm
    · intro x
      refine ⟨⟨@TopCat.ofHom _ Bool _ ⊥ ⟨fun t => b t, continuous_bot⟩, ?_⟩, ?_⟩
      · rfl
      · apply Subtype.ext
        have := x.property
        simp only [Category.comp_id] at this
        rw [this]
        rfl
  · intro h
    have hb := ((OMA.P_mo_480756.part1 _ _ _ _ _ _ _ _ _ h.toCommSq).1 h indiscreteBool
      (𝟙 _)).2 ⟨𝟙 _, rfl⟩
    obtain ⟨⟨a, ha⟩, -⟩ := hb
    have hid : ∀ t, (ConcreteCategory.hom a) t = t := fun t =>
      congrArg (fun m => (ConcreteCategory.hom m) t) ha
    have hopen0 := (ConcreteCategory.hom a).continuous.isOpen_preimage {true}
      (@isOpen_discrete Bool ⊥ ⟨rfl⟩ {true})
    have hset : (ConcreteCategory.hom a) ⁻¹' {true} = ({true} : Set Bool) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hid]
      rfl
    rw [hset] at hopen0
    have hopen : @IsOpen Bool ⊤ ({true} : Set Bool) := hopen0
    rcases (TopologicalSpace.isOpen_top_iff _).1 hopen with h0 | h0
    · have : true ∈ ({true} : Set Bool) := rfl
      rw [h0] at this
      exact this
    · have : false ∈ (Set.univ : Set Bool) := trivial
      rw [← h0] at this
      exact Bool.false_ne_true this
