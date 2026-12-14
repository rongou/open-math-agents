import OMAStatements.S_mo_43909

open OMA.S_mo_43909 CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_43909.main := by
  intro C _ X Y f
  constructor
  · intro hf
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst)
      (fun s => by simp)
      (fun s => by simp [← cancel_mono f, s.condition])
      (fun s m hm _ => by simpa using hm)⟩⟩
  · intro hpb
    refine ⟨fun {Z} g h hgh => ?_⟩
    have h1 : hpb.lift g h hgh ≫ 𝟙 X = g := hpb.lift_fst g h hgh
    have h2 : hpb.lift g h hgh ≫ 𝟙 X = h := hpb.lift_snd g h hgh
    simp only [Category.comp_id] at h1 h2
    exact h1.symm.trans h2
