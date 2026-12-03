import OMAStatements.S_mo_425071

open Set OMA.S_mo_425071

namespace OMA.X_mo_425071

universe u

lemma enlarge {A B : Type u} (R : Set B) (h₁ : Cardinal.mk R ≤ Cardinal.mk A)
    (h₂ : Cardinal.mk A ≤ Cardinal.mk B) :
    ∃ C : Set B, R ⊆ C ∧ Cardinal.mk C = Cardinal.mk A := by
  rcases eq_or_lt_of_le h₁ with he | hlt
  · exact ⟨R, Subset.rfl, he⟩
  obtain ⟨C, hC⟩ := Cardinal.le_mk_iff_exists_set.1 h₂
  obtain ⟨D, hDC, hD⟩ := Cardinal.le_mk_iff_exists_subset.1 (show Cardinal.mk R ≤ Cardinal.mk C by rwa [hC])
  obtain ⟨e⟩ := Cardinal.eq.mp hD
  let f : D ↪ B := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hlt' : Cardinal.mk D < Cardinal.mk B := hD ▸ hlt.trans_le h₂
  obtain ⟨g, hg⟩ := Cardinal.extend_function_of_lt f hlt' ⟨Equiv.refl B⟩
  refine ⟨g '' C, ?_, ?_⟩
  · intro r hr
    let d := e.symm ⟨r, hr⟩
    have hd : g d = r := (hg d).trans (congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩))
    exact ⟨d, hDC d.property, hd⟩
  · exact (Cardinal.mk_image_eq g.injective).trans hC

end OMA.X_mo_425071

open OMA.X_mo_425071

theorem OMA.solution : type_of% @OMA.S_mo_425071.main := by
  classical
  intro A B T hT
  constructor
  · rintro ⟨f, S, hf, _, hST⟩
    obtain ⟨g, hg⟩ := hf.hasRightInverse
    have hprof (b : B) : profile T (g (f b)) = profile T b := by
      ext U
      constructor
      · rintro ⟨hU, hb⟩
        obtain ⟨V, _, rfl⟩ := hST.symm ▸ hU
        exact ⟨hU, show f b ∈ V by simpa only [mem_preimage, hg (f b)] using hb⟩
      · rintro ⟨hU, hb⟩
        obtain ⟨V, _, rfl⟩ := hST.symm ▸ hU
        exact ⟨hU, show f (g (f b)) ∈ V by rwa [hg (f b)]⟩
    have he : range (profile T ∘ g) = range (profile T) := by
      apply Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        exact ⟨g x, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨f x, hprof x⟩
    exact ⟨he ▸ Cardinal.mk_range_le, Cardinal.mk_le_of_surjective hf⟩
  · rintro ⟨hlo, hhi⟩
    let Q := range (profile T)
    let p : B → Q := fun b => ⟨profile T b, ⟨b, rfl⟩⟩
    have hp : Function.Surjective p := rangeFactorization_surjective
    obtain ⟨r, hr⟩ := hp.hasRightInverse
    let R := range r
    have hR : Cardinal.mk R ≤ Cardinal.mk A :=
      (Cardinal.mk_range_le (f := r)).trans hlo
    obtain ⟨C, hRC, hC⟩ := enlarge R hR hhi
    obtain ⟨e⟩ := Cardinal.eq.mp hC
    let f₀ (b : B) : C :=
      if hb : b ∈ C then ⟨b, hb⟩ else ⟨r (p b), hRC ⟨p b, rfl⟩⟩
    let f (b : B) : A := e (f₀ b)
    have hf : Function.Surjective f := by
      intro a
      let x := e.symm a
      refine ⟨x, ?_⟩
      simp [f, f₀, x.property, x]
    have hp₀ (b : B) : p (f₀ b) = p b := by
      by_cases hb : b ∈ C <;> simp [f₀, hb]
      exact hr (p b)
    have hprof {b b' : B} (he : f b = f b') : profile T b = profile T b' := by
      have h₀ := congrArg (fun x : C => p x) (e.injective he)
      exact congrArg Subtype.val ((hp₀ b).symm.trans (h₀.trans (hp₀ b')))
    have hpre (U : Set B) (hU : U ∈ T) : f ⁻¹' (f '' U) = U := by
      ext b
      constructor
      · rintro ⟨b', hb', he⟩
        have hm : U ∈ profile T b' := ⟨hU, hb'⟩
        have he' := hprof he
        rw [he'] at hm
        exact hm.2
      · intro hb
        exact ⟨b, hb, rfl⟩
    let S := (fun U : Set B => f '' U) '' T
    refine ⟨f, S, hf, ?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne hle
      apply hT hU hV (fun he => hne (congrArg (fun W => f '' W) he))
      have h := preimage_mono (f := f) hle
      rwa [hpre U hU, hpre V hV] at h
    · ext U
      constructor
      · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
        simpa only [hpre V hV] using hV
      · intro hU
        exact ⟨f '' U, ⟨U, hU, rfl⟩, hpre U hU⟩
