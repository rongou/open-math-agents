import OMAStatements.S_mo_481612
import Mathlib
open OMA.S_mo_481612
private theorem transfer {X Y : Type} {A : Set X} (f : A → Y) (hf : Function.Injective f) (hc : (Set.range f).Countable) : A.Countable := by
  have := hc.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable (f := fun x : A => (⟨f x, x, rfl⟩ : Set.range f)) (fun x y e => hf (congrArg Subtype.val e)))

theorem OMA.solution : type_of% @OMA.S_mo_481612.main := by
  classical
  intro T _ h hm pred tree levels chains
  constructor
  · rintro ⟨P, inst, ne, cc, R, mono, down, chain, dense⟩
    let p := Classical.choice ne
    obtain ⟨q,t,_,_,ht⟩ := dense p (⟨0, Ordinal.omega_pos 1⟩ : Level)
    refine ⟨{x | ∃ r, R r x}, ⟨t,q,ht⟩, ?_, ?_, ?_⟩
    · rintro x ⟨r,hr⟩ y hy
      exact ⟨r, down r x y hy hr⟩
    · rintro x ⟨r,hr⟩ a ha
      obtain ⟨s,y,hs,hy,hy'⟩ := dense r a
      refine ⟨y, ⟨s,hy'⟩, ?_,hy⟩
      rcases chain s x y (mono r s x hs hr) hy' with e|e
      · exact e
      · by_contra hn
        exact absurd (hm (lt_of_le_not_ge e hn)) (by simpa [hy] using ha)
    · intro A sub anti
      choose f hf using fun x : A => sub x.property
      have bad : ∀ x y : A, x ≠ y → ¬ ∃ r, r ≤ f x ∧ r ≤ f y := by
        rintro x y hn ⟨r,hx,hy⟩
        exact anti x.property y.property (hn ∘ Subtype.ext)
          (chain r _ _ (mono _ _ _ hx (hf x)) (mono _ _ _ hy (hf y)))
      apply transfer f
      · intro x y e
        by_contra hn
        exact bad x y hn ⟨f x,le_rfl,e.le⟩
      · apply cc
        rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hn
        exact bad x y (hn ∘ congrArg f)
  · rintro ⟨S,ne,down,extn,anti⟩
    let P := OrderDual S
    refine ⟨P, inferInstance, ⟨⟨ne.choose,ne.choose_spec⟩⟩, ?_, (fun p t => t ≤ (p : S).val), ?_, ?_, ?_, ?_⟩
    · intro A hA
      let f (x : A) : T := (x.val : S).val
      apply transfer f (fun _ _ e => Subtype.ext (Subtype.ext e))
      apply anti
      · rintro _ ⟨x,rfl⟩
        exact (x.val : S).property
      · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hn (hxy|hyx)
        · exact hA x.property y.property (hn ∘ congrArg Subtype.val) ⟨y.val,hxy,le_rfl⟩
        · exact hA x.property y.property (hn ∘ congrArg Subtype.val) ⟨x.val,le_rfl,hyx⟩
    · intro p q t hp ht
      exact ht.trans hp
    · intro p t u hu ht
      exact hu.trans ht
    · intro p t u ht hu
      exact tree _ _ _ ht hu
    · intro p a
      rcases le_total (h (p : S).val) a with ha|ha
      · obtain ⟨u,hu,hle,he⟩ := extn _ (p : S).property a ha
        exact ⟨⟨u,hu⟩,u,hle,he,le_rfl⟩
      · obtain ⟨u,⟨hu,he⟩,hle⟩ := pred (p : S).val a ha
        exact ⟨p,u,le_rfl,he,hu⟩
