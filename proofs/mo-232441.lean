import OMAStatements.S_mo_232441

open OMA.S_mo_232441

namespace OMA.P_mo_232441

lemma lift (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : IsClosedMap f) (hs : IsSurjective f) (hf : HasConnectedFibers f)
    (S : Y.Carrier → Prop) (hS : IsConnected Y S) :
    IsConnected X (preimage f S) := by
  intro A B hA hB hcover hdisj ⟨a, ha, haa⟩ ⟨b, hb, hbb⟩
  apply hS (image f A) (image f B) (hc A hA) (hc B hB)
  · intro y hy
    obtain ⟨x, hx⟩ := hs y
    have hxs : preimage f S x := by simpa [preimage, hx] using hy
    rcases hcover x hxs with h | h
    · exact Or.inl ⟨x, h, hx⟩
    · exact Or.inr ⟨x, h, hx⟩
  · intro y hy ⟨⟨u, hu, he⟩, ⟨v, hv, he'⟩⟩
    apply hf y A B hA hB
    · intro x hx
      apply hcover x
      simpa [preimage, hx] using hy
    · intro x hx
      apply hdisj x
      simpa [preimage, hx] using hy
    · exact ⟨u, he, hu⟩
    · exact ⟨v, he', hv⟩
  · exact ⟨f a, ha, a, haa, rfl⟩
  · exact ⟨f b, hb, b, hbb, rfl⟩

abbrev genericSpace : TopSpace where
  Carrier := Fin 3
  IsClosed := fun C => C 2 → ∀ x, C x
  closed_empty := by intro h; cases h
  closed_univ := by intros; trivial
  closed_union := by
    intro A B hA hB h x
    exact h.elim (fun ha => Or.inl (hA ha x)) (fun hb => Or.inr (hB hb x))
  closed_sInter := by
    intro F h h2 x A hFA
    exact h A hFA (h2 A hFA) x

abbrev pointSpace : TopSpace where
  Carrier := Unit
  IsClosed := fun _ => True
  closed_empty := trivial
  closed_univ := trivial
  closed_union := by intros; trivial
  closed_sInter := by intros; trivial

lemma exampleBad : ∃ (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (Z : X.Carrier → Prop),
    IsContinuous f ∧ IsClosedMap f ∧ IsSurjective f ∧ HasConnectedFibers f ∧
    IsConnected Y (image f Z) ∧ ¬ IsConnected X Z := by
  refine ⟨genericSpace, pointSpace, fun _ => (), fun x => x = 0 ∨ x = 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C _ h _
    exact h
  · intro C hC
    change True
    trivial
  · intro y
    exact ⟨0, Subsingleton.elim _ _⟩
  · intro y A B hA hB hcov hdis ⟨a, ha, hAa⟩ ⟨b, hb, hBb⟩
    rcases hcov 2 (Subsingleton.elim _ _) with h | h
    · exact hdis b hb ⟨hA h b, hBb⟩
    · exact hdis a ha ⟨hAa, hB h a⟩
  · intro A B _ _ _ hdis ⟨a, ha, hAa⟩ ⟨b, _, hBb⟩
    have e : a = b := Subsingleton.elim _ _
    subst b
    exact hdis a ha ⟨hAa, hBb⟩
  · intro h
    apply h (fun x => x = 0) (fun x => x = 1)
    · intro h2
      exact False.elim ((by decide : (2 : Fin 3) ≠ 0) h2)
    · intro h2
      exact False.elim ((by decide : (2 : Fin 3) ≠ 1) h2)
    · exact fun _ hx => hx
    · intro x _ ⟨ha, hb⟩
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      exact h01 (ha.symm.trans hb)
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨1, Or.inr rfl, rfl⟩

lemma connectedImage (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : IsContinuous f) (S : X.Carrier → Prop) (hS : IsConnected X S) :
    IsConnected Y (image f S) := by
  intro A B hA hB hcov hdis ⟨a, ⟨u, hu, e⟩, ha⟩ ⟨b, ⟨v, hv, e'⟩, hb⟩
  exact hS (preimage f A) (preimage f B) (hc A hA) (hc B hB)
    (fun x hx => hcov (f x) ⟨x, hx, rfl⟩)
    (fun x hx => hdis (f x) ⟨x, hx, rfl⟩)
    ⟨u, hu, by change A (f u); rw [e]; exact ha⟩
    ⟨v, hv, by change B (f v); rw [e']; exact hb⟩

lemma imagePreimage {α β : Type} (f : α → β) (hs : IsSurjective f) (S : β → Prop) :
    image f (preimage f S) = S := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, hy, rfl⟩

lemma disconnectedLift (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hc : IsContinuous f) (hs : IsSurjective f) (S : Y.Carrier → Prop)
    (hd : ¬ IsConnected Y S) : ¬ IsConnected X (preimage f S) := by
  intro h
  apply hd
  rw [← imagePreimage f hs S]
  exact connectedImage X Y f hc _ h

lemma closedRest (Y : TopSpace) (ht : IsT1 Y) (a : Y.Carrier) (l : List Y.Carrier) :
    Y.IsClosed (fun x => x ∈ l ∧ x ≠ a) := by
  classical
  induction l with
  | nil => simpa using Y.closed_empty
  | cons b l ih =>
    by_cases hab : b = a
    · subst b
      have e : (fun x => x ∈ a :: l ∧ x ≠ a) = (fun x => x ∈ l ∧ x ≠ a) := by
        funext x
        apply propext
        simp only [List.mem_cons]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact False.elim (hn h)
          · exact ⟨h, hn⟩
        · rintro ⟨h, hn⟩
          exact ⟨Or.inr h, hn⟩
      rw [e]
      exact ih
    · have e : (fun x => x ∈ b :: l ∧ x ≠ a) =
          (fun x => x = b ∨ (x ∈ l ∧ x ≠ a)) := by
        funext x
        apply propext
        simp only [List.mem_cons]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, hn⟩
        · rintro (rfl | ⟨h, hn⟩)
          · exact ⟨Or.inl rfl, hab⟩
          · exact ⟨Or.inr h, hn⟩
      rw [e]
      exact Y.closed_union _ _ (ht b) ih

lemma listDisconnected (Y : TopSpace) (ht : IsT1 Y)
    (l : List Y.Carrier) (a b : Y.Carrier) (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) : ¬ IsConnected Y (listSet l) := by
  classical
  intro h
  exact h (fun x => x = a) (fun x => x ∈ l ∧ x ≠ a) (ht a) (closedRest Y ht a l)
    (fun x hx => if e : x = a then Or.inl e else Or.inr ⟨hx, e⟩)
    (fun _ _ h => h.2.2 h.1) ⟨a, ha, rfl⟩ ⟨b, hb, hb, Ne.symm hne⟩

end OMA.P_mo_232441

open OMA.P_mo_232441

theorem OMA.solution : type_of% @OMA.S_mo_232441.main := by
  refine ⟨⟨lift, exampleBad, ?_⟩, ?_, ⟨disconnectedLift, listDisconnected, ?_⟩, ⟨connectedImage, ?_⟩⟩
  · intro α β γ f g H
    refine ⟨rfl, ?_⟩
    intro hs y
    exact Iff.of_eq (congrFun (imagePreimage f hs (preimage g H)) y)
  · intro D hd H hh
    exact lift D.X D.X' D.f' D.f'_closed D.f'_surj D.f'_conn_fibers _
      (D.ample_connected (D.dim_eq.symm ▸ hd) _ (D.pullback_ample H hh))
  · intro X Y f hc hs ht l a b ha hb hne
    exact disconnectedLift X Y f hc hs _ (listDisconnected Y ht l a b ha hb hne)
  · intro X Y Z f g hfc hfcl hfs hff hgc hgcl hgs hgf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C hC
      exact hfc _ (hgc C hC)
    · intro C hC
      have h := hgcl _ (hfcl C hC)
      have e : image g (image f C) = image (fun x => g (f x)) C := by
        funext z
        apply propext
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, he⟩
          exact ⟨x, hx, he⟩
        · rintro ⟨x, hx, he⟩
          exact ⟨f x, ⟨x, hx, rfl⟩, he⟩
      change Z.IsClosed (image (fun x => g (f x)) C)
      rw [← e]
      exact h
    · intro z
      obtain ⟨y, hy⟩ := hgs z
      obtain ⟨x, hx⟩ := hfs y
      exact ⟨x, by change g (f x) = z; rw [hx, hy]⟩
    · intro z
      exact lift X Y f hfcl hfs hff _ (hgf z)
