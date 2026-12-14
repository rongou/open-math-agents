import OMAStatements.S_mo_172159
import Mathlib

open OMA.S_mo_172159 Finset

lemma G {C X Y : Type} [Nonempty C] (R : C → X → Y → Prop) (P : X → Y → Prop) :
    (∃ dec : X → Y → C, ∀ c x y, R c x y → P x y → dec x y = c) ↔
      ∀ c₁ c₂ x y, R c₁ x y → R c₂ x y → P x y → c₁ = c₂ := by
  classical
  refine ⟨fun ⟨d, h⟩ c₁ c₂ x y h₁ h₂ hp => (h _ _ _ h₁ hp).symm.trans (h _ _ _ h₂ hp), fun h =>
    ⟨fun x y => if e : ∃ c, R c x y then e.choose else Classical.arbitrary C, fun c x y hc hp => ?_⟩⟩
  have e : ∃ c, R c x y := ⟨c, hc⟩
  dsimp only
  rw [dif_pos e]
  exact h _ _ _ _ e.choose_spec hc hp

theorem OMA.solution : type_of% @OMA.S_mo_172159.main := by
  intro A _ _ k n t enc
  have hE (a b : Fin n → A) : errorSet a b = errorSet b a := by ext; simp [errorSet, ne_comm]
  have tri (a b c : Fin n → A) : errorSet a c ⊆ errorSet a b ∪ errorSet b c := fun i => by
    simp [errorSet]; contrapose!; exact fun h => h.1.trans h.2
  have hEr (s) [Nonempty A] : ErasureCorrectable enc s ↔
      ∀ c₁ c₂, c₁ ≠ c₂ → s + 1 ≤ #(errorSet (enc c₁) (enc c₂)) := by
    refine (G (fun c b S => errorSet (enc c) b ⊆ S) fun _ S => #S ≤ s).trans
      ⟨fun H c₁ c₂ hne => ?_, fun H c₁ c₂ b S h₁ h₂ hS => ?_⟩
    · by_contra h
      exact hne (H c₁ c₂ (enc c₁) _ (by simp [errorSet]) (hE _ _).le (by omega))
    · by_contra hne
      have := card_le_card ((tri _ b _).trans (union_subset h₁ (hE b _ ▸ h₂)))
      have := H c₁ c₂ hne
      omega
  have hK (s) [Nonempty A] : KnownErrorSetCorrectable enc s ↔
      ∀ c₁ c₂ b E, errorSet (enc c₁) b = E → errorSet (enc c₂) b = E → #E ≤ s → c₁ = c₂ :=
    (⟨fun ⟨d, h⟩ => ⟨d, fun c b E e => e ▸ h c b⟩, fun ⟨d, h⟩ => ⟨d, fun c b => h c b _ rfl⟩⟩ :
      _ ↔ ∃ dec : _ → _ → _, _).trans (G (fun c b E => errorSet (enc c) b = E) fun _ E => #E ≤ s)
  have hC : 2 ≤ Fintype.card A → (ClassicCorrectable enc t ↔
      ∀ c₁ c₂, c₁ ≠ c₂ → 2 * t + 1 ≤ #(errorSet (enc c₁) (enc c₂))) := fun hA => by
    have : Nonempty A := Fintype.card_pos_iff.1 (by omega)
    refine (⟨fun ⟨d, h⟩ => ⟨fun x _ => d x, fun c x _ r _ => h c x r⟩,
      fun ⟨d, h⟩ => ⟨fun x => d x (), fun c x r => h c x () r trivial⟩⟩ : _ ↔ ∃ dec : _ → Unit → _, _).trans <|
      (G (fun c b _ => #(errorSet (enc c) b) ≤ t) fun _ _ => True).trans ⟨fun H c₁ c₂ hne => ?_, fun H c₁ c₂ b _ h₁ h₂ _ => ?_⟩
    · by_contra h
      obtain ⟨D, hD, hc⟩ := exists_subset_card_eq (Nat.min_le_right t #(errorSet (enc c₁) (enc c₂)))
      refine hne (H c₁ c₂ (fun i => if i ∈ D then enc c₂ i else enc c₁ i) () ?_ ?_ trivial)
      · refine (card_le_card (t := D) fun i => ?_).trans (by omega)
        simp [errorSet]; tauto
      · refine (card_le_card (t := errorSet (enc c₁) (enc c₂) \ D) fun i => ?_).trans ?_
        · simp [errorSet]; exact fun h1 h2 => ⟨Ne.symm h2, h1⟩
        · rw [card_sdiff_of_subset hD]; omega
    · by_contra hne
      have := (card_le_card (tri (enc c₁) b (enc c₂))).trans (card_union_le _ _)
      have := H c₁ c₂ hne
      rw [hE b] at *
      omega
  rcases isEmpty_or_nonempty A with h | h
  · simp
  refine ⟨fun hA => ⟨hC hA, hEr t, (hC hA).trans (hEr _).symm⟩, fun hA => ?_, fun hA => (hK t).trans
    ⟨fun H c₁ c₂ e => H c₁ c₂ (enc c₁) ∅ (by simp [errorSet]) (by simp [errorSet, e]) (by simp),
     fun H c₁ c₂ b E h₁ h₂ _ => H (funext fun i => ?_)⟩⟩
  · have hK3 (s) : KnownErrorSetCorrectable enc s ↔
        ∀ c₁ c₂, c₁ ≠ c₂ → s + 1 ≤ #(errorSet (enc c₁) (enc c₂)) := by
      refine (hK s).trans ⟨fun H c₁ c₂ hne => by_contra fun h => hne ?_, fun H c₁ c₂ b E h₁ h₂ hs =>
        by_contra fun hne => by
          have := card_le_card ((tri _ b _).trans (union_subset h₁.le (hE b _ ▸ h₂.le)))
          have := H c₁ c₂ hne
          omega⟩
      choose f hf using fun i => exists_mem_notMem_of_card_lt_card (s := {enc c₁ i, enc c₂ i})
        (t := univ) ((card_le_two).trans_lt (by simp; omega))
      refine H c₁ c₂ (fun i => if enc c₁ i = enc c₂ i then enc c₁ i else f i) (errorSet (enc c₁) (enc c₂))
        ?_ ?_ (by omega) <;> ext i <;> by_cases e : enc c₁ i = enc c₂ i <;> simp [errorSet, e] <;>
        exact fun h => (hf i).2 (by simp [h])
    exact ⟨hK3 t, (hC (by omega)).trans (hK3 _).symm⟩
  have := congrArg (i ∈ ·) (h₁.trans h₂.symm)
  simp [errorSet, not_iff_not] at this
  by_cases e : enc c₁ i = b i
  · exact e.trans (this.1 e).symm
  by_contra hne
  have hc := (card_le_univ ({enc c₁ i, enc c₂ i, b i} : Finset A)).trans_eq hA
  rw [card_eq_three.2 ⟨_, _, _, hne, e, fun h => e (this.2 h), rfl⟩] at hc
  omega
