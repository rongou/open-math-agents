import OMAStatements.S_mo_203476

open OMA.S_mo_203476

namespace OMA.P_mo_203476

variable {A B : Type} {R : A → B → Prop}

theorem cover_swap {S : Finset A} {T : Finset B} (h : cover R S T) :
    cover (flip R) T S := by
  intro Y X hc
  exact (h X Y ⟨hc.1.symm, hc.2.2, hc.2.1⟩).symm

theorem large_has_one [Fintype A] [DecidableEq A] {U : Finset A} {T : Finset B}
    (hc : cover R Uᶜ T) (X : Finset A) (hX : X ⊆ U) (hl : 1 < X.card) :
    ∃ b, one R X b := by
  by_contra hn
  have hk : critical R X ∅ := by
    refine ⟨Or.inl (Finset.card_pos.mp (by omega)), ?_, ?_⟩
    · intro a _ hs
      rcases hs with h | h
      · omega
      · have hz : X.card = 0 := by simp [h.1]
        omega
    · intro b _ hs
      rcases hs with h | h
      · simp at h
      · exact hn ⟨b, h.2⟩
  rcases hc X ∅ hk with ⟨a, ha, hu⟩ | ⟨b, hb, _⟩
  · exact Finset.mem_compl.mp hu (hX ha)
  · simpa using hb

theorem peel_of_rows {U V : Finset A} {T : Finset B} [Fintype A] [DecidableEq A]
    (hc : cover R Uᶜ T) (hV : V ⊆ U) (hr : ∀ a ∈ V, ∃ b, R a b) : peel R V := by
  intro X hX hne
  by_cases hl : 1 < X.card
  · exact large_has_one hc X (fun _ ha => hV (hX ha)) hl
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨b, hb⟩ := hr a (hX ha)
    exact ⟨b, a, ha, hb, fun z hz _ => Finset.card_le_one.mp (by omega) z hz a ha⟩

theorem extract [Fintype A] [DecidableEq A] {U : Finset A} {T : Finset B} {k : Nat}
    (hc : cover R Uᶜ T) (hk : k + 1 ≤ U.card) : ∃ V, peel R V ∧ k ≤ V.card := by
  classical
  by_cases hz : ∃ a ∈ U, ∀ b, ¬ R a b
  · obtain ⟨a, ha, hzero⟩ := hz
    refine ⟨U.erase a, peel_of_rows hc (fun _ hx => Finset.mem_of_mem_erase hx) ?_, ?_⟩
    · intro z hz
      by_contra hn
      have hza := Finset.mem_erase.mp hz
      have hl : 1 < ({z, a} : Finset A).card := by simp [hza.1]
      obtain ⟨b, x, hx, hxb, _⟩ := large_has_one hc {z, a} (by
        intro x hx
        rcases Finset.mem_insert.mp hx with he | he
        · exact he.symm ▸ hza.2
        · exact (Finset.mem_singleton.mp he).symm ▸ ha) hl
      rcases Finset.mem_insert.mp hx with he | he
      · exact hn ⟨b, he ▸ hxb⟩
      · exact hzero b ((Finset.mem_singleton.mp he) ▸ hxb)
    · have hh := Finset.card_erase_add_one ha
      omega
  · exact ⟨U, peel_of_rows hc (fun _ h => h) (fun a ha => by
      by_contra hn
      exact hz ⟨a, ha, fun b hb => hn ⟨b, hb⟩⟩), by omega⟩

theorem extend [Fintype A] [Fintype B] (hp : padded R) (hq : padded (flip R))
    {U : Finset A} (hu : peel R U) {k : Nat} (hk : k ≤ U.card) :
    ∃ S T, cover R S T ∧ S.card + T.card + k + 2 ≤ Fintype.card A + Fintype.card B := by
  classical
  obtain ⟨a, a', haa, ha, _⟩ := hp
  obtain ⟨b, b', hbb, _, hb'⟩ := hq
  have han : a ∉ U := by
    intro ham
    obtain ⟨y, x, hx, hxy, _⟩ := hu {a} (by simpa) (by simp)
    exact ha y ((Finset.mem_singleton.mp hx) ▸ hxy)
  let V := insert a U
  let W : Finset B := {b}
  refine ⟨Vᶜ, Wᶜ, ?_, ?_⟩
  · intro X Y hc
    by_contra hn
    have hX : X ⊆ V := fun x hx => Finset.notMem_compl.mp (fun h => hn (Or.inl ⟨x, hx, h⟩))
    have hY : Y ⊆ W := fun y hy => Finset.notMem_compl.mp (fun h => hn (Or.inr ⟨y, hy, h⟩))
    by_cases hy : Y.Nonempty
    · obtain ⟨y, hym⟩ := hy
      have hyb : y = b := Finset.mem_singleton.mp (hY hym)
      have hcard : Y.card = 1 := by
        have he : Y = W := Finset.Subset.antisymm hY (by simpa [W, ← hyb])
        simp [he, W]
      exact hc.2.2 b' (fun h => hbb (Finset.mem_singleton.mp (hY h)).symm)
        (Or.inl ⟨hcard, fun x _ => hb' x⟩)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hy
      have hx := hc.1.resolve_right hy
      by_cases hcard : X.card = 1
      · by_cases ham : a ∈ X
        · have han' : a' ∉ X := fun hm => haa ((Finset.card_le_one.mp (by omega)) a ham a' hm)
          exact hc.2.1 a' han' (Or.inl ⟨hcard, by simp [he]⟩)
        · exact hc.2.1 a ham (Or.inl ⟨hcard, by simp [he]⟩)
      · have hne : (X.erase a).Nonempty := by
          apply Finset.card_pos.mp
          by_cases ham : a ∈ X
          · have hh := Finset.card_erase_add_one ham
            have hp := Finset.card_pos.mpr hx
            omega
          · simpa [Finset.erase_eq_of_notMem ham] using Finset.card_pos.mpr hx
        obtain ⟨y, x, hx, hxy, huniq⟩ := hu (X.erase a) (by
          intro z hz
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
          exact (Finset.mem_insert.mp (hX hm)).resolve_left hne) hne
        exact hc.2.2 y (by simp [he]) (Or.inr ⟨he, x, Finset.mem_of_mem_erase hx, hxy,
          fun z hz hzy => huniq z (Finset.mem_erase.mpr ⟨fun e => ha y (e ▸ hzy), hz⟩) hzy⟩)
  · have hV := Finset.card_insert_of_notMem han
    have hW : W.card = 1 := by simp [W]
    have hA := Finset.card_add_card_compl V
    have hB := Finset.card_add_card_compl W
    change V.card = U.card + 1 at hV
    omega

end OMA.P_mo_203476

open OMA.P_mo_203476

theorem OMA.solution : type_of% @OMA.S_mo_203476.main := by
  classical
  intro A B _ _ R hp hq k
  constructor
  · rintro ⟨S, T, hc, hk⟩
    have hS := Finset.card_add_card_compl S
    have hT := Finset.card_add_card_compl T
    by_cases hsmall : Tᶜ.card ≤ 1
    · exact Or.inl (extract (U := Sᶜ) (by simpa) (by omega))
    · have hsmall' : Sᶜ.card ≤ 1 := by
        by_contra hn
        have hnS : (Sᶜ : Finset A).Nonempty := Finset.card_pos.mp (by omega)
        have hcrit : critical R Sᶜ Tᶜ := by
          refine ⟨Or.inl hnS, ?_, ?_⟩
          · intro a _ hs
            rcases hs with h | h
            · omega
            · exact hnS.ne_empty h.1
          · intro b _ hs
            rcases hs with h | h
            · omega
            · have hz : (Tᶜ : Finset B).card = 0 := by simp [h.1]
              omega
        rcases hc Sᶜ Tᶜ hcrit with ⟨a, ha, ha'⟩ | ⟨b, hb, hb'⟩
        · exact Finset.mem_compl.mp ha ha'
        · exact Finset.mem_compl.mp hb hb'
      exact Or.inr (extract (U := Tᶜ) (by simpa using cover_swap hc) (by omega))
  · rintro (⟨U, hu, hk⟩ | ⟨W, hw, hk⟩)
    · exact extend hp hq hu hk
    · obtain ⟨T, S, hc, hh⟩ := extend hq hp hw hk
      exact ⟨S, T, cover_swap hc, by omega⟩
