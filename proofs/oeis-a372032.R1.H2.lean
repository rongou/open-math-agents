import OMAReductions.R_oeis_a372032_R1

-- Credit: @longvvy

open OMA.S_oeis_a372032 OMA.R_oeis_a372032_R1

private lemma choose_eq_a_even (k : ℕ) :
    a (2 * k + 2) = choose (terms k) (k + 1) := by
  have hlen : (terms k).length = 2 * k + 1 := (prefix_facts k).1
  have hlen1 : (terms (k + 1)).length = 2 * (k + 1) + 1 := (prefix_facts (k + 1)).1
  have hidx : 2 * k + 1 < (terms (k + 1)).length := by omega
  have hle : k + 1 ≤ 2 * k + 2 := by omega
  change (terms (2 * k + 2)).getD (2 * k + 1) 0 = choose (terms k) (k + 1)
  rw [same_entry hle hidx]
  have hstep : terms (k + 1) = terms k ++ [choose (terms k) (k + 1),
      op (choose (terms k) (k + 1)) ((terms k).getD k 0)] := rfl
  rw [hstep, List.getD_eq_getElem _ 0 (by simpa [hstep] using hidx)]
  have hlen' : (terms k).length ≤ 2 * k + 1 := by omega
  rw [List.getElem_append_right hlen']
  simp [hlen]

private lemma getD_terms_eq_a (k i : ℕ) (hi : i < (terms k).length) :
    (terms k).getD i 0 = a (i + 1) := by
  have hlen : (terms k).length = 2 * k + 1 := (prefix_facts k).1
  have hlen_i : (terms (i + 1)).length = 2 * (i + 1) + 1 := (prefix_facts (i + 1)).1
  have hii : i < (terms (i + 1)).length := by omega
  change (terms k).getD i 0 = (terms (i + 1)).getD i 0
  rcases le_or_gt k (i + 1) with hki | hik
  · exact (same_entry hki hi).symm
  · exact same_entry hik.le hii

private lemma mem_terms_range {k y : ℕ} (hy : y ∈ terms k) :
    y ∈ Set.range (fun n : ℕ ↦ a (n + 1)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  exact ⟨i, ((List.getD_eq_getElem (terms k) 0 hi).symm.trans (getD_terms_eq_a k i hi)).symm⟩

theorem OMA.solution : OMA.R_oeis_a372032_R1.H2 := by
  classical
  intro m hm_pos hm_miss
  let S : Finset ℕ := (Finset.Ico 2 m).filter (fun y => ∃ k : ℕ, a (2 * k + 2) = y)
  let g : ℕ → ℕ := fun y => if h : ∃ k : ℕ, a (2 * k + 2) = y then a (h.choose + 1) else 0
  let exceptions : Finset ℕ := S.image g
  refine ⟨exceptions, ?_, ?_⟩
  · calc
      exceptions.card ≤ S.card := Finset.card_image_le
      _ ≤ (Finset.Ico 2 m).card := Finset.card_filter_le _ _
      _ = m - 2 := Nat.card_Ico 2 m
  · intro x hx hnot_exc
    obtain ⟨k, rfl⟩ := hx
    by_contra hx_miss
    let L := terms k
    let t := L.getD k 0
    have hlen : L.length = 2 * k + 1 := (prefix_facts k).1
    have hk_mem : k < L.length := by omega
    have ht_eq : t = a (k + 1) := getD_terms_eq_a k k hk_mem
    have ht_pos : 0 < t := by
      rw [ht_eq]
      exact positive_injective.1 (show 1 ≤ k + 1 by omega)
    have hm_not_L : m ∉ L := fun hmL => hm_miss (mem_terms_range hmL)
    have hop_pos : 0 < op m t := by
      change 0 < m ^^^ t
      rw [Nat.pos_iff_ne_zero]
      intro hmt
      have heq : m = t := by
        calc
          m = (m ^^^ t) ^^^ t := by simp
          _ = 0 ^^^ t := by rw [hmt]
          _ = t := Nat.zero_xor t
      exact hm_miss ⟨k, ht_eq.symm.trans heq.symm⟩
    have hop_not_L : op m t ∉ L := by
      intro hL
      apply hx_miss
      have := mem_terms_range hL
      change m ^^^ t ∈ Set.range (fun n : ℕ ↦ a (n + 1)) at this
      rwa [ht_eq] at this
    have hop_ne : op m t ≠ m := by
      change m ^^^ t ≠ m
      intro he
      have hz : t = 0 := by
        calc
          t = m ^^^ (m ^^^ t) := by simp
          _ = m ^^^ m := by rw [he]
          _ = 0 := Nat.xor_self m
      omega
    have hle : a (2 * k + 2) ≤ m := by
      rw [choose_eq_a_even k]
      exact Nat.sInf_le ⟨hm_pos, hm_not_L, hop_pos, hop_not_L, hop_ne⟩
    have hne_m : a (2 * k + 2) ≠ m := fun he => hm_miss ⟨2 * k + 1, he⟩
    have ha1 : a 1 = 1 := by simp [a, terms]
    have hne_1 : a (2 * k + 2) ≠ 1 := by
      intro he
      have hinj := positive_injective.2 (show 1 ≤ 2 * k + 2 by omega) (show 1 ≤ 1 by omega)
        (he.trans ha1.symm)
      omega
    have hge_2 : 2 ≤ a (2 * k + 2) := by
      have hpos : 0 < a (2 * k + 2) := positive_injective.1 (show 1 ≤ 2 * k + 2 by omega)
      omega
    have hy_mem : a (2 * k + 2) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge_2, lt_of_le_of_ne hle hne_m⟩, k, rfl⟩
    apply hnot_exc
    refine Finset.mem_image.mpr ⟨a (2 * k + 2), hy_mem, ?_⟩
    have hex_k : ∃ j : ℕ, a (2 * j + 2) = a (2 * k + 2) := ⟨k, rfl⟩
    dsimp only [g]
    rw [dif_pos hex_k]
    have hj_eq : 2 * hex_k.choose + 2 = 2 * k + 2 :=
      positive_injective.2 (show 1 ≤ 2 * hex_k.choose + 2 by omega)
        (show 1 ≤ 2 * k + 2 by omega) hex_k.choose_spec
    have hk_eq : hex_k.choose = k := by omega
    rw [hk_eq]
