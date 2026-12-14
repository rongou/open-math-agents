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

theorem OMA.solution : OMA.R_oeis_a372032_R1.H1 := by
  classical
  intro e
  cases e with
  | zero =>
    exact ⟨0, by simp [a, terms]⟩
  | succ e =>
    let B : ℕ := 2 ^ (e + 1)
    have hB1 : 1 < B := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero e)
    have hnot : ¬ ∀ x ∈ terms B, x < B := by
      intro hall
      have hpf := prefix_facts B
      have hsub : (terms B).toFinset ⊆ Finset.Ico 1 B := by
        intro x hx
        rw [List.mem_toFinset] at hx
        exact Finset.mem_Ico.mpr ⟨hpf.2.2 x hx, hall x hx⟩
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hpf.2.1, hpf.1, Nat.card_Ico] at hcard
      omega
    have hex : ∃ k : ℕ, ¬ ∀ x ∈ terms k, x < B := ⟨B, hnot⟩
    let m : ℕ := Nat.find hex
    have hm_spec : ¬ ∀ x ∈ terms m, x < B := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra hm0
      have h0 : ∀ x ∈ terms 0, x < B := by
        intro x hx
        simp [terms] at hx
        omega
      have : m = 0 := Nat.eq_zero_of_not_pos hm0
      exact hm_spec (this ▸ h0)
    let k : ℕ := m - 1
    have hmk : m = k + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hk_lt : k < m := by omega
    have hk_all : ∀ x ∈ terms k, x < B := by
      by_contra h
      exact Nat.find_min hex hk_lt h
    let L := terms k
    let t := L.getD k 0
    have hlen : L.length = 2 * k + 1 := (prefix_facts k).1
    have hk_mem : k < L.length := by omega
    have ht_mem : t ∈ L := by
      dsimp only [t]
      rw [List.getD_eq_getElem _ 0 hk_mem]
      exact List.getElem_mem hk_mem
    have ht_pos : 0 < t := (prefix_facts k).2.2 t ht_mem
    have ht_lt : t < B := hk_all t ht_mem
    have hadd : op B t = B + t := by
      change B ^^^ t = B + t
      rw [Nat.xor_comm]
      exact xor_power_is_add ht_lt
    have hB_elig : 0 < B ∧ B ∉ L ∧ 0 < op B t ∧ op B t ∉ L ∧ op B t ≠ B := by
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · intro hmem
        exact (hk_all B hmem).false
      · rw [hadd]; omega
      · intro hmem
        have := hk_all (op B t) hmem
        rw [hadd] at this
        omega
      · rw [hadd]; omega
    have hu_le : choose L (k + 1) ≤ B := by
      exact Nat.sInf_le hB_elig
    have hu_eq : choose L (k + 1) = B := by
      by_contra hne
      have hu_lt : choose L (k + 1) < B := lt_of_le_of_ne hu_le hne
      have hv_lt : op (choose L (k + 1)) t < B := by
        change choose L (k + 1) ^^^ t < 2 ^ (e + 1)
        exact Nat.xor_lt_two_pow hu_lt ht_lt
      apply hm_spec
      rw [hmk]
      intro x hx
      have hstep : terms (k + 1) = L ++ [choose L (k + 1), op (choose L (k + 1)) t] := rfl
      rw [hstep, List.mem_append, List.mem_cons, List.mem_singleton] at hx
      rcases hx with hx | rfl | rfl
      · exact hk_all x hx
      · exact hu_lt
      · exact hv_lt
    refine ⟨2 * k + 1, ?_⟩
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, choose_eq_a_even k, hu_eq]
