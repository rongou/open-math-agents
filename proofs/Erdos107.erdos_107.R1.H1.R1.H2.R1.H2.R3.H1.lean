import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R2.H1.lean (author @YevhenDiachenko0)
-- The SignotopeCupCap section below is copied verbatim from that merged proof; R3.H1 is the same
-- statement as R2.H1 (rank-three signotope cups-caps theorem).

namespace SignotopeCupCap

open Finset

variable {α : Type*} [LinearOrder α] (h : α → α → α → Bool)

def Sig : Prop := ∀ a b c d : α, a < b → b < c → c < d →
  (h a b c = h a b d ∧ h a b d = h a c d) ∨
  (h a b c = h a b d ∧ h a c d = h b c d) ∨
  (h a b d = h a c d ∧ h a c d = h b c d)

def Mono (v : Bool) (C : Finset α) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a < b → b < c → h a b c = v

variable {h}

lemma sig_trans (hs : Sig h) {a b c d : α} (hab : a < b) (hbc : b < c) (hcd : c < d) {v : Bool}
    (h1 : h a b c = v) (h2 : h b c d = v) : h a b d = v ∧ h a c d = v := by
  rcases hs a b c d hab hbc hcd with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1 ▸ h1, e2 ▸ e1 ▸ h1⟩
  · exact ⟨e1 ▸ h1, e2.symm ▸ h2⟩
  · exact ⟨e1.symm ▸ e2.symm ▸ h2, e2.symm ▸ h2⟩

lemma mono_small (v : Bool) {C : Finset α} (hC : C.card ≤ 2) : Mono h v C := by
  intro a ha b hb c hc hab hbc
  exfalso
  have hsub : ({a, b, c} : Finset α) ⊆ C := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; exact hbc.ne
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, (hab.trans hbc).ne⟩
  have := card_le_card hsub
  omega

lemma cup_extend (hs : Sig h) {C : Finset α} {p q t : α} (hC : Mono h true C)
    (hp : p ∈ C) (hpmax : ∀ c ∈ C, c ≤ p) (hq : q ∈ C) (hqp : q < p)
    (hqmax : ∀ c ∈ C, c ≠ p → c ≤ q) (hpt : p < t) (hqpt : h q p t = true) :
    Mono h true (insert t C) := by
  have step1 : ∀ a ∈ C, a < p → h a p t = true := by
    intro a ha hap
    by_cases haq : a = q
    · rw [haq]; exact hqpt
    · have haq' : a < q := lt_of_le_of_ne (hqmax a ha hap.ne) haq
      exact (sig_trans hs haq' hqp hpt (hC a ha q hq p hp haq' hqp) hqpt).2
  intro a ha b hb c hc hab hbc
  rw [mem_insert] at ha hb hc
  have hlt : ∀ x ∈ C, x < t := fun x hx => (hpmax x hx).trans_lt hpt
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact absurd hab (lt_irrefl _)
    · exact absurd hab (not_lt.mpr (hlt b hb).le)
  rcases hb with rfl | hb
  · rcases hc with rfl | hc
    · exact absurd hbc (lt_irrefl _)
    · exact absurd hbc (not_lt.mpr (hlt c hc).le)
  rcases hc with rfl | hc
  · by_cases hbp : b = p
    · rw [hbp] at hab ⊢; exact step1 a ha hab
    · have hbp' : b < p := lt_of_le_of_ne (hpmax b hb) hbp
      exact (sig_trans hs hab hbp' hpt (hC a ha b hb p hp hab hbp') (step1 b hb hbp')).1
  · exact hC a ha b hb c hc hab hbc

lemma cap_extend (hs : Sig h) {D : Finset α} {p q t : α} (hD : Mono h false D)
    (hp : p ∈ D) (hpmin : ∀ d ∈ D, p ≤ d) (ht : t ∈ D) (hpt : p < t)
    (htmin : ∀ d ∈ D, d ≠ p → t ≤ d) (hqp : q < p) (hqpt : h q p t = false) :
    Mono h false (insert q D) := by
  have step1 : ∀ c ∈ D, p < c → h q p c = false := by
    intro c hc hpc
    by_cases hct : c = t
    · rw [hct]; exact hqpt
    · have htc : t < c := lt_of_le_of_ne (htmin c hc hpc.ne') (Ne.symm hct)
      exact (sig_trans hs hqp hpt htc hqpt (hD p hp t ht c hc hpt htc)).1
  intro a ha b hb c hc hab hbc
  rw [mem_insert] at ha hb hc
  have hgt : ∀ x ∈ D, q < x := fun x hx => hqp.trans_le (hpmin x hx)
  rcases hb with rfl | hb
  · rcases ha with rfl | ha
    · exact absurd hab (lt_irrefl _)
    · exact absurd hab (not_lt.mpr (hgt a ha).le)
  rcases hc with rfl | hc
  · exact absurd hbc (not_lt.mpr (hgt b hb).le)
  rcases ha with rfl | ha
  · by_cases hbp : b = p
    · rw [hbp] at hbc ⊢; exact step1 c hc hbc
    · have hpb : p < b := lt_of_le_of_ne (hpmin b hb) (Ne.symm hbp)
      exact (sig_trans hs hqp hpb hbc (step1 b hb hpb) (hD p hp b hb c hc hpb hbc)).2
  · exact hD a ha b hb c hc hab hbc

theorem es (hs : Sig h) : ∀ n r s : ℕ, r + s = n → ∀ X : Finset α, (r + s).choose r + 1 ≤ X.card →
    (∃ C ⊆ X, C.card = r + 2 ∧ Mono h true C) ∨ (∃ D ⊆ X, D.card = s + 2 ∧ Mono h false D) := by
  classical
  intro n
  induction n with
  | zero =>
    intro r s hrs X hX
    have hr : r = 0 := by omega
    subst hr
    obtain ⟨C, hCX, hC⟩ := exists_subset_card_eq (s := X) (n := 2) (by simp at hX; omega)
    exact Or.inl ⟨C, hCX, hC, mono_small true hC.le⟩
  | succ n ih =>
    intro r s hrs X hX
    rcases r with _ | r
    · obtain ⟨C, hCX, hC⟩ := exists_subset_card_eq (s := X) (n := 2) (by simp at hX; omega)
      exact Or.inl ⟨C, hCX, hC, mono_small true hC.le⟩
    rcases s with _ | s
    · obtain ⟨D, hDX, hD⟩ := exists_subset_card_eq (s := X) (n := 2) (by simp at hX; omega)
      exact Or.inr ⟨D, hDX, hD, mono_small false hD.le⟩
    let P : α → Prop := fun p => ∃ C ⊆ X, C.card = r + 2 ∧ Mono h true C ∧ p ∈ C ∧ ∀ c ∈ C, c ≤ p
    let E := X.filter P
    let Y := X.filter (fun p => ¬ P p)
    have hcard : E.card + Y.card = X.card := card_filter_add_card_filter_not P
    have pascal : (r + 1 + (s + 1)).choose (r + 1) =
        (r + (s + 1)).choose r + (r + 1 + s).choose (r + 1) := by
      rw [show r + 1 + (s + 1) = (r + s + 1) + 1 by omega, Nat.choose_succ_succ,
        show r + (s + 1) = r + s + 1 by omega, show r + 1 + s = r + s + 1 by omega]
    by_cases hY : (r + (s + 1)).choose r + 1 ≤ Y.card
    · rcases ih r (s + 1) (by omega) Y hY with ⟨C, hCY, hC, hCm⟩ | ⟨D, hDY, hD, hDm⟩
      · exfalso
        have hne : C.Nonempty := by rw [← card_pos]; omega
        have hm := hCY (C.max'_mem hne)
        simp only [Y, mem_filter] at hm
        exact hm.2 ⟨C, hCY.trans (filter_subset _ _), hC, hCm, C.max'_mem hne,
          fun c hc => C.le_max' c hc⟩
      · exact Or.inr ⟨D, hDY.trans (filter_subset _ _), hD, hDm⟩
    · have hE : (r + 1 + s).choose (r + 1) + 1 ≤ E.card := by omega
      rcases ih (r + 1) s (by omega) E hE with ⟨C, hCE, hC, hCm⟩ | ⟨D, hDE, hD, hDm⟩
      · exact Or.inl ⟨C, hCE.trans (filter_subset _ _), hC, hCm⟩
      · have hDne : D.Nonempty := by rw [← card_pos]; omega
        set p := D.min' hDne with hpdef
        have hpD : p ∈ D := D.min'_mem hDne
        have hpmin : ∀ d ∈ D, p ≤ d := fun d hd => D.min'_le d hd
        have hpE := hDE hpD
        simp only [E, mem_filter] at hpE
        obtain ⟨C, hCX, hC, hCm, hpC, hpmax⟩ := hpE.2
        have hCne : (C.erase p).Nonempty := by
          rw [← card_pos, card_erase_of_mem hpC]; omega
        have hDne' : (D.erase p).Nonempty := by
          rw [← card_pos, card_erase_of_mem hpD]; omega
        set q := (C.erase p).max' hCne
        set t := (D.erase p).min' hDne'
        have hqC' := (C.erase p).max'_mem hCne
        have htD' := (D.erase p).min'_mem hDne'
        rw [mem_erase] at hqC' htD'
        have hqp : q < p := lt_of_le_of_ne (hpmax q hqC'.2) hqC'.1
        have hpt : p < t := lt_of_le_of_ne (hpmin t htD'.2) (Ne.symm htD'.1)
        have hqmax : ∀ c ∈ C, c ≠ p → c ≤ q := fun c hc hcp =>
          (C.erase p).le_max' c (mem_erase.mpr ⟨hcp, hc⟩)
        have htmin : ∀ d ∈ D, d ≠ p → t ≤ d := fun d hd hdp =>
          (D.erase p).min'_le d (mem_erase.mpr ⟨hdp, hd⟩)
        have hDX : D ⊆ X := hDE.trans (filter_subset _ _)
        cases hv : h q p t
        · right
          refine ⟨insert q D, insert_subset (hCX hqC'.2) hDX, ?_,
            cap_extend hs hDm hpD hpmin htD'.2 hpt htmin hqp hv⟩
          rw [card_insert_of_notMem (fun hq => absurd (hpmin q hq) (not_le.mpr hqp)), hD]
        · left
          refine ⟨insert t C, insert_subset (hDX htD'.2) hCX, ?_,
            cup_extend hs hCm hpC hpmax hqC'.2 hqp hqmax hpt hv⟩
          rw [card_insert_of_notMem (fun ht => absurd (hpmax t ht) (not_le.mpr hpt)), hC]

end SignotopeCupCap

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro r s N h hsig
  have hs : SignotopeCupCap.Sig h := hsig
  rcases SignotopeCupCap.es hs (r + s) r s rfl Finset.univ (by simp [N]) with
    ⟨C, -, hC, hCm⟩ | ⟨D, -, hD, hDm⟩
  · exact Or.inl ⟨C, hC, hCm⟩
  · exact Or.inr ⟨D, hD, hDm⟩
