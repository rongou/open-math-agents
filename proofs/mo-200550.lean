import OMAStatements.S_mo_200550
import Mathlib

theorem OMA.aux_200550 : ∀ (b : ℕ) (l : List Bool), l.length ≤ b →
    ∃ w : Fin b → Option Bool, (List.ofFn w).reduceOption = l := by
  intro b
  induction b with
  | zero =>
    intro l hl
    refine ⟨Fin.elim0, ?_⟩
    have h0 : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    simp [h0]
  | succ b ih =>
    intro l hl
    cases l with
    | nil =>
      obtain ⟨w, hw⟩ := ih [] (Nat.zero_le _)
      refine ⟨Fin.cons none w, ?_⟩
      rw [List.ofFn_cons, List.reduceOption_cons_of_none, hw]
    | cons a l =>
      obtain ⟨w, hw⟩ := ih l (by simpa using hl)
      refine ⟨Fin.cons (some a) w, ?_⟩
      rw [List.ofFn_cons, List.reduceOption_cons_of_some, hw]

theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  intro data hex
  refine ⟨?_, ?_⟩
  · intro b c hc x hx
    simp only [OMA.S_mo_200550.search, Finset.mem_filter] at hc
    have h := hc.2 hx
    rw [Finset.mem_image] at h
    obtain ⟨w, -, hw⟩ := h
    exact ⟨_, hw⟩
  · obtain ⟨c, hc⟩ := hex
    choose! w hw using hc
    obtain ⟨B1, hB1⟩ : ∃ B, ∀ x ∈ data, (w x).length ≤ B :=
      ⟨∑ x ∈ data, (w x).length, fun x hx =>
        Finset.single_le_sum (f := fun x => (w x).length) (fun _ _ => Nat.zero_le _) hx⟩
    obtain ⟨B2, hB2⟩ : ∃ B, ∀ r j, (c r j).natAbs ≤ B :=
      ⟨∑ r, ∑ j, (c r j).natAbs, fun r j =>
        le_trans
          (Finset.single_le_sum (f := fun j => (c r j).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j))
          (Finset.single_le_sum (f := fun r => ∑ j, (c r j).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ r))⟩
    refine ⟨B1 + B2, c, ?_⟩
    simp only [OMA.S_mo_200550.search, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun r j => ⟨(c r j + (B1 + B2 : ℕ)).toNat, ?_, ?_⟩, ?_⟩
    · have h1 := hB2 r j
      omega
    · have h1 := hB2 r j
      omega
    · intro x hx
      rw [Finset.mem_image]
      obtain ⟨v, hv⟩ := OMA.aux_200550 (B1 + B2) (w x)
        (le_trans (hB1 x hx) (Nat.le_add_right _ _))
      exact ⟨v, Finset.mem_univ _, by rw [hv]; exact hw x hx⟩
