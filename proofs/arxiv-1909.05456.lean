import OMAStatements.S_arxiv_1909_05456
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ htr P hP g
  have hne : ∀ B ∈ P.parts, B.Nonempty := fun B hB => P.nonempty_of_mem_parts hB
  have hsame : ∀ B ∈ P.parts, ∀ B' ∈ P.parts, B'.card = B.card := by
    intro B hB B' hB'
    obtain ⟨x, hx⟩ := hne B hB
    obtain ⟨y, hy⟩ := hne B' hB'
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G x y
    have hmem : y ∈ B.image (fun z => h • z) := Finset.mem_image.2 ⟨x, hx, hh⟩
    have heq : B.image (fun z => h • z) = B' := P.eq_of_mem_parts (hP h B hB) hB' hmem hy
    rw [← heq, Finset.card_image_of_injective _ (MulAction.injective h)]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, div_zero]
    positivity
  obtain ⟨x0⟩ : Nonempty Ω := Fintype.card_pos_iff.mp hpos
  obtain ⟨B0, hB0, -⟩ := P.exists_mem (Finset.mem_univ x0)
  have hcard : Fintype.card Ω = P.parts.card * B0.card := by
    have := P.sum_card_parts
    rw [Finset.sum_congr rfl (fun B hB => hsame B0 hB0 B hB), Finset.sum_const, smul_eq_mul,
      Finset.card_univ] at this
    exact this.symm
  have hfix : (Finset.univ.filter (fun x : Ω => g • x = x)).card ≤
      (P.parts.filter (fun B => B.image (fun x => g • x) = B)).card * B0.card := by
    calc (Finset.univ.filter (fun x : Ω => g • x = x)).card
        ≤ ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).biUnion id).card := by
          apply Finset.card_le_card
          intro x hx
          have hfx : g • x = x := (Finset.mem_filter.1 hx).2
          obtain ⟨B, hB, hxB⟩ := P.exists_mem (Finset.mem_univ x)
          refine Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨hB, ?_⟩, hxB⟩
          exact P.eq_of_mem_parts (hP g B hB) hB (Finset.mem_image.2 ⟨x, hxB, hfx⟩) hxB
      _ ≤ ∑ B ∈ P.parts.filter (fun B => B.image (fun x => g • x) = B), (id B).card :=
          Finset.card_biUnion_le
      _ = _ := by
          simp only [id]
          rw [Finset.sum_congr rfl (fun B hB => hsame B0 hB0 B (Finset.mem_filter.1 hB).1),
            Finset.sum_const, smul_eq_mul]
  have hb : 0 < B0.card := Finset.card_pos.2 (hne B0 hB0)
  have hp : 0 < P.parts.card := Finset.card_pos.2 ⟨B0, hB0⟩
  rw [hcard]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) ≤
      ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) * B0.card := by
    exact_mod_cast hfix
  have h2 : (0 : ℚ) ≤ P.parts.card := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]
