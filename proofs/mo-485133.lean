import OMAStatements.S_mo_485133
import Mathlib
open Finset OMA.S_mo_485133

theorem OMA.solution : type_of% @OMA.S_mo_485133.main := by
  intro n G _ hd
  suffices ∀ k (s : Finset (Fin n)), s.card ≤ k → ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → paint G k s u ≠ paint G k s v from
    fun u v => this n _ (by simp) u (by simp) v (by simp)
  intro k
  induction k with
  | zero => simp_all
  | succ k ih =>
    intro s h u hu v hv huv
    obtain ⟨w, hw, hdw⟩ := hd s ⟨u, hu⟩
    have he : (easy G s).Nonempty := ⟨w, mem_filter.2 ⟨hw, hdw⟩⟩
    obtain ⟨has, had⟩ := mem_filter.1 ((easy G s).min'_mem he)
    set a := (easy G s).min' he
    set c := paint G k (s.erase a)
    set t := s.filter (G.Adj a)
    have hf : (univ \ t.image c).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
      intro h
      have := card_le_card h
      have := card_image_le (s := t) (f := c)
      simp at *
      omega
    have hb (w) (hw : w ∈ s) (h : G.Adj a w) : (univ \ t.image c).min' hf ≠ c w := fun e =>
      (mem_sdiff.1 (min'_mem _ hf)).2 (e ▸ mem_image_of_mem _ (mem_filter.2 ⟨hw, h⟩))
    simp only [paint, dif_pos he, dif_pos hf, Function.update_apply]
    split_ifs with eu ev ev
    · exact (G.ne_of_adj huv (eu.trans ev.symm)).elim
    · subst eu; exact hb v hv huv
    · subst ev; exact (hb u hu huv.symm).symm
    · exact ih _ (by rw [card_erase_of_mem has]; omega) u (mem_erase.2 ⟨eu, hu⟩) v (mem_erase.2 ⟨ev, hv⟩) huv
