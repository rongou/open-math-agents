import OMAStatements.S_mo_485133
import Mathlib
open OMA.S_mo_485133

theorem OMA.solution : type_of% @OMA.S_mo_485133.main := by
  intro n G inst hd
  suffices aux : ∀ k (s : Finset (Fin n)), s.card ≤ k → ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → paint G k s u ≠ paint G k s v by
    exact fun u v => aux n _ (by simp) u (by simp) v (by simp)
  intro k
  induction k with
  | zero =>
    intro s h u hu
    have := Finset.card_pos.mpr (show s.Nonempty from ⟨u,hu⟩)
    omega
  | succ k ih =>
    intro s h u hu v hv huv
    obtain ⟨w,hw,hdw⟩ := hd s ⟨u,hu⟩
    have he : (easy G s).Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw,hdw⟩⟩
    let a := (easy G s).min' he
    have ha : a ∈ easy G s := Finset.min'_mem _ _
    obtain ⟨has,had⟩ := Finset.mem_filter.mp ha
    let c := paint G k (s.erase a)
    let t := s.filter (G.Adj a)
    let f := Finset.univ \ t.image c
    have hs : t.card ≤ 3 := had
    have hc := Finset.card_image_le (s := t) (f := c)
    have hl : (t.image c).card < (Finset.univ : Finset (Fin 4)).card := by simp; omega
    obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
    have hf : f.Nonempty := ⟨i, Finset.mem_sdiff.mpr ⟨hi,hn⟩⟩
    let b := f.min' hf
    have hb : b ∉ t.image c := (Finset.mem_sdiff.mp (f.min'_mem hf)).2
    have hnbr : ∀ w ∈ s, G.Adj a w → b ≠ c w := by
      intro z hz haz eq
      apply hb
      rw [eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,haz⟩)
    simp only [paint, dif_pos he]
    change Function.update c a (if h : f.Nonempty then f.min' h else 0) u ≠ Function.update c a (if h : f.Nonempty then f.min' h else 0) v
    rw [dif_pos hf]
    by_cases eu : u = a
    · subst u
      have ev : v ≠ a := (G.ne_of_adj huv).symm
      simpa [Function.update, ev, b] using hnbr v hv huv
    · by_cases ev : v = a
      · subst v
        simpa [Function.update, eu, b] using (hnbr u hu huv.symm).symm
      · have hk : (s.erase a).card ≤ k := by rw [Finset.card_erase_of_mem has]; omega
        simpa [Function.update, eu, ev, c] using ih _ hk u (Finset.mem_erase.mpr ⟨eu,hu⟩) v (Finset.mem_erase.mpr ⟨ev,hv⟩) huv
