import OMAReductions.R_Green72_no_k_in_line_big_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Green72_no_k_in_line_big_R1.H2 := by
  intro k N s hk hs hp
  have hb (i) (h : i ∈ s) : i.1 < N ∧ i.2 < N := by simpa using hs h
  refine ⟨hb, fun t hts htc hcol => ?_⟩
  obtain ⟨p, hp', q, hq, hne⟩ := one_lt_card.1 (by omega : 1 < t.card)
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by exact ⟨p, hp', rfl⟩)).1 hcol
  obtain ⟨r, hr⟩ := hv _ ⟨q, hq, rfl⟩
  have := hb p (hts hp')
  have := hb q (hts hq)
  refine absurd ((card_le_card fun i hi => mem_filter.2 ⟨hts hi, ?_⟩).trans (hp ((q.2 : ℤ) - p.2) ((p.1 : ℤ) - q.1) (((q.2 : ℤ) - p.2) * p.1 + ((p.1 : ℤ) - q.1) * p.2) ?_ (by omega) (by omega) (by omega) (by omega))) (by omega)
  · obtain ⟨u, hu⟩ := hv _ ⟨i, hi, rfl⟩
    simp [Prod.ext_iff] at hu hr
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hu.1, hu.2, hr.1, hr.2]
    ring
  · by_contra!
    exact hne (Prod.ext (by omega) (by omega))
