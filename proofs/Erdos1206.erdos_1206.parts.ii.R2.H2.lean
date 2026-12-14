import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R2

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R2.H2 := by
  intro K N0 hK g S hS
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (cofinite : Filter ℕ)
  rw [Nat.cofinite_eq_atTop] at hU
  refine ⟨{a | ∀ᶠ n in U, a ∈ S n}, fun a ha b hb c hc d hd => ?_, fun N hN => ?_⟩
  · obtain ⟨n, h1, h2, h3, h4⟩ := (ha.and (hb.and (hc.and hd))).exists
    exact (hS n).2.1 a h1 b h2 c h3 d h4
  obtain ⟨n, hn, h⟩ := (Eventually.and (hU (eventually_ge_atTop N)) ((eventually_all_finset (Finset.range N)).2 fun a _ => show ∀ᶠ n in U, (a ∈ S n ↔ a ∈ {a | ∀ᶠ n in U, a ∈ S n}) from
    if h : ∀ᶠ n in U, a ∈ S n then h.mono fun n h' => iff_of_true h' h else (Ultrafilter.eventually_not.2 h).mono fun n h' => iff_of_false h' h)).exists
  rw [← Finset.filter_congr h]
  exact (hS n).2.2 N hN (hn.trans (hS n).1)
