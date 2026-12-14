import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1

open Filter

/- The largest fiber of a coloring of a finite interval meets the average. -/
def H1 : Prop :=
  ∀ (L r : ℕ) (f : ℕ → Fin r), ∃ c : Fin r,
    L ≤ r * ((Finset.Icc 1 L).filter (fun x => f x = c)).card

/- The inverse fourth logarithmic power saving is a consequence of the
quasipolynomial upper bound for progression-free subsets of an interval. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ L : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 L →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    Real.log (L : ℝ) ^ (4 : ℕ) * A.card < L

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2.H2 := by
  classical
  intro havg hext k hk
  filter_upwards [hext k hk] with L hL
  intro r hr f
  obtain ⟨c, hc⟩ := havg L r f
  let A := (Finset.Icc 1 L).filter (fun x => f x = c)
  have hcard : (L : ℝ) ≤ (r : ℝ) * A.card := by exact_mod_cast hc
  have hdense := hcard.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg A.card))
  have hprog : ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
    by_contra! h
    exact (not_lt_of_ge hdense) (hL A (Finset.filter_subset ..) h)
  obtain ⟨a, d, hd, hi⟩ := hprog
  have ha : a ∈ A := by simpa using hi 0 (by omega)
  refine ⟨a, d, hd, ?_⟩
  intro i hik
  obtain ⟨hx, hcolor⟩ := Finset.mem_filter.mp (hi i hik)
  exact ⟨hx, hcolor.trans (Finset.mem_filter.mp ha).2.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1
