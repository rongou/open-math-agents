import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R13

/-- Cover an interval by translates of a dense set. Random shifts from an
interval of twice its length give the logarithmic covering overhead. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) →
    4 ^ j < j ^ 2 * S.card →
    ∃ c : ℕ → Fin (4 * j ^ 3), ∃ t : Fin (4 * j ^ 3) → ℕ,
      ∀ x ∈ Finset.Icc 1 (4 ^ j), ∃ y ∈ S, x + t (c x) = y + 4 ^ j

/-- Quantitative multicolor van der Waerden estimate at cubic color growth. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∀ᶠ j : ℕ in atTop,
    ∀ c : ℕ → Fin (4 * j ^ 3), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2.H1 := by
  intro cover ramsey k hk hmod
  filter_upwards [cover, ramsey k hk hmod] with j hj hr
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer (k := k) (by omega) (4 ^ j)
  rw [he]
  by_contra! hdense
  obtain ⟨c, t, ht⟩ := hj S hS hdense
  obtain ⟨a, d, hd, ha⟩ := hr c
  obtain ⟨b, _, hb⟩ := ht a (by simpa using (ha 0 (by omega)).1)
  apply (apFree_iff (by omega)).mp hf
  refine ⟨b, d, hd, ?_⟩
  intro i hi
  obtain ⟨y, hy, heq⟩ := ht _ (ha i hi).1
  rw [(ha i hi).2] at heq
  have : b + i * d = y := by omega
  simpa [this] using hy

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1_H2_R2_H1_R1
