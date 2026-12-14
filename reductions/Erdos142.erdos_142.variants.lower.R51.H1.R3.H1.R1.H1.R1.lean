import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1

open Filter

/-- Random integer translates of a dense set cover the interval. Assign
each point the index of one translate covering it. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) →
    (2 : ℝ) ^ m ≤ A.card * (m + 1 : ℝ) ^ 4 →
    ∃ c : ℕ → Fin ((m + 1) ^ 6), ∃ t : Fin ((m + 1) ^ 6) → ℤ,
      ∀ x ∈ Finset.Icc 1 (2 ^ m : ℕ), ∃ y ∈ A, (y : ℤ) = x + t (c x)

/-- A quantitative multicolor van der Waerden bound on dyadic intervals. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 →
    ∀ᶠ m : ℕ in atTop, ∀ c : ℕ → Fin ((m + 1) ^ 6),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1.H1 := by
  intro cover mono k hk hr
  filter_upwards [cover, mono k hk hr] with m hcover hmono
  intro A hA hfree
  by_contra! hmass
  obtain ⟨c, t, ht⟩ := hcover A hA hmass
  obtain ⟨a, d, hd, hap⟩ := hmono c
  have ha : a ∈ Finset.Icc 1 (2 ^ m) := by
    simpa using (hap 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := ht a ha
  obtain ⟨i, hi, hmiss⟩ := hfree b d hd
  obtain ⟨hx, hc⟩ := hap i hi
  obtain ⟨y, hy, he⟩ := ht _ hx
  rw [hc] at he
  push_cast at he
  have heq : y = b + i * d := by exact_mod_cast (show (y : ℤ) = b + (i : ℤ) * d by linarith)
  exact hmiss (heq ▸ hy)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1
