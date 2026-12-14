import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1

/-- A logarithmic number of translates per inverse density suffices to cover
an interval. Assign each point to a covering translate and translate back. -/
def H1 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), (∀ x ∈ S, Nat.log2 x = m) → S.Nonempty →
    ∃ (r : ℕ) (c : ℕ → Fin r) (t : Fin r → ℤ),
      (r : ℝ) * S.card ≤ 8 * ((m : ℝ) + 1) * 2 ^ m ∧
      ∀ x : ℕ, x < 2 ^ m → ∃ y ∈ S, (y : ℤ) = x + t (c x)

/-- Quantitative multicolour van der Waerden hypothesis at dyadic lengths. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∃ B : ℝ, 0 < B ∧
    ∀ (m r : ℕ) (c : ℕ → Fin r), B * r < ((m : ℝ) + 1) ^ 5 →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i*d < 2 ^ m ∧ c (a + i*d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2.H1 := by
  intro cover mono k hk he
  obtain ⟨B, hB, hm⟩ := mono k hk he
  refine ⟨8 * B, by positivity, ?_⟩
  intro m S hs hf
  by_cases hn : S.Nonempty
  · obtain ⟨r,c,t,hr,ht⟩ := cover m S hs hn
    have hl : ((m : ℝ) + 1) ^ 5 ≤ B * r := by
      by_contra! h
      obtain ⟨a,d,hd,ha⟩ := hm m r c h
      have ha0 := (ha 0 (by omega)).1
      simp at ha0
      obtain ⟨b,hb,heb⟩ := ht a ha0
      apply hf
      refine ⟨b,d,hd,?_⟩
      intro i hi
      obtain ⟨hx,hc⟩ := ha i hi
      obtain ⟨y,hy,hey⟩ := ht _ hx
      rw [hc] at hey
      have eq : (y : ℤ) = ((b + i*d : ℕ) : ℤ) := by push_cast at hey ⊢; linarith
      exact (show y = b + i*d by exact_mod_cast eq) ▸ hy
    have h := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg S.card)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr hB.le)
    apply (le_div_iff₀ (by positivity)).2
    apply (le_of_mul_le_mul_right _ (show 0 < (m : ℝ) + 1 by positivity))
    convert h using 1 <;> ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    positivity

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R1
