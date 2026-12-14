import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R1

open Filter Real

/-- A short interval forces a monochromatic triple. Quantitative Roth bounds
give an interval length quasipolynomial in the number of colours. -/
def H1 : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ 4 * log (N : ℝ) ^ (3 : ℝ) →
      ∃ M : ℕ, 0 < M ∧ 4 * M ≤ N ∧
        16 * (q : ℝ) * (M : ℝ)^3 < exp (log (N : ℝ) ^ γ) ∧
        ∀ b : ℕ → Fin q, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + 2*d ≤ M ∧
          b a = b (a+d) ∧ b a = b (a+2*d)

/-- Count triples inside all affine copies of the short interval. A fixed
triple occurs in at most M squared copies, by choosing its two indices. -/
def H2 : Prop :=
  ∀ N M q : ℕ, 0 < M → 4 * M ≤ N → 0 < q →
    (∀ b : ℕ → Fin q, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ a + 2*d ≤ M ∧
      b a = b (a+d) ∧ b a = b (a+2*d)) →
    ∀ c : ℕ → Fin q, ∃ j : Fin q,
      let A := (Finset.Icc 1 N).filter fun x => c x = j
      (N : ℝ)^2 / (16 * (q : ℝ) * (M : ℝ)^3) ≤
        (((A ×ˢ Finset.Icc 1 N).filter fun p =>
          p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2.H1 := by
  intro hshort hcount γ hγ
  filter_upwards [hshort γ hγ] with N hN
  intro q hq c
  have hpos : 0 < q := Nat.zero_lt_of_lt (c 0).isLt
  obtain ⟨M, hM, hfit, hsmall, hforced⟩ := hN q hpos hq
  obtain ⟨j, hj⟩ := hcount N M q hM hfit hpos hforced c
  refine ⟨_, Finset.filter_subset _ _, ⟨j, fun x hx => (Finset.mem_filter.mp hx).2⟩, ?_⟩
  have hNpos : 0 < N := by omega
  exact lt_of_lt_of_le (div_lt_div_of_pos_left (by positivity) (by positivity) hsmall) hj

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R1
