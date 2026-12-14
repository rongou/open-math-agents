import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R2

open Filter Real

/-- Quantitative Roth bound applied to a largest colour class on a short interval. -/
def H1 : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, ∀ q : ℕ, 0 < q → ∃ M : ℕ,
    0 < M ∧ (M : ℝ) ≤ exp (C * (log (2 * (q : ℝ))) ^ k) ∧
    ∀ b : ℕ → Fin q, ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 2*d ≤ M ∧
      b a = b (a+d) ∧ b a = b (a+2*d)

/-- Count affine copies of the short interval, bound the multiplicity of each
witness by the number of pairs of internal positions, and pigeonhole colours. -/
def H2 : Prop :=
  ∀ N M q : ℕ, 0 < M → 4*M ≤ N → 0 < q →
    (∀ b : ℕ → Fin q, ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 2*d ≤ M ∧
      b a = b (a+d) ∧ b a = b (a+2*d)) →
    ∀ c : ℕ → Fin q, ∃ j : Fin q,
      let A := (Finset.Icc 1 N).filter (fun x => c x = j)
      (N : ℝ)^2 / (16 * (q : ℝ) * (M : ℝ)^3) ≤
        (((A ×ˢ Finset.Icc 1 N).filter fun p =>
          p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A).card : ℝ)

/-- Any fixed power of the iterated logarithm is negligible against a
positive power of the logarithm, even after the counting losses. -/
def H3 : Prop :=
  ∀ (C : ℝ) (k : ℕ) (γ : ℝ), 0 < γ → ∀ᶠ N : ℕ in atTop,
    ∀ q M : ℕ, 0 < q → 0 < M → (q : ℝ) ≤ 4 * log (N : ℝ) ^ (3 : ℝ) →
    (M : ℝ) ≤ exp (C * (log (2 * (q : ℝ))) ^ k) →
    4*M ≤ N ∧ 16 * (q : ℝ) * (M : ℝ)^3 < exp (log (N : ℝ) ^ γ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2.H1 := by
  rintro ⟨C, k, hshort⟩ hcount hscale γ hγ
  filter_upwards [hscale C k γ hγ] with N hN
  intro q hq c
  have hpos : 0 < q := (c 0).isLt |> lt_of_le_of_lt (Nat.zero_le _)
  obtain ⟨M, hM, hsize, hlocal⟩ := hshort q hpos
  obtain ⟨hfit, hloss⟩ := hN q M hpos hM hq hsize
  obtain ⟨j, hj⟩ := hcount N M q hM hfit hpos hlocal c
  refine ⟨_, Finset.filter_subset _ _, ⟨j, fun x hx => (Finset.mem_filter.mp hx).2⟩, ?_⟩
  have hNpos : 0 < N := by omega
  exact lt_of_lt_of_le (div_lt_div_of_pos_left (by positivity) (by positivity) hloss) hj

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R2
