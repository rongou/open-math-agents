import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R2_H1_R1

open Real Filter

/-- Quantitative interval van der Waerden bound at a polynomially smaller scale. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) < 16 * log (N : ℝ) ^ (2 + ε) →
      ∃ M : ℕ, 4 * M ^ 3 ≤ N ∧ 0 < M ∧
        ∀ b : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < M ∧
          ∀ j : Fin k, b (a + j.val * d) = b a

/-- Count affine copies of the interval, bounding the multiplicity of each witness
by the choices of its internal start and internal step. -/
def H2 : Prop :=
  ∀ k M N q : ℕ, 3 ≤ k → 0 < M → 4 * M ^ 3 ≤ N →
    (∀ b : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < M ∧
      ∀ j : Fin k, b (a + j.val * d) = b a) →
    ∀ c : ℕ → Fin q,
      N ≤ (((Finset.range N) ×ˢ (Finset.range N)).filter fun p =>
        p.2 ≠ 0 ∧ ∀ j : Fin k, c ((p.1 + j.val * p.2) % N) = c p.1).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R2.H1 := by
  rintro ⟨ε, hε, hinterval⟩ hcount
  refine ⟨ε, hε, ?_⟩
  intro k hk hmod
  filter_upwards [hinterval k hk hmod] with N hN
  intro q hq
  obtain ⟨M, hsize, hpos, hmono⟩ := hN q hq
  exact hcount k M N q hk hpos hsize hmono

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R2_H1_R1
