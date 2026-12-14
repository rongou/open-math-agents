import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2_H1_R1

open Filter Real

/-- Random cyclic translates cover all residues after a logarithmic
overhead on the reciprocal density. Record one covering index per point. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.range (4*N+1) →
    (N : ℝ) ≤ (log N)^4 * A.card →
    ∃ r : ℕ, (r : ℝ) ≤ 10 * (log N)^5 ∧
      ∃ t : Fin r → ℕ, ∃ c : ℕ → Fin r,
        ∀ x < 4*N+1, (x + t (c x)) % (4*N+1) ∈ A

/-- A quantitative multicolor van der Waerden bound on an interval. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) → ∀ᶠ N : ℕ in atTop,
    ∀ r : ℕ, (r : ℝ) ≤ 10 * (log N)^5 → ∀ c : ℕ → Fin r,
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a+j*d < 4*N+1 ∧ c (a+j*d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2.H1 := by
  intro cover ramsey k hk hmod
  filter_upwards [cover, ramsey k hk hmod] with N hcover hramsey
  intro A hsub hcard
  obtain ⟨r, hr, t, c, ht⟩ := hcover A hsub hcard
  obtain ⟨a, d, hd, hprog⟩ := hramsey r hr c
  have hbound := (hprog 1 (by omega)).1
  simp only [one_mul] at hbound
  refine ⟨a + t (c a), d, hd, by omega, ?_⟩
  intro j hj
  obtain ⟨hlt, hcolor⟩ := hprog j hj
  have hmem := ht (a+j*d) hlt
  rw [hcolor] at hmem
  simpa only [Nat.add_right_comm a (t (c a)) (j*d)] using hmem

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2_H1_R1
