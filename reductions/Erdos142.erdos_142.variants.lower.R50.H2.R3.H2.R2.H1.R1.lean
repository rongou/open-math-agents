import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R1

open Real

-- At a quasipolynomial scale, every progression-free subset has density below 1/q.
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, 1 ≤ C ∧ ∀ q : ℕ, 0 < q →
    ∃ M : ℕ, (M : ℝ) ≤ exp (C * (2 + log (q + 1 : ℝ)) ^ C) ∧
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) → q * A.card < M

-- One monochromatic subset has at least the average color-class size.
def H2 : Prop :=
  ∀ q M : ℕ, 0 < q → ∀ f : ℕ → Fin q,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 M ∧ M ≤ q * A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, f x = f y

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2.H1 := by
  intro hext hpart k hk
  obtain ⟨C, hC, h⟩ := hext k hk
  refine ⟨C, hC, fun q => ?_⟩
  by_cases hq : 0 < q
  · obtain ⟨M, hb, hsmall⟩ := h q hq
    refine ⟨M, hb, fun f => ?_⟩
    obtain ⟨A, hsub, hcard, hmono⟩ := hpart q M hq f
    have hap : ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
      by_contra hn
      exact (Nat.not_lt_of_ge hcard) (hsmall A hsub hn)
    obtain ⟨a, d, hd, hi⟩ := hap
    have ha : a ∈ A := by simpa using hi 0 (by omega)
    exact ⟨a, d, (Finset.mem_Icc.mp (hsub ha)).1, hd,
      (Finset.mem_Icc.mp (hsub (hi (k - 1) (by omega)))).2,
      fun i h_i => hmono _ (hi i h_i) _ ha⟩
  · refine ⟨0, by simpa only [Nat.cast_zero] using (Real.exp_pos _).le, fun f => ?_⟩
    exact False.elim (by have := (f 0).isLt; omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R1
