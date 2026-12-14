import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1

open Real

/-- A Varnavides bound counting progressions including the diagonal. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ B : ℕ, ∀ N r : ℕ, 0 < N → 0 < r →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N ≤ r * S.card →
      ∃ P : Finset (ℕ × ℕ),
        (N : ℝ)^2 ≤ exp (B * (1 + log (r : ℝ))^B) * P.card ∧
        ∀ p ∈ P, p.1 ∈ S ∧ ∀ i < k, p.1 + i * p.2 ∈ S

/-- The logarithmic budget makes the counting bound exceed the diagonal. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ N r : ℕ, 0 < N → 0 < r →
    C * (1 + log (r : ℝ))^C ≤ log (N : ℝ) →
      exp (B * (1 + log (r : ℝ))^B) * N < (N : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1.H1 := by
  intro hcount hbudget k hk
  obtain ⟨B, hB⟩ := hcount k hk
  obtain ⟨C, hC, hlarge⟩ := hbudget B
  refine ⟨C, hC, ?_⟩
  intro N r hN hr hlog S hS hdensity
  obtain ⟨P, hmass, hprog⟩ := hB N r hN hr S hS hdensity
  by_contra hnone
  have hzero (p) (hp : p ∈ P) : p.2 = 0 := by
    by_contra h
    exact hnone ⟨p.1, p.2, Nat.pos_of_ne_zero h, (hprog p hp).2⟩
  have hsub : P ⊆ S ×ˢ ({0} : Finset ℕ) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨(hprog p hp).1, by simp [hzero p hp]⟩
  have hcard : P.card ≤ N := calc
    P.card ≤ _ := Finset.card_le_card hsub
    _ = S.card := by simp
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
    _ = N := by simp
  exact (not_le_of_gt (hlarge N r hN hr hlog))
    (hmass.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (exp_pos _).le))

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1
