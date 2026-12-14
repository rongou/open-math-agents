import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2

/-! Extract a positive common difference by bounding the constant progressions. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2_H1_R1

open Finset Real

/-- A quantitative Varnavides estimate, counting also constant progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ B : ℕ, ∀ N q : ℕ, 0 < q →
    ∀ A ⊆ Icc 1 N, (N : ℝ) / q ≤ (A.card : ℝ) →
    let pairs := (A ×ˢ Icc 0 N).filter
      (fun p => ∀ j < k, p.1 + j * p.2 ∈ A)
    (N : ℝ) ^ 2 / exp ((2 + log q) ^ B) ≤ (pairs.card : ℝ)

/-- Increasing the exponent makes the quadratic count exceed the diagonal. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ N q : ℕ, 0 < q →
    exp ((2 + log q) ^ C) ≤ N →
    (N : ℝ) < (N : ℝ) ^ 2 / exp ((2 + log q) ^ B)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2.H1 := by
  intro count threshold k hk
  obtain ⟨B, hB⟩ := count k hk
  obtain ⟨C, hC⟩ := threshold B
  refine ⟨C, ?_⟩
  intro N q hq hN A hA hdensity
  classical
  let pairs := (A ×ˢ Icc 0 N).filter
    (fun p => ∀ j < k, p.1 + j * p.2 ∈ A)
  have hmany : (N : ℝ) < (pairs.card : ℝ) :=
    (hC N q hq hN).trans_le (hB N q hq A hA hdensity)
  by_contra! habs
  have hsub : pairs ⊆ (Icc 1 N) ×ˢ ({0} : Finset ℕ) := by
    intro p hp
    obtain ⟨hmem, hprog⟩ := mem_filter.mp hp
    refine mem_product.mpr ⟨hA (mem_product.mp hmem).1, ?_⟩
    apply mem_singleton.mpr
    by_contra hn
    obtain ⟨j, hj, hbad⟩ := habs p.1 p.2 (Nat.pos_of_ne_zero hn)
    exact hbad (hprog j hj)
  have hsmall : pairs.card ≤ N := by simpa using card_le_card hsub
  exact (not_lt_of_ge (by exact_mod_cast hsmall : (pairs.card : ℝ) ≤ N)) hmany

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2_H1_R1
