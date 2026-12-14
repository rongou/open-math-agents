import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1

open Filter Real

/-- The quantitative extremal bound for progression-free sets in prime fields. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ B : Finset (ZMod p),
    (∀ xy ∈ B.offDiag, ¬ ∀ i : Fin k,
      xy.1 + (i.val : ZMod p) * (xy.2 - xy.1) ∈ B) →
    (B.card : ℝ) * (3 * (log p) ^ 4) < p

/-- The independent set bound for a graph specified by ordered edges.
For a uniformly random vertex order, take vertices preceding all their
neighbors, and apply Cauchy-Schwarz to the reciprocal closed degrees. -/
def H2 : Prop :=
  ∀ (p : ℕ) (A : Finset (ZMod p)) (E : Finset (ZMod p × ZMod p)),
    E ⊆ A.offDiag → ∃ B ⊆ A, (∀ xy ∈ B.offDiag, xy ∉ E) ∧
      A.card ^ 2 ≤ B.card * (A.card + 2 * E.card)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2.H1 := by
  classical
  intro hext hind k hk
  filter_upwards [hext k hk, eventually_gt_atTop 1] with p he hp
  intro hprime A hA
  let E := A.offDiag.filter (fun xy ↦ ∀ i : Fin k,
    xy.1 + (i.val : ZMod p) * (xy.2 - xy.1) ∈ A)
  change p ≤ E.card
  by_contra! hfew
  obtain ⟨B, hBA, hB, hsize⟩ := hind p A E (Finset.filter_subset ..)
  have hsmall := he hprime B (by
    intro xy hxy hall
    apply hB xy hxy
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hBA hx, hBA hy, hne⟩,
      fun i ↦ hBA (hall i)⟩)
  haveI : NeZero p := ⟨by omega⟩
  have hcard : A.card ≤ p := by simpa using A.card_le_univ
  have hbound : (A.card : ℝ) ^ 2 ≤ B.card * (3 * (p : ℝ)) := by
    exact_mod_cast hsize.trans (Nat.mul_le_mul_left B.card (show A.card + 2 * E.card ≤ 3 * p by omega))
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hl := Real.log_pos hp'
  have hd := (div_le_iff₀ (sq_pos_of_pos hl)).mp hA
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (p : ℝ)) hd 2
  have hc := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ (log p) ^ 4)
  have ht := mul_lt_mul_of_pos_right hsmall (by linarith : 0 < (p : ℝ))
  nlinarith only [hs, hc, ht]

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1
