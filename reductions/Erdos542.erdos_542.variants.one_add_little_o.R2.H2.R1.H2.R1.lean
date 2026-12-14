import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1

-- Reduction Erdos542.erdos_542.variants.one_add_little_o.R2.H2.R1.H2.R1 of step Erdos542.erdos_542.variants.one_add_little_o.R2.H2.R1.H2
-- Credit: @tomo3141592653

/-!
The step asks for the window bound for every cutoff `K ≥ 8`. It splits at `K = 300`.

* `H1` (`8 ≤ K ≤ 300`) is finite: a residue-weight certificate (weights on sub-bands `⌊2n/m⌋` and on
  `gcd(m, 6)`, every local cover at least one, logarithmic mass at most `6`) for `K = 300` settles every
  smaller cutoff at once. Builds on @KagariLinghuasdo's transfer lemma (note #909295).
* `H2` (`K > 300`) is the window bound uniformly in the cutoff, the open core. For large `K` the covers
  of the far bands and the logarithmic mass become the same quantity, so a certificate of fixed size is
  pinned at mass one; a certificate with mass at most `6(1+η)` for every `K` would be enough.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ K : ℕ, 8 ≤ K → K ≤ 300 → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → (∀ a ∈ A, n < K * a) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η

def H2 : Prop :=
  ∀ K : ℕ, 301 ≤ K → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → (∀ a ∈ A, n < K * a) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1.H2 := by
  intro h1 h2 K hK8 η hη
  by_cases hK : K ≤ 300
  · exact h1 K hK8 hK η hη
  · exact h2 K (by omega) η hη

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R1
