import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2

open Erdos142 Filter Real

/-- Summing the extremal cardinality bound over the fibers of a coloring. -/
def H1 : Prop :=
  ∀ (k N q : ℕ) (f : ℕ → Fin q),
    (∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ f x = j}.IsAPOfLengthFree k) →
    N ≤ q * r k N

/-- The fixed fourth logarithmic moment of the extremal density eventually
falls below one, by the quasipolynomial progression bound. -/
def H2 : Prop :=
  ∀ k : ℕ, Nat.Prime k → 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    log (N : ℝ) ^ 4 * (r k N : ℝ) < N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3.H2 := by
  intro count density k hp hk
  filter_upwards [density k hp hk] with N hN
  intro q hq f
  by_contra! hfree
  have hcount : (N : ℝ) ≤ (q : ℝ) * (r k N : ℝ) := by
    exact_mod_cast count k N q f hfree
  exact (not_lt_of_ge (hcount.trans
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)))) hN

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2
