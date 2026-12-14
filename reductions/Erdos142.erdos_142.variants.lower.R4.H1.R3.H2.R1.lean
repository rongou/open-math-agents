import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1

open Filter Real

/-- A largest color class covers at least the average number of points. -/
def H1 : Prop :=
  ∀ N q : ℕ, ∀ c : ℕ → Fin q, ∃ t : Fin q, ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ N ≤ q * A.card ∧ ∀ x ∈ A, c x = t

/-- Supersaturation at logarithmic density, counting pairs of start and step
including degeneracies. The squared count formulation avoids square roots. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → (N : ℝ) ≤ (log N) ^ 4 * A.card →
    N ^ 3 ≤ (((Finset.Icc 1 N ×ˢ Finset.range (N + 1)).filter
      fun p : ℕ × ℕ => ∀ i < k, p.1 + i * p.2 ∈ A).card) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3.H2 := by
  intro heavy count k hk
  filter_upwards [count k hk, eventually_ge_atTop 2] with N hcount hN
  intro q hq c
  obtain ⟨t, A, hA, hs, ht⟩ := heavy N q c
  have hdens : (N : ℝ) ≤ (log N) ^ 4 * A.card :=
    (show (N : ℝ) ≤ (q : ℝ) * A.card by exact_mod_cast hs).trans
      (mul_le_mul_of_nonneg_right hq.le (by positivity))
  classical
  let P := (Finset.Icc 1 N ×ˢ Finset.range (N + 1)).filter
    fun p : ℕ × ℕ => ∀ i < k, p.1 + i * p.2 ∈ A
  have hc : N ^ 3 ≤ P.card ^ 2 := hcount A hA hdens
  by_contra hn
  have sub : P ⊆ Finset.Icc 1 N ×ˢ ({0} : Finset ℕ) := by
    rintro ⟨a,d⟩ hp
    obtain ⟨had, hall⟩ := Finset.mem_filter.mp hp
    have ha := (Finset.mem_product.mp had).1
    apply Finset.mem_product.mpr
    refine ⟨ha, Finset.mem_singleton.mpr ?_⟩
    by_contra hne
    apply hn
    refine ⟨a, d, (Finset.mem_Icc.mp ha).1, Nat.pos_of_ne_zero hne,
      (Finset.mem_Icc.mp (hA (hall (k - 1) (by omega)))).2, ?_⟩
    intro i hi
    exact (ht _ (hall i hi)).trans (ht a (by simpa using hall 0 (by omega))).symm
  have hcard := Finset.card_le_card sub
  have hle : P.card ≤ N := by simpa using hcard
  have hpow := Nat.pow_le_pow_left hle 2
  have hlt : N ^ 2 * 1 < N ^ 2 * N :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  rw [pow_succ] at hc
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1
