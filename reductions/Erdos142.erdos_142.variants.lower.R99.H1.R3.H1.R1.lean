import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1

open Real Filter

/-- Cyclic supersaturation, counting ordered start and nonzero step pairs. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) < 16 * log (N : ℝ) ^ (2 + ε) → ∀ c : ℕ → Fin q,
      N ≤ (((Finset.range N) ×ˢ (Finset.range N)).filter fun p =>
        p.2 ≠ 0 ∧ ∀ j : Fin k, c ((p.1 + j.val * p.2) % N) = c p.1).card

/-- Refine a choice of covering colour by the quarter containing the residue.
Within one quarter all successive signed differences have the same lift. -/
def H2 : Prop :=
  ∀ k N t : ℕ, 3 ≤ k → 0 < N → ∀ A : Fin t → Set ℕ,
    (∀ x ∈ Set.Icc 1 N, ∃ i, x ∈ A i) →
    (∀ i, (A i).IsAPOfLengthFree k) →
    ∃ c : ℕ → Fin (4 * t), ∀ x < N, ∀ d < N, d ≠ 0 →
      ∃ j : Fin k, c ((x + j.val * d) % N) ≠ c x

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3.H1 := by
  classical
  rintro ⟨ε, hε, hmany⟩ hlift
  refine ⟨ε, hε, ?_⟩
  intro k hk hmod
  filter_upwards [hmany k hk hmod, eventually_gt_atTop (0 : ℕ)] with N hcount hN
  intro t A hcover hfree
  by_contra! hsmall
  obtain ⟨c, hc⟩ := hlift k N t hk hN A hcover hfree
  have h := hcount (4 * t) (by push_cast; linarith) c
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le hN h)
  obtain ⟨hpair, hd, hmono⟩ := Finset.mem_filter.mp hp
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpair
  obtain ⟨j, hj⟩ := hc p.1 (Finset.mem_range.mp hx) p.2 (Finset.mem_range.mp hy) hd
  exact hj (hmono j)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1
