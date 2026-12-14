import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2_H1_R1

open Erdos142 Real

/-- A dense cyclic set contains at least one nonconstant progression per
group element, counted with its initial point and common difference. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧ ∀ (j : ℕ)
      (S : Finset (ZMod (2 ^ j))),
      A * exp (-c * (j : ℝ) ^ ε) < (S.card : ℝ) / (2 : ℝ) ^ j →
      ∃ P : Finset (ZMod (2 ^ j) × ZMod (2 ^ j)), 2 ^ j ≤ P.card ∧
        ∀ p ∈ P, p.2 ≠ 0 ∧ ∀ i : Fin k, p.1 + (i.val : ZMod (2 ^ j)) * p.2 ∈ S

/-- Restrict an extremizer to its denser half before embedding it in
the cyclic group. Equal successive differences then lift uniquely. -/
def H2 : Prop :=
  ∀ k j : ℕ, 3 ≤ k → ∃ S : Finset (ZMod (2 ^ j)),
    r k (2 ^ j) ≤ 2 * S.card ∧
    ∀ a d : ZMod (2 ^ j), d ≠ 0 →
      ∃ i : Fin k, a + (i.val : ZMod (2 ^ j)) * d ∉ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2.H1 := by
  intro count embed k hk hres
  obtain ⟨A, c, ε, hA, hc, hε, hcount⟩ := count k hk hres
  refine ⟨2 * A, c, ε, by positivity, hc, hε, fun j => ?_⟩
  obtain ⟨S, hsize, hfree⟩ := embed k j hk
  have hd : (S.card : ℝ) / (2 : ℝ) ^ j ≤ A * exp (-c * (j : ℝ) ^ ε) := by
    by_contra! h
    obtain ⟨P, hP, hall⟩ := hcount j S h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos (by decide : 0 < 2) j) hP)
    obtain ⟨hd, hi⟩ := hall p hp
    obtain ⟨i, hout⟩ := hfree p.1 p.2 hd
    exact hout (hi i)
  have hr : (r k (2 ^ j) : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hsize
  calc
    _ ≤ (2 * (S.card : ℝ)) / (2 : ℝ) ^ j := div_le_div_of_nonneg_right hr (by positivity)
    _ = 2 * ((S.card : ℝ) / (2 : ℝ) ^ j) := by ring
    _ ≤ _ := by linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2_H1_R1
