import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H1_R1

/-!
# From single prime gaps to prime pairs for Erdős 402

A prime within D below each integer in [N,2N] supplies both witnesses.
First take q just below N, then p just below N+q-1. The deficit 2N-p
is bounded by 2D+1. This gives a certificate using ordinary prime gaps,
without enumerating triples (N,p,q).

The gap widths are compatible with the computed maximal gaps in the table
of Tomas Oliveira e Silva and collaborators (see https://t5k.org/notes/GapsTable.html).
The interval statements below remain explicit Lean hypotheses.
-/

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 1000000 ≤ x → x ≤ 3400000 →
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ x ≤ r + 490

def H2 : Prop :=
  ∀ x : ℕ, 1700000 ≤ x → x ≤ 4440000000000 →
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ x ≤ r + 651

theorem primePair {N D : ℕ}
    (hsize : 2 * (2 * D + 1) + 8 ≤ N)
    (hsquare : (2 * D + 1) ^ 2 + (2 * D + 1) < N)
    (hgap : ∀ x : ℕ, N ≤ x → x ≤ 2 * N →
      ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ x ≤ r + D) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < 2 * N ∧
      3 * N ≤ 2 * p ∧ 3 < p - N ∧ q ∈ Finset.Icc (p - N) N ∧
      (2 * N - p) ^ 2 < p - N := by
  obtain ⟨q, hq, hqN, hNq⟩ := hgap N le_rfl (by omega)
  obtain ⟨p, hp, hpx, hxp⟩ := hgap (N + q - 1) (by omega) (by omega)
  have hd : 2 * N - p ≤ 2 * D + 1 := by omega
  refine ⟨p, q, hp, hq, by omega, by omega, by omega, by omega,
    Finset.mem_Icc.mpr ⟨by omega, hqN⟩, ?_⟩
  exact (Nat.pow_le_pow_left hd 2).trans_lt (by omega)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1.H2 := by
  intro small large N hN htop _
  by_cases h : N ≤ 1700000
  · apply primePair (D := 490) (by omega) (by norm_num; omega)
    intro x hlo hhi
    exact small x (by omega) (by omega)
  · apply primePair (D := 651) (by omega) (by norm_num; omega)
    intro x hlo hhi
    exact large x (by omega) (by omega)

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1
