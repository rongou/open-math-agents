import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R3

/-! Counting carry-free cofactors and removing square multiples. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H1_R1

open Finset
open scoped Classical

/-- Bound the number of starts covered by shifts of products of a prime
and a cofactor whose doubling has no carry at any digit. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ C : ℕ, ∀ u : ℕ, 0 < u → ∀ M : ℕ,
    ∃ N ≥ M, let I := range (N + 1 - L)
             let B := I.filter (fun a => ∃ j < L, ∃ p k : ℕ,
               p.Prime ∧ N < p ^ u ∧ a + j + 1 = p * k ∧
               ∀ s : ℕ, 2 * (k % p ^ s) < p ^ s)
             N < C * (I.card - B.card)

/-- Large square divisors cover a vanishing proportion of fixed windows,
even when all integer bases are counted. -/
def H2 : Prop :=
  ∀ L D : ℕ, ∃ K : ℕ, ∀ N : ℕ, ∃ E : Finset ℕ, D * E.card ≤ N ∧
    ∀ a j q : ℕ, a + L ≤ N → j < L → K < q → q ^ 2 ∣ a + j + 1 → a ∈ E

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3.H1 := by
  classical
  intro density squares L
  obtain ⟨C, hc⟩ := density L
  refine ⟨2 * C, ?_⟩
  intro u hu M
  obtain ⟨K, hK⟩ := squares L (2 * C)
  obtain ⟨N, hN, hcount⟩ := hc u hu (max M (K ^ u))
  let I := range (N + 1 - L)
  let B := I.filter (fun a => ∃ j < L, ∃ p k : ℕ,
    p.Prime ∧ N < p ^ u ∧ a + j + 1 = p * k ∧
    ∀ s : ℕ, 2 * (k % p ^ s) < p ^ s)
  change N < C * (I.card - B.card) at hcount
  obtain ⟨E, hE, hit⟩ := hK N
  let A := I \ B
  have ha : N < C * A.card := by
    have incl : B ⊆ I := filter_subset _ _
    simpa only [A, card_sdiff_of_subset incl] using hcount
  refine ⟨N, le_trans (le_max_left _ _) hN, A \ E, ?_, ?_⟩
  · have hle := card_le_card_sdiff_add_card (s := A) (t := E)
    have hm := Nat.mul_le_mul_left (2 * C) hle
    rw [Nat.mul_add] at hm
    nlinarith
  · intro a h
    obtain ⟨haA, hne⟩ := mem_sdiff.mp h
    obtain ⟨hai, hab⟩ := mem_sdiff.mp haA
    have hr := mem_range.mp hai
    have hbound : a + L ≤ N := by omega
    refine ⟨hbound, ?_⟩
    intro j hj p hp hcut hd
    have hlarge : K < p := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle u
      omega
    refine ⟨fun hsq => hne (hit a j p hbound hj hlarge hsq), ?_⟩
    obtain ⟨k, hk⟩ := hd
    have hex : ∃ s : ℕ, p ^ s ≤ 2 * (k % p ^ s) := by
      by_contra! hbad
      exact hab (mem_filter.mpr ⟨hai, j, hj, p, k, hp, hcut, hk, hbad⟩)
    obtain ⟨s, hs⟩ := hex
    refine ⟨s + 1, by omega, ?_⟩
    rw [hk, pow_succ', Nat.mul_mod_mul_left]
    nlinarith [Nat.mul_le_mul_left p hs]

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H1_R1
