import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2_H3_R1

/-! Separating the single-carry sieve from repeated prime factors. -/

open scoped Classical

namespace OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1_H2_R2

-- A positive proportion along arbitrarily large cutoffs pass the single-carry sieve.
def H1 : Prop :=
  ∀ k t : ℕ, ∃ d : ℕ, ∀ L : ℕ, ∃ X ≥ L,
    X < d * ((Finset.range X).filter (fun n =>
      (2 * k + 2) ^ 2 ≤ n ∧ (2 * k + 2).factorial ^ t ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k + 2 < p → p ∣ n - i →
        ∃ j ∈ Finset.Icc 2 (2 * n), p ^ j ≤ 2 * (n % p ^ j))).card

-- Repeated prime factors with too few carries form a density-zero exceptional set.
-- For a fixed prime use digit counting, and for the tail sieve by prime squares.
def H2 : Prop :=
  ∀ k d : ℕ, ∃ L : ℕ, ∀ X ≥ L,
    d * ((Finset.range X).filter (fun n =>
      ∃ i ≤ k, ∃ p ≤ n, p.Prime ∧ 2 * k + 2 < p ∧
        2 ≤ (n - i).factorization p ∧
        ((Finset.Icc 2 (2 * n)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card <
          (n - i).factorization p)).card ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1.H2 := by
  intro single repeated k t
  obtain ⟨d, hd⟩ := single k t
  obtain ⟨L, hL⟩ := repeated k d
  obtain ⟨X, hX, hgood⟩ := hd L
  have hbad := hL X hX
  by_contra! hnone
  apply (Nat.not_lt_of_ge hbad)
  apply lt_of_lt_of_le hgood
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hr, hsize, hprog, hone⟩ := Finset.mem_filter.mp hn
  obtain ⟨i, hi, p, hp, hlarge, hdiv, hfail⟩ := hnone n hsize hprog
  obtain ⟨j, hj, hc⟩ := hone i hi p hp hlarge hdiv
  have hpos := Finset.card_pos.mpr
    (⟨j, Finset.mem_filter.mpr ⟨hj, hc⟩⟩ :
      ((Finset.Icc 2 (2 * n)).filter (fun a => p ^ a ≤ 2 * (n % p ^ a))).Nonempty)
  have hkn : k < n := by nlinarith
  have hpn := Nat.le_of_dvd (by omega : 0 < n - i) hdiv
  exact Finset.mem_filter.mpr ⟨hr, i, hi, p, by omega, hp, hlarge, by omega, hfail⟩

end OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1_H2_R2
