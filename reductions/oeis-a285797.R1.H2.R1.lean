import OMAReductions.R_oeis_a285797_R1
import Mathlib

/-! Count the desired parity pattern on odd squarefree pairs by two signed sums. -/

-- Source: reductions/oeis-a285797.R1.lean
namespace OMA.R_oeis_a285797_R1_H2_R1

private lemma parity_weight (a b : ℕ) :
    4 * (if Even a ∧ Odd b then (1 : ℤ) else 0) =
      1 - ((-1 : ℤ) ^ b - (-1 : ℤ) ^ a) - (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with ha | ha
  · rcases Nat.even_or_odd b with hb | hb
    · rw [if_neg (fun h => (Nat.not_even_iff_odd.mpr h.2) hb), ha.neg_one_pow, hb.neg_one_pow]
      norm_num
    · rw [if_pos ⟨ha, hb⟩, ha.neg_one_pow, hb.neg_one_pow]
      norm_num
  · rw [if_neg (fun h => (Nat.not_even_iff_odd.mpr ha) h.1), ha.neg_one_pow]
    ring

private lemma count (s : Finset ℕ) (a b : ℕ → ℕ) :
    4 * ((s.filter (fun u => Even (a u) ∧ Odd (b u))).card : ℤ) =
      (s.card : ℤ) - (∑ u ∈ s, ((-1 : ℤ) ^ b u - (-1 : ℤ) ^ a u)) -
        ∑ u ∈ s, (-1 : ℤ) ^ a u * (-1 : ℤ) ^ b u := by
  have h := Finset.sum_congr (s₁ := s) rfl (fun u _ => parity_weight (a u) (b u))
  simpa only [← Finset.mul_sum, Finset.sum_boole, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- One-sided difference of the two marginal signs. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n →
    let s := (Finset.range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
    4 * (∑ u ∈ s, ((-1 : ℤ) ^ (n - 2 * u).primeFactors.card -
      (-1 : ℤ) ^ u.primeFactors.card)) ≤ (s.card : ℤ)

/-- A one-sided correlation bound relative to the actual number of squarefree pairs. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n →
    let s := (Finset.range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
    3 * (∑ u ∈ s, (-1 : ℤ) ^ u.primeFactors.card *
      (-1 : ℤ) ^ (n - 2 * u).primeFactors.card) < 2 * (s.card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a285797_R1.H2 := by
  intro h1 h2 n hn ho
  let s := (Finset.range (n / 2 + 1)).filter fun u =>
    Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
  let a := fun u : ℕ => u.primeFactors.card
  let b := fun u : ℕ => (n - 2 * u).primeFactors.card
  let w := s.filter fun u => Even (a u) ∧ Odd (b u)
  have d : 4 * (∑ u ∈ s, ((-1 : ℤ) ^ b u - (-1 : ℤ) ^ a u)) ≤ (s.card : ℤ) :=
    h1 n hn ho
  have c : 3 * (∑ u ∈ s, (-1 : ℤ) ^ a u * (-1 : ℤ) ^ b u) < 2 * (s.card : ℤ) :=
    h2 n hn ho
  have many : (s.card : ℤ) < 48 * (w.card : ℤ) := by
    unfold w
    linarith only [count s a b, d, c]
  have hw : 0 < w.card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hw
  obtain ⟨hs, ha, hb⟩ := Finset.mem_filter.mp hu
  obtain ⟨hr, huo, hvo, hus, hvs⟩ := Finset.mem_filter.mp hs
  have := Finset.mem_range.mp hr
  exact ⟨u, n - 2 * u, huo, hvo, hus, hvs, ha, hb, by omega⟩

end OMA.R_oeis_a285797_R1_H2_R1
