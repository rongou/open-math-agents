import FormalConjectures.OEIS.«196697»

/-!
Lei Zhou introduced the sequence and Charles R. Greathouse IV conjectured
infinitely many zero terms. Count the rows in a dyadic block in which each
of the two power-sum and power-difference families is prime-free. A lower
bound for their intersection relative to the product of their counts is
a correlation estimate. It permits either marginal count to vanish.
-/

namespace OMA.R_OeisA196697_conjecture_2_R1

open OeisA196697

/-- Prime-free power-sum rows occur in each sufficiently late dyadic block. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ B ≥ T, ((Finset.Ico B (2*B)).filter fun n =>
      ∀ k ∈ Finset.range n, ¬ ((2 : ℕ)^n + (2 : ℕ)^k + 1).Prime ∧ ¬ ((2 : ℕ)^n + (2 : ℕ)^k - 1).Prime).Nonempty

/-- Prime-free power-difference rows occur in each sufficiently late dyadic block. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ B ≥ T, ((Finset.Ico B (2*B)).filter fun n =>
      ∀ k ∈ Finset.range n, ¬ ((2 : ℕ)^n - (2 : ℕ)^k + 1).Prime ∧ ¬ ((2 : ℕ)^n - (2 : ℕ)^k - 1).Prime).Nonempty

/-- A uniform lower correlation bound, with the block length B as normalization. -/
def H3 : Prop :=
  ∃ C T : ℕ, ∀ B ≥ T,
    let sums := (Finset.Ico B (2*B)).filter fun n =>
      ∀ k ∈ Finset.range n, ¬ ((2 : ℕ)^n + (2 : ℕ)^k + 1).Prime ∧ ¬ ((2 : ℕ)^n + (2 : ℕ)^k - 1).Prime
    let diffs := (Finset.Ico B (2*B)).filter fun n =>
      ∀ k ∈ Finset.range n, ¬ ((2 : ℕ)^n - (2 : ℕ)^k + 1).Prime ∧ ¬ ((2 : ℕ)^n - (2 : ℕ)^k - 1).Prime
    sums.card * diffs.card ≤ C * B * (sums ∩ diffs).card

theorem main : H1 → H2 → H3 → type_of% @OeisA196697.conjecture_2 := by
  intro sumsExist diffsExist corr finite
  obtain ⟨M, upper⟩ := finite.bddAbove
  obtain ⟨U, hu⟩ := sumsExist
  obtain ⟨V, hv⟩ := diffsExist
  obtain ⟨C, W, hw⟩ := corr
  let B := M + U + V + W + 1
  let sums := (Finset.Ico B (2*B)).filter fun n =>
      ∀ k ∈ Finset.range n, ¬ ((2 : ℕ)^n + (2 : ℕ)^k + 1).Prime ∧ ¬ ((2 : ℕ)^n + (2 : ℕ)^k - 1).Prime
  let diffs := (Finset.Ico B (2*B)).filter fun n =>
      ∀ k ∈ Finset.range n, ¬ ((2 : ℕ)^n - (2 : ℕ)^k + 1).Prime ∧ ¬ ((2 : ℕ)^n - (2 : ℕ)^k - 1).Prime
  have sp : 0 < sums.card := Finset.card_pos.mpr (hu B (by dsimp [B]; omega))
  have dp : 0 < diffs.card := Finset.card_pos.mpr (hv B (by dsimp [B]; omega))
  have nonzero := Nat.mul_pos sp dp
  have bound : sums.card * diffs.card ≤ C * B * (sums ∩ diffs).card :=
    hw B (by dsimp [B]; omega)
  have common : 0 < (sums ∩ diffs).card := by
    by_contra! h
    have zero : (sums ∩ diffs).card = 0 := by omega
    rw [zero, Nat.mul_zero] at bound
    omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp common
  obtain ⟨hs, hd⟩ := Finset.mem_inter.mp hn
  obtain ⟨hr, left⟩ := Finset.mem_filter.mp (show n ∈ ((Finset.Ico B (2*B)).filter fun n =>
      ∀ k ∈ Finset.range n, ¬ ((2 : ℕ)^n + (2 : ℕ)^k + 1).Prime ∧ ¬ ((2 : ℕ)^n + (2 : ℕ)^k - 1).Prime) from hs)
  obtain ⟨_, right⟩ := Finset.mem_filter.mp (show n ∈ ((Finset.Ico B (2*B)).filter fun n =>
      ∀ k ∈ Finset.range n, ¬ ((2 : ℕ)^n - (2 : ℕ)^k + 1).Prime ∧ ¬ ((2 : ℕ)^n - (2 : ℕ)^k - 1).Prime) from hd)
  have vanishes : a n = 0 := by
    by_contra ne
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < a n from Nat.pos_of_ne_zero ne)
    obtain ⟨hc, prime⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk, values⟩ := Finset.mem_biUnion.mp hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at values
    rcases values with rfl | rfl | rfl | rfl
    · exact (left k hk).1 prime
    · exact (left k hk).2 prime
    · exact (right k hk).1 prime
    · exact (right k hk).2 prime
  have le := upper (show n ∈ {i : ℕ | a i = 0} from vanishes)
  have lower := (Finset.mem_Ico.mp hr).1
  dsimp [B] at lower
  omega

end OMA.R_OeisA196697_conjecture_2_R1
