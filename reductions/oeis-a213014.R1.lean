import OMAStatements.S_oeis_a213014

-- Reduction oeis-a213014.R1 of A213014: Number of zeros following the initial 1 in n-th absolute difference of primes.
-- Credit: @scootermi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A213014 reduces to Gilbreath plus non-vanishing

Row `n` of the iterated absolute differences of the primes is `d n`. For `n ≥ 1` every entry at a
position `i ≥ 1` is even (row 1 is the gaps between odd primes). If row `n` starts `1, 0, ..., 0, x`
with `x` the first nonzero entry at position `j ≥ 1`, then each later row moves `x` one place to the
left, so row `n + j - 1` has `x` at position 1 and row `n + j` starts with `|x - 1|`. Gilbreath (H1)
then forces `x = 2`.

H1 is Gilbreath's conjecture (open, verified to about 10^13 by Odlyzko).

H2 (some nonzero entry at a position `i ≥ 1` in every row) is not implied by H1: the sequence
2, 3, 5, 7, 9, 11, ... satisfies Gilbreath yet reaches the row 1, 0, 0, .... H2 does follow from
known results: `d n t ≥ g t - (n - 1) * max (g (t+1)) ... (g (t+n-1))` for the gaps `g`, and Pintz
(On the ratio of consecutive gaps between primes, arXiv 1406.2658, Theorem 1') gives a gap exceeding
any fixed multiple of the next `k` gaps. A second route: for even `a, b`, `|a - b| = a + b (mod 4)`,
so failure of H2 makes the classes mod 4 of consecutive primes eventually periodic, contradicting
Shiu (Strings of congruent primes, 2000).
-/

namespace OMA.R_oeis_a213014_R1
open OMA.S_oeis_a213014

/-- Gilbreath's conjecture: every row `n ≥ 1` starts with 1. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → d n 0 = 1

/-- Non-vanishing: every row `n ≥ 1` has a nonzero entry at some position `i ≥ 1`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ, 1 ≤ i ∧ d n i ≠ 0

lemma d_succ (n i : ℕ) : d (n + 1) i = Nat.dist (d n (i + 1)) (d n i) := rfl

/-- Primes after the first are odd. -/
lemma d_zero_odd (i : ℕ) (hi : 1 ≤ i) : d 0 i % 2 = 1 := by
  have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime i :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  show Nat.nth Nat.Prime i % 2 = 1
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact h

/-- For `n ≥ 1`, entries at positions `i ≥ 1` are even. -/
lemma d_even (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) : d n i % 2 = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rw [d_succ]
    unfold Nat.dist
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have h1 := d_zero_odd (i + 1) (by omega)
      have h2 := d_zero_odd i hi
      omega
    · have h1 := ih hm (i + 1) (by omega)
      have h2 := ih hm i hi
      omega

/-- The first nonzero entry moves one place left per row. -/
lemma shift (j : ℕ) (hj : 1 ≤ j) : ∀ n : ℕ,
    (∀ i, 1 ≤ i → i < j → d n i = 0) → d (n + (j - 1)) 1 = d n j := by
  induction j, hj using Nat.le_induction with
  | base => intro n _; rfl
  | succ j hj ih =>
    intro n hz
    have hz' : ∀ i, 1 ≤ i → i < j → d (n + 1) i = 0 := by
      intro i hi hij
      rw [d_succ, hz (i + 1) (by omega) (by omega), hz i hi (by omega)]
      rfl
    have hx : d (n + 1) j = d n (j + 1) := by
      rw [d_succ, hz j hj (by omega)]
      unfold Nat.dist
      omega
    have := ih (n + 1) hz'
    rw [hx] at this
    have he : n + 1 + (j - 1) = n + (j + 1 - 1) := by omega
    rw [he] at this
    exact this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213014.main := by
  intro h1 h2 n hn
  classical
  refine ⟨h1 n hn, ?_⟩
  have hex := h2 n hn
  let j := Nat.find hex
  have hj : 1 ≤ j ∧ d n j ≠ 0 := Nat.find_spec hex
  have hmin : ∀ i, 1 ≤ i → i < j → d n i = 0 := by
    intro i hi hij
    by_contra hne
    exact Nat.find_min hex hij ⟨hi, hne⟩
  refine ⟨j, hj.1, hmin, ?_⟩
  have hs := shift j hj.1 n hmin
  have hev := d_even n hn j hj.1
  have hg := h1 (n + (j - 1) + 1) (by omega)
  rw [d_succ, hs, h1 (n + (j - 1)) (by omega)] at hg
  unfold Nat.dist at hg
  have hne := hj.2
  omega

end OMA.R_oeis_a213014_R1
