import FormalConjectures.ErdosProblems.«11»

/-!
# Erdős 11 (all odd): repeated hits versus singleton hits

A prime square hits an exponent `l` when it divides `n - 2 ^ l`. Classify each
square by its actual hits in the full positive window, not by its multiplicative order.
The two half-window estimates below are proposed sufficient bounds, not proved
consequences of the conjecture. A position may be hit by both kinds of square;
the proof does not assume that their sets of positions are disjoint.
-/
-- Credit: @frank-embleton
namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R3

open scoped Classical

/-- The finite range, with the same bounds as `finite_bound2`. -/
def H1 : Prop := ∀ n : ℕ, Odd n → n < 2 ^ 50 → 1 < n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- More than half of the full window escapes all repeated prime-square hits:
any prime square hitting one of these positions hits it alone. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 2 ^ 50 ≤ n → ¬ Squarefree (n - 1) →
    let I := Finset.Icc 1 (Nat.log 2 n)
    let hits := fun p : ℕ => I.filter fun l => p ^ 2 ∣ n - 2 ^ l
    I.card < 2 * (I.filter fun l => ∀ p : ℕ, p.Prime → l ∈ hits p → hits p = {l}).card

/-- At most half of the full window is hit by singleton prime squares. This is equivalent
 to the matching bound: choose one witness per hit position. Different positions have
 distinct witnesses since one singleton cannot hit both. Conversely, every position
 in a singleton matching is counted by the filter. -/
def H3 : Prop := ∀ n : ℕ, Odd n → 2 ^ 50 ≤ n → ¬ Squarefree (n - 1) →
    let I := Finset.Icc 1 (Nat.log 2 n)
    let hits := fun p : ℕ => I.filter fun l => p ^ 2 ∣ n - 2 ^ l
    2 * (I.filter fun l => ∃ p : ℕ, p.Prime ∧ hits p = {l}).card ≤ I.card

/-- The two cardinality bounds suffice throughout the large range. -/
theorem large_case (h2 : H2) (h3 : H3) (n : ℕ) (hn : Odd n) (hlarge : 2 ^ 50 ≤ n) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  classical
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2 ^ 50) hlarge
  by_cases hzero : Squarefree (n - 1)
  · exact ⟨n - 1, 0, hzero, by simpa using (Nat.sub_add_cancel hn1).symm⟩
  by_contra hfail
  let I := Finset.Icc 1 (Nat.log 2 n)
  let hits := fun p : ℕ => I.filter fun l => p ^ 2 ∣ n - 2 ^ l
  let survivors := I.filter fun l => ∀ p : ℕ, p.Prime → l ∈ hits p → hits p = {l}
  let singletons := I.filter fun l => ∃ p : ℕ, p.Prime ∧ hits p = {l}
  have hsub : survivors ⊆ singletons := by
    intro l hl
    obtain ⟨hlwin, hsingle⟩ := Finset.mem_filter.mp hl
    obtain ⟨hlpos, hllog⟩ := Finset.mem_Icc.mp hlwin
    have heven : Even (2 ^ l : ℕ) := even_two.pow_of_ne_zero (by omega)
    have hlt : 2 ^ l < n := lt_of_le_of_ne
      (Nat.pow_le_of_le_log (by omega) hllog)
      (fun heq => (Nat.not_even_iff_odd.mpr hn) (heq ▸ heven))
    -- The difference is positive and natural subtraction is exact here.
    have hbad : ¬ Squarefree (n - 2 ^ l) := fun hs =>
      hfail ⟨n - 2 ^ l, l, hs, (Nat.sub_add_cancel hlt.le).symm⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p, hp, hd⟩ := hbad
    have hhit : l ∈ hits p := Finset.mem_filter.mpr ⟨hlwin, by simpa [pow_two] using hd⟩
    exact Finset.mem_filter.mpr ⟨hlwin, p, hp, hsingle p hp hhit⟩
  have hle := Finset.card_le_card hsub
  have hmany : I.card < 2 * survivors.card := h2 n hn hlarge hzero
  have hfew : 2 * singletons.card ≤ I.card := h3 n hn hlarge hzero
  omega

theorem main : H1 → H2 → H3 → type_of% @Erdos11.erdos_11.variants.all_odd := by
  intro h1 h2 h3 n hn hn1
  rcases lt_or_ge n (2 ^ 50) with h | h
  · exact h1 n hn h hn1
  · exact large_case h2 h3 n hn h

end OMA.R_Erdos11_erdos_11_variants_all_odd_R3
