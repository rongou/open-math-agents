import OMAStatements.S_oeis_a324296

/-! A finite range for the first exponent with an adjacent equal decimal pair.
A certificate for H1 covers every positive decimal prefix using exponents through
22. With H1, a counterexample to the proposed bound 16 must have its first hit in
17 through 22. H2 asks only for an earlier hit when one of those six powers hits. -/

namespace OMA.R_oeis_a324296_R2
open OMA.S_oeis_a324296

/-- Uniform exponent bound certified by the decimal-prefix tree. -/
def H1 : Prop := ∀ n : ℕ, 2≤n → ∃ k : ℕ, 1≤k ∧ k≤22 ∧ HasRepeat (n^k)

/-- Each hit among the six residual exponents is preceded by a smaller one. -/
def H2 : Prop := ∀ n : ℕ, 2≤n → ∀ k : ℕ, 17≤k → k≤22 → HasRepeat (n^k) →
    ∃ j : ℕ, 1≤j ∧ j<k ∧ HasRepeat (n^j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324296.main := by
  intro bounded descent n hn
  obtain ⟨k,hpos,hmax,hhit⟩:=bounded n hn
  suffices ∀ w : ℕ, 1≤w → w≤22 → HasRepeat (n^w) →
      ∃ j : ℕ, 1≤j ∧ j≤16 ∧ HasRepeat (n^j) from this k hpos hmax hhit
  intro w
  induction w using Nat.strong_induction_on with
  | h w smaller =>
    intro hw h22 hit
    by_cases h16 : w≤16
    · exact ⟨w,hw,h16,hit⟩
    · obtain ⟨j,hj,hjw,jhit⟩:=descent n hn w (by omega) h22 hit
      exact smaller j hjw hj (by omega) jhit

end OMA.R_oeis_a324296_R2
