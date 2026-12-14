import OMAStatements.S_erdos_432

-- Reduction erdos-432.R1 of Erdős Problem 432
-- Credit: @amtamaddon
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/- The statement is a conjunction of three bounds on S(x) = |(A+B) ∩ [1,x]| for admissible pairs.
Part 1 (S(x) ≤ π(x)) is proved here: each element of A+B is at least 2, and n ↦ minFac n is
injective on a pairwise coprime set, with values among the primes up to x.
The two lower-bound constructions remain as steps:
H1: a pair with S(x) ≥ c (log x / log log x)^2 for all large x (uniform growth; elementary
    Chinese-remainder / Bonferroni construction, needs Chebyshev-type prime estimates);
H2: for every F(x) = x^(o(1)) a pair with S(x) ≥ F(x) infinitely often (block insertion; needs a
    fundamental-lemma-type lower-bound sieve). -/
namespace OMA.R_erdos_432_R1

open Filter
open scoped Pointwise Topology

/-- Part 2 of the statement: an admissible pair with `S(x) ≫ (log x / log log x)^2`. -/
def H1 : Prop :=
  ∃ A B : Set ℕ, OMA.S_erdos_432.Admissible A B ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℕ in atTop, c * (Real.log x / Real.log (Real.log x)) ^ 2 ≤ (OMA.S_erdos_432.S A B x : ℝ)

/-- Part 3 of the statement: for every `F(x) = x^(o(1))` with `F ≥ 1`, an admissible pair with
`S(x) ≥ F(x)` for arbitrarily large `x`. -/
def H2 : Prop :=
  ∀ F : ℕ → ℝ, (∀ x, 1 ≤ F x) →
    Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) atTop (𝓝 0) →
    ∃ A B : Set ℕ, OMA.S_erdos_432.Admissible A B ∧ ∃ᶠ x : ℕ in atTop, F x ≤ (OMA.S_erdos_432.S A B x : ℝ)

/-- Part 1, general form: a pairwise coprime set of naturals `≥ 2` has at most `π x`
elements in `[1, x]`. -/
lemma card_le_primeCounting_of_pairwise_coprime (E : Set ℕ) (h2 : ∀ n ∈ E, 2 ≤ n)
    (hE : E.Pairwise Nat.Coprime) (x : ℕ) :
    (E ∩ Set.Icc 1 x).ncard ≤ Nat.primeCounting x := by
  have ht : ((Nat.primesBelow (x + 1) : Finset ℕ) : Set ℕ).ncard = Nat.primeCounting x := by
    rw [Set.ncard_coe_finset, Nat.primesBelow_card_eq_primeCounting']
    rfl
  rw [← ht]
  apply Set.ncard_le_ncard_of_injOn Nat.minFac
  · intro n hn
    have h1 : n ≠ 1 := by have := h2 n hn.1; omega
    simp only [Finset.mem_coe, Nat.mem_primesBelow]
    refine ⟨?_, Nat.minFac_prime h1⟩
    have := Nat.minFac_le (show 0 < n by have := h2 n hn.1; omega)
    have := hn.2.2
    omega
  · intro m hm n hn hmn
    by_contra hne
    have hc := hE hm.1 hn.1 hne
    have hm1 : m ≠ 1 := by have := h2 m hm.1; omega
    have hd1 : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hd2 : Nat.minFac m ∣ n := hmn ▸ Nat.minFac_dvd n
    exact (Nat.minFac_prime hm1).one_lt.ne' ((Nat.Coprime.coprime_dvd_left hd1 hc).eq_one_of_dvd hd2)

lemma part1 : ∀ A B : Set ℕ, OMA.S_erdos_432.Admissible A B → ∀ x : ℕ, OMA.S_erdos_432.S A B x ≤ Nat.primeCounting x := by
  intro A B hAB x
  obtain ⟨-, -, hA0, hB0, hcop⟩ := hAB
  apply card_le_primeCounting_of_pairwise_coprime _ _ hcop
  intro n hn
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hn
  have : a ≠ 0 := fun h => hA0 (h ▸ ha)
  have : b ≠ 0 := fun h => hB0 (h ▸ hb)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_erdos_432.main := by
  intro h1 h2
  exact ⟨part1, h1, h2⟩

end OMA.R_erdos_432_R1
