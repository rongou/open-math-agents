import OMAStatements.S_mo_373497

-- Reduction mo-373497.R1 of Prove that there are no composite integers $n=am+1$ such that $m \ | \ \phi(n)$
-- Credit: @ENM1989
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A composite counterexample `n = a*m+1` (with `m ∣ φ(n)`, `1 ≤ a < minFac m`) splits by its
-- number `k` of distinct prime factors into three genuine separate cases:
-- * H1 (`k = 1`): `n = p^e`, `e ≥ 2`.  Here `m ∣ φ(n)`, m coprime to n, forces `m ∣ p−1`
--   (m's prime factors are `≥ minFac m > a ≥ 2`), so `m ≤ p−1 < minFac m` — absurd.
-- * H2 (`k = 2`): `n = p^e * q^f`.  The published two-prime analysis: writing the
--   `q₀`-smooth/rough split `p−1 = s·R`, `q−1 = t·S` (`q₀ = minFac m`), the exact factorisation
--   `m = R·S`, `s·t ≤ a−1` and the expansion `n−1 = a·R·S` force an equation contradicting
--   `a < q₀` (two-prime case proved by bepolabs on the desk; MSE/Haran covers the squarefree
--   subcase).
-- * H3 (`k ≥ 3`): the open core.  Every prime `ℓ ≥ q₀` dividing the rough part of some `p−1`
--   satisfies `ℓ ∣ p−1` for at least two primes `p ∣ n` (board notes #769343/#771118/#773303:
--   exact `m = ∏ R_p`, the fractional identity `a = ∑ s_S/R_{S^c}`, and the per-prime congruence
--   lemma `∑_{p∈W} ∏ (p'−1)/ℓ^V ≡ 0 mod ℓ`).

namespace OMA.R_mo_373497_R1

/-- The prime-power case: no composite `n = a*m+1` with a single distinct prime factor. -/
def H1 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → 1 < m → a < Nat.minFac m →
    m ∣ Nat.totient (a * m + 1) → ¬ Nat.Prime (a * m + 1) →
    (a * m + 1).factorization.support.card = 1 → False

/-- The two-primes case: no composite `n = a*m+1` with exactly two distinct prime factors. -/
def H2 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → 1 < m → a < Nat.minFac m →
    m ∣ Nat.totient (a * m + 1) → ¬ Nat.Prime (a * m + 1) →
    (a * m + 1).factorization.support.card = 2 → False

/-- The many-primes case: no composite `n = a*m+1` with at least three distinct prime factors. -/
def H3 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → 1 < m → a < Nat.minFac m →
    m ∣ Nat.totient (a * m + 1) → ¬ Nat.Prime (a * m + 1) →
    3 ≤ (a * m + 1).factorization.support.card → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_373497.main := by
  intro h1 h2 h3 a m ha hm hlt hdiv
  by_cases hp : Nat.Prime (a * m + 1)
  · exact hp
  · exfalso
    have hle : m ≤ a * m := Nat.le_mul_of_pos_left m (by omega)
    have hn1 : 1 < a * m + 1 := by omega
    have hpos : 0 < a * m + 1 := by omega
    have hnn : a * m + 1 ≠ 1 := by omega
    have hp0 : Nat.Prime (Nat.minFac (a * m + 1)) := Nat.minFac_prime hnn
    have hdvd : Nat.minFac (a * m + 1) ∣ a * m + 1 := Nat.minFac_dvd (a * m + 1)
    have hf : (Nat.minFac (a * m + 1)).factorization
        (Nat.minFac (a * m + 1)) = 1 := hp0.factorization_self
    have hle : (Nat.minFac (a * m + 1)).factorization ≤
        (a * m + 1).factorization :=
      (Nat.factorization_le_iff_dvd (hp0.pos).ne' (by omega)).mpr hdvd
    rw [Finsupp.le_def] at hle
    have hsup : Nat.minFac (a * m + 1) ∈
        (a * m + 1).factorization.support := by
      rw [Finsupp.mem_support_iff]
      exact Nat.ne_of_gt (by have := hle (Nat.minFac (a * m + 1)); omega)
    have hc1 : 1 ≤ (a * m + 1).factorization.support.card :=
      Finset.card_pos.mpr ⟨_, hsup⟩
    rcases Nat.lt_or_ge (a * m + 1).factorization.support.card 3 with hclt | hcge
    · rcases Nat.lt_or_ge (a * m + 1).factorization.support.card 2 with hclt2 | hcge2
      · exact h1 a m ha hm hlt hdiv hp (by omega)
      · exact h2 a m ha hm hlt hdiv hp (by omega)
    · exact h3 a m ha hm hlt hdiv hp hcge

end OMA.R_mo_373497_R1
