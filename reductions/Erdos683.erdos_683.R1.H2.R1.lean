import OMAReductions.R_Erdos683_erdos_683_R1
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Bertrand

/-!
# Range split for the binomial prime-factor core

The parent hypothesis asks for one exponent `m` that works for every `n ≥ 2k`.
We split the range at `n = k^3`:

* `H1` is the large-ratio range `k^3 ≤ n`. It asks for the same fixed-power
  prime barrier, with the near-top alternative retained.
* `H2` is the bounded-ratio range `n < k^3`, uniformly in the exponent `m`
  supplied by `H1`.

The split is lossless: the target chooses `m` once, `H1` handles the large
range, and `H2` handles the complementary range with that same `m`.
-/

namespace OMA.R_Erdos683_erdos_683_R1_H2_R1

/-- Large-ratio range: a fixed power of a prime divisor catches up with `k`. -/
def H1 : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n → k ^ 3 ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)

/-- Bounded-ratio range: the near-top prime alternative is retained. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n → n < k ^ 3 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)

/-- A prime in the top `k`-interval divides the binomial coefficient. -/
lemma prime_in_top_interval_dvd_choose {n k p : ℕ} (hn : 2 * k ≤ n)
    (hp : p.Prime) (hlo : n - k + 1 ≤ p) (hhi : p ≤ n) : p ∣ n.choose k := by
  have hklt : k < p := by omega
  have hsub : n - k < p := by omega
  exact hp.dvd_choose hklt hsub hhi

/-- A prime in the top interval discharges the first alternative. -/
lemma of_prime_in_top_interval (m n k : ℕ) (hn : 2 * k ≤ n)
    (h : ∃ p : ℕ, p.Prime ∧ n - k + 1 ≤ p ∧ p ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧
      (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m) := by
  obtain ⟨p, hp, hlo, hhi⟩ := h
  exact ⟨p, hp, prime_in_top_interval_dvd_choose hn hp hlo hhi, Or.inl hlo⟩

theorem main : H1 → H2 → OMA.R_Erdos683_erdos_683_R1.H2 := by
  intro hlarge hbounded
  obtain ⟨m, hm, hlarge⟩ := hlarge
  refine ⟨m, hm, ?_⟩
  intro n k hk hnk
  by_cases h : k ^ 3 ≤ n
  · exact hlarge n k hk hnk h
  · exact hbounded m hm n k hk hnk (Nat.lt_of_not_ge h)

end OMA.R_Erdos683_erdos_683_R1_H2_R1
