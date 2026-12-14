import OMAStatements.S_oeis_a348424

/-!
# Reduction of OEIS A348424: Conjecture 1 from a prime in a short interval above the primorial

Write `P = A002110(n)` and `p = prime(n)`, the largest prime factor of `P`. Conjecture 1 asks for a
prime `q > p` with `P + q` prime. This follows from a prime `r` with `P + 1 < r < P + (p + 1)^2`
(`H1`, a Fortune-type short-interval statement): put `q = r - P > 1`. Every prime `l ≤ p` divides
`P`, so a prime factor `l ≤ p` of `q` would divide `P + q = r` and equal `r > p`, which is
impossible. So every prime factor of `q` exceeds `p`. If `q` were composite, its least prime factor
`m` would satisfy `(p + 1)^2 ≤ m^2 ≤ q < (p + 1)^2`. Hence `q` is a prime above `p` and `P + q = r`
is prime. (This is the classical reason why Fortunate numbers below `prime(n+1)^2` are prime.)

Conjecture 2 (`a n < prime(n)`) is kept as `H2`.
-/

namespace OMA.R_oeis_a348424_R1

open OMA.S_oeis_a348424

/-- A prime in the short interval `(P + 1, P + (prime(n) + 1)^2)` above the primorial
`P = A002110(n)`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, r.Prime ∧ primorialFirst n + 1 < r ∧
  r < primorialFirst n + (Nat.nth Nat.Prime (n - 1) + 1) ^ 2

/-- Conjecture 2 of the entry: `a(n) < prime(n)`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → a n < Nat.nth Nat.Prime (n - 1)

/-- Every prime `l ≤ prime(n)` divides `A002110(n)`. -/
theorem dvd_primorialFirst_of_le {n l : ℕ} (hn : 1 ≤ n) (hl : l.Prime)
    (hle : l ≤ Nat.nth Nat.Prime (n - 1)) : l ∣ primorialFirst n := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime l) = l := Nat.nth_count hl
  have hi : Nat.count Nat.Prime l ≤ n - 1 := by
    rw [← hmono.le_iff_le, hc]; exact hle
  rw [← hc]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))

theorem primorialFirst_pos' (n : ℕ) : 0 < primorialFirst n :=
  Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348424.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, h2⟩
  obtain ⟨r, hr, hlo, hhi⟩ := h1 n hn
  set P := primorialFirst n with hP
  set p := Nat.nth Nat.Prime (n - 1) with hp
  have hpP : p ≤ P := Nat.le_of_dvd (primorialFirst_pos' n)
    (dvd_primorialFirst_of_le hn (Nat.prime_nth_prime (n - 1)) le_rfl)
  have hq1 : 1 < r - P := by omega
  have hrq : P + (r - P) = r := by omega
  have hbig : ∀ l : ℕ, l.Prime → l ∣ r - P → p < l := by
    intro l hl hld
    by_contra hcon
    have hcon' : l ≤ p := Nat.le_of_not_lt hcon
    have hlP : l ∣ P := dvd_primorialFirst_of_le hn hl hcon'
    have hlr : l ∣ r := by rw [← hrq]; exact dvd_add hlP hld
    have := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr
    omega
  have hmf := hbig _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  have hqprime : (r - P).Prime := by
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < r - P) hnp
    have : (p + 1) ^ 2 ≤ (r - P).minFac ^ 2 := Nat.pow_le_pow_left hmf 2
    omega
  refine ⟨r - P, hqprime, ?_, by rw [hrq]; exact hr⟩
  exact lt_of_lt_of_le hmf (Nat.minFac_le (by omega))

end OMA.R_oeis_a348424_R1
