import FormalConjectures.OEIS.«242174»

/-!
# Primitive prime divisors of higher-order Franel numbers

For each order greater than two, a large prime factor of the current term is
primitive if the prime factors of its gcds with earlier terms lie below the same cutoff.

Credit: @UCHAkerman.
-/

namespace OMA.R_OeisA242174_conjecture_2_R1

open OeisA242174

private theorem franel_pos (r n : ℕ) : 0 < franel r n := by
  have h := Finset.single_le_sum (f := fun k => n.choose k ^ r)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  change 1 ≤ franel r n
  simpa [franel] using h

private theorem primitive_ne_one_of_prime (r n p : ℕ) (hp : p.Prime)
    (hd : p ∣ franel r n) (hfresh : ∀ k, 0 < k → k < n → ¬p ∣ franel r k) :
    primitivePrimeDivisorFranel r n ≠ 1 := by
  let candidates := (franel r n).primeFactorsList.filter fun q =>
    (List.range' 1 (n - 1)).all fun k => !(q ∣ franel r k)
  have hmem : p ∈ candidates := by
    refine List.mem_filter.mpr ⟨(Nat.mem_primeFactorsList (franel_pos r n).ne').mpr ⟨hp, hd⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    simp only [List.mem_range'_1] at hk
    simpa using hfresh k (by omega) (by omega)
  change candidates.head?.getD 1 ≠ 1
  cases hc : candidates with
  | nil => simp [hc] at hmem
  | cons q qs =>
    have hq : q ∈ candidates := by simp [hc]
    have hprime := ((Nat.mem_primeFactorsList (franel_pos r n).ne').mp
      (List.mem_filter.mp hq).1).1
    exact hprime.ne_one

/-- For each order, the largest prime factor eventually exceeds the cubic cutoff. -/
def H1 : Prop := ∀ r : ℕ, 2 < r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p ∣ franel r n

/-- For each order, pairwise gcds with earlier rows eventually have only
prime factors at or below the cubic cutoff for the later row. -/
def H2 : Prop := ∀ r : ℕ, 2 < r → ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
  ∀ k : ℕ, 0 < k → k < n → ∀ p : ℕ, p.Prime →
    p ∣ Nat.gcd (franel r k) (franel r n) → p ≤ n ^ 3

theorem main : H1 → H2 → type_of% @OeisA242174.conjecture_2 := by
  intro hlarge hshared r hr
  obtain ⟨N, hN⟩ := hlarge r hr
  obtain ⟨M, hM⟩ := hshared r hr
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨p, hp, hbig, hd⟩ := hN n ((le_max_left N M).trans hn)
  apply primitive_ne_one_of_prime r n p hp hd
  intro k hk hkn hpk
  exact (not_le_of_gt hbig)
    (hM n ((le_max_right N M).trans hn) k hk hkn p hp (Nat.dvd_gcd hpk hd))

end OMA.R_OeisA242174_conjecture_2_R1
