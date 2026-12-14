import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Insert

/-!
# A200918: the first nine prime factors of (3^1006003 - 3)/1006003^2

Source: https://oeis.org/A200918 (successive prime factors, with multiplicity, of
(3^p - 3)/p^2 for the base-3 Wieferich prime p = 1006003 = A014127(2); data
2, 2, 2, 3, 7, 13, 19, 37, 757, 111779, ...).
Credit: @yhay81

Stated here: the first nine terms of the data. With p = 1006003 and N = (3^p - 3)/p^2,
p^2 divides 3^p - 3 (so N is an integer, here natural-number division is exact), and for every
prime q ≤ 757 the exact power of q dividing N is q^v(q), where v(2) = 3,
v(3) = v(7) = v(13) = v(19) = v(37) = v(757) = 1 and v(q) = 0 for all other primes q ≤ 757.
So the prime factors of N up to 757, counted with multiplicity and in increasing order, are
2, 2, 2, 3, 7, 13, 19, 37, 757, the first nine terms of the sequence.

Not stated here: the later terms (111779, ...), the completeness of the factorization, the
entry's remark that 2 is the only prime occurring to a power greater than 1, and any conjecture
the entry cites.
-/

namespace OMA.S_oeis_a200918

theorem main :
    1006003 ^ 2 ∣ 3 ^ 1006003 - 3 ∧
    ∀ q : ℕ, q.Prime → q ≤ 757 → ∀ e : ℕ,
      q ^ e ∣ (3 ^ 1006003 - 3) / 1006003 ^ 2 ↔
        e ≤ (if q = 2 then 3 else if q ∈ ({3, 7, 13, 19, 37, 757} : Finset ℕ) then 1 else 0) := by
  sorry

end OMA.S_oeis_a200918
