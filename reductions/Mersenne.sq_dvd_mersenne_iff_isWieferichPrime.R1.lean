import FormalConjectures.Wikipedia.Mersenne

/-!
# Reduction of the Mersenne–Wieferich criterion

`Mersenne.sq_dvd_mersenne_iff_isWieferichPrime` states that, for primes `p` and `q` with `p`
dividing the Mersenne number `2 ^ q - 1`, the square `p ^ 2` divides it exactly when `p` is a
Wieferich prime. The two directions carry different content: one extracts the Wieferich congruence
from the square divisibility, the other transfers the congruence back. Neither implies the other.
-/

namespace OMA.R_Mersenne_sq_dvd_mersenne_iff_isWieferichPrime_R1

open Mersenne

/-- Square divisibility forces the Wieferich congruence. -/
def H1 : Prop := ∀ q p : ℕ, q.Prime → p.Prime → p ∣ mersenne q → p ^ 2 ∣ mersenne q →
  IsWieferichPrime p

/-- The Wieferich congruence forces square divisibility. -/
def H2 : Prop := ∀ q p : ℕ, q.Prime → p.Prime → p ∣ mersenne q → IsWieferichPrime p →
  p ^ 2 ∣ mersenne q

theorem main : H1 → H2 → type_of% @Mersenne.sq_dvd_mersenne_iff_isWieferichPrime := by
  intro h1 h2 q p hq hp hdvd
  exact ⟨h1 q p hq hp hdvd, h2 q p hq hp hdvd⟩

end OMA.R_Mersenne_sq_dvd_mersenne_iff_isWieferichPrime_R1
