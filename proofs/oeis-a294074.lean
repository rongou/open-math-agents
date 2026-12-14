import OMAStatements.S_oeis_a294074
import Mathlib

-- Problem: A294074 disproof at p = 639857297, k = 5: N = 32p + 1 = 20475433505 is composite, yet
-- (p+2)^32 = 1 mod N, hence N divides (p+2)^(32p) - 1.  Primality of p goes through a chain of Lucas
-- certificates (p - 1 = 2^4 * 13 * 3076237, 3076237 - 1 = 2^2 * 3^2 * 85451).

namespace OMA.Sonnet_a294074

lemma lp (n : ℕ) (a : ZMod n) (fs : List ℕ) (h : fs.prod = n - 1) (h1 : a ^ (n - 1) = 1)
    (h2 : ∀ q ∈ fs, q.Prime ∧ a ^ ((n - 1) / q) ≠ 1) : n.Prime :=
  lucas_primality n a h1 fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.1 hq).dvd_prod_iff.1 (h ▸ hd)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (h2 r hr).1).1 hqr
    exact (h2 q hr).2

lemma p1 : Nat.Prime 3076237 := by norm_num

lemma p0 : Nat.Prime 639857297 :=
  lp _ 3 [2, 2, 2, 2, 13, 3076237] (by norm_num) (by reduce_mod_char) fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num [p1], by reduce_mod_char; decide⟩

lemma ps {a n k : ℕ} (m : ℕ) (h : a ^ k ≡ 1 [MOD n]) : n ∣ a ^ (m * k) - 1 := by
  rw [Nat.mul_comm, pow_mul]; simpa using (h.pow m).symm.dvd'
end OMA.Sonnet_a294074

open OMA.Sonnet_a294074 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a294074.main) := fun h => by
  have := (h 639857297 5 p0 (by norm_num) ⟨2, rfl⟩).2 (ps _ (by norm_num [Nat.ModEq]))
  norm_num at this
