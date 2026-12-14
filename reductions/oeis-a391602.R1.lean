import OMAStatements.S_oeis_a391602

-- Reduction oeis-a391602.R1 of A391602: largest m with pi(gpf(m(m+1))) - omega(m(m+1)) = 1
-- Credit: sias
--
-- The problem asks for the largest `m >= 1` with `delta m = 1`, where
-- `delta m = pi(gpf(m(m+1))) - omega(m(m+1))`.  We split the claim into the concrete
-- certification of the candidate `80061344` and the (open) global finality statement.
--
-- The certification is a finite computation: `80061344 = 2^5 * 11^2 * 23 * 29 * 31` and
-- `80061345 = 3^3 * 5 * 7^4 * 13 * 19`, so `m(m+1)` has the ten distinct prime factors
-- `2, 3, 5, 7, 11, 13, 19, 23, 29, 31` with greatest prime factor `31`, whence
-- `delta 80061344 = pi 31 - 10 = 11 - 10 = 1`.

namespace OMA.R_oeis_a391602_R1

open OMA.S_oeis_a391602

/-- H1: the candidate satisfies the defining equation. -/
def H1 : Prop := OMA.S_oeis_a391602.delta 80061344 = 1

/-- H2: no larger `m` has `delta m = 1`; this is the open content of the problem. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → OMA.S_oeis_a391602.delta m = 1 → m ≤ 80061344

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391602.main := by
  intro h1 h2
  exact ⟨⟨by norm_num, h1⟩, fun m hm => h2 m hm.1 hm.2⟩

end OMA.R_oeis_a391602_R1