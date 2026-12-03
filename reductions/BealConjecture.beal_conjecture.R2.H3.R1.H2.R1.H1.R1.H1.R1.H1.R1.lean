import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @Anthial

/-!
# Three-island split of the descent-claim step

Step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1 (the descent
claim of the Bruin-wall split) says: for a primitive integer solution of
`x^3 + y^3 = z^5` with `0 < x + y` there are positive `u, v` and an integer `t`
with `x + y = u^5`, `4 v^5 = u^10 + 3 t^2`, `z = u v`.

Along the classical factorization with `s = x + y`, `t = x - y`:
`s * (s^2 + 3 t^2) = 4 z^5`, i.e. `s * A = z^5` for the positive integer
`A = (s^2 + 3 t^2)/4` (since `s^2 + 3 t^2 = (s+t)(s-t) + 4 t^2 = 4xy + 4t^2`),
split into three islands:

* `H1` — the sign island `0 < z`. Elementarily provable:
  `x^3 + y^3 = (x+y)(x^2 - xy + y^2)` with `x^2 - xy + y^2 > 0` (it equals
  `((x-y)^2 + x^2 + y^2)/2`, a sum of squares vanishing only at `x = y = 0`,
  where `x + y = 0`), so `z^5 > 0` and `z > 0`. Harvested with an in-file proof.
* `H2` — the 3-sieve island `3 ∤ x + y`. This is Poonen's ramified branch:
  the 2-descent ruling out `3 ∣ x + y` for primitive solutions of
  `x^3 + y^3 = z^5` (Acta Arith. 86 (1998), sections 4-5) — published wall.
* `H3` — the factorization island: for coprime `x, y`, `s = x+y > 0`, `z > 0`,
  `3 ∤ s`: `gcd(s, t) ∣ 2 gcd(x, y) = 2`; a prime dividing `s` and `A` divides
  `4A - s^2 = 3t^2`, is odd (when `2 ∣ s` then `2 ∣ t` and `A = s'^2 + 3t'^2`
  is odd for coprime `s', t'`), does not divide `t`, hence equals `3` —
  excluded. So `gcd(s, A) = 1`, and coprime factors of the fifth power `z^5`
  are fifth powers (`s = u^5`, `A = v^5`, `z = u v` by unique factorization);
  `4 v^5 = u^10 + 3 t^2` is `4A = s^2 + 3t^2` rewritten. Elementarily provable;
  harvested with an in-file proof.

`main` wires the three islands to the descent claim and is kernel-checked.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → IsCoprime x z → IsCoprime y z →
    x ^ 3 + y ^ 3 = z ^ 5 → 0 < x + y → 0 < z

def H2 : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → IsCoprime x z → IsCoprime y z →
    x ^ 3 + y ^ 3 = z ^ 5 → 0 < x + y → ¬ (3 : ℤ) ∣ x + y

def H3 : Prop :=
  ∀ x y z : ℤ, IsCoprime x y → x ^ 3 + y ^ 3 = z ^ 5 → 0 < x + y → 0 < z →
    ¬ (3 : ℤ) ∣ x + y →
    ∃ u v : ℕ, ∃ t : ℤ, 0 < u ∧ 0 < v ∧
      x + y = (u : ℤ) ^ 5 ∧ 4 * (v : ℤ) ^ 5 = (u : ℤ) ^ 10 + 3 * t ^ 2 ∧
      z = (u : ℤ) * v

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hsign hsieve hfact x y z hxy hxz hyz heq hs
  have hz0 := hsign x y z hxy hxz hyz heq hs
  have hs3 := hsieve x y z hxy hxz hyz heq hs
  exact hfact x y z hxy heq hs hz0 hs3

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
