import Mathlib

/-!
# More questions involving characteristic 2 theta series identities

Source: https://mathoverflow.net/questions/74480
Credit: @jagraj28

Paul Monsky (MathOverflow): l is an odd prime and [j] is the sum of the x^(n^2), where n runs
over the integers congruent to j mod l; we view the theta series [j] as elements of Z/2[[x]].
F is the power series x+x^9+x^25+x^49+x^81..., G=F(x^l) and H=G(x^l).
There is evidently a unique C in Z/2[[x]], having constant term 0, with C^2+C=G+H.
If (r,s,t) is a triple of integers, we define C(r,s,t) to be the sum of the power series
[rj][sj][tj] where j runs from 1 to (l-1)/2. Define C(r,s,t,u) similarly.
(2) When l=23 I think that C=C(3,3,1,2)+C(1,3,6)
(3) When l=31 I think that C=C(3,3,2,3)+C(2,3,7)
(4) When l=47 I think that C=C(3,3,2,5)+C(2,3,9)
QUESTION 1: Can one establish the truth of (2),(3) and (4)?

Interpretation choices:
- Question 1 is formalized as the conjunction of the identities (2), (3) and (4).
  Question 2 (identities for l > 50) is open-ended and not part of this statement.
- The coefficient of x^m in [j] is the parity of the number of integers n with n ≡ j mod l
  and n^2 = m (such n satisfy |n| ≤ m, so the count is over a finite range).
- F = x + x^9 + x^25 + ... is the sum of x^(n^2) over the positive odd integers n.
- G = F(x^l) and H = G(x^l) = F(x^(l^2)) are obtained by the substitution x ↦ x^l,
  implemented as the coefficient map `expand`.
- Since the C with constant term 0 and C^2 + C = G + H is unique (as the source notes),
  the claim C = D for an explicit D is stated as: D has constant term 0 and D^2 + D = G + H.
- C(r,s,t) = sum over j = 1, ..., (l-1)/2 of [rj][sj][tj], and
  C(r,s,t,u) = sum over j = 1, ..., (l-1)/2 of [rj][sj][tj][uj].
-/

namespace OMA.S_mo_74480

open PowerSeries

/-- The characteristic 2 theta series `[j]` of level `l`: the sum of `x^(n^2)` over all
integers `n ≡ j (mod l)`, as an element of `(ZMod 2)[[x]]`. -/
noncomputable def theta (l : ℕ) (j : ℤ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m =>
    (((Finset.Icc (-(m : ℤ)) m).filter
      (fun n => n % (l : ℤ) = j % (l : ℤ) ∧ n ^ 2 = (m : ℤ))).card : ZMod 2)

/-- `F = x + x^9 + x^25 + x^49 + x^81 + ...`, the sum of `x^(n^2)` over positive odd `n`. -/
noncomputable def F : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m =>
    (((Finset.range (m + 1)).filter (fun n => n % 2 = 1 ∧ n ^ 2 = m)).card : ZMod 2)

/-- The substitution `f(x) ↦ f(x^k)` on `(ZMod 2)[[x]]`. -/
noncomputable def expand (k : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => if k ∣ m then PowerSeries.coeff (m / k) f else 0

/-- `G = F(x^l)`. -/
noncomputable def G (l : ℕ) : PowerSeries (ZMod 2) := expand l F

/-- `H = G(x^l)`. -/
noncomputable def H (l : ℕ) : PowerSeries (ZMod 2) := expand l (G l)

/-- `C(r,s,t)`: the sum of `[rj][sj][tj]` for `j = 1, ..., (l-1)/2`. -/
noncomputable def C3 (l : ℕ) (r s t : ℤ) : PowerSeries (ZMod 2) :=
  ∑ j ∈ Finset.Icc 1 ((l - 1) / 2),
    theta l (r * j) * theta l (s * j) * theta l (t * j)

/-- `C(r,s,t,u)`: the sum of `[rj][sj][tj][uj]` for `j = 1, ..., (l-1)/2`. -/
noncomputable def C4 (l : ℕ) (r s t u : ℤ) : PowerSeries (ZMod 2) :=
  ∑ j ∈ Finset.Icc 1 ((l - 1) / 2),
    theta l (r * j) * theta l (s * j) * theta l (t * j) * theta l (u * j)

/-- `D` is the series `C` of level `l`: constant term 0 and `D^2 + D = G + H`. -/
def IsC (l : ℕ) (D : PowerSeries (ZMod 2)) : Prop :=
  PowerSeries.constantCoeff D = 0 ∧ D ^ 2 + D = G l + H l

theorem main :
    IsC 23 (C4 23 3 3 1 2 + C3 23 1 3 6) ∧
    IsC 31 (C4 31 3 3 2 3 + C3 31 2 3 7) ∧
    IsC 47 (C4 47 3 3 2 5 + C3 47 2 3 9) := by
  sorry

end OMA.S_mo_74480
