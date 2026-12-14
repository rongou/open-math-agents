import Mathlib.Logic.Basic

namespace OMA.S_mo_458327

-- Holomorphic Euler characteristic of a connected smooth complex projective surface
-- with Hodge numbers h^{0,0} = 1, h^{0,1} = h01, h^{0,2} = h02.
def surfaceChi (h01 h02 : Nat) : Int :=
  1 - (h01 : Int) + (h02 : Int)

-- Binomial coefficient C(m, 4) for m : Nat.
def choose4 (m : Nat) : Int :=
  ((m : Int) * ((m : Int) - 1) * ((m : Int) - 2) * ((m : Int) - 3)) / 24

-- Holomorphic Euler characteristic chi(O_{X_d}) = 1 - C(d - 1, 4) of a smooth
-- hypersurface X_d of degree d in unweighted P^4.
def p4HypersurfaceChi (d : Nat) : Int :=
  1 - choose4 (d - 1)

-- Concrete integer polynomials represented by their coefficient sequence Nat -> Int.
abbrev IntPoly := Nat -> Int

def polyOne : IntPoly := fun k => if k = 0 then 1 else 0

-- Multiplication of a polynomial p(t) by (1 - t^a).
def polyMulOneMinus (p : IntPoly) (a : Nat) : IntPoly :=
  fun k => if k < a then p k else p k - p (k - a)

-- Multiplication of a polynomial p(t) by (t + c).
def polyMulXPlusC (p : IntPoly) (c : Int) : IntPoly :=
  fun k => (if k = 0 then 0 else p (k - 1)) + c * p k

-- The binomial polynomial 1 - t^d.
def oneMinusXPow (d : Nat) : IntPoly :=
  fun k => (if k = 0 then 1 else 0) - (if k = d then 1 else 0)

-- Sum of the 5 positive weights of weighted projective 4-space P(a0, a1, a2, a3, a4).
def weightSum (a : Fin 5 -> Nat) : Nat :=
  a 0 + a 1 + a 2 + a 3 + a 4

-- Number of coordinates of weight 1: #{i : a_i = 1} = h^0(H, O_H(1)) = p_g(H).
def countWeightOne (a : Fin 5 -> Nat) : Nat :=
  (if a 0 = 1 then 1 else 0) +
  (if a 1 = 1 then 1 else 0) +
  (if a 2 = 1 then 1 else 0) +
  (if a 3 = 1 then 1 else 0) +
  (if a 4 = 1 then 1 else 0)

-- Denominator polynomial D_a(t) = prod_{i=0}^4 (1 - t^{a_i}) of the Hilbert series
-- of a hypersurface in P(a0, a1, a2, a3, a4).
def weightDenom (a : Fin 5 -> Nat) : IntPoly :=
  polyMulOneMinus
    (polyMulOneMinus
      (polyMulOneMinus
        (polyMulOneMinus
          (polyMulOneMinus polyOne (a 0))
          (a 1))
        (a 2))
      (a 3))
    (a 4)

-- Numerator N_a(t) = (1 - t^{s+1}) - (t + c_1) * D_a(t) of the strictly proper rational
-- remainder r_a(t) = N_a(t) / D_a(t) in the Hilbert series of a canonically embedded
-- hypersurface H of degree s + 1 in P(a0, a1, a2, a3, a4), where s = sum a_i and
-- c_1 = #{i : a_i = 1}. Since deg N_a < deg D_a and D_a(0) = 1, the quasipolynomial
-- evaluation at 0 gives chi(O_H) = r_a(0) = N_a(0).
def remainderNum (a : Fin 5 -> Nat) : IntPoly :=
  fun k =>
    oneMinusXPow (weightSum a + 1) k -
      polyMulXPlusC (weightDenom a) (countWeightOne a : Int) k

-- Well-formedness of P(a0, a1, a2, a3, a4): every 4-element subset has gcd = 1.
def IsWellFormedWeights (a : Fin 5 -> Nat) : Prop :=
  Nat.gcd (Nat.gcd (a 1) (a 2)) (Nat.gcd (a 3) (a 4)) = 1 /\
  Nat.gcd (Nat.gcd (a 0) (a 2)) (Nat.gcd (a 3) (a 4)) = 1 /\
  Nat.gcd (Nat.gcd (a 0) (a 1)) (Nat.gcd (a 3) (a 4)) = 1 /\
  Nat.gcd (Nat.gcd (a 0) (a 1)) (Nat.gcd (a 2) (a 4)) = 1 /\
  Nat.gcd (Nat.gcd (a 0) (a 1)) (Nat.gcd (a 2) (a 3)) = 1

-- Reid's terminal criterion for a 3-dimensional cyclic quotient singularity (1/r)(b1, b2, b3):
-- r >= 2 and every nontrivial element k in {1, ..., r - 1} has age > 1.
def IsTerminalCyclicQuotient (r b1 b2 b3 : Nat) : Prop :=
  r >= 2 /\
  forall k : Nat, 1 <= k -> k < r ->
    ((k * b1) % r) + ((k * b2) % r) + ((k * b3) % r) > r

-- Concrete Iano-Fletcher weights (1, 2, 2, 3, 3) for the degree-12 hypersurface
-- H_12 = {x0^12 + x1^6 + x2^6 + x3^4 + x4^4 = 0} in P(1, 2, 2, 3, 3).
def fletcherWeights : Fin 5 -> Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 3

def fletcherDeg : Nat := 12

theorem main :
    -- Part 1: Simply connected smooth projective surfaces (h^{0,1} = 0) never have chi(O_S) = 0.
    (forall h01 h02 : Nat, h01 = 0 -> surfaceChi h01 h02 >= 1 /\ surfaceChi h01 h02 ≠ 0) /\
    -- Part 2: In unweighted P^4, the Calabi-Yau quintic (d = 5) has chi = 0, while every
    -- general-type smooth hypersurface (d >= 6) has chi(O_{X_d}) <= -4 < 0.
    (p4HypersurfaceChi 5 = 0 /\ forall d : Nat, d >= 6 -> p4HypersurfaceChi d <= -4) /\
    -- Part 3: General Hilbert-series theorem for any degree-(s + 1) weighted hypersurface H
    -- in P(a0, a1, a2, a3, a4) with positive weights a_i >= 1:
    -- D_a(0) = 1, deg(N_a) < s = deg(D_a), and chi(O_H) = N_a(0) = 1 - #{i : a_i = 1}.
    (forall a : Fin 5 -> Nat, (forall i : Fin 5, a i >= 1) ->
      weightDenom a 0 = 1 /\
      (forall k : Nat, k >= weightSum a -> remainderNum a k = 0) /\
      remainderNum a 0 = 1 - (countWeightOne a : Int)) /\
    -- Part 4: Concrete Iano-Fletcher general-type threefold H_12 in P(1, 2, 2, 3, 3):
    -- well-formed, canonically embedded (d = s + 1), Fermat quasi-smooth, isolated terminal
    -- cyclic quotient singularities of types (1/2)(1,1,1) and (1/3)(1,2,2), and chi(O_X) = 0.
    (IsWellFormedWeights fletcherWeights /\
     fletcherDeg = weightSum fletcherWeights + 1 /\
     (forall i : Fin 5, fletcherDeg % fletcherWeights i = 0) /\
     (forall x : Fin 5 -> Int,
       (12 * (x 0) ^ 11 = 0 /\ 6 * (x 1) ^ 5 = 0 /\ 6 * (x 2) ^ 5 = 0 /\
        4 * (x 3) ^ 3 = 0 /\ 4 * (x 4) ^ 3 = 0) -> forall i : Fin 5, x i = 0) /\
     IsTerminalCyclicQuotient 2 1 1 1 /\
     IsTerminalCyclicQuotient 3 1 2 2 /\
     countWeightOne fletcherWeights = 1 /\
     remainderNum fletcherWeights 0 = 0) := by
  sorry

end OMA.S_mo_458327
