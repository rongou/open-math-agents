import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_241516

/-- Numerical rational Chow ring A*(Y)_Q = Q + A1 + A2 + Q of a smooth projective threefold Y,
    equipped with intersection products and tangent Chern classes c1(Y), c2(Y). -/
structure ThreefoldChow (A1 A2 : Type) where
  zero1 : A1
  add1 : A1 → A1 → A1
  neg1 : A1 → A1
  smul1 : ℚ → A1 → A1
  zero2 : A2
  add2 : A2 → A2 → A2
  neg2 : A2 → A2
  smul2 : ℚ → A2 → A2
  mul11 : A1 → A1 → A2
  mul12 : A1 → A2 → ℚ
  c1Y : A1
  c2Y : A2

/-- Graded-commutative Q-algebra axioms for the truncated Chow ring of a smooth projective threefold. -/
def IsThreefoldChow {A1 A2 : Type} (Y : ThreefoldChow A1 A2) : Prop :=
  (∀ x y z : A1, Y.add1 (Y.add1 x y) z = Y.add1 x (Y.add1 y z)) ∧
  (∀ x y : A1, Y.add1 x y = Y.add1 y x) ∧
  (∀ x : A1, Y.add1 Y.zero1 x = x) ∧
  (∀ x : A1, Y.add1 x (Y.neg1 x) = Y.zero1) ∧
  (∀ a : ℚ, ∀ x y : A1, Y.smul1 a (Y.add1 x y) = Y.add1 (Y.smul1 a x) (Y.smul1 a y)) ∧
  (∀ a b : ℚ, ∀ x : A1, Y.smul1 (a + b) x = Y.add1 (Y.smul1 a x) (Y.smul1 b x)) ∧
  (∀ a b : ℚ, ∀ x : A1, Y.smul1 (a * b) x = Y.smul1 a (Y.smul1 b x)) ∧
  (∀ x : A1, Y.smul1 1 x = x) ∧
  (∀ x : A1, Y.smul1 0 x = Y.zero1) ∧
  (∀ a : ℚ, Y.smul1 a Y.zero1 = Y.zero1) ∧
  (∀ x : A1, Y.neg1 x = Y.smul1 (-1) x) ∧
  (∀ x y z : A2, Y.add2 (Y.add2 x y) z = Y.add2 x (Y.add2 y z)) ∧
  (∀ x y : A2, Y.add2 x y = Y.add2 y x) ∧
  (∀ x : A2, Y.add2 Y.zero2 x = x) ∧
  (∀ x : A2, Y.add2 x (Y.neg2 x) = Y.zero2) ∧
  (∀ a : ℚ, ∀ x y : A2, Y.smul2 a (Y.add2 x y) = Y.add2 (Y.smul2 a x) (Y.smul2 a y)) ∧
  (∀ a b : ℚ, ∀ x : A2, Y.smul2 (a + b) x = Y.add2 (Y.smul2 a x) (Y.smul2 b x)) ∧
  (∀ a b : ℚ, ∀ x : A2, Y.smul2 (a * b) x = Y.smul2 a (Y.smul2 b x)) ∧
  (∀ x : A2, Y.smul2 1 x = x) ∧
  (∀ x : A2, Y.smul2 0 x = Y.zero2) ∧
  (∀ a : ℚ, Y.smul2 a Y.zero2 = Y.zero2) ∧
  (∀ x : A2, Y.neg2 x = Y.smul2 (-1) x) ∧
  (∀ x y : A1, Y.mul11 x y = Y.mul11 y x) ∧
  (∀ x y z : A1, Y.mul11 (Y.add1 x y) z = Y.add2 (Y.mul11 x z) (Y.mul11 y z)) ∧
  (∀ a : ℚ, ∀ x y : A1, Y.mul11 (Y.smul1 a x) y = Y.smul2 a (Y.mul11 x y)) ∧
  (∀ x : A1, Y.mul11 Y.zero1 x = Y.zero2) ∧
  (∀ x y : A1, ∀ z : A2, Y.mul12 (Y.add1 x y) z = Y.mul12 x z + Y.mul12 y z) ∧
  (∀ x : A1, ∀ y z : A2, Y.mul12 x (Y.add2 y z) = Y.mul12 x y + Y.mul12 x z) ∧
  (∀ a : ℚ, ∀ x : A1, ∀ y : A2, Y.mul12 (Y.smul1 a x) y = a * Y.mul12 x y) ∧
  (∀ a : ℚ, ∀ x : A1, ∀ y : A2, Y.mul12 x (Y.smul2 a y) = a * Y.mul12 x y) ∧
  (∀ y : A2, Y.mul12 Y.zero1 y = 0) ∧
  (∀ x : A1, Y.mul12 x Y.zero2 = 0) ∧
  (∀ x y z : A1, Y.mul12 x (Y.mul11 y z) = Y.mul12 z (Y.mul11 x y))

/-- Chern character (ch0, ch1, ch2, ch3) of an object in D^b(Y). -/
structure ChernChar (A1 A2 : Type) where
  ch0 : ℚ
  ch1 : A1
  ch2 : A2
  ch3 : ℚ

/-- Addition of Chern characters (exact triangles and direct sums). -/
def chAdd {A1 A2 : Type} (Y : ThreefoldChow A1 A2)
    (x y : ChernChar A1 A2) : ChernChar A1 A2 :=
  ⟨x.ch0 + y.ch0, Y.add1 x.ch1 y.ch1, Y.add2 x.ch2 y.ch2, x.ch3 + y.ch3⟩

/-- Negation of a Chern character, corresponding to cohomological shift [1]. -/
def chNeg {A1 A2 : Type} (Y : ThreefoldChow A1 A2)
    (x : ChernChar A1 A2) : ChernChar A1 A2 :=
  ⟨-x.ch0, Y.neg1 x.ch1, Y.neg2 x.ch2, -x.ch3⟩

/-- Derived dual Chern character ch(E^v) = (ch0, -ch1, ch2, -ch3). -/
def chDual {A1 A2 : Type} (Y : ThreefoldChow A1 A2)
    (x : ChernChar A1 A2) : ChernChar A1 A2 :=
  ⟨x.ch0, Y.neg1 x.ch1, x.ch2, -x.ch3⟩

/-- Truncated graded product in A*(Y)_Q, corresponding to derived tensor product. -/
def chMul {A1 A2 : Type} (Y : ThreefoldChow A1 A2)
    (x y : ChernChar A1 A2) : ChernChar A1 A2 :=
  ⟨x.ch0 * y.ch0,
   Y.add1 (Y.smul1 x.ch0 y.ch1) (Y.smul1 y.ch0 x.ch1),
   Y.add2 (Y.add2 (Y.smul2 x.ch0 y.ch2) (Y.mul11 x.ch1 y.ch1)) (Y.smul2 y.ch0 x.ch2),
   x.ch0 * y.ch3 + Y.mul12 x.ch1 y.ch2 + Y.mul12 y.ch1 x.ch2 + x.ch3 * y.ch0⟩

/-- Todd class td(Y) = (1, c1/2, (c1^2 + c2)/12, (c1 * c2)/24) of a smooth projective threefold. -/
def tdClass {A1 A2 : Type} (Y : ThreefoldChow A1 A2) : ChernChar A1 A2 :=
  ⟨1,
   Y.smul1 (1 / 2) Y.c1Y,
   Y.smul2 (1 / 12) (Y.add2 (Y.mul11 Y.c1Y Y.c1Y) Y.c2Y),
   (1 / 24) * Y.mul12 Y.c1Y Y.c2Y⟩

/-- Chern character ch(O_Y(D)) = (1, D, D^2/2, D^3/6) of a line bundle O_Y(D). -/
def chLineBundle {A1 A2 : Type} (Y : ThreefoldChow A1 A2) (D : A1) : ChernChar A1 A2 :=
  ⟨1,
   D,
   Y.smul2 (1 / 2) (Y.mul11 D D),
   (1 / 6) * Y.mul12 D (Y.mul11 D D)⟩

/-- Hirzebruch-Riemann-Roch holomorphic Euler characteristic chi(Y, E) = int_Y ch(E) * td(Y). -/
def chiSheaf {A1 A2 : Type} (Y : ThreefoldChow A1 A2) (E : ChernChar A1 A2) : ℚ :=
  (chMul Y E (tdClass Y)).ch3

/-- Hirzebruch-Riemann-Roch Euler pairing chi(M, N) = int_Y ch(M)^v * ch(N) * td(Y). -/
def chiPair {A1 A2 : Type} (Y : ThreefoldChow A1 A2) (M N : ChernChar A1 A2) : ℚ :=
  chiSheaf Y (chMul Y (chDual Y M) N)

/-- Predicate that N is supported in dimension at most 1 (ch0 = 0 and ch1 = 0). -/
def IsCurveSupported {A1 A2 : Type} (Y : ThreefoldChow A1 A2) (N : ChernChar A1 A2) : Prop :=
  N.ch0 = 0 ∧ N.ch1 = Y.zero1

/-- Concrete Chow ring of projective 3-space P^3: A*(P^3)_Q = Q[H]/(H^4), c1 = 4H, c2 = 6H^2. -/
def P3Chow : ThreefoldChow ℚ ℚ where
  zero1 := 0
  add1 := (· + ·)
  neg1 := (- ·)
  smul1 := (· * ·)
  zero2 := 0
  add2 := (· + ·)
  neg2 := (- ·)
  smul2 := (· * ·)
  mul11 := (· * ·)
  mul12 := (· * ·)
  c1Y := 4
  c2Y := 6

/-- Chern character of O_L for a line L = P^1 in P^3 via its Koszul resolution
    0 -> O(-2) -> O(-1)^2 -> O -> O_L -> 0. -/
def chP3Line : ChernChar ℚ ℚ :=
  chAdd P3Chow
    (chAdd P3Chow
      (chLineBundle P3Chow 0)
      (chNeg P3Chow (chAdd P3Chow (chLineBundle P3Chow (-1)) (chLineBundle P3Chow (-1)))))
    (chLineBundle P3Chow (-2))

/-- Chern character of the twisted line sheaf O_L(k) = O_L tensor O_{P^3}(k) on L = P^1 in P^3. -/
def chP3LineTwist (k : ℚ) : ChernChar ℚ ℚ :=
  chMul P3Chow chP3Line (chLineBundle P3Chow k)

/-- Chern character of O_{C_e} for a smooth plane curve C_e of degree e in P^3 via its Koszul
    resolution 0 -> O(-e-1) -> O(-1) + O(-e) -> O -> O_{C_e} -> 0. -/
def chP3PlaneCurve (e : ℚ) : ChernChar ℚ ℚ :=
  chAdd P3Chow
    (chAdd P3Chow
      (chLineBundle P3Chow 0)
      (chNeg P3Chow (chAdd P3Chow (chLineBundle P3Chow (-1)) (chLineBundle P3Chow (-e)))))
    (chLineBundle P3Chow (-e - 1))

/-- Main theorem for mo-241516 (Bridgeland, Flops and derived categories, Lemma 4.6):
    1. General threefold HRR master formula for any M in D^b(Y) with ch0(M) = r, c1(M) = D'
       and any curve-supported N' with 1-cycle class C' = ch2(N'):
       (a) chi(M, N') = r * chi(Y, N') - D' * C' and chi(M, N'[1]) = D' * C' - r * chi(Y, N');
       (b) chi(M, N'[1]) = D' * C' iff r * chi(Y, N') = 0;
       (c) twisting N' by O_Y(L) preserves curve support and shifts chi(Y, N') by L * C',
           and adjunction holds: chi(O_Y(D'), N') = chi(Y, N' tensor O_Y(-D')).
    2. Resolution of the MathOverflow discrepancy and Bridgeland's Lemma 4.6:
       (a) for a curve sheaf with Riemann-Roch Euler characteristic chi(Y, N') = k + 1 - g,
           chi(M, N'[1]) = D' * C' - r * (k + 1 - g);
       (b) for untwisted O_{C'} (k = 0) and M = O_Y(D') (r = 1),
           chi(O_Y(D'), O_{C'}[1]) = D' * C' - 1 + g, which equals D' * C' iff g = 1;
       (c) for Bridgeland's rational curve sheaf O_C(-1) (g = 0, k = -1), chi(Y, N') = 0
           and chi(O_W(D), O_C(-1)[1]) = D * C (preserved under any derived equivalence Phi).
    3. Concrete non-degeneracy witnesses on Y = P^3 via Koszul resolutions:
       (a) P3Chow is a valid threefold Chow ring;
       (b) for a line L = P^1 in P^3, ch(O_L) is curve-supported with [L] = H^2 and chi(O_L) = 1,
           giving the counterexample chi(O(d), O_L[1]) = d - 1 != d, whereas Bridgeland's twist
           O_L(-1) has chi(O_L(-1)) = 0 and chi(O(d), O_L(-1)[1]) = d = D * L;
       (c) for a smooth plane curve C_e of degree e, chi(O_{C_e}) = 1 - (e-1)(e-2)/2, so the
           elliptic cubic (e = 3, g = 1) satisfies chi(O(d), O_{C_3}[1]) = 3d = D * C_3, while
           the genus-3 quartic (e = 4) fails with chi(O(d), O_{C_4}[1]) = 4d + 2 != 4d. -/
theorem main :
    (∀ {A1 A2 : Type} (Y : ThreefoldChow A1 A2), IsThreefoldChow Y →
      ∀ (M N : ChernChar A1 A2), IsCurveSupported Y N →
        chiPair Y M N = M.ch0 * chiSheaf Y N - Y.mul12 M.ch1 N.ch2 ∧
        chiPair Y M (chNeg Y N) = Y.mul12 M.ch1 N.ch2 - M.ch0 * chiSheaf Y N ∧
        (chiPair Y M (chNeg Y N) = Y.mul12 M.ch1 N.ch2 ↔ M.ch0 * chiSheaf Y N = 0) ∧
        (∀ L : A1,
          IsCurveSupported Y (chMul Y N (chLineBundle Y L)) ∧
          (chMul Y N (chLineBundle Y L)).ch2 = N.ch2 ∧
          chiSheaf Y (chMul Y N (chLineBundle Y L)) = chiSheaf Y N + Y.mul12 L N.ch2) ∧
        chiPair Y (chLineBundle Y M.ch1) N =
          chiSheaf Y (chMul Y N (chLineBundle Y (Y.neg1 M.ch1)))) ∧
    (∀ {A1 A2 : Type} (Y : ThreefoldChow A1 A2), IsThreefoldChow Y →
      ∀ (M N : ChernChar A1 A2) (k g : ℚ),
        IsCurveSupported Y N → chiSheaf Y N = k + 1 - g →
        chiPair Y M (chNeg Y N) = Y.mul12 M.ch1 N.ch2 - M.ch0 * (k + 1 - g) ∧
        (k = 0 →
          chiPair Y (chLineBundle Y M.ch1) (chNeg Y N) = Y.mul12 M.ch1 N.ch2 - 1 + g ∧
          (chiPair Y (chLineBundle Y M.ch1) (chNeg Y N) = Y.mul12 M.ch1 N.ch2 ↔ g = 1)) ∧
        (g = 0 → k = -1 →
          chiSheaf Y N = 0 ∧
          chiPair Y (chLineBundle Y M.ch1) (chNeg Y N) = Y.mul12 M.ch1 N.ch2)) ∧
    (IsThreefoldChow P3Chow ∧
      IsCurveSupported P3Chow chP3Line ∧
      chP3Line.ch2 = 1 ∧
      chiSheaf P3Chow chP3Line = 1 ∧
      (∀ d : ℚ,
        chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow chP3Line) = d - 1 ∧
        chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow chP3Line) ≠ d) ∧
      IsCurveSupported P3Chow (chP3LineTwist (-1)) ∧
      (chP3LineTwist (-1)).ch2 = 1 ∧
      chiSheaf P3Chow (chP3LineTwist (-1)) = 0 ∧
      (∀ d : ℚ,
        chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow (chP3LineTwist (-1))) = d) ∧
      (∀ e : ℚ,
        IsCurveSupported P3Chow (chP3PlaneCurve e) ∧
        (chP3PlaneCurve e).ch2 = e ∧
        chiSheaf P3Chow (chP3PlaneCurve e) = 1 - (e - 1) * (e - 2) / 2) ∧
      (∀ d : ℚ,
        chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow (chP3PlaneCurve 3)) = 3 * d ∧
        chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow (chP3PlaneCurve 4)) = 4 * d + 2 ∧
        chiPair P3Chow (chLineBundle P3Chow d) (chNeg P3Chow (chP3PlaneCurve 4)) ≠ 4 * d)) := by
  sorry

end OMA.S_mo_241516
