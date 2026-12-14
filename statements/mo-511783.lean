import Mathlib

/-!
# Descent of Zink's Witt-vector exact sequence from rational algebras

Source: https://mathoverflow.net/questions/511783

Zink's right Cartier operator $F$ acts as Verschiebung. The curve in
(212) is the inverse of the product of the positive Artin–Hasse factors
$E_p(x_i t^{p^i})$, using the sign convention $1-at$ from (197).
The integral Artin–Hasse series is the Cartier-theoretic input already
available in the paper. The theorem takes that series with its exact
rational coefficient identity and descends rational group exactness.
-/

namespace OMA.S_mo_511783

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]
variable {B A : Type} [CommRing B] [CommRing A]

/-- Witt vectors with finite support and all coordinates in the nilpotent ideal. -/
def FiniteWitt (I : Ideal A) (x : WittVector p A) : Prop :=
  (∀ i, x.coeff i ∈ I) ∧ ∃ n, ∀ i ≥ n, x.coeff i = 0

/-- Right multiplication by $F-1$ in Zink's convention. -/
noncomputable def difference (x : WittVector p A) : WittVector p A :=
  WittVector.verschiebung x - x

/-- The normalized polynomial used to evaluate a single Witt coordinate. -/
noncomputable def coordinateExp [Algebra B A] (q : Polynomial B) (a : A) : A :=
  1 + a + a ^ 2 * q.eval₂ (algebraMap B A) a

/-- The product of the Artin–Hasse factors evaluated at one. -/
noncomputable def hex [Algebra B A] (q : Polynomial B) (x : WittVector p A) : A :=
  ∏ᶠ i : ℕ, coordinateExp q (x.coeff i)

/-- Exactness for Witt addition and multiplication of principal units. -/
structure GroupExact (p : ℕ) [Fact p.Prime] (I : Ideal A)
    (H : WittVector p A → A) : Prop where
  difference_closed : ∀ x : WittVector p A, FiniteWitt I x → FiniteWitt I (difference x)
  difference_inj : ∀ x y : WittVector p A, FiniteWitt I x → FiniteWitt I y → difference x = difference y → x = y
  principal : ∀ x : WittVector p A, FiniteWitt I x → H x - 1 ∈ I
  kernel : ∀ y : WittVector p A, FiniteWitt I y →
    (H y = 1 ↔ ∃ x : WittVector p A, FiniteWitt I x ∧ difference x = y)
  onto : ∀ u, u - 1 ∈ I → ∃ x : WittVector p A, FiniteWitt I x ∧ H x = u
  zero : FiniteWitt I (0 : WittVector p A)
  add : ∀ x y : WittVector p A, FiniteWitt I x → FiniteWitt I y → FiniteWitt I (x + y)
  neg : ∀ x : WittVector p A, FiniteWitt I x → FiniteWitt I (-x)
  difference_add : ∀ x y : WittVector p A, difference (x + y) = difference x + difference y
  map_zero : H 0 = 1
  map_add : ∀ x y : WittVector p A, FiniteWitt I x → FiniteWitt I y → H (x + y) = H x * H y

/-- The exact sequence written with the positive Artin–Hasse factors. -/
abbrev SequenceExact [Algebra B A] (p : ℕ) [Fact p.Prime]
    (q : Polynomial B) (I : Ideal A) : Prop :=
  GroupExact p I (hex q)

/-- The prime ideal $(p)$ of the integers. -/
def integerPrime (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

instance integerPrime_isPrime (p : ℕ) [Fact p.Prime] : (integerPrime p).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)

/-- The coefficient ring $\mathbb Z_{(p)}$. -/
abbrev LocalIntegers (p : ℕ) [Fact p.Prime] := Localization.AtPrime (integerPrime p)

/-- The canonical map from $\mathbb Z_{(p)}$ to the rationals. -/
noncomputable def localToRat (p : ℕ) [Fact p.Prime] : LocalIntegers p →+* ℚ :=
  IsLocalization.lift (g := Int.castRingHom ℚ) (M := (integerPrime p).primeCompl) fun y => by
    apply isUnit_iff_ne_zero.mpr
    have hy : (y : ℤ) ≠ 0 := fun h =>
      (Ideal.mem_primeCompl_iff.mp y.property) (h.symm ▸ (integerPrime p).zero_mem)
    change ((y : ℤ) : ℚ) ≠ 0
    exact_mod_cast hy

noncomputable instance localRatAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra (LocalIntegers p) ℚ := (localToRat p).toAlgebra

/-- Zink's projector in logarithmic coordinates, retaining the $p$-power degrees. -/
noncomputable def pTypicalPart (p : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ := by
  classical
  exact PowerSeries.mk fun n =>
    if n ≠ 0 ∧ ∃ j : ℕ, p ^ j = n then PowerSeries.coeff n f else 0

/-- The series $-\log(1-X)$ with zero constant coefficient. -/
noncomputable def negativeLogOneSubX : PowerSeries ℚ :=
  PowerSeries.mk fun n => (n : ℚ)⁻¹

/-- The logarithm of the positive factor obtained from the Cartier projector. -/
noncomputable def artinHasseLog (p : ℕ) : PowerSeries ℚ :=
  pTypicalPart p negativeLogOneSubX

/-- The positive rational Artin–Hasse series $\exp(\sum_j X^{p^j}/p^j)$. -/
noncomputable def rationalArtinHasse (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (artinHasseLog p) (PowerSeries.exp ℚ)

/-- The terms of degree at least two, shifted down by two before truncation. -/
noncomputable def artinHasseTail (e : PowerSeries B) (r : ℕ) : Polynomial B :=
  PowerSeries.trunc r (PowerSeries.mk fun n => PowerSeries.coeff (n + 2) e)

/-- The Artin–Hasse factor truncated below the nilpotence bound. -/
noncomputable def artinHasseFactor (e : PowerSeries B) (r : ℕ) : Polynomial B :=
  PowerSeries.trunc (r + 2) e

/-- The positive curve before inversion in (212), with parameter $t$. -/
noncomputable def positiveCurve [Algebra B A] (e : PowerSeries B) (r : ℕ)
    (x : WittVector p A) : Polynomial A :=
  ∏ᶠ i : ℕ, (artinHasseFactor e r).eval₂
    ((Polynomial.C : A →+* Polynomial A).comp (algebraMap B A))
    (Polynomial.C (x.coeff i) * Polynomial.X ^ (p ^ i))

/-- Zink's map in (212), using the curve convention from (197). -/
noncomputable def zinkHex [Algebra B A] (e : PowerSeries B) (r : ℕ)
    (x : WittVector p A) : A :=
  (Ring.inverse (positiveCurve e r x)).eval 1

/-- The kernel of the scalar projection of the unitalization. -/
def augmentationIdeal (B N : Type) [CommRing B] [NonUnitalCommRing N] [Module B N]
    [IsScalarTower B N N] [SMulCommClass B N N] : Ideal (Unitization B N) :=
  RingHom.ker (Unitization.fstHom B N).toRingHom

/-- Nilpotence of the nonunital algebra, expressed on products of its elements. -/
def NilpotentProducts (B N : Type) [CommRing B] [NonUnitalCommRing N] [Module B N]
    [IsScalarTower B N N] [SMulCommClass B N N] (n : ℕ) : Prop :=
  ∀ x : Fin n → N, (∏ i, Unitization.inr (R := B) (x i)) = 0

/-- Rational group exactness descends to every nilpotent nonunital algebra. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (e : PowerSeries (LocalIntegers p)),
      PowerSeries.map (localToRat p) e = rationalArtinHasse p →
      ∀ (r : ℕ),
      (∀ (C : Type) [CommRing C] [Algebra ℚ C] [Algebra (LocalIntegers p) C]
        [IsScalarTower (LocalIntegers p) ℚ C] (J : Ideal C),
          J ^ (r + 2) = ⊥ → GroupExact p J (zinkHex e r)) →
      ∀ (N : Type) [NonUnitalCommRing N] [Module (LocalIntegers p) N]
        [IsScalarTower (LocalIntegers p) N N] [SMulCommClass (LocalIntegers p) N N],
        NilpotentProducts (LocalIntegers p) N (r + 2) →
        GroupExact p (augmentationIdeal (LocalIntegers p) N) (zinkHex e r) := by
  sorry

end OMA.S_mo_511783
