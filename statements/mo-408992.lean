import Mathlib.Algebra.Ring.Int.Defs

/-!
# Lie Derivations of Poisson Algebras and Symplectic Function Algebras (mo-408992)

This file formalizes the algebraic theory of Lie derivations on Poisson algebras
(in particular, the algebra of functions on a symplectic manifold), addressing
MathOverflow question 408992:
- General Lie algebra and ideal structure of `Der_Lie(A) ⊇ Der_Pois(A) ⊇ Ham(A)`
  and preservation of the Poisson center.
- The Avez-Lichnerowicz-Diaz-Miranda mechanisms producing Lie derivations that
  are not associative derivations (vector fields): conformal/Liouville Lie
  derivations `X + c * id` and central/integral Lie derivations `lambda * 1`.
- Concrete non-compact symplectic model: the polynomial Poisson algebra `Z[q, p]`
  with Darboux bracket `{f, g} = d_q f * d_p g - d_p f * d_q g`, its Poisson
  center `Q * 1`, unique scalar extraction `D(1) = c * 1`, explicit non-Poisson
  conformal Lie derivation `D_conf`, and unique decomposition `D = D_0 + c * D_conf`.
- Concrete compact symplectic model: the symplectic 2-torus Laurent Poisson
  algebra `Z[u^{+-1}, v^{+-1}]` with integral functional `tau(f) = coeff_{0,0}(f)`
  vanishing on `{A, A}`, yielding an integral central Lie derivation `D_tau` that
  is neither an associative derivation nor of conformal type `X + c * id`.
-/

namespace OMA.S_mo_408992

/-- A commutative `R`-algebra equipped with an `R`-bilinear, alternating, Jacobi,
    Leibniz Poisson bracket `{·, ·}`. -/
structure PoissonAlg (R : Type) [CommRing R] where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  smul : R → carrier → carrier
  bracket : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (r + s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (r * s) a = smul r (smul s a)
  one_smul : ∀ a, smul 1 a = a
  zero_smul : ∀ a, smul 0 a = zero
  smul_mul_assoc : ∀ r a b, mul (smul r a) b = smul r (mul a b)
  bracket_add_left : ∀ a b c, bracket (add a b) c = add (bracket a c) (bracket b c)
  bracket_smul_left : ∀ r a b, bracket (smul r a) b = smul r (bracket a b)
  bracket_skew : ∀ a b, bracket b a = neg (bracket a b)
  bracket_self : ∀ a, bracket a a = zero
  bracket_jacobi : ∀ a b c,
    add (add (bracket a (bracket b c)) (bracket b (bracket c a)))
      (bracket c (bracket a b)) = zero
  bracket_leibniz : ∀ a b c,
    bracket a (mul b c) = add (mul (bracket a b) c) (mul b (bracket a c))

/-- An `R`-linear endomorphism of a Poisson algebra. -/
def IsRLinear {R : Type} [CommRing R] (A : PoissonAlg R) (D : A.carrier → A.carrier) : Prop :=
  (∀ a b, D (A.add a b) = A.add (D a) (D b)) ∧
  (∀ r a, D (A.smul r a) = A.smul r (D a))

/-- An `R`-linear functional `A → R`. -/
def IsRFunctional {R : Type} [CommRing R] (A : PoissonAlg R) (lam : A.carrier → R) : Prop :=
  (∀ a b, lam (A.add a b) = lam a + lam b) ∧
  (∀ r a, lam (A.smul r a) = r * lam a)

/-- An associative derivation of `A` (the algebraic analogue of a vector field). -/
def IsAssocDer {R : Type} [CommRing R] (A : PoissonAlg R) (D : A.carrier → A.carrier) : Prop :=
  IsRLinear A D ∧
  ∀ a b, D (A.mul a b) = A.add (A.mul (D a) b) (A.mul a (D b))

/-- A Lie derivation of `(A, {·, ·})`: `R`-linear and `D{f, g} = {Df, g} + {f, Dg}`. -/
def IsLieDer {R : Type} [CommRing R] (A : PoissonAlg R) (D : A.carrier → A.carrier) : Prop :=
  IsRLinear A D ∧
  ∀ a b, D (A.bracket a b) = A.add (A.bracket (D a) b) (A.bracket a (D b))

/-- A Poisson derivation (the algebraic analogue of a symplectic vector field). -/
def IsPoisDer {R : Type} [CommRing R] (A : PoissonAlg R) (D : A.carrier → A.carrier) : Prop :=
  IsAssocDer A D ∧ IsLieDer A D

/-- A conformal Poisson derivation of weight `c ∈ R` (analogue of a conformal
    symplectic vector field satisfying `L_X ω = -c ω`, i.e.,
    `X{f, g} = {Xf, g} + {f, Xg} + c {f, g}`). -/
def IsConformalPoisDer {R : Type} [CommRing R] (A : PoissonAlg R) (c : R)
    (X : A.carrier → A.carrier) : Prop :=
  IsAssocDer A X ∧
  ∀ a b, X (A.bracket a b) =
    A.add (A.add (A.bracket (X a) b) (A.bracket a (X b))) (A.smul c (A.bracket a b))

/-- Element in the Poisson center `Z_Pois(A)`. -/
def IsPoissonCentral {R : Type} [CommRing R] (A : PoissonAlg R) (h : A.carrier) : Prop :=
  ∀ g, A.bracket h g = A.zero

/-- Hamiltonian derivation `ad_h(f) = {h, f}`. -/
def hamDer {R : Type} [CommRing R] (A : PoissonAlg R) (h : A.carrier) : A.carrier → A.carrier :=
  fun f => A.bracket h f

/-- Commutator `[D1, D2] = D1 ∘ D2 - D2 ∘ D1` of maps on `A`. -/
def commDer {R : Type} [CommRing R] (A : PoissonAlg R)
    (D1 D2 : A.carrier → A.carrier) : A.carrier → A.carrier :=
  fun f => A.add (D1 (D2 f)) (A.neg (D2 (D1 f)))

/-- The associative Leibniz defect `D(fg) - (Df)g - f(Dg)`. -/
def leibnizDefect {R : Type} [CommRing R] (A : PoissonAlg R)
    (D : A.carrier → A.carrier) (a b : A.carrier) : A.carrier :=
  A.add (D (A.mul a b)) (A.neg (A.add (A.mul (D a) b) (A.mul a (D b))))

/-- Finite sum `∑_{k=0}^{n-1} f k` in `Int`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- Bivariate polynomials `Z[q, p]` represented as finitely supported coefficient
    tables `Nat → Nat → Int`. -/
structure Poly2 where
  coeff : Nat → Nat → Int
  finite : ∃ N : Nat, ∀ i j, N ≤ i ∨ N ≤ j → coeff i j = 0

/-- Constant polynomial `c ∈ Z[q, p]`. -/
def poly2Const (c : Int) : Poly2 where
  coeff i j := if i = 0 ∧ j = 0 then c else 0
  finite := ⟨1, fun i j h => by
    have hne : ¬ (i = 0 ∧ j = 0) := by omega
    simp [hne]⟩

/-- Coordinate polynomial `q ∈ Z[q, p]`. -/
def poly2Q : Poly2 where
  coeff i j := if i = 1 ∧ j = 0 then 1 else 0
  finite := ⟨2, fun i j h => by
    have hne : ¬ (i = 1 ∧ j = 0) := by omega
    simp [hne]⟩

/-- Coordinate polynomial `p ∈ Z[q, p]`. -/
def poly2P : Poly2 where
  coeff i j := if i = 0 ∧ j = 1 then 1 else 0
  finite := ⟨2, fun i j h => by
    have hne : ¬ (i = 0 ∧ j = 1) := by omega
    simp [hne]⟩

/-- Addition on `Z[q, p]`. -/
def poly2Add (f g : Poly2) : Poly2 where
  coeff i j := f.coeff i j + g.coeff i j
  finite := by
    rcases f.finite with ⟨Nf, hNf⟩
    rcases g.finite with ⟨Ng, hNg⟩
    refine ⟨max Nf Ng, fun i j h => ?_⟩
    have hf : f.coeff i j = 0 := hNf i j (by omega)
    have hg : g.coeff i j = 0 := hNg i j (by omega)
    rw [hf, hg, add_zero]

/-- Negation on `Z[q, p]`. -/
def poly2Neg (f : Poly2) : Poly2 where
  coeff i j := -f.coeff i j
  finite := by
    rcases f.finite with ⟨Nf, hNf⟩
    exact ⟨Nf, fun i j h => by rw [hNf i j h, neg_zero]⟩

/-- Scalar multiplication on `Z[q, p]`. -/
def poly2Smul (r : Int) (f : Poly2) : Poly2 where
  coeff i j := r * f.coeff i j
  finite := by
    rcases f.finite with ⟨Nf, hNf⟩
    exact ⟨Nf, fun i j h => by rw [hNf i j h, mul_zero]⟩

/-- Multiplication (Cauchy product) on `Z[q, p]`. -/
def poly2Mul (f g : Poly2) : Poly2 where
  coeff i j :=
    sumInt (i + 1) (fun a =>
      sumInt (j + 1) (fun b => f.coeff a b * g.coeff (i - a) (j - b)))
  finite := by
    rcases f.finite with ⟨Nf, hNf⟩
    rcases g.finite with ⟨Ng, hNg⟩
    have hsum0 : ∀ (n : Nat) (h : Nat → Int), (∀ k, k < n → h k = 0) → sumInt n h = 0 := by
      intro n h hh
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [sumInt]
        rw [ih (fun k hk => hh k (by omega)), hh m (by omega), add_zero]
    refine ⟨Nf + Ng, fun i j hij => ?_⟩
    apply hsum0
    intro a ha
    apply hsum0
    intro b hb
    cases Nat.lt_or_ge a Nf with
    | inr ha' => rw [hNf a b (Or.inl ha'), zero_mul]
    | inl ha' =>
      cases Nat.lt_or_ge b Nf with
      | inr hb' => rw [hNf a b (Or.inr hb'), zero_mul]
      | inl hb' =>
        have h2 : Ng ≤ i - a ∨ Ng ≤ j - b := by omega
        rw [hNg (i - a) (j - b) h2, mul_zero]

/-- Formal partial derivative `∂/∂q` on `Z[q, p]`. -/
def poly2Dq (f : Poly2) : Poly2 where
  coeff i j := ((i + 1 : Nat) : Int) * f.coeff (i + 1) j
  finite := by
    rcases f.finite with ⟨Nf, hNf⟩
    exact ⟨Nf, fun i j h => by rw [hNf (i + 1) j (by omega), mul_zero]⟩

/-- Formal partial derivative `∂/∂p` on `Z[q, p]`. -/
def poly2Dp (f : Poly2) : Poly2 where
  coeff i j := ((j + 1 : Nat) : Int) * f.coeff i (j + 1)
  finite := by
    rcases f.finite with ⟨Nf, hNf⟩
    exact ⟨Nf, fun i j h => by rw [hNf i (j + 1) (by omega), mul_zero]⟩

/-- Darboux Poisson bracket `{f, g} = (∂_q f)(∂_p g) - (∂_p f)(∂_q g)` on `Z[q, p]`. -/
def poly2Bracket (f g : Poly2) : Poly2 :=
  poly2Add (poly2Mul (poly2Dq f) (poly2Dp g)) (poly2Neg (poly2Mul (poly2Dp f) (poly2Dq g)))

/-- Coefficient extraction for formal Laurent polynomials on the 2-torus `T^2`. -/
def torus2Eval : List (Int × Int × Int) → Int → Int → Int
  | [], _, _ => 0
  | (m, n, c) :: rest, i, j =>
    (if m = i ∧ n = j then c else 0) + torus2Eval rest i j

/-- Equivalence relation identifying Laurent polynomial presentations with the
    same Fourier coefficients. -/
def torus2Rel (L1 L2 : List (Int × Int × Int)) : Prop :=
  ∀ i j : Int, torus2Eval L1 i j = torus2Eval L2 i j

/-- The algebra `Z[u^{+-1}, v^{+-1}]` of Laurent/trigonometric polynomials on
    the compact symplectic 2-torus `T^2`. -/
def Torus2 : Type := Quot torus2Rel

/-- Monomial `c * u^m * v^n` in `Torus2`. -/
def torus2Mono (m n : Int) (c : Int) : Torus2 :=
  Quot.mk torus2Rel [(m, n, c)]

/-- Integral / constant-term functional `tau(f) = coeff_{0,0}(f)` on `Torus2`. -/
def torus2Trace : Torus2 → Int :=
  Quot.lift (fun L => torus2Eval L 0 0) (fun _ _ h => h 0 0)

/-- Main theorem for mo-408992: algebraic structure of Lie derivations on Poisson
    and symplectic function algebras, conformal vs. central non-Poisson Lie
    derivations, and concrete non-compact (`Z[q, p]`) and compact (`T^2`)
    symplectic witnesses. -/
theorem main :
    -- Part 1: Lie algebra structure of `Der_Lie(A)`, ideal property of `Ham(A)`,
    -- and preservation of the Poisson center `Z_Pois(A)`.
    (∀ (R : Type) [CommRing R] (A : PoissonAlg R),
      (∀ D1 D2, IsLieDer A D1 → IsLieDer A D2 → IsLieDer A (commDer A D1 D2)) ∧
      (∀ D1 D2, IsPoisDer A D1 → IsPoisDer A D2 → IsPoisDer A (commDer A D1 D2)) ∧
      (∀ h, IsPoisDer A (hamDer A h)) ∧
      (∀ D h, IsLieDer A D → commDer A D (hamDer A h) = hamDer A (D h)) ∧
      (∀ D h, IsLieDer A D → IsPoissonCentral A h → IsPoissonCentral A (D h))) ∧
    -- Part 2: Avez-Lichnerowicz-Diaz-Miranda mechanisms for non-Poisson Lie derivations.
    (∀ (R : Type) [CommRing R] (A : PoissonAlg R),
      (∀ (c : R) (X : A.carrier → A.carrier) (lam : A.carrier → R),
        IsConformalPoisDer A c X →
        IsRFunctional A lam →
        (∀ f g, lam (A.bracket f g) = 0) →
        IsLieDer A (fun f => A.add (A.add (X f) (A.smul c f)) (A.smul (lam f) A.one))) ∧
      (∀ (c : R) (X : A.carrier → A.carrier),
        IsConformalPoisDer A c X →
        (∀ f g, leibnizDefect A (fun u => A.add (X u) (A.smul c u)) f g =
          A.neg (A.smul c (A.mul f g))) ∧
        (IsAssocDer A (fun u => A.add (X u) (A.smul c u)) ↔ A.smul c A.one = A.zero)) ∧
      (∀ (lam : A.carrier → R), IsRFunctional A lam →
        (IsLieDer A (fun f => A.smul (lam f) A.one) ↔ ∀ f g, A.smul (lam (A.bracket f g)) A.one = A.zero) ∧
        (A.smul (lam A.one) A.one ≠ A.zero → ¬ IsAssocDer A (fun f => A.smul (lam f) A.one)))) ∧
    -- Part 3: Concrete non-compact symplectic model `Z[q, p]`.
    (∃ A : PoissonAlg Int,
      ∃ hEq : A.carrier = Poly2,
        hEq ▸ A.zero = poly2Const 0 ∧
        hEq ▸ A.one = poly2Const 1 ∧
        (∀ f g, hEq ▸ A.add (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Add f g) ∧
        (∀ r f, hEq ▸ A.smul r (hEq.symm ▸ f) = poly2Smul r f) ∧
        (∀ f g, hEq ▸ A.mul (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Mul f g) ∧
        (∀ f g, hEq ▸ A.bracket (hEq.symm ▸ f) (hEq.symm ▸ g) = poly2Bracket f g) ∧
        poly2Bracket poly2Q poly2P = poly2Const 1 ∧
        (∀ h, IsPoissonCentral A (hEq.symm ▸ h) ↔ ∃ c : Int, h = poly2Const c) ∧
        (∀ D, IsLieDer A D → ∃! c : Int, D A.one = A.smul c A.one) ∧
        (∃ Dconf : A.carrier → A.carrier,
          IsLieDer A Dconf ∧
          ¬ IsAssocDer A Dconf ∧
          Dconf A.one = A.one ∧
          ∀ D, IsLieDer A D →
            ∃! c : Int,
              let D0 := fun f => A.add (D f) (A.neg (A.smul c (Dconf f)))
              IsLieDer A D0 ∧ D0 A.one = A.zero)) ∧
    -- Part 4: Concrete compact symplectic 2-torus model `Z[u^{+-1}, v^{+-1}]`.
    (∃ B : PoissonAlg Int,
      ∃ hEq : B.carrier = Torus2,
        hEq ▸ B.one = torus2Mono 0 0 1 ∧
        (let tau : B.carrier → Int := fun x => torus2Trace (hEq ▸ x)
         IsRFunctional B tau ∧
         tau B.one = 1 ∧
         (∀ f g, tau (B.bracket f g) = 0) ∧
         (let Dtau : B.carrier → B.carrier := fun f => B.smul (tau f) B.one
          IsLieDer B Dtau ∧
          ¬ IsAssocDer B Dtau ∧
          ∀ (X : B.carrier → B.carrier) (c : Int),
            IsAssocDer B X → Dtau ≠ fun f => B.add (X f) (B.smul c f)))) := by
  sorry

end OMA.S_mo_408992
