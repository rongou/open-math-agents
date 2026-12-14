import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_61300

/-!
# The Ample Cone and Ranks of Frobenius on Cohomology (MO 61300)

We formalize the core algebraic-geometric phenomena for the Frobenius action
`F^e : H^i(X, O_X(-D)) → H^i(X, O_X(-p^e D))` in characteristic `p > 0`:

1. **Projective space `P^d` benchmark (integral and `Q`-divisors)**:
   In the explicit Čech top cohomology `H^d(P^d, O(-m))` spanned by Laurent monomials
   `x_0^(-a_0) ⋯ x_d^(-a_d)` (`a_i ≥ 1`, `∑ a_i = m`), the `e`-th Frobenius map
   `F^e : H^d(P^d, O(-m)) → H^d(P^d, O(-p^e m))` is injective over every reduced
   commutative ring (kernel `= 0`), and remains injective even after any `Q`-divisor
   floor shift `Δ ≤ p^e - 1`.
2. **Smooth Fermat quintic curve `X = V(x^5 + y^5 + z^5) ⊂ P^2` in characteristic `2`
   (sharp boundary & non-cone behavior in the ample cone)**:
   - `X` is smooth (`∂f/∂x = x^4`, `∂f/∂y = y^4`, `∂f/∂z = z^4` vanish simultaneously
     only at `(0, 0, 0)` over any reduced char-`2` ring).
   - At the ample divisor `D = H` (`m = 1`), the Frobenius map
     `F : H^1(X, O_X(-H)) → H^1(X, O_X(-2H))` (realized by `ξ ↦ (x^5 + y^5 + z^5) · ξ^2`
     in `H^2(P^2, O(-7))`) has **exact 1-dimensional kernel** spanned by `x^(-2) y^(-2) z^(-2)`.
   - For **every** `m ≥ 2` (`D = mH`), `F : H^1(X, O_X(-mH)) → H^1(X, O_X(-2mH))` is
     **injective** (`ker = 0`). Thus the positive-kernel locus in the ample cone is
     nonempty, bounded near the boundary, and **not** closed under positive scaling.
3. **Hasse invariant dichotomy on plane cubics (`m = 0`, char `2`)**:
   On `H^1(X, O_X) = H^2(P^2, O(-3))`, the Čech Frobenius operator
   `ξ ↦ (aX3 x^3 + aY3 y^3 + aZ3 z^3 + aXYZ x y z) · ξ^2` vanishes identically for the
   supersingular Fermat cubic `x^3 + y^3 + z^3` (`aXYZ = 0`) and is injective for the
   ordinary cubic `x^3 + y^3 + z^3 + x y z` (`aXYZ = 1`).
4. **Iterated Frobenius kernel monotonicity and Serre–Cartier semilinear duality**:
   - The kernels of iterated Frobenius maps `F^(e) : V_0 → V_e` form an ascending chain
     `ker(F^(e_1)) ⊆ ker(F^(e_2))` for all `e_1 ≤ e_2`.
   - For any matrix-defined semilinear Frobenius map `F` and its transpose Cartier/trace
     map `Tr`, surjectivity of `Tr` implies injectivity of `F`, while non-injectivity of
     `F` (when Frobenius is injective on scalars) forces `Tr` to be non-surjective.
-/

/-- Finite sum of natural numbers indexed by `Fin n`. -/
def sumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumNat (fun j => f j.succ)

/-- Finite sum in an additive commutative monoid indexed by `Fin n`. -/
def sumFin {R : Type} [AddCommMonoid R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun j => f j.succ)

/-- Support predicate for the canonical Laurent-monomial basis of `H^d(P^d, O(-m))`:
all `d + 1` exponents are positive (`≥ 1`) and sum to `m`. -/
def IsNegBasis (d m : Nat) (a : Fin (d + 1) → Nat) : Prop :=
  (∀ i, 1 ≤ a i) ∧ sumNat a = m

/-- A Čech top-cohomology class in `H^d(P^d, O(-m))` is a coefficient function
supported on `IsNegBasis d m`. -/
def IsTopCechClass {R : Type} [CommRing R] (d m : Nat) (ξ : (Fin (d + 1) → Nat) → R) : Prop :=
  ∀ a, ¬ IsNegBasis d m a → ξ a = 0

/-- The `e`-th Frobenius map `H^d(P^d, O(-m)) → H^d(P^d, O(-p^e m))`,
optionally composed with a `Q`-divisor floor shift `Δ` on the first coordinate
(sending `x_0^(-a_0) ⋯ x_d^(-a_d)` to `x_0^(-(p^e a_0 - Δ)) x_1^(-p^e a_1) ⋯ x_d^(-p^e a_d)`). -/
def frobShiftTopCech {R : Type} [CommRing R] (d p e Δ : Nat)
    (ξ : (Fin (d + 1) → Nat) → R) (b : Fin (d + 1) → Nat) : R :=
  let q := p ^ e
  if (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) % q = 0 ∧
      (∀ i : Fin d, b i.succ % q = 0) then
    (ξ (fun i =>
      if i.val = 0 then (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / q else b i / q)) ^ q
  else 0

/-- Helper building a triple `Fin 3 → Nat` from three natural numbers. -/
def tripleNat (a0 a1 a2 : Nat) : Fin 3 → Nat :=
  fun i => if i.val = 0 then a0 else if i.val = 1 then a1 else a2

/-- Frobenius map `F : H^1(X, O_X(-mH)) → H^1(X, O_X(-2mH))` on the Fermat quintic
`X = V(x^5 + y^5 + z^5) ⊂ P^2` in characteristic `2`, realized via
`ξ ↦ (x^5 + y^5 + z^5) · ξ^2` in `H^2(P^2, O(-(2m + 5)))`. -/
def frobFermatQuintic {R : Type} [CommRing R] (m : Nat)
    (ξ : (Fin 3 → Nat) → R) (b : Fin 3 → Nat) : R :=
  let b0 := b ⟨0, by decide⟩
  let b1 := b ⟨1, by decide⟩
  let b2 := b ⟨2, by decide⟩
  if 1 ≤ b0 ∧ 1 ≤ b1 ∧ 1 ≤ b2 ∧ b0 + b1 + b2 = 2 * m + 5 then
    (if b0 % 2 = 1 ∧ b1 % 2 = 0 ∧ b2 % 2 = 0 then
      (ξ (tripleNat ((b0 + 5) / 2) (b1 / 2) (b2 / 2))) ^ 2 else 0) +
    (if b0 % 2 = 0 ∧ b1 % 2 = 1 ∧ b2 % 2 = 0 then
      (ξ (tripleNat (b0 / 2) ((b1 + 5) / 2) (b2 / 2))) ^ 2 else 0) +
    (if b0 % 2 = 0 ∧ b1 % 2 = 0 ∧ b2 % 2 = 1 then
      (ξ (tripleNat (b0 / 2) (b1 / 2) ((b2 + 5) / 2))) ^ 2 else 0)
  else 0

/-- Frobenius map `F : H^1(X, O_X) → H^1(X, O_X)` on a plane cubic
`X = V(aX3 x^3 + aY3 y^3 + aZ3 z^3 + aXYZ x y z) ⊂ P^2` in characteristic `2`,
realized via `ξ ↦ f · ξ^2` in `H^2(P^2, O(-3))`. -/
def frobPlaneCubic {R : Type} [CommRing R] (aX3 aY3 aZ3 aXYZ : R)
    (ξ : (Fin 3 → Nat) → R) (b : Fin 3 → Nat) : R :=
  let b0 := b ⟨0, by decide⟩
  let b1 := b ⟨1, by decide⟩
  let b2 := b ⟨2, by decide⟩
  if 1 ≤ b0 ∧ 1 ≤ b1 ∧ 1 ≤ b2 ∧ b0 + b1 + b2 = 3 then
    (if b0 % 2 = 1 ∧ b1 % 2 = 0 ∧ b2 % 2 = 0 then
      aX3 * (ξ (tripleNat ((b0 + 3) / 2) (b1 / 2) (b2 / 2))) ^ 2 else 0) +
    (if b0 % 2 = 0 ∧ b1 % 2 = 1 ∧ b2 % 2 = 0 then
      aY3 * (ξ (tripleNat (b0 / 2) ((b1 + 3) / 2) (b2 / 2))) ^ 2 else 0) +
    (if b0 % 2 = 0 ∧ b1 % 2 = 0 ∧ b2 % 2 = 1 then
      aZ3 * (ξ (tripleNat (b0 / 2) (b1 / 2) ((b2 + 3) / 2))) ^ 2 else 0) +
    (if b0 % 2 = 1 ∧ b1 % 2 = 1 ∧ b2 % 2 = 1 then
      aXYZ * (ξ (tripleNat ((b0 + 1) / 2) ((b1 + 1) / 2) ((b2 + 1) / 2))) ^ 2 else 0)
  else 0

/-- Iterated composition `F^(e) : V 0 → V e` of a sequence of maps `F_k : V k → V (k + 1)`. -/
def iterMap (V : Nat → Type) (F : ∀ k, V k → V (k + 1)) : (e : Nat) → V 0 → V e
  | 0, x => x
  | e + 1, x => F e (iterMap V F e x)

/-- Matrix-defined semilinear Frobenius map `F(ξ)_i = ∑_j M_{i,j} · φ(ξ_j)`. -/
def semilinearFrob {R : Type} [CommRing R] {n m : Nat}
    (M : Fin m → Fin n → R) (φ : R → R) (ξ : Fin n → R) : Fin m → R :=
  fun i => sumFin (fun j => M i j * φ (ξ j))

/-- Transpose Cartier/trace map `Tr(η)_j = ∑_i M_{i,j} · η_i`. -/
def cartierTrace {R : Type} [CommRing R] {n m : Nat}
    (M : Fin m → Fin n → R) (η : Fin m → R) : Fin n → R :=
  fun j => sumFin (fun i => M i j * η i)

theorem main :
    -- (1) On P^d over any reduced ring (x^p = 0 → x = 0), Frobenius F^e on H^d(P^d, O(-m))
    -- preserves support and is injective, even with any Q-divisor floor shift Δ ≤ p^e - 1.
    (∀ (R : Type) [CommRing R] (d p e m Δ : Nat)
      (_hp : 2 ≤ p) (_hΔ : Δ < p ^ e)
      (_hred : ∀ x : R, x ^ p = 0 → x = 0)
      (ξ : (Fin (d + 1) → Nat) → R),
      IsTopCechClass d m ξ →
      IsTopCechClass d (p ^ e * m - Δ) (frobShiftTopCech d p e Δ ξ) ∧
      ((∀ b, frobShiftTopCech d p e Δ ξ b = 0) → ∀ a, ξ a = 0)) ∧
    -- (2) Smooth Fermat quintic curve X = V(x^5 + y^5 + z^5) ⊂ P^2 in char 2:
    -- (2a) Smoothness: Jacobian (5 x^4, 5 y^4, 5 z^4) vanishes only at (0, 0, 0).
    -- (2b) At ample D = H (m = 1): exact 1-dimensional Frobenius kernel spanned by x^(-2) y^(-2) z^(-2).
    -- (2c) At ample D = mH for all m ≥ 2: Frobenius is injective (kernel = 0).
    (∀ (R : Type) [CommRing R] (_h2 : (2 : R) = 0) (_h01 : (1 : R) ≠ 0)
      (_hred : ∀ x : R, x ^ 2 = 0 → x = 0),
      (∀ x y z : R, 5 * x ^ 4 = 0 → 5 * y ^ 4 = 0 → 5 * z ^ 4 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
      (∃ ξ0 : (Fin 3 → Nat) → R,
        IsTopCechClass 2 6 ξ0 ∧
        (∃ a, ξ0 a ≠ 0) ∧
        (∀ b, frobFermatQuintic 1 ξ0 b = 0) ∧
        (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 6 ξ →
          ((∀ b, frobFermatQuintic 1 ξ b = 0) ↔
            ∃ c : R, ∀ a, ξ a = c * ξ0 a))) ∧
      (∀ m : Nat, 2 ≤ m → ∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 (m + 5) ξ →
        (∀ b, frobFermatQuintic m ξ b = 0) → ∀ a, ξ a = 0)) ∧
    -- (3) Hasse invariant dichotomy on plane cubics (m = 0, char 2):
    -- Supersingular Fermat cubic x^3 + y^3 + z^3 has F = 0 on H^1(X, O_X) = H^2(P^2, O(-3)),
    -- while ordinary cubic x^3 + y^3 + z^3 + x y z has injective F (kernel = 0).
    (∀ (R : Type) [CommRing R] (_hred : ∀ x : R, x ^ 2 = 0 → x = 0),
      (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 3 ξ →
        ∀ b, frobPlaneCubic (1 : R) 1 1 0 ξ b = 0) ∧
      (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 3 ξ →
        (∀ b, frobPlaneCubic (1 : R) 1 1 1 ξ b = 0) → ∀ a, ξ a = 0)) ∧
    -- (4) Iterated Frobenius kernel ascending chain and Serre–Cartier semilinear duality.
    ((∀ (V : Nat → Type) (z : ∀ k, V k) (F : ∀ k, V k → V (k + 1)),
        (∀ k, F k (z k) = z (k + 1)) →
        ∀ e1 e2 : Nat, e1 ≤ e2 → ∀ x : V 0,
          iterMap V F e1 x = z e1 → iterMap V F e2 x = z e2) ∧
      (∀ (R : Type) [CommRing R] (n m : Nat) (M : Fin m → Fin n → R) (φ : R → R),
        (∀ η : Fin m → R, ∀ ξ : Fin n → R,
          sumFin (fun i => η i * semilinearFrob M φ ξ i) =
          sumFin (fun j => cartierTrace M η j * φ (ξ j))) ∧
        ((∀ x : R, φ x = 0 → x = 0) →
          (∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w) →
          ∀ ξ : Fin n → R, (∀ i, semilinearFrob M φ ξ i = 0) → ∀ j, ξ j = 0) ∧
        ((1 : R) ≠ 0 →
          (∀ x : R, φ x = 0 → x = 0) →
          (∃ ξ : Fin n → R, (∃ j, ξ j ≠ 0) ∧ ∀ i, semilinearFrob M φ ξ i = 0) →
          ¬ (∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w)))) := by
  sorry

end OMA.S_mo_61300
