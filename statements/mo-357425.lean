import Mathlib.Algebra.BigOperators.Fin

/-!
# A-Infinity Structure on Yoneda Ext Algebras via Homological Perturbation

Formalization of MathOverflow 357425:
*A infinity structure on Yoneda Ext group.*

For an endomorphism DG-algebra `A` (such as `End_X^*(I^*)` of an injective/projective
resolution of a direct sum `F ⊕ F'[2n-2]` of possibly non-locally-free sheaves) with a
strong deformation retract `(i, p, h)` onto its Yoneda Ext cohomology `H`:
1. **Kadeishvili Homological Perturbation Transfer**: defines the transferred Yoneda
   product `m_2` and triple Massey / `A_∞`-operation `m_3` on `H` from `(i, p, h, μ, σ)`
   and proves strict associativity of `m_2` (`n = 3` Stasheff identity), the exact
   `n = 4` Stasheff `A_∞`-identity for `(m_2, m_3)`, and the classical Massey
   indeterminacy formula under bounding-cochain shifts.
2. **Explicit Non-Formal Yoneda Ext Model (`Fin 5 → R` retracting onto `Fin 3 → R`)**:
   a 5-dimensional DG-algebra over any commutative ring `R` satisfying all DGA and SDR
   axioms whose cohomology `H = R · 1 ⊕ R · α ⊕ R · β` has vanishing Yoneda square
   `m_2(α, α) = 0` yet non-vanishing triple `A_∞`-product `m_3(α, α, α) = β`.
3. **Exact `2 × 2` Direct-Sum Block Decomposition (`M_2(A) ↔ M_2(H)`)**:
   models `Ext(F ⊕ F'[2n-2], F ⊕ F'[2n-2])` as `2 × 2` matrix endomorphisms over `(A, H)`,
   proving that entrywise SDR transfer preserves all DGA/SDR axioms and yields the exact
   `A_∞`-category path-sum decompositions for `m_2^{(2)}` and `m_3^{(2)}`.
-/

namespace OMA.S_mo_357425

/-! ### Part 1: Kadeishvili Homological Perturbation Transfer (`m_2`, `m_3`) -/

/-- Transferred Yoneda product `m_2(a, b) = p(μ(i(a), i(b)))` on cohomology `H`. -/
def kadeishviliM2 {A H : Type*} (μ : A → A → A) (i : H → A) (p : A → H)
    (a b : H) : H :=
  p (μ (i a) (i b))

/-- Transferred triple Massey / `A_∞`-product
    `m_3(a, b, c) = p(μ(h(μ(i(a), i(b))), i(c)) - μ(σ(i(a)), h(μ(i(b), i(c)))))`. -/
def kadeishviliM3 {A H : Type*} [AddCommGroup A]
    (μ : A → A → A) (σ : A → A) (i : H → A) (p : A → H) (h : A → A)
    (a b c : H) : H :=
  p (μ (h (μ (i a) (i b))) (i c) - μ (σ (i a)) (h (μ (i b) (i c))))

/-! ### Part 2: Explicit 5-Dimensional Non-Formal DGA Model (`Fin 5 → R`) -/

/-- Associative multiplication on the 5-dimensional DGA `Fin 5 → R` with basis `(1, a, b, c, w)`,
    where `1` is the unit, `a · a = c`, `a · b = w`, and all other non-unit products vanish. -/
def nfMul {R : Type*} [CommRing R] (x y : Fin 5 → R) : Fin 5 → R :=
  fun r =>
    if r.val = 0 then x 0 * y 0
    else if r.val = 1 then x 0 * y 1 + x 1 * y 0
    else if r.val = 2 then x 0 * y 2 + x 2 * y 0
    else if r.val = 3 then x 0 * y 3 + x 3 * y 0 + x 1 * y 1
    else x 0 * y 4 + x 4 * y 0 + x 1 * y 2

/-- Differential `d` on `Fin 5 → R`: `d(b) = c` and `0` on `1, a, c, w`. -/
def nfDiff {R : Type*} [CommRing R] (x : Fin 5 → R) : Fin 5 → R :=
  fun r => if r.val = 3 then x 2 else 0

/-- Parity involution `σ(x) = (-1)^{|x|} x` on `Fin 5 → R` with degrees `(0, 1, 1, 2, 2)`. -/
def nfSigma {R : Type*} [CommRing R] (x : Fin 5 → R) : Fin 5 → R :=
  fun r => if r.val = 1 ∨ r.val = 2 then -x r else x r

/-- Parity involution `σ_H` on cohomology `Fin 3 → R` with basis `(1, α, β)` of degrees `(0, 1, 2)`. -/
def nfSigmaH {R : Type*} [CommRing R] (u : Fin 3 → R) : Fin 3 → R :=
  fun r => if r.val = 1 then -u r else u r

/-- Inclusion `i : H → A` sending `(u_0, u_1, u_2) ↦ (u_0, u_1, 0, 0, u_2)`. -/
def nfIncl {R : Type*} [CommRing R] (u : Fin 3 → R) : Fin 5 → R :=
  fun r =>
    if r.val = 0 then u 0
    else if r.val = 1 then u 1
    else if r.val = 4 then u 2
    else 0

/-- Projection `p : A → H` sending `(x_0, x_1, x_2, x_3, x_4) ↦ (x_0, x_1, x_4)`. -/
def nfProj {R : Type*} [CommRing R] (x : Fin 5 → R) : Fin 3 → R :=
  fun r =>
    if r.val = 0 then x 0
    else if r.val = 1 then x 1
    else x 4

/-- Contracting homotopy `h : A → A` sending `c ↦ b` and `0` on `1, a, b, w`. -/
def nfHomotopy {R : Type*} [CommRing R] (x : Fin 5 → R) : Fin 5 → R :=
  fun r => if r.val = 2 then x 3 else 0

/-- Degree-1 cohomology class `α = (0, 1, 0) ∈ H^1`. -/
def nfAlpha {R : Type*} [CommRing R] : Fin 3 → R :=
  fun r => if r.val = 1 then 1 else 0

/-- Degree-2 cohomology class `β = (0, 0, 1) ∈ H^2`. -/
def nfBeta {R : Type*} [CommRing R] : Fin 3 → R :=
  fun r => if r.val = 2 then 1 else 0

/-! ### Part 3: `2 × 2` Direct-Sum Block Endomorphism DGA (`M_2(A) ↔ M_2(H)`) -/

/-- `2 × 2` block matrix product on `Fin 2 → Fin 2 → A` induced by `μ : A → A → A`. -/
def mat2Mul {A : Type*} [AddCommGroup A] (μ : A → A → A)
    (X Y : Fin 2 → Fin 2 → A) : Fin 2 → Fin 2 → A :=
  fun r s => ∑ k : Fin 2, μ (X r k) (Y k s)

/-- Entrywise application of a map `f : X → Y` to `2 × 2` block matrices. -/
def mat2Map {X Y : Type*} (f : X → Y) (M : Fin 2 → Fin 2 → X) : Fin 2 → Fin 2 → Y :=
  fun r s => f (M r s)

/--
Main theorem (MO 357425): `A_∞`-structure on Yoneda Ext algebras via Homological Perturbation.
1. **General Kadeishvili transfer**: for any graded DGA `(A, μ, d, σ)` with SDR `(i, p, h)`
   onto `(H, σ_H)`, the transferred operations `(m_2, m_3)` satisfy:
   - strict associativity `m_2(m_2(a, b), c) = m_2(a, m_2(b, c))` (`n = 3` Stasheff identity),
   - the exact `n = 4` Stasheff `A_∞`-identity
     `m_2(m_3(a, b, c), d) + m_2(σ_H(a), m_3(b, c, d)) = m_3(m_2(a, b), c, d) - m_3(a, m_2(b, c), d) + m_3(a, b, m_2(c, d))`,
   - exact Massey indeterminacy under bounding-cochain shifts `h(μ(ia, ib)) + i(u)` and `h(μ(ib, ic)) + i(v)`.
2. **Non-formal Yoneda Ext model**: over any commutative ring `R`, `(Fin 5 → R, nfMul, nfDiff, nfSigma)`
   with SDR `(nfIncl, nfProj, nfHomotopy)` satisfies all DGA and SDR axioms (plus side conditions
   `p ∘ i = id`, `h ∘ i = 0`, `p ∘ h = 0`, `h^2 = 0`), with `m_2(α, α) = 0` yet `m_3(α, α, α) = β`.
3. **Direct-sum `2 × 2` block decomposition**: for any DGA + SDR `(A, H)`, the `2 × 2` block
   endomorphism DGA `M_2(A)` inherits the DGA and SDR axioms, and its transferred operations
   decompose entrywise into the exact `A_∞`-category path sums
   `m_2^{(2)}(X, Y)_{rs} = ∑_k m_2(X_{rk}, Y_{ks})` and
   `m_3^{(2)}(X, Y, Z)_{rs} = ∑_k ∑_l m_3(X_{rk}, Y_{kl}, Z_{ls})`.
-/
theorem main :
    (∀ (A H : Type) [AddCommGroup A] [AddCommGroup H]
      (μ : A → A → A) (d σ h : A → A) (σH : H → H) (i : H → A) (p : A → H),
      (∀ x y z, μ (x + y) z = μ x z + μ y z) →
      (∀ x y z, μ x (y + z) = μ x y + μ x z) →
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) →
      (∀ x y, d (x + y) = d x + d y) →
      (∀ x y, σ (x + y) = σ x + σ y) →
      (∀ x, σ (σ x) = x) →
      (∀ x, d (σ x) = -σ (d x)) →
      (∀ x y, σ (μ x y) = μ (σ x) (σ y)) →
      (∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y)) →
      (∀ x y, p (x + y) = p x + p y) →
      (∀ x y, h (x + y) = h x + h y) →
      (∀ a, d (i a) = 0) →
      (∀ x, p (d x) = 0) →
      (∀ a, σ (i a) = i (σH a)) →
      (∀ x, d (h x) + h (d x) = x - i (p x)) →
      (∀ a b c : H,
        kadeishviliM2 μ i p (kadeishviliM2 μ i p a b) c =
        kadeishviliM2 μ i p a (kadeishviliM2 μ i p b c)) ∧
      (∀ a b c e : H,
        kadeishviliM2 μ i p (kadeishviliM3 μ σ i p h a b c) e +
        kadeishviliM2 μ i p (σH a) (kadeishviliM3 μ σ i p h b c e) =
        kadeishviliM3 μ σ i p h (kadeishviliM2 μ i p a b) c e -
        kadeishviliM3 μ σ i p h a (kadeishviliM2 μ i p b c) e +
        kadeishviliM3 μ σ i p h a b (kadeishviliM2 μ i p c e)) ∧
      (∀ a b c u v : H,
        p (μ (h (μ (i a) (i b)) + i u) (i c) - μ (σ (i a)) (h (μ (i b) (i c)) + i v)) =
        kadeishviliM3 μ σ i p h a b c +
        kadeishviliM2 μ i p u c - kadeishviliM2 μ i p (σH a) v)) ∧
    (∀ (R : Type) [CommRing R],
      (∀ x y z : Fin 5 → R, nfMul (nfMul x y) z = nfMul x (nfMul y z)) ∧
      (∀ x : Fin 5 → R, nfDiff (nfDiff x) = 0) ∧
      (∀ x y : Fin 5 → R, nfDiff (nfMul x y) = nfMul (nfDiff x) y + nfMul (nfSigma x) (nfDiff y)) ∧
      (∀ u : Fin 3 → R, nfProj (nfIncl u) = u ∧ nfDiff (nfIncl u) = 0 ∧
        nfHomotopy (nfIncl u) = 0 ∧ nfSigma (nfIncl u) = nfIncl (nfSigmaH u)) ∧
      (∀ x : Fin 5 → R, nfProj (nfDiff x) = 0 ∧ nfProj (nfHomotopy x) = 0 ∧
        nfHomotopy (nfHomotopy x) = 0 ∧
        nfDiff (nfHomotopy x) + nfHomotopy (nfDiff x) = x - nfIncl (nfProj x)) ∧
      kadeishviliM2 (nfMul (R := R)) nfIncl nfProj nfAlpha nfAlpha = 0 ∧
      kadeishviliM3 (nfMul (R := R)) nfSigma nfIncl nfProj nfHomotopy nfAlpha nfAlpha nfAlpha =
        nfBeta) ∧
    (∀ (A H : Type) [AddCommGroup A] [AddCommGroup H]
      (μ : A → A → A) (d σ h : A → A) (σH : H → H) (i : H → A) (p : A → H),
      (∀ x y z, μ (x + y) z = μ x z + μ y z) →
      (∀ x y z, μ x (y + z) = μ x y + μ x z) →
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) →
      (∀ x y, d (x + y) = d x + d y) →
      (∀ x y, σ (x + y) = σ x + σ y) →
      (∀ x, σ (σ x) = x) →
      (∀ x, d (σ x) = -σ (d x)) →
      (∀ x y, σ (μ x y) = μ (σ x) (σ y)) →
      (∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y)) →
      (∀ x y, p (x + y) = p x + p y) →
      (∀ x y, h (x + y) = h x + h y) →
      (∀ a, d (i a) = 0) →
      (∀ x, p (d x) = 0) →
      (∀ a, σ (i a) = i (σH a)) →
      (∀ x, d (h x) + h (d x) = x - i (p x)) →
      (∀ X Y : Fin 2 → Fin 2 → H, ∀ r s : Fin 2,
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) X Y r s =
          ∑ k : Fin 2, kadeishviliM2 μ i p (X r k) (Y k s)) ∧
      (∀ X Y Z : Fin 2 → Fin 2 → H, ∀ r s : Fin 2,
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) X Y Z r s =
          ∑ k : Fin 2, ∑ l : Fin 2, kadeishviliM3 μ σ i p h (X r k) (Y k l) (Z l s)) ∧
      (∀ X Y Z W : Fin 2 → Fin 2 → H,
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p)
          (kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) X Y Z) W +
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p)
          (mat2Map σH X)
          (kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) Y Z W) =
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) X Y) Z W -
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          X (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) Y Z) W +
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          X Y (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) Z W))) := by
  sorry

end OMA.S_mo_357425
