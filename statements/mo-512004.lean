import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Local Ring Completion of Contracting a `(-n)`-Curve on a Smooth Surface

This file formalizes the explicit structure of the completed local ring
`O_{S', p}^hat` obtained by contracting a smooth rational curve `C ~= P^1` of
self-intersection `C^2 = -n` (`n >= 1`) on a smooth projective surface `S`
(Iskovskikh and Shafarevich, Algebraic Surfaces, Chap. 6.3):

1. **Chart gluing on `Tot(O_{P^1}(-n))`**: Regular monomials `x^a * y^m` on the chart
   `U_0` that extend regularly to `U_infty` (`x' = x^{-1}`, `y' = x^n * y`) are precisely
   those with `0 <= a <= m * n`. The map `(m, a) |-> (m * n - a, a)` is a bijection onto
   `{(i, j) in N^2 | n | i + j}`, identifying the global functions on the formal
   neighborhood of the zero section with the power series subring
   `R_n = { sum_{n | i + j} a_{i,j} t_1^i t_2^j } <= Q[[t_1, t_2]]`.
2. **Commutative ring structure and Veronese cone equations**: `R_n` is a commutative
   subring of the formal power series ring `Q[[t_1, t_2]]`, generated topologically by
   the `n + 1` degree-`n` monomials `u_r = t_1^{n-r} t_2^r` (`0 <= r <= n`), which
   satisfy all Veronese `2 x 2` minor relations `u_r * u_s = u_{r'} * u_{s'}` whenever
   `r + s = r' + s'` (for `n = 2`, the `A_1` surface singularity `u_0 * u_2 = u_1^2`).
3. **Exact cotangent space `m_n / m_n^2 ~= Q^{n+1}` and Castelnuovo criterion**:
   An element `f in m_n` lies in `m_n^2` (finite sums of products of two elements of
   `m_n`, in fact already `u_0 * h_0 + u_n * h_n`) if and only if `f` vanishes on all
   degree-`n` pairs `i + j = n`. Thus the degree-`n` extraction map `m_n -> Q^{n+1}` is
   `Q`-linear, surjective with explicit right inverse, and has kernel exactly `m_n^2`.
   Hence `dim_Q (m_n / m_n^2) = n + 1`, so `R_n` is regular (embedding dimension `2`)
   if and only if `n = 1` (Castelnuovo's criterion).
4. **Graded pieces and Grauert rigidity**: The `m`-th graded piece `H^0(P^1, O(m*n))`
   has exact dimension `m * n + 1`, and for all `n >= 1, k >= 1`, the Serre degrees
   `2 + k * n` and `(k - 1) * n` lie in the `H^1`-vanishing range `d >= -1`.
-/

namespace OMA.S_mo_512004

/-- Formal power series in two variables `t_1, t_2` over `Q`, represented by coefficient
functions `(i, j) |-> a_{i,j}`. -/
abbrev FPS2 := ℕ × ℕ → ℚ

/-- Zero formal power series. -/
def fpsZero : FPS2 :=
  fun _ => 0

/-- Multiplicative identity `1` in `Q[[t_1, t_2]]`. -/
def fpsOne : FPS2 :=
  fun p => if p.1 = 0 ∧ p.2 = 0 then 1 else 0

/-- Pointwise addition of formal power series. -/
def fpsAdd (f g : FPS2) : FPS2 :=
  fun p => f p + g p

/-- Pointwise negation of formal power series. -/
def fpsNeg (f : FPS2) : FPS2 :=
  fun p => -f p

/-- Scalar multiplication by `c : Q`. -/
def fpsSmul (c : ℚ) (f : FPS2) : FPS2 :=
  fun p => c * f p

/-- Cauchy product of two formal power series in `Q[[t_1, t_2]]`. -/
def fpsMul (f g : FPS2) : FPS2 :=
  fun p => ∑ a ∈ Finset.range (p.1 + 1), ∑ b ∈ Finset.range (p.2 + 1),
    f (a, b) * g (p.1 - a, p.2 - b)

/-- The monomial `t_1^i * t_2^j` in `Q[[t_1, t_2]]`. -/
def fpsMonom (i j : ℕ) : FPS2 :=
  fun p => if p.1 = i ∧ p.2 = j then 1 else 0

/-- Membership in the Veronese / cyclic-quotient power series ring
`R_n = { sum_{n | i + j} a_{i,j} t_1^i t_2^j } <= Q[[t_1, t_2]]`. -/
def InVeroneseRing (n : ℕ) (f : FPS2) : Prop :=
  ∀ i j : ℕ, ¬ (n ∣ i + j) → f (i, j) = 0

/-- The `r`-th degree-`n` Veronese generator `u_r = t_1^{n - r} * t_2^r` (`0 <= r <= n`). -/
def veroneseGen (n r : ℕ) : FPS2 :=
  fpsMonom (n - r) r

/-- Membership in the maximal ideal `m_n = { f in R_n | f(0, 0) = 0 }`. -/
def InMaxIdeal (n : ℕ) (f : FPS2) : Prop :=
  InVeroneseRing n f ∧ f (0, 0) = 0

/-- Membership in `m_n^2`: finite sums of products `g_k * h_k` with `g_k, h_k in m_n`. -/
def InMaxIdealSq (n : ℕ) (f : FPS2) : Prop :=
  ∃ (k : ℕ) (g h : Fin k → FPS2),
    (∀ idx, InMaxIdeal n (g idx)) ∧
    (∀ idx, InMaxIdeal n (h idx)) ∧
    f = fun p => ∑ idx : Fin k, fpsMul (g idx) (h idx) p

/-- The degree-`n` extraction map `m_n -> Q^{n+1}` sending `f` to `(f(n - r, r))_{r=0}^n`,
representing the quotient projection `m_n -> m_n / m_n^2`. -/
def degNMap (n : ℕ) (f : FPS2) : Fin (n + 1) → ℚ :=
  fun r => f (n - r.1, r.1)

/-- The explicit section `Q^{n+1} -> m_n` sending `v` to `sum_{r=0}^n v(r) * u_r`. -/
def degNSection (n : ℕ) (v : Fin (n + 1) → ℚ) : FPS2 :=
  fun p => ∑ r : Fin (n + 1), fpsSmul (v r) (veroneseGen n r.1) p

/-- Gluing map from regular monomials `x^a * y^m` (`a <= m * n`) on `Tot(O_{P^1}(-n))`
to exponents `(i, j)` with `n | i + j`. -/
def chartToExp (n : ℕ) (ma : ℕ × ℕ) : ℕ × ℕ :=
  (ma.1 * n - ma.2, ma.2)

/-- Inverse gluing map from exponents `(i, j)` with `n | i + j` to `(m, a)` on `U_0`. -/
def expToChart (n : ℕ) (ij : ℕ × ℕ) : ℕ × ℕ :=
  ((ij.1 + ij.2) / n, ij.2)

/-- Main theorem establishing the complete algebraic and geometric structure of
`O_{S', p}^hat ~= R_n = { sum_{n | i + j} a_{i,j} t_1^i t_2^j }`:
1. Exact chart-gluing bijection between regular monomials on `Tot(O_{P^1}(-n))` and
   `{(i, j) | n | i + j}`, plus `m`-th graded piece bijection with `Fin (m * n + 1)`.
2. Commutative ring axioms on `FPS2` (associativity, commutativity, identity, distributivity)
   and subring closure of `R_n` for every `n >= 1`, together with `R_1 = FPS2`.
3. Veronese `2 x 2` minor relations `u_r * u_s = u_{r'} * u_{s'}` whenever `r + s = r' + s'`
   (in particular `u_0 * u_2 = u_1 * u_1` for the `A_1` singularity `n = 2`).
4. Exact characterization of `m_n^2`: for every `n >= 1` and `f in R_n`,
   `InMaxIdealSq n f <-> (∀ i j, i + j < 2 * n -> f (i, j) = 0)`,
   and every such `f` decomposes as `u_0 * h_0 + u_n * h_n` with `h_0, h_n in m_n`.
5. Exact cotangent space `m_n / m_n^2 ~= Q^{n+1}` via `degNMap` and `degNSection`
   (linearity, right inverse, and `ker(degNMap n) = m_n^2` on `m_n`), yielding
   Castelnuovo's criterion: embedding dimension `n + 1 = 2 <-> n = 1`.
6. Grauert rigidity degree bounds: for all `n >= 1` and `k >= 1`, both `2 + k * n` and
   `(k - 1) * n` are nonnegative (hence `H^1(P^1, O(d)) = 0`). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (∀ m a : ℕ, a ≤ m * n →
        n ∣ (chartToExp n (m, a)).1 + (chartToExp n (m, a)).2 ∧
        expToChart n (chartToExp n (m, a)) = (m, a)) ∧
      (∀ i j : ℕ, n ∣ i + j →
        (expToChart n (i, j)).2 ≤ (expToChart n (i, j)).1 * n ∧
        chartToExp n (expToChart n (i, j)) = (i, j)) ∧
      (∀ m : ℕ,
        (∀ r : Fin (m * n + 1), (m * n - r.1) + r.1 = m * n) ∧
        (∀ i j : ℕ, i + j = m * n → ∃! r : Fin (m * n + 1), m * n - r.1 = i ∧ r.1 = j))) ∧
    ((∀ f g h : FPS2, fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h)) ∧
      (∀ f g : FPS2, fpsMul f g = fpsMul g f) ∧
      (∀ f : FPS2, fpsMul fpsOne f = f) ∧
      (∀ f g h : FPS2, fpsMul f (fpsAdd g h) = fpsAdd (fpsMul f g) (fpsMul f h)) ∧
      (∀ n : ℕ, InVeroneseRing n fpsZero ∧ InVeroneseRing n fpsOne ∧
        (∀ f g : FPS2, InVeroneseRing n f → InVeroneseRing n g →
          InVeroneseRing n (fpsAdd f g) ∧ InVeroneseRing n (fpsNeg f) ∧
          InVeroneseRing n (fpsMul f g))) ∧
      (∀ f : FPS2, InVeroneseRing 1 f)) ∧
    (∀ n r s r' s' : ℕ, r ≤ n → s ≤ n → r' ≤ n → s' ≤ n → r + s = r' + s' →
      fpsMul (veroneseGen n r) (veroneseGen n s) =
        fpsMul (veroneseGen n r') (veroneseGen n s')) ∧
    (fpsMul (veroneseGen 2 0) (veroneseGen 2 2) =
      fpsMul (veroneseGen 2 1) (veroneseGen 2 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ f : FPS2, InVeroneseRing n f →
      (InMaxIdealSq n f ↔ ∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) ∧
      ((∀ i j : ℕ, i + j < 2 * n → f (i, j) = 0) →
        ∃ h0 hn : FPS2, InMaxIdeal n h0 ∧ InMaxIdeal n hn ∧
          f = fpsAdd (fpsMul (veroneseGen n 0) h0) (fpsMul (veroneseGen n n) hn))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ f g : FPS2, degNMap n (fpsAdd f g) = fun r => degNMap n f r + degNMap n g r) ∧
      (∀ (c : ℚ) (f : FPS2), degNMap n (fpsSmul c f) = fun r => c * degNMap n f r) ∧
      (∀ v : Fin (n + 1) → ℚ, InMaxIdeal n (degNSection n v) ∧
        degNMap n (degNSection n v) = v) ∧
      (∀ f : FPS2, InMaxIdeal n f → (degNMap n f = (fun _ => 0) ↔ InMaxIdealSq n f)) ∧
      (n + 1 = 2 ↔ n = 1)) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 3 ≤ 2 + k * n ∧ 0 ≤ (k - 1) * n) := by
  sorry

end OMA.S_mo_512004
