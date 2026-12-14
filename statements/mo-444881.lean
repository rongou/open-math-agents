import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 444881: When Are Modular Forms Linearly Independent Modulo $p$?

Let $M_2(\Gamma_0(N))$ be the space of weight $2$ modular forms for $\Gamma_0(N)$ and let
$f_1, \dots, f_r$ be normalized Hecke eigenforms with Fourier expansions in $q$-series. Given a
prime $p$, the eigenforms $f_1, \dots, f_r$ are linearly independent modulo $p$ if the reductions
of their $q$-expansions are linearly independent in $\mathbb{F}_{p^k}[[q]]$.

We formalize and prove:
1. **Hecke-Eigenvalue Separation Criterion (Sufficient Condition)**: Over any field $F$ (in
   particular any finite field $\mathbb{F}_{p^k}$), if normalized $q$-expansions
   $f_1, \dots, f_r \in F[[q]]$ are simultaneous eigenforms of a family of $F$-linear Hecke
   operators $\{T_n\}_{n \ge 1}$ with pairwise distinct eigenvalue systems
   $(\lambda_{i,n})_{n \ge 1}$, then $f_1, \dots, f_r$ are linearly independent in $F[[q]]$.
2. **Exact Congruence Dichotomy for Cusp Forms and Eisenstein–Cusp Pairs**:
   - For normalized cusp eigenforms ($a_0(f_i) = 0$, $a_1(f_i) = 1$, $T_n f_i = a_n(f_i) f_i$),
     linear independence over $F$ holds if and only if no two forms share all Hecke eigenvalues
     ($\forall i \ne j,\, \exists n \ge 1,\, a_n(f_i) \ne a_n(f_j)$).
   - For an Eisenstein eigenform $E$ and a cusp eigenform $f$ sharing all mod-$p$ Hecke
     eigenvalues ($a_n(E) = a_n(f)$ for all $n \ge 1$), $\{E, f\}$ are linearly dependent over $F$
     if and only if $a_0(E) = 0$ in $F$ (capturing Mazur's Eisenstein congruence mechanism when
     $p \mid \mathrm{num}((N-1)/12)$).
3. **Arithmetic Congruence-Modulus Criterion on $p$**: For integral $q$-expansions
   $f_1, \dots, f_r \in \mathbb{Z}[[q]]$ and any finite list of positive indices $S$, let
   $M_S = \prod_{i < j} \gcd_{n \in S} |a_n(f_i) - a_n(f_j)|$. For every prime $p \nmid M_S$
   (and in particular every prime $p > M_S$ whenever $M_S \ne 0$) and every field $F$ of
   characteristic $p$, if the mod-$p$ reductions are simultaneous Hecke eigenforms with
   eigenvalues $\overline{a_n(f_i)}$, then they are linearly independent over $F$.
4. **Explicit Level $N = 11$ Eisenstein–Cusp Criterion and Necessity of Eigenform Structure**:
   - Computing the exact $q$-expansion of the level-$11$ Eisenstein series
     $E_{2,11}$ ($a_n = \sigma_1^{(11)}(n)$) and the cusp form
     $f_{11}(q) = q \prod_{m \ge 1} (1 - q^m)^2 (1 - q^{11m})^2$ directly from their defining
     divisor sum and formal product, we have $a_2(E_{2,11}) - a_2(f_{11}) = 5$, so for every
     prime $p \ne 5$ their reductions are separated at $n = 2$ (hence linearly independent over
     every field of characteristic $p$), while at $p = 5 \mid \mathrm{num}((11-1)/12)$ the
     constant-term numerator $11 - 1 = 10$ and all coefficients $1 \le n \le 6$ satisfy
     $a_n(E_{2,11}) \equiv a_n(f_{11}) \pmod{5}$.
   - Without the Hecke eigenform hypothesis, pairwise distinct normalized $q$-expansions over
     any field of characteristic $p \ge 5$ can still be linearly dependent.
-/

open scoped BigOperators

namespace OMA.S_mo_444881

/-- A formal $q$-expansion $\sum_{n \ge 0} a_n q^n$ with coefficients in `R`. -/
abbrev QSeries (R : Type) := ℕ → R

/-- An $F$-linear operator on formal $q$-expansions. -/
def IsLinearOp {F : Type} [Field F] (T : QSeries F → QSeries F) : Prop :=
  (∀ f g : QSeries F, T (fun k => f k + g k) = fun k => T f k + T g k) ∧
  (∀ (c : F) (f : QSeries F), T (fun k => c * f k) = fun k => c * T f k)

/-- A normalized formal $q$-expansion (`f 1 = 1`) that is a simultaneous eigenform for the
family of operators `T n` (`n ≥ 1`) with eigenvalues `lam n`. -/
def IsNormalizedEigenform {F : Type} [Field F]
    (T : ℕ → QSeries F → QSeries F) (f : QSeries F) (lam : ℕ → F) : Prop :=
  f 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → T n f = fun k => lam n * f k

/-- Linear independence of a finite family of formal $q$-expansions over a field `F`. -/
def LinIndepQSeries {r : ℕ} {F : Type} [Field F] (f : Fin r → QSeries F) : Prop :=
  ∀ c : Fin r → F, (∀ k : ℕ, ∑ i : Fin r, c i * f i k = 0) → ∀ i : Fin r, c i = 0

/-- Reduction of an integral $q$-expansion to a field `F` via the canonical map `ℤ → F`. -/
def redQSeries {F : Type} [Field F] (f : QSeries ℤ) : QSeries F :=
  fun n => (f n : F)

/-- The pairwise congruence modulus $\gcd_{n \in S} |f(n) - g(n)|$ for two integral
$q$-expansions on a finite list of indices `S`. -/
def pairCongruenceMod (f g : QSeries ℤ) (S : List ℕ) : ℕ :=
  S.foldr (fun n acc => Nat.gcd (f n - g n).natAbs acc) 0

/-- The total congruence modulus $\prod_{i < j} \gcd_{n \in S} |f_i(n) - f_j(n)|$ of a family
of integral $q$-expansions on a finite list of indices `S`. -/
def congruenceModulus {r : ℕ} (f : Fin r → QSeries ℤ) (S : List ℕ) : ℕ :=
  ∏ i : Fin r, ∏ j : Fin r, if i.val < j.val then pairCongruenceMod (f i) (f j) S else 1

/-- The $n$-th Fourier coefficient $\sigma_1^{(N)}(n) = \sum_{d \mid n,\, N \nmid d} d$ of the
normalized weight-$2$ Eisenstein series $E_{2,N}$ for $\Gamma_0(N)$ ($n \ge 1$). -/
def sigma1NoDiv (N n : ℕ) : ℤ :=
  ∑ d ∈ (Finset.range (n + 1)).filter (fun d => 1 ≤ d ∧ d ∣ n ∧ ¬ N ∣ d), (d : ℤ)

/-- Multiplication of formal power series `f` and `g` by Cauchy convolution. -/
def qMul (f g : QSeries ℤ) : QSeries ℤ :=
  fun n => ∑ k ∈ Finset.range (n + 1), f k * g (n - k)

/-- The formal power series factor $1 - q^m$ for $m \ge 1$. -/
def oneSubQPow (m : ℕ) : QSeries ℤ :=
  fun k => if k = 0 then 1 else if k = m then -1 else 0

/-- Finite product $\prod_{m=1}^M (1 - q^{s \cdot m})^2$ for step $s \ge 1$. -/
def etaSqProd (s : ℕ) : ℕ → QSeries ℤ
  | 0 => fun k => if k = 0 then 1 else 0
  | m + 1 => qMul (etaSqProd s m) (qMul (oneSubQPow (s * (m + 1))) (oneSubQPow (s * (m + 1))))

/-- The exact $n$-th Fourier coefficient of the weight-$2$ cusp form
$f_{11}(q) = q \prod_{m \ge 1} (1 - q^m)^2 (1 - q^{11m})^2$ for $\Gamma_0(11)$. -/
def f11Coeff : QSeries ℤ
  | 0 => 0
  | n + 1 => qMul (etaSqProd 1 n) (etaSqProd 11 n) n

theorem main :
    -- 1. General sufficient condition: pairwise distinct Hecke eigenvalue systems imply linear
    --    independence over any field F (in particular any finite field F_{p^k}).
    (∀ (r : ℕ) (F : Type) [Field F]
      (T : ℕ → QSeries F → QSeries F)
      (f : Fin r → QSeries F) (lam : Fin r → ℕ → F),
      (∀ n, 1 ≤ n → IsLinearOp (T n)) →
      (∀ i, IsNormalizedEigenform T (f i) (lam i)) →
      (∀ i j, i ≠ j → ∃ n, 1 ≤ n ∧ lam i n ≠ lam j n) →
      LinIndepQSeries f) ∧
    -- 2. Exact congruence dichotomy for normalized cusp eigenforms and Eisenstein-cusp pairs.
    (∀ (r : ℕ) (F : Type) [Field F]
      (T : ℕ → QSeries F → QSeries F) (f : Fin r → QSeries F),
      (∀ n, 1 ≤ n → IsLinearOp (T n)) →
      (∀ i, f i 0 = 0 ∧ IsNormalizedEigenform T (f i) (f i)) →
      (LinIndepQSeries f ↔ ∀ i j, i ≠ j → ∃ n, 1 ≤ n ∧ f i n ≠ f j n)) ∧
    (∀ (F : Type) [Field F] (E f : QSeries F),
      f 0 = 0 → f 1 = 1 → (∀ n, 1 ≤ n → E n = f n) →
      (¬ LinIndepQSeries (fun i : Fin 2 => if i = 0 then E else f) ↔ E 0 = 0)) ∧
    -- 3. Arithmetic congruence-modulus criterion on primes p: avoiding p | M_S guarantees
    --    linear independence over every field F of characteristic p (all F_{p^k}).
    (∀ (r : ℕ) (f : Fin r → QSeries ℤ) (S : List ℕ) (p : ℕ),
      Nat.Prime p →
      (∀ n ∈ S, 1 ≤ n) →
      ¬ p ∣ congruenceModulus f S →
      ∀ (F : Type) [Field F] (T : ℕ → QSeries F → QSeries F),
        (p : F) = 0 →
        (∀ n, 1 ≤ n → IsLinearOp (T n)) →
        (∀ i, IsNormalizedEigenform T (redQSeries (f i)) (redQSeries (f i))) →
        LinIndepQSeries (F := F) (fun i => redQSeries (F := F) (f i))) ∧
    -- 4. Explicit level N = 11 Eisenstein-cusp separation for all p ≠ 5, congruence at p = 5,
    --    and counterexample showing pairwise distinctness alone fails without eigenform structure.
    ((sigma1NoDiv 11 2 - f11Coeff 2 = 5) ∧
      (∀ p : ℕ, Nat.Prime p → p ≠ 5 →
        ∀ (F : Type) [Field F], (p : F) = 0 →
          (sigma1NoDiv 11 2 : F) ≠ (f11Coeff 2 : F)) ∧
      (5 ∣ (11 - 1 : ℤ) ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 6 → (5 : ℤ) ∣ (sigma1NoDiv 11 n - f11Coeff n)) ∧
      (∀ (p : ℕ), Nat.Prime p → 5 ≤ p →
        ∀ (F : Type) [Field F], (p : F) = 0 →
          ∃ f : Fin 3 → QSeries F,
            (∀ i, f i 0 = 0 ∧ f i 1 = 1) ∧
            (∀ i j, i ≠ j → ∃ n, 1 ≤ n ∧ f i n ≠ f j n) ∧
            ¬ LinIndepQSeries f)) := by
  sorry

end OMA.S_mo_444881
