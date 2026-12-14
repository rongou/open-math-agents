import Mathlib.Tactic.Ring

/-!
# Formalization of MathOverflow 462980: Growth of Betti Numbers of $\overline{\mathcal{M}}_{g,n}$

This statement formalizes the core structural theorems behind the growth of the rational Betti
number sequences $\beta(j, g)_n = b_j(\overline{\mathcal{M}}_{g,n})$ as the number of marked
points $n$ varies with $j, g \in \mathbb{N}$ fixed:

1. **Exact Keel Recursion for $\overline{\mathcal{M}}_{0,n}$**:
   The Poincaré polynomial $P_n(q) = \sum_m b_{2m}(\overline{\mathcal{M}}_{0,n}) q^m$ satisfies
   $P_3(q) = 1$ and
   $$P_{n+1}(q) = (1 + q) P_n(q) + \frac{q}{2} \sum_{j=2}^{n-2} \binom{n}{j} P_{j+1}(q) P_{n-j+1}(q)$$
   for all $n \ge 3$, with exact divisibility by $2$, low-$n$ values ($n = 4, 5, 6$), and the
   exact closed form $b_2(\overline{\mathcal{M}}_{0,n}) = 2^{n-1} - \binom{n}{2} - 1$.
2. **Complete Genus-0 Characterization of $Z(0)$ and $P(0)$**:
   $Z(0) = \{2k + 1 : k \in \mathbb{N}\}$ and $P(0) = \{0\} \cup \{2k + 1 : k \in \mathbb{N}\}$,
   so every positive even Betti number $b_{2m}(\overline{\mathcal{M}}_{0,n})$ ($m \ge 1$) grows
   super-polynomially via the inductive exponential lower bound
   $b_{2m}(\overline{\mathcal{M}}_{0,n}) \ge b_2(\overline{\mathcal{M}}_{0, n - (m - 1)})$.
3. **Poincaré Duality and Top-Degree Vanishing for $\overline{\mathcal{M}}_{0,n}$**:
   $b_{2m}(\overline{\mathcal{M}}_{0,n}) = 0$ for $m > n - 3$ and
   $b_{2m}(\overline{\mathcal{M}}_{0,n}) = b_{2(n-3-m)}(\overline{\mathcal{M}}_{0,n})$ for $m \le n - 3$.
4. **Tosteson-Type Exponential Upper Bound in Genus 0**:
   For every fixed $j \in \mathbb{N}$, the sequence $n \mapsto b_j(\overline{\mathcal{M}}_{0,n})$
   grows at most exponentially (with explicit base $m + 1$ for $j = 2m$).
5. **Higher-Genus Arbarello-Cornalba $b_2(\overline{\mathcal{M}}_{g,n})$ and Binomial Polynomial Growth**:
   Derivation of $b_2(\overline{\mathcal{M}}_{g,n}) = 1 + (g + 1) 2^{n-1}$ ($g \ge 3, n \ge 1$)
   from the tautological and boundary divisor count, proof that $2 \notin P(g)$ for every
   $g \in \mathbb{N}$, and the binomial polynomial-growth mechanism ($c \binom{n}{k} \in P \setminus Z$).
-/

namespace OMA.S_mo_462980

/-- Standard binomial coefficient $\binom{n}{k}$ defined by Pascal's recursion. -/
def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `ℕ`. -/
def natSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

/-- Convolution term $\sum_{j=2}^{n-2} \binom{n}{j} \sum_{r=0}^{m} P_{j+1}(r) P_{n-j+1}(m-r)$
using a table `prev` of lower-index Poincaré polynomials. -/
def keelConvWith (prev : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  natSum (n - 3) fun idx =>
    let j := idx + 2
    binom n j * natSum (m + 1) fun r => prev (j + 1) r * prev (n - j + 1) (m - r)

/-- One step of Keel's recursion producing the coefficients of $P_{n+1}(q)$ from `prev`. -/
def keelStep (prev : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  if n < 3 then
    if m = 0 then 1 else 0
  else
    match m with
    | 0 => prev n 0
    | m' + 1 => prev n (m' + 1) + prev n m' + keelConvWith prev n m' / 2

/-- Memoized table of Keel's Poincaré polynomials up to index `N`. -/
def keelMemo : ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ m => if m = 0 then 1 else 0
  | N + 1 => fun k m => if k = N + 1 then keelStep (keelMemo N) N m else keelMemo N k m

/-- Coefficient of $q^m = t^{2m}$ in Keel's Poincaré polynomial $P_n(q)$ of
$\overline{\mathcal{M}}_{0,n}$ ($n \ge 3$). -/
def keelPoly (n m : ℕ) : ℕ :=
  keelMemo n n m

/-- Convolution sum $\sum_{j=2}^{n-2} \binom{n}{j} \sum_{r=0}^{m} b_{2r}(\overline{\mathcal{M}}_{0,j+1})
b_{2(m-r)}(\overline{\mathcal{M}}_{0,n-j+1})$ evaluated on `keelPoly`. -/
def keelConv (n m : ℕ) : ℕ :=
  keelConvWith keelPoly n m

/-- Full $j$-th rational Betti number $b_j(\overline{\mathcal{M}}_{0,n})$ ($n \ge 3$):
`keelPoly n (j / 2)` for even $j$, and $0$ for odd $j$. -/
def bettiM0 (j n : ℕ) : ℕ :=
  if j % 2 = 0 then keelPoly n (j / 2) else 0

/-- A Betti sequence belongs to $Z(g)$ if it vanishes for all $n \ge 3$. -/
def IsZeroSeq (seq : ℕ → ℕ) : Prop :=
  ∀ n, 3 ≤ n → seq n = 0

/-- A Betti sequence belongs to $P(g)$ if it is bounded by a polynomial $C \cdot n^d$ for $n \ge 3$. -/
def IsPolyBounded (seq : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n, 3 ≤ n → seq n ≤ C * n ^ d

/-- A Betti sequence has at most exponential growth if it is bounded by $C \cdot B^n$ for $n \ge 3$. -/
def IsExpBounded (seq : ℕ → ℕ) : Prop :=
  ∃ C B : ℕ, 1 ≤ B ∧ ∀ n, 3 ≤ n → seq n ≤ C * B ^ n

/-- Count of reducible boundary divisors $\delta_{h, S}$ on $\overline{\mathcal{M}}_{g,n}$
for $g \ge 3, n \ge 1$: $h = 0$ with $|S| \ge 2$ ($2^n - n - 1$), $1 \le h < g / 2$ with
arbitrary $S$ ($\lfloor (g-1)/2 \rfloor \cdot 2^n$), and $h = g / 2$ when $g$ is even ($2^{n-1}$). -/
def boundaryDivisorCount (g n : ℕ) : ℕ :=
  (2 ^ n - n - 1) + ((g - 1) / 2) * 2 ^ n + (if g % 2 = 0 then 2 ^ (n - 1) else 0)

/-- Exact Arbarello-Cornalba formula for $b_2(\overline{\mathcal{M}}_{g,n})$ ($n \ge 3$ for $g = 0$,
$n \ge 1$ for $g \ge 1$). -/
def arbarelloCornalbaB2 (g n : ℕ) : ℕ :=
  match g with
  | 0 => 2 ^ (n - 1) - binom n 2 - 1
  | 1 => 2 ^ n - n
  | 2 => 3 * 2 ^ (n - 1)
  | _ + 3 => 1 + (g + 1) * 2 ^ (n - 1)

theorem main :
    -- (1) Exactness of Keel's recursion, low-n values, and closed form for b_0 and b_2
    ((∀ n m, 3 ≤ n → 2 ∣ keelConv n m) ∧
      (∀ n, 3 ≤ n → bettiM0 0 n = 1) ∧
      (bettiM0 2 4 = 1 ∧ bettiM0 2 5 = 5 ∧ bettiM0 4 5 = 1 ∧
        bettiM0 2 6 = 16 ∧ bettiM0 4 6 = 16 ∧ bettiM0 6 6 = 1) ∧
      (∀ n, 3 ≤ n → bettiM0 2 n = 2 ^ (n - 1) - binom n 2 - 1)) ∧
    -- (2) Complete characterization of Z(0) and P(0), plus exponential lower bound for all positive even j
    ((∀ j, IsZeroSeq (bettiM0 j) ↔ j % 2 = 1) ∧
      (∀ j, IsPolyBounded (bettiM0 j) ↔ j = 0 ∨ j % 2 = 1) ∧
      (∀ m n, 1 ≤ m → m + 2 ≤ n → bettiM0 2 (n - (m - 1)) ≤ bettiM0 (2 * m) n)) ∧
    -- (3) Top-degree vanishing and Poincaré duality for M_{0,n}
    ((∀ n m, 3 ≤ n → n - 3 < m → keelPoly n m = 0) ∧
      (∀ n m, 3 ≤ n → m ≤ n - 3 → keelPoly n m = keelPoly n (n - 3 - m))) ∧
    -- (4) Tosteson-type exponential upper bound for every fixed Betti degree in genus 0
    ((∀ m, ∃ C, ∀ n, 3 ≤ n → keelPoly n m ≤ C * (m + 1) ^ n) ∧
      (∀ j, IsExpBounded (bettiM0 j))) ∧
    -- (5) Higher-genus Arbarello-Cornalba b_2 (2 ∉ P(g) for all g) and binomial polynomial growth
    ((∀ g n, 3 ≤ g → 1 ≤ n → arbarelloCornalbaB2 g n = 2 + n + boundaryDivisorCount g n) ∧
      (∀ g, ¬ IsPolyBounded (arbarelloCornalbaB2 g)) ∧
      (∀ c k, 1 ≤ c → 1 ≤ k →
        ¬ IsZeroSeq (fun n => c * binom n k) ∧ IsPolyBounded (fun n => c * binom n k))) := by
  sorry

end OMA.S_mo_462980
