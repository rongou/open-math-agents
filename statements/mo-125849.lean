import Mathlib.Data.Rat.Defs

/-!
# Nontrivial Lower Bounds on Cheeger Inequalities for Reversible Markov Chains (MO 125849)

We formalize a four-part framework for nontrivial lower bounds on the Cheeger constant
(conductance) $\Phi$ and spectral gap of finite reversible Markov chains over $\mathbb{Q}$:

1. **Canonical-Paths / Congestion Lower Bound (Jerrum–Sinclair)**:
   If a reversible chain $(K, \pi)$ admits canonical paths $\{\gamma_{x,y}\}$ with edge
   congestion at most $\rho > 0$, then every cut $S$ with $0 < \pi(S) \le \frac{1}{2}$
   satisfies $\Phi(S) \ge \frac{1}{2\rho}$.
2. **Two-Sided Discrete Cheeger Inequality (Lawler–Sokal / Sinclair–Jerrum)**:
   - Upper bound: for every cut $S$ with $0 < \pi(S) \le \frac{1}{2}$, the indicator
     $f_S = \mathbf{1}_S$ satisfies $0 < \operatorname{Var}_\pi(f_S)$ and
     $\mathcal{E}(f_S, f_S) \le 2\,\Phi(S)\,\operatorname{Var}_\pi(f_S)$.
   - Lower bound: if $\Phi(S) \ge \Phi_0 \ge 0$ for all $0 < \pi(S) \le \frac{1}{2}$,
     then every function $f$ satisfies $\frac{\Phi_0^2}{2}\,\operatorname{Var}_\pi(f)
     \le \mathcal{E}(f, f)$.
3. **$n$-Fold Coordinate-Update Product-Chain Tensorization**:
   For any reversible chain $C$ with canonical-path congestion $\rho > 0$ and any $n \ge 1$,
   the $n$-fold coordinate-update product chain $C^{\otimes n}$ is reversible and admits
   coordinate-fixing canonical paths of congestion $n \cdot \rho$, yielding
   $\Phi(C^{\otimes n}) \ge \frac{1}{2 n \rho}$.
4. **Sharp Concrete Applications**:
   - **Hypercube $Q_n$ ($n \ge 1$)**: $\Phi(S) \ge \frac{1}{n}$ for all $0 < \pi(S) \le \frac{1}{2}$,
     attained with exact equality $\Phi(S_0) = \frac{1}{n}$ on the half-cube.
   - **Discrete Interval Local Walk $P_m$ ($m \ge 2$, discrete Yuen model)**:
     $\Phi(S) \ge \frac{1}{m}$ for all $0 < \pi(S) \le \frac{1}{2}$, with matching
     half-interval witness $\Phi(S_0) \le \frac{2}{m}$.
   - **$n$-Fold Product of the Interval Local Walk $P_m^{\otimes n}$ ($n \ge 1, m \ge 2$)**:
     $\Phi(S) \ge \frac{1}{n m}$ and Dirichlet spectral-gap bound
     $\frac{1}{2 n^2 m^2}\,\operatorname{Var}_\pi(f) \le \mathcal{E}(f, f)$.
-/

namespace OMA.S_mo_125849

/-! ### 1. Finite Sums and Reversible Markov Chains -/

/-- Sum of a rational-valued function over `Fin N`. -/
def finSumRat : (N : Nat) → (Fin N → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSumRat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- A finite reversible Markov chain on `Fin N` with rational kernel `K` and stationary
distribution `pi`. -/
structure ReversibleChain (N : Nat) where
  K : Fin N → Fin N → Rat
  pi : Fin N → Rat
  K_nonneg : ∀ x y : Fin N, 0 ≤ K x y
  K_row_sum : ∀ x : Fin N, finSumRat N (fun y => K x y) = 1
  pi_nonneg : ∀ x : Fin N, 0 ≤ pi x
  pi_sum : finSumRat N pi = 1
  reversible : ∀ x y : Fin N, pi x * K x y = pi y * K y x

/-- Ergodic flow $Q(x, y) = \pi(x) K(x, y)$. -/
def ergodicFlow {N : Nat} (C : ReversibleChain N) (x y : Fin N) : Rat :=
  C.pi x * C.K x y

/-- Stationary measure $\pi(S)$ of a subset $S \subseteq \mathrm{Fin}\,N$. -/
def setMeasure {N : Nat} (C : ReversibleChain N) (S : Fin N → Bool) : Rat :=
  finSumRat N (fun x => if S x then C.pi x else 0)

/-- Ergodic boundary flow $Q(S, S^c) = \sum_{x \in S, y \notin S} \pi(x) K(x, y)$. -/
def cutFlow {N : Nat} (C : ReversibleChain N) (S : Fin N → Bool) : Rat :=
  finSumRat N (fun x =>
    if S x then finSumRat N (fun y => if !S y then ergodicFlow C x y else 0) else 0)

/-- Conductance (Cheeger ratio) $\Phi(S) = Q(S, S^c) / \pi(S)$. -/
def cheegerRatio {N : Nat} (C : ReversibleChain N) (S : Fin N → Bool) : Rat :=
  cutFlow C S / setMeasure C S

/-- Expectation $\mathbb{E}_\pi[f] = \sum_x \pi(x) f(x)$. -/
def mean {N : Nat} (C : ReversibleChain N) (f : Fin N → Rat) : Rat :=
  finSumRat N (fun x => C.pi x * f x)

/-- Variance $\operatorname{Var}_\pi(f) = \sum_x \pi(x) (f(x) - \mathbb{E}_\pi[f])^2$. -/
def variance {N : Nat} (C : ReversibleChain N) (f : Fin N → Rat) : Rat :=
  finSumRat N (fun x => C.pi x * (f x - mean C f) * (f x - mean C f))

/-- Dirichlet form $\mathcal{E}(f, f) = \frac{1}{2} \sum_{x, y} Q(x, y) (f(x) - f(y))^2$. -/
def dirichletForm {N : Nat} (C : ReversibleChain N) (f : Fin N → Rat) : Rat :=
  (1 / 2 : Rat) * finSumRat N (fun x =>
    finSumRat N (fun y => ergodicFlow C x y * (f x - f y) * (f x - f y)))

/-! ### 2. Canonical Paths and Edge Congestion -/

/-- A list of vertices forms a valid directed path in `C` from `x` to `y` along positive-flow edges. -/
def IsChainPath {N : Nat} (C : ReversibleChain N) (x y : Fin N) : List (Fin N) → Prop
  | [] => False
  | [v] => v = x ∧ v = y
  | v :: w :: rest => v = x ∧ 0 < ergodicFlow C v w ∧ IsChainPath C w y (w :: rest)

/-- Decidable check whether the directed edge `(u, v)` occurs as a consecutive pair in `p`. -/
def edgeInPath {N : Nat} (u v : Fin N) : List (Fin N) → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest => (decide (a = u) && decide (b = v)) || edgeInPath u v (b :: rest)

/-- Total stationary-weighted traffic routed through directed edge `(u, v)`. -/
def edgeLoad {N : Nat} (C : ReversibleChain N)
    (paths : Fin N → Fin N → List (Fin N)) (u v : Fin N) : Rat :=
  finSumRat N (fun x =>
    finSumRat N (fun y => if edgeInPath u v (paths x y) then C.pi x * C.pi y else 0))

/-- Canonical paths `paths` satisfy congestion bound `rho > 0` in `C`. -/
def HasCongestionBound {N : Nat} (C : ReversibleChain N)
    (paths : Fin N → Fin N → List (Fin N)) (rho : Rat) : Prop :=
  0 < rho ∧
  (∀ x y : Fin N, IsChainPath C x y (paths x y)) ∧
  (∀ u v : Fin N, 0 < ergodicFlow C u v → edgeLoad C paths u v ≤ rho * ergodicFlow C u v)

/-! ### 3. Coordinate-Update $n$-Fold Product Chain -/

/-- Extract the `i`-th base-`M` digit of `x : Fin (M ^ n)` (for `0 < M`). -/
def baseDigit (M n : Nat) (hM : 0 < M) (x : Fin (M ^ n)) (i : Fin n) : Fin M :=
  ⟨(x.val / M ^ i.val) % M, Nat.mod_lt _ hM⟩

/-- Product of `f i` for `i : Fin n`. -/
def finProdRat : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 1
  | k + 1, f => finProdRat k (fun i => f i.castSucc) * f ⟨k, Nat.lt_succ_self k⟩

/-- Transition kernel of the $n$-fold coordinate-update product chain $C^{\otimes n}$:
pick a coordinate $i \in \mathrm{Fin}\,n$ uniformly at random and update coordinate $i$
using `K`, leaving all other coordinates unchanged. -/
def prodKernel (M n : Nat) (hM : 0 < M) (K : Fin M → Fin M → Rat)
    (x y : Fin (M ^ n)) : Rat :=
  ((1 : Rat) / (n : Rat)) * finSumRat n (fun i =>
    if ∀ j : Fin n, j ≠ i → baseDigit M n hM x j = baseDigit M n hM y j
    then K (baseDigit M n hM x i) (baseDigit M n hM y i)
    else 0)

/-- Product stationary distribution $\pi^{\otimes n}(x) = \prod_{i=0}^{n-1} \pi(x_i)$. -/
def prodPi (M n : Nat) (hM : 0 < M) (pi : Fin M → Rat)
    (x : Fin (M ^ n)) : Rat :=
  finProdRat n (fun i => pi (baseDigit M n hM x i))

/-! ### 4. Concrete Kernels: Two-Point Flip and Discrete Interval $P_m$ -/

/-- Simple flip kernel on `Fin 2`: $K(0,1) = K(1,0) = 1$, $K(0,0) = K(1,1) = 0$. -/
def twoPointKernel (x y : Fin 2) : Rat :=
  if x = y then 0 else 1

/-- Lazy nearest-neighbor local walk on the discrete interval `Fin m` ($m \ge 2$):
step left or right with probability $\frac{1}{2}$ each, staying put with probability
$\frac{1}{2}$ at the two boundary endpoints $0$ and $m - 1$. -/
def intervalKernel (m : Nat) (x y : Fin m) : Rat :=
  (if y.val + 1 = x.val then (1 / 2 : Rat) else 0) +
  (if x.val + 1 = y.val then (1 / 2 : Rat) else 0) +
  (if x.val = 0 ∧ y.val = 0 then (1 / 2 : Rat) else 0) +
  (if x.val + 1 = m ∧ y.val + 1 = m then (1 / 2 : Rat) else 0)

/-- Uniform stationary distribution on `Fin m`. -/
def uniformPi (m : Nat) (_ : Fin m) : Rat :=
  (1 : Rat) / (m : Rat)

/-! ### 5. Main Theorem Statement -/

theorem main :
    -- Part 1: General Jerrum–Sinclair canonical-paths lower bound on Cheeger conductance
    (∀ (N : Nat) (C : ReversibleChain N) (paths : Fin N → Fin N → List (Fin N)) (rho : Rat),
      HasCongestionBound C paths rho →
      ∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
        (1 : Rat) / (2 * rho) ≤ cheegerRatio C S) ∧
    -- Part 2: Exact two-sided discrete Cheeger inequality (Lawler–Sokal / Sinclair–Jerrum)
    (∀ (N : Nat) (C : ReversibleChain N),
      (∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
        let indS : Fin N → Rat := fun x => if S x then 1 else 0
        0 < variance C indS ∧
        dirichletForm C indS ≤ 2 * cheegerRatio C S * variance C indS) ∧
      (∀ Phi : Rat, 0 ≤ Phi →
        (∀ S : Fin N → Bool, 0 < setMeasure C S → setMeasure C S ≤ 1 / 2 →
          Phi ≤ cheegerRatio C S) →
        ∀ f : Fin N → Rat,
          (Phi * Phi / 2) * variance C f ≤ dirichletForm C f)) ∧
    -- Part 3: General n-fold coordinate-update product-chain reversibility & congestion tensorization
    (∀ (M n : Nat) (hM : 0 < M) (hn : 0 < n) (C : ReversibleChain M),
      ∃ Cprod : ReversibleChain (M ^ n),
        Cprod.K = prodKernel M n hM C.K ∧
        Cprod.pi = prodPi M n hM C.pi ∧
        (∀ (paths : Fin M → Fin M → List (Fin M)) (rho : Rat),
          HasCongestionBound C paths rho →
          ∃ prodPaths : Fin (M ^ n) → Fin (M ^ n) → List (Fin (M ^ n)),
            HasCongestionBound Cprod prodPaths ((n : Rat) * rho) ∧
            (∀ S : Fin (M ^ n) → Bool, 0 < setMeasure Cprod S → setMeasure Cprod S ≤ 1 / 2 →
              (1 : Rat) / (2 * (n : Rat) * rho) ≤ cheegerRatio Cprod S))) ∧
    -- Part 4: Concrete sharp lower bounds for Hypercube Q_n, Interval P_m, and Product P_m^{⊗ n}
    ((∀ (n : Nat) (hn : 0 < n),
      ∃ Q : ReversibleChain (2 ^ n),
        Q.K = prodKernel 2 n (by omega) twoPointKernel ∧
        Q.pi = prodPi 2 n (by omega) (uniformPi 2) ∧
        (∀ S : Fin (2 ^ n) → Bool, 0 < setMeasure Q S → setMeasure Q S ≤ 1 / 2 →
          (1 : Rat) / (n : Rat) ≤ cheegerRatio Q S) ∧
        (∃ S₀ : Fin (2 ^ n) → Bool,
          setMeasure Q S₀ = 1 / 2 ∧ cheegerRatio Q S₀ = (1 : Rat) / (n : Rat))) ∧
     (∀ (m : Nat) (hm : 2 ≤ m),
      ∃ P : ReversibleChain m,
        P.K = intervalKernel m ∧
        P.pi = uniformPi m ∧
        (∀ S : Fin m → Bool, 0 < setMeasure P S → setMeasure P S ≤ 1 / 2 →
          (1 : Rat) / (m : Rat) ≤ cheegerRatio P S) ∧
        (∃ S₀ : Fin m → Bool,
          0 < setMeasure P S₀ ∧ setMeasure P S₀ ≤ 1 / 2 ∧
          cheegerRatio P S₀ ≤ (2 : Rat) / (m : Rat)) ∧
        (∀ (n : Nat) (hn : 0 < n),
          ∃ Pn : ReversibleChain (m ^ n),
            Pn.K = prodKernel m n (by omega) P.K ∧
            Pn.pi = prodPi m n (by omega) P.pi ∧
            (∀ S : Fin (m ^ n) → Bool, 0 < setMeasure Pn S → setMeasure Pn S ≤ 1 / 2 →
              (1 : Rat) / ((n : Rat) * (m : Rat)) ≤ cheegerRatio Pn S) ∧
            (∀ f : Fin (m ^ n) → Rat,
              ((1 : Rat) / (2 * (n : Rat) * (n : Rat) * (m : Rat) * (m : Rat))) * variance Pn f ≤
                dirichletForm Pn f)))) := by
  sorry

end OMA.S_mo_125849
