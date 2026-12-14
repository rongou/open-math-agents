import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Positivity in excess Porteous formula on $\mathbb{P}^n$ (MO-508239)

For split vector bundles $\mathcal{E} = \bigoplus_{j=1}^e \mathcal{O}_{\mathbb{P}^n}(a_j)$
and $\mathcal{F} = \bigoplus_{i=1}^f \mathcal{O}_{\mathbb{P}^n}(b_i)$ on $\mathbb{P}^n$
with $\mathcal{H}om(\mathcal{E}, \mathcal{F}) = \mathcal{E}^\vee \otimes \mathcal{F}$ ample
(i.e. $b_i > a_j$ for all $i, j$), the question asks about positivity in the excess Porteous
formula, focusing on the corank-$1$ case $k + 1 = e \le f$ with expected dimension $0$
($f = n + e - 1$) and the kernel incidence correspondence
$K = \{(x, [v]) \in \mathbb{P}(\mathcal{E}) \mid \varphi(x) v = 0\}$.

We formalize the four core intersection-theoretic results in the corank-$1$ setting:
1. **Kernel-incidence pushforward identity**: the Segre classes satisfy the Whitney
   inversion relation $\sum_{p=0}^m c_p(\mathcal{E}) s_{m-p}(\mathcal{E}) = \delta_{m,0}$,
   and the intersection degree $\int_{\mathbb{P}(\mathcal{E})} \prod_{i=1}^f (\xi + b_i h)$
   of the $f$ ample hyperplane classes cutting out $K \subset \mathbb{P}(\mathcal{E})$ equals
   the corank-$1$ Porteous number $\rho = [c(\mathcal{F}) / c(\mathcal{E})]_{h^n}$.
2. **Twist invariance of the corank-$1$ Porteous number**: twisting both bundles by
   $\mathcal{O}_{\mathbb{P}^n}(c)$ ($a_j \mapsto a_j + c$, $b_i \mapsto b_i + c$) leaves
   $\rho$ unchanged, reflecting that $\mathcal{H}om(\mathcal{E}(c), \mathcal{F}(c)) =
   \mathcal{H}om(\mathcal{E}, \mathcal{F})$.
3. **Strict positivity under ampleness**: whenever $n \ge 1$, $e \ge 1$, and $b_i > a_j$
   for all $i, j$, the corank-$1$ Porteous number satisfies $\rho > 0$.
4. **Transverse vs. excess corank-$1$ degeneracy loci on $\mathbb{P}^2$**
   ($n = 2, e = 2, f = 3, \mathcal{E} = \mathcal{O}^{\oplus 2}, \mathcal{F} = \mathcal{O}(1)^{\oplus 3}$):
   the Porteous number is $\rho = 3$; a transverse $3 \times 2$ linear matrix has degeneracy
   locus consisting of exactly $3$ isolated coordinate points, whereas an excess $3 \times 2$
   linear matrix has degeneracy locus splitting into a $1$-dimensional line $z = 0$ plus
   only $1 < 3$ isolated point $[0:0:1]$, with explicit kernel-incidence lifts.
-/

namespace OMA.S_mo_508239

/-- Total Chern polynomial $c(\mathcal{V}) = \prod_i (1 + v_i h) \in \mathbb{Z}[h]$ of a
split vector bundle $\bigoplus_i \mathcal{O}(v_i)$. -/
noncomputable def chernPoly {m : ℕ} (v : Fin m → ℤ) : Polynomial ℤ :=
  ∏ i : Fin m, (1 + Polynomial.C (v i) * Polynomial.X)

/-- Truncated Segre series $\prod_{j=1}^e \sum_{r=0}^N (-a_j)^r h^r \in \mathbb{Z}[h]$
computing $c(\mathcal{E})^{-1} \pmod{h^{N+1}}$. -/
noncomputable def segreSeries {e : ℕ} (a : Fin e → ℤ) (N : ℕ) : Polynomial ℤ :=
  ∏ j : Fin e, ∑ r ∈ Finset.range (N + 1), Polynomial.C ((-a j) ^ r) * Polynomial.X ^ r

/-- The $m$-th Segre class $s_m(\mathcal{E}) = [c(\mathcal{E})^{-1}]_{h^m}$. -/
noncomputable def segreClass {e : ℕ} (a : Fin e → ℤ) (m : ℕ) : ℤ :=
  (segreSeries a m).coeff m

/-- The corank-$1$ Porteous number $\rho = [c(\mathcal{F}) / c(\mathcal{E})]_{h^n}$ for
ranks $e$ and $f = n + e - 1$. -/
noncomputable def porteousCorank1 (n : ℕ) {e : ℕ} (a : Fin e → ℤ)
    (b : Fin (n + e - 1) → ℤ) : ℤ :=
  ∑ p ∈ Finset.range (n + 1), (chernPoly b).coeff p * segreClass a (n - p)

/-- The intersection degree $\int_{\mathbb{P}(\mathcal{E})} \prod_{i=1}^{n+e-1} (\xi + b_i h)$
of the $f = n + e - 1$ ample divisor classes cutting out the kernel incidence $K \subset
\mathbb{P}(\mathcal{E})$, computed via $\pi_*(\xi^r) = s_{r-(e-1)}(\mathcal{E})$. -/
noncomputable def kernelIncidenceDeg (n : ℕ) {e : ℕ} (a : Fin e → ℤ)
    (b : Fin (n + e - 1) → ℤ) : ℤ :=
  ∑ p ∈ Finset.range (n + e),
    (chernPoly b).coeff p *
      if n + e - 1 - p < e - 1 then 0 else segreClass a (n + e - 1 - p - (e - 1))

/-- A transverse $3 \times 2$ linear matrix on $\mathbb{P}^2$:
$\begin{pmatrix} x & 0 \\ 0 & y \\ z & z \end{pmatrix}$. -/
def transMat32 {K : Type*} [CommRing K] (p : K × K × K) : Fin 3 → Fin 2 → K
  | ⟨0, _⟩, ⟨0, _⟩ => p.1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩, ⟨0, _⟩ => p.2.2
  | ⟨2, _⟩, ⟨1, _⟩ => p.2.2

/-- An excess $3 \times 2$ linear matrix on $\mathbb{P}^2$:
$\begin{pmatrix} x & z \\ y & 0 \\ 0 & z \end{pmatrix}$. -/
def excessMat32 {K : Type*} [CommRing K] (p : K × K × K) : Fin 3 → Fin 2 → K
  | ⟨0, _⟩, ⟨0, _⟩ => p.1
  | ⟨0, _⟩, ⟨1, _⟩ => p.2.2
  | ⟨1, _⟩, ⟨0, _⟩ => p.2.1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => p.2.2

/-- Vanishing of all three $2 \times 2$ minors of a $3 \times 2$ matrix ($\operatorname{rank} \le 1$). -/
def rankLeOne32 {K : Type*} [CommRing K] (M : Fin 3 → Fin 2 → K) : Prop :=
  M 0 0 * M 1 1 = M 0 1 * M 1 0 ∧
  M 0 0 * M 2 1 = M 0 1 * M 2 0 ∧
  M 1 0 * M 2 1 = M 1 1 * M 2 0

/-- Membership of $v = (v_0, v_1)$ in the kernel of a $3 \times 2$ matrix $M$. -/
def inKernel32 {K : Type*} [CommRing K] (M : Fin 3 → Fin 2 → K) (v : K × K) : Prop :=
  ∀ i : Fin 3, M i 0 * v.1 + M i 1 * v.2 = 0

theorem main :
    -- 1. Whitney/Segre inversion and exact kernel-incidence pushforward identity
    (∀ (e : ℕ) (a : Fin e → ℤ) (m : ℕ),
      ∑ p ∈ Finset.range (m + 1), (chernPoly a).coeff p * segreClass a (m - p) =
        if m = 0 then 1 else 0) ∧
    (∀ (n e : ℕ), 1 ≤ e → ∀ (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ),
      kernelIncidenceDeg n a b = porteousCorank1 n a b) ∧
    -- 2. Twist invariance of the corank-1 Porteous number
    (∀ (n e : ℕ), 1 ≤ n → 1 ≤ e →
      ∀ (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ) (c : ℤ),
        porteousCorank1 n (fun j => a j + c) (fun i => b i + c) = porteousCorank1 n a b) ∧
    -- 3. Strict positivity of the corank-1 Porteous number under ampleness (b_i > a_j)
    (∀ (n e : ℕ), 1 ≤ n → 1 ≤ e →
      ∀ (a : Fin e → ℤ) (b : Fin (n + e - 1) → ℤ),
        (∀ i j, a j < b i) → 0 < porteousCorank1 n a b) ∧
    -- 4. Transverse (3 isolated points) vs. excess (line + 1 isolated point) on P^2
    (porteousCorank1 2 (fun _ : Fin 2 => 0) (fun _ : Fin 3 => 1) = 3 ∧
      ∀ (K : Type*) [Field K],
        (∀ p : K × K × K, rankLeOne32 (transMat32 p) ↔
          (p.2.1 = 0 ∧ p.2.2 = 0) ∨ (p.1 = 0 ∧ p.2.2 = 0) ∨ (p.1 = 0 ∧ p.2.1 = 0)) ∧
        (∀ p : K × K × K, rankLeOne32 (excessMat32 p) ↔
          p.2.2 = 0 ∨ (p.1 = 0 ∧ p.2.1 = 0)) ∧
        (∀ v : K × K, inKernel32 (excessMat32 (0, 0, (1 : K))) v ↔ v.2 = 0) ∧
        (∀ x y : K, (x ≠ 0 ∨ y ≠ 0) →
          ∀ v : K × K, inKernel32 (excessMat32 (x, y, 0)) v ↔ v.1 = 0)) := by
  sorry

end OMA.S_mo_508239
