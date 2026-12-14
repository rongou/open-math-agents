import Mathlib.Tactic.Ring

/-!
# Comultiplication formula for cooperations in connective and periodic $K$-theory (MathOverflow 489771)

In the rationalized periodic Hopf algebroid $(KU_* \otimes \mathbb{Q}, KU_*(KU) \otimes \mathbb{Q})
= (\mathbb{Q}[u^{\pm 1}], \mathbb{Q}[u^{\pm 1}, v^{\pm 1}])$ and its connective sub-Hopf-algebroid
$(ku_* \otimes \mathbb{Q}, ku_*(ku) \otimes \mathbb{Q}) = (\mathbb{Q}[u], \mathbb{Q}[u, v])$,
the canonical comultiplication $\Delta(u) = u \otimes 1$, $\Delta(v) = 1 \otimes v$ is represented
over the balanced tensor product $\otimes_{\mathbb{Q}[u^{\pm 1}]}$ (where $\eta_R(u) = m$ on the
left factor and $\eta_L(u) = m$ on the right factor) by passing from $(u, v)$ to $(u, m, v)$.

We formalize:
1. **Reconciliation of the two coproducts**: On the degree-0 ratio $w = u^{-1} v$, balancing $u$
   across the tensor product yields $u^{-1} \otimes_{KU_*} v = w \otimes w$, so $\Delta$ restricts
   to $KU_0(KU)_\mathbb{Q}$ as the multiplicative (group-like) coproduct $\Delta_{\mathrm{mul}}(w^n) = w^n \otimes w^n$.
   On the connective degree-2 difference $t = v - u \in ku_2(ku)_\mathbb{Q}$, the exact same
   comultiplication yields the primitive binomial formula $\Delta(t^n) = \sum_{i=0}^n \binom{n}{i} t^i \otimes t^{n-i}$.
2. **Coassociativity and counit laws** for both generators in the balanced 4-variable model $(u, m_1, m_2, v)$.
3. **Exact duality with Adams operations $\psi^k \psi^\ell = \psi^{k\ell}$**:
   Under $\Delta_{\mathrm{mul}}$, the convolution of evaluation functionals $\mathrm{ev}_k$ and $\mathrm{ev}_\ell$
   equals $\mathrm{ev}_{k \cdot \ell}$ (matching $\psi^k \psi^\ell = \psi^{k\ell}$);
   under $\Delta_{\mathrm{add}}$, the convolution equals $\mathrm{ev}_{k + \ell}$, which strictly
   disagrees with $\mathrm{ev}_{k \cdot \ell}$ (e.g. on $f(X) = X$ at $k = 2, \ell = 3$).
4. **$p$-local integrality preservation for $KU_0(KU)$**:
   For every prime $p$, the unit group $\mathbb{Z}_{(p)}^\times \subset \mathbb{Q}^\times$ is closed
   under multiplication and inversion, so the Adams–Clarke–Johnson condition
   ($f(x) \in \mathbb{Z}_{(p)}$ for all $x \in \mathbb{Z}_{(p)}^\times$) is preserved by $\Delta_{\mathrm{mul}}$.
-/

namespace OMA.S_mo_489771

/-- Inclusive finite sum $\sum_{i=0}^n f(i)$ in $\mathbb{Q}$. -/
def sumUpTo : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | n + 1, f => sumUpTo n f + f (n + 1)

/-- Binomial coefficient $\binom{n}{k}$ via Pascal's recurrence. -/
def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Polynomial evaluation $\sum_{n=0}^N c(n) x^n$. -/
def evalPoly (N : ℕ) (c : ℕ → ℚ) (x : ℚ) : ℚ :=
  sumUpTo N (fun n => c n * x ^ n)

/-- Standard monomial basis coefficient sequence $\delta_{n,k}$. -/
def basis (k : ℕ) (n : ℕ) : ℚ :=
  if n = k then 1 else 0

/-- Dual convolution product induced by the multiplicative coproduct $w^n \mapsto w^n \otimes w^n$. -/
def convMul (N : ℕ) (φ χ : (ℕ → ℚ) → ℚ) (c : ℕ → ℚ) : ℚ :=
  sumUpTo N (fun n => c n * φ (basis n) * χ (basis n))

/-- Dual convolution product induced by the binomial coproduct $X^n \mapsto \sum_i \binom{n}{i} X^i \otimes X^{n-i}$. -/
def convAdd (N : ℕ) (φ χ : (ℕ → ℚ) → ℚ) (c : ℕ → ℚ) : ℚ :=
  sumUpTo N (fun n => c n * sumUpTo n (fun i => (binom n i : ℚ) * φ (basis i) * χ (basis (n - i))))

/-- Degree-0 periodic cooperation generator $w = u^{-1} v$. -/
def wGen (u v : ℚ) : ℚ :=
  u⁻¹ * v

/-- Degree-2 connective cooperation generator $t = v - u$. -/
def tGen (u v : ℚ) : ℚ :=
  v - u

/-- Concrete Euclid primality predicate for $p \in \mathbb{N}$: $p \ge 2$ and $p \mid ab \implies p \mid a \lor p \mid b$. -/
def IsEuclidPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ a b : ℤ, (p : ℤ) ∣ a * b → (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b

/-- Membership in the $p$-local ring $\mathbb{Z}_{(p)} \subset \mathbb{Q}$. -/
def IsPLocal (p : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ ((p : ℤ) ∣ (b : ℤ)) ∧ q = (a : ℚ) / (b : ℚ)

/-- Membership in the $p$-local unit group $\mathbb{Z}_{(p)}^\times \subset \mathbb{Q}^\times$. -/
def IsPLocalUnit (p : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧
    ¬ ((p : ℤ) ∣ a) ∧ ¬ ((p : ℤ) ∣ (b : ℤ)) ∧ q = (a : ℚ) / (b : ℚ)

theorem main :
    -- (1) Balanced Hopf algebroid comultiplication: multiplicative on w = u⁻¹v, binomial on t = v - u
    (∀ u m v : ℚ, u ≠ 0 → m ≠ 0 →
      wGen u v = wGen u m * wGen m v ∧
      ∀ n : ℕ, (wGen u v) ^ n = (wGen u m) ^ n * (wGen m v) ^ n) ∧
    (∀ u m v : ℚ,
      tGen u v = tGen u m + tGen m v ∧
      ∀ n : ℕ, (tGen u v) ^ n =
        sumUpTo n (fun i => (binom n i : ℚ) * (tGen u m) ^ i * (tGen m v) ^ (n - i))) ∧
    -- (2) Coassociativity and counit laws on both generators
    (∀ u m₁ m₂ v : ℚ, u ≠ 0 → m₁ ≠ 0 → m₂ ≠ 0 →
      wGen u m₁ * (wGen m₁ m₂ * wGen m₂ v) = wGen u v ∧
      (wGen u m₁ * wGen m₁ m₂) * wGen m₂ v = wGen u v ∧
      wGen u u = 1) ∧
    (∀ u m₁ m₂ v : ℚ,
      tGen u m₁ + (tGen m₁ m₂ + tGen m₂ v) = tGen u v ∧
      (tGen u m₁ + tGen m₁ m₂) + tGen m₂ v = tGen u v ∧
      tGen u u = 0) ∧
    -- (3) Exact duality: convMul gives Adams law ψ^k ψ^ℓ = ψ^{kℓ}, convAdd gives additive law k + ℓ
    (∀ (N : ℕ) (c : ℕ → ℚ) (k ℓ : ℚ),
      convMul N (fun f => evalPoly N f k) (fun f => evalPoly N f ℓ) c = evalPoly N c (k * ℓ)) ∧
    (∀ (N : ℕ) (c : ℕ → ℚ) (k ℓ : ℚ),
      convAdd N (fun f => evalPoly N f k) (fun f => evalPoly N f ℓ) c = evalPoly N c (k + ℓ)) ∧
    -- Explicit separation on f(X) = X at k = 2, ℓ = 3
    (convMul 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) = 6 ∧
     convAdd 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) = 5 ∧
     convMul 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1) ≠
     convAdd 1 (fun f => evalPoly 1 f 2) (fun f => evalPoly 1 f 3) (basis 1)) ∧
    -- (4) p-local unit group closure and preservation of KU_0(KU) integrality under Δ_mul
    (∀ p : ℕ, IsEuclidPrime p →
      IsPLocalUnit p 1 ∧
      (∀ x y : ℚ, IsPLocalUnit p x → IsPLocalUnit p y → IsPLocalUnit p (x * y)) ∧
      (∀ x : ℚ, IsPLocalUnit p x → IsPLocalUnit p x⁻¹) ∧
      (∀ (N : ℕ) (c : ℕ → ℚ),
        (∀ x : ℚ, IsPLocalUnit p x → IsPLocal p (evalPoly N c x)) →
        ∀ x y : ℚ, IsPLocalUnit p x → IsPLocalUnit p y →
          IsPLocal p (evalPoly N c (x * y)))) := by
  sorry

end OMA.S_mo_489771
