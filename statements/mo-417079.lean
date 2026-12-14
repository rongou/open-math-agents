import Mathlib.Tactic.Ring

/-!
# Courant algebroids, Dorfman brackets, and the Roytenberg–Weinstein axioms (MathOverflow 417079)

We formalize the concrete standard Courant algebroid $E = T\mathbb{A}^1 \oplus T^*\mathbb{A}^1$
over the concrete differential $\mathbb{Q}$-algebra $A = \mathbb{Q}[[x]]$ (represented as
`ℕ → ℚ` with Cauchy product and formal derivative), together with the universal
Dorfman-to-Courant Jacobiator theorem on $\mathbb{Q}^n$:

1. **Dorfman–Courant dictionary**: The Dorfman product $\alpha \circ \beta = [\alpha, \beta] + \mathcal{D}\langle \alpha, \beta \rangle$
   and skew-symmetric Courant bracket $[\alpha, \beta] = \frac{1}{2}(\alpha \circ \beta - \beta \circ \alpha)$
   determine each other; $\mathcal{D}$ is uniquely determined by $\langle \mathcal{D}f, \alpha \rangle = \frac{1}{2}\rho(\alpha)(f)$.
2. **The three Dorfman axioms** (left Leibniz, symmetric part $2\mathcal{D}\langle\alpha,\beta\rangle$,
   and metric invariance $\rho(\alpha)\langle\beta_1,\beta_2\rangle = \langle\alpha\circ\beta_1,\beta_2\rangle + \langle\beta_1,\alpha\circ\beta_2\rangle$).
3. **All five Roytenberg–Weinstein Courant algebroid axioms** on $E = A \times A$:
   - (CA1) Exact Jacobiator $\sum_{\mathrm{cyc}} [[\alpha_1,\alpha_2],\alpha_3] = \mathcal{D}(T(\alpha_1,\alpha_2,\alpha_3))$,
   - (CA2) Anchor bracket homomorphism $\rho([\alpha_1,\alpha_2]) = [\rho(\alpha_1),\rho(\alpha_2)]$,
   - (CA3) Corrected Leibniz rule $[\alpha_1, f\alpha_2] = f[\alpha_1,\alpha_2] + \rho(\alpha_1)(f)\alpha_2 - \langle\alpha_1,\alpha_2\rangle\mathcal{D}(f)$,
   - (CA4) Isotropy $\langle\mathcal{D}f, \mathcal{D}g\rangle = 0$ together with $\rho(\mathcal{D}f) = 0$ and $\mathcal{D}f \circ \alpha = 0$,
   - (CA5) Metric invariance in Courant form (directly equivalent to Dorfman metric invariance).
4. **Nondegeneracy** of the symmetric pairing $\langle \cdot, \cdot \rangle$ on $E = A \times A$.
5. **Genuine non-Lie Jacobiator**: Explicit sections $\alpha_1 = \partial_x$, $\alpha_2 = x\partial_x$,
   $\alpha_3 = x\,dx$ have nonzero Jacobiator $\mathcal{D}(\frac{1}{4} x) = \frac{1}{4}\,dx \neq 0$.
6. **Universal $\frac{1}{3}$ Jacobiator theorem**: On $\mathbb{Q}^n$, any $\mathbb{Q}$-bilinear
   Dorfman product satisfying left Leibniz and $\alpha \circ \beta + \beta \circ \alpha = 2 S(\alpha, \beta)$
   has skew-symmetrization $[\alpha,\beta] = \frac{1}{2}(\alpha\circ\beta - \beta\circ\alpha)$
   obeying $\sum_{\mathrm{cyc}} [[\alpha,\beta],\gamma] = \frac{1}{3}\sum_{\mathrm{cyc}} S([\alpha,\beta],\gamma)$.
-/

namespace OMA.S_mo_417079

/-- Inclusive finite sum $\sum_{k=0}^n f(k)$ in $\mathbb{Q}$. -/
def sumUpTo : ℕ → (ℕ → ℚ) → ℚ
  | 0, f => f 0
  | n + 1, f => sumUpTo n f + f (n + 1)

/-- Zero series in $A = \mathbb{Q}[[x]]$. -/
def serZero : ℕ → ℚ := fun _ => 0

/-- Constant $1$ in $A = \mathbb{Q}[[x]]$. -/
def serOne : ℕ → ℚ := fun n => if n = 0 then 1 else 0

/-- Indeterminate $x$ in $A = \mathbb{Q}[[x]]$. -/
def serX : ℕ → ℚ := fun n => if n = 1 then 1 else 0

/-- Addition in $A = \mathbb{Q}[[x]]$. -/
def serAdd (f g : ℕ → ℚ) : ℕ → ℚ := fun n => f n + g n

/-- Negation in $A = \mathbb{Q}[[x]]$. -/
def serNeg (f : ℕ → ℚ) : ℕ → ℚ := fun n => -(f n)

/-- Subtraction in $A = \mathbb{Q}[[x]]$. -/
def serSub (f g : ℕ → ℚ) : ℕ → ℚ := fun n => f n - g n

/-- Rational scalar multiplication in $A = \mathbb{Q}[[x]]$. -/
def serSmul (c : ℚ) (f : ℕ → ℚ) : ℕ → ℚ := fun n => c * f n

/-- Cauchy product in $A = \mathbb{Q}[[x]]$. -/
def serMul (f g : ℕ → ℚ) : ℕ → ℚ :=
  fun n => sumUpTo n (fun k => f k * g (n - k))

/-- Formal derivative $\frac{d}{dx}$ on $A = \mathbb{Q}[[x]]$. -/
def serDeriv (f : ℕ → ℚ) : ℕ → ℚ :=
  fun n => ((n : ℚ) + 1) * f (n + 1)

/-- Addition of sections in $E = A \times A$ ($T\mathbb{A}^1 \oplus T^*\mathbb{A}^1$). -/
def secAdd (α β : (ℕ → ℚ) × (ℕ → ℚ)) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (serAdd α.1 β.1, serAdd α.2 β.2)

/-- Negation of sections in $E = A \times A$. -/
def secNeg (α : (ℕ → ℚ) × (ℕ → ℚ)) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (serNeg α.1, serNeg α.2)

/-- Subtraction of sections in $E = A \times A$. -/
def secSub (α β : (ℕ → ℚ) × (ℕ → ℚ)) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (serSub α.1 β.1, serSub α.2 β.2)

/-- Rational scalar multiplication on $E = A \times A$. -/
def secQSmul (c : ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (serSmul c α.1, serSmul c α.2)

/-- $A$-module scalar multiplication $f \cdot \alpha$ on $E = A \times A$. -/
def secASmul (f : ℕ → ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (serMul f α.1, serMul f α.2)

/-- Symmetric pairing $\langle (X,\xi), (Y,\eta) \rangle = \frac{1}{2}(X\eta + Y\xi)$ on $E$. -/
def pair (α β : (ℕ → ℚ) × (ℕ → ℚ)) : ℕ → ℚ :=
  serSmul (1 / 2) (serAdd (serMul α.1 β.2) (serMul β.1 α.2))

/-- Anchor map $\rho(X, \xi)(f) = X \cdot f'$ on $E$. -/
def anchor (α : (ℕ → ℚ) × (ℕ → ℚ)) (f : ℕ → ℚ) : ℕ → ℚ :=
  serMul α.1 (serDeriv f)

/-- Differential map $\mathcal{D}(f) = (0, f')$ from $A$ to $E$. -/
def diffD (f : ℕ → ℚ) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (serZero, serDeriv f)

/-- Standard Dorfman bracket $(X, \xi) \circ (Y, \eta) = (XY' - YX', (X\eta)')$ on $E$. -/
def dorfman (α β : (ℕ → ℚ) × (ℕ → ℚ)) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (serSub (serMul α.1 (serDeriv β.1)) (serMul β.1 (serDeriv α.1)),
   serDeriv (serMul α.1 β.2))

/-- Skew-symmetric Courant bracket $[\alpha, \beta] = \frac{1}{2}(\alpha \circ \beta - \beta \circ \alpha)$. -/
def courant (α β : (ℕ → ℚ) × (ℕ → ℚ)) : (ℕ → ℚ) × (ℕ → ℚ) :=
  secQSmul (1 / 2) (secSub (dorfman α β) (dorfman β α))

/-- Roytenberg–Weinstein Nijenhuis function $T(\alpha_1, \alpha_2, \alpha_3) = \frac{1}{3}\sum_{\mathrm{cyc}} \langle [\alpha_1,\alpha_2], \alpha_3 \rangle$. -/
def nijenhuisT (α₁ α₂ α₃ : (ℕ → ℚ) × (ℕ → ℚ)) : ℕ → ℚ :=
  serSmul (1 / 3) (serAdd (serAdd (pair (courant α₁ α₂) α₃) (pair (courant α₂ α₃) α₁))
                          (pair (courant α₃ α₁) α₂))

/-- Pointwise addition on $\mathbb{Q}^n$. -/
def vecAdd {n : ℕ} (u v : Fin n → ℚ) : Fin n → ℚ := fun i => u i + v i

/-- Pointwise subtraction on $\mathbb{Q}^n$. -/
def vecSub {n : ℕ} (u v : Fin n → ℚ) : Fin n → ℚ := fun i => u i - v i

/-- Scalar multiplication on $\mathbb{Q}^n$. -/
def vecSmul {n : ℕ} (c : ℚ) (u : Fin n → ℚ) : Fin n → ℚ := fun i => c * u i

theorem main :
    -- (1) Dorfman–Courant dictionary and determination of 𝒟 by ⟨·,·⟩ and ρ
    (∀ α β : (ℕ → ℚ) × (ℕ → ℚ),
      dorfman α β = secAdd (courant α β) (diffD (pair α β)) ∧
      courant α β = secNeg (courant β α) ∧
      secAdd (dorfman α β) (dorfman β α) = secQSmul 2 (diffD (pair α β))) ∧
    (∀ (f : ℕ → ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)),
      pair (diffD f) α = serSmul (1 / 2) (anchor α f)) ∧
    -- (2) The three Dorfman axioms (D1 left Leibniz, D3 metric invariance; D2 is in part 1)
    (∀ α β γ : (ℕ → ℚ) × (ℕ → ℚ),
      dorfman α (dorfman β γ) = secAdd (dorfman (dorfman α β) γ) (dorfman β (dorfman α γ))) ∧
    (∀ α β₁ β₂ : (ℕ → ℚ) × (ℕ → ℚ),
      anchor α (pair β₁ β₂) = serAdd (pair (dorfman α β₁) β₂) (pair β₁ (dorfman α β₂))) ∧
    -- (3) All five Roytenberg–Weinstein Courant algebroid axioms on E = T𝔸¹ ⊕ T*𝔸¹
    -- (CA1) Exact Jacobiator = 𝒟(T(α₁, α₂, α₃))
    (∀ α₁ α₂ α₃ : (ℕ → ℚ) × (ℕ → ℚ),
      secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
             (courant (courant α₃ α₁) α₂) =
        diffD (nijenhuisT α₁ α₂ α₃)) ∧
    -- (CA2) Anchor preserves brackets
    (∀ (α₁ α₂ : (ℕ → ℚ) × (ℕ → ℚ)) (f : ℕ → ℚ),
      anchor (courant α₁ α₂) f = serSub (anchor α₁ (anchor α₂ f)) (anchor α₂ (anchor α₁ f))) ∧
    -- (CA3) Corrected Leibniz rule
    (∀ (α₁ α₂ : (ℕ → ℚ) × (ℕ → ℚ)) (f : ℕ → ℚ),
      courant α₁ (secASmul f α₂) =
        secSub (secAdd (secASmul f (courant α₁ α₂)) (secASmul (anchor α₁ f) α₂))
               (secASmul (pair α₁ α₂) (diffD f))) ∧
    -- (CA4) Isotropy ⟨𝒟f, 𝒟g⟩ = 0, ρ(𝒟f) = 0, and 𝒟f ∘ α = 0
    (∀ (f g : ℕ → ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)),
      pair (diffD f) (diffD g) = serZero ∧
      anchor (diffD f) g = serZero ∧
      dorfman (diffD f) α = (serZero, serZero)) ∧
    -- (CA5) Metric invariance in Courant form
    (∀ α β₁ β₂ : (ℕ → ℚ) × (ℕ → ℚ),
      anchor α (pair β₁ β₂) =
        serAdd (pair (secAdd (courant α β₁) (diffD (pair α β₁))) β₂)
               (pair β₁ (secAdd (courant α β₂) (diffD (pair α β₂))))) ∧
    -- (4) Nondegeneracy of the symmetric pairing
    (∀ α : (ℕ → ℚ) × (ℕ → ℚ),
      (∀ β : (ℕ → ℚ) × (ℕ → ℚ), pair α β = serZero) → α = (serZero, serZero)) ∧
    -- (5) Genuine non-Lie Jacobiator on explicit sections ∂_x, x∂_x, x dx
    (let α₁ : (ℕ → ℚ) × (ℕ → ℚ) := (serOne, serZero)
     let α₂ : (ℕ → ℚ) × (ℕ → ℚ) := (serX, serZero)
     let α₃ : (ℕ → ℚ) × (ℕ → ℚ) := (serZero, serX)
     nijenhuisT α₁ α₂ α₃ = serSmul (1 / 4) serX ∧
     (secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
             (courant (courant α₃ α₁) α₂)).2 0 = 1 / 4 ∧
     secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
            (courant (courant α₃ α₁) α₂) ≠ (serZero, serZero)) ∧
    -- (6) Universal 1/3 Jacobiator theorem from Dorfman axioms on ℚⁿ
    (∀ (n : ℕ) (dorf symm : (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → ℚ)),
      (∀ u v w, dorf u (vecAdd v w) = vecAdd (dorf u v) (dorf u w)) →
      (∀ u v w, dorf (vecAdd u v) w = vecAdd (dorf u w) (dorf v w)) →
      (∀ c u v, dorf u (vecSmul c v) = vecSmul c (dorf u v)) →
      (∀ c u v, dorf (vecSmul c u) v = vecSmul c (dorf u v)) →
      (∀ u v w, dorf u (dorf v w) = vecAdd (dorf (dorf u v) w) (dorf v (dorf u w))) →
      (∀ u v, vecAdd (dorf u v) (dorf v u) = vecSmul 2 (symm u v)) →
      (∀ u v w, dorf (symm u v) w = fun _ => 0) →
      let br : (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) :=
        fun u v => vecSmul (1 / 2) (vecSub (dorf u v) (dorf v u))
      ∀ u v w : Fin n → ℚ,
        vecAdd (vecAdd (br (br u v) w) (br (br v w) u)) (br (br w u) v) =
          vecSmul (1 / 3) (vecAdd (vecAdd (symm (br u v) w) (symm (br v w) u)) (symm (br w u) v))) := by
  sorry

end OMA.S_mo_417079
