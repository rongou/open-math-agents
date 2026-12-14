import Mathlib.Init

/-!
# Interpreting the Higher-Order Hodge-Laplace Operator (MO 420705)

On a Riemannian manifold or discrete simplicial cochain complex
$$\Omega^0 \xrightarrow{d^0} \Omega^1 \xrightarrow{d^1} \Omega^2 \xrightarrow{d^2} \cdots$$
equipped with inner products and adjoints $(d^k)^\dagger$, the $n$-th Hodge-Laplace operator is
$$\Delta_n = (d^n)^\dagger d^n + d^{n-1} (d^{n-1})^\dagger.$$
While $\Delta_0 = (d^0)^\dagger d^0$ measures the local average difference between a function's
value at a vertex and its values at neighbouring vertices, for $n \ge 1$ the Hodge-Laplacian
splits into two local comparison operators:
- the **upper Laplacian** $L_n^{\mathrm{up}} = (d^n)^\dagger d^n$, which on $1$-forms compares
  the value $\alpha(e)$ on an edge $e = (u, v)$ against the integral $\alpha(u, w) + \alpha(w, v)$
  along adjacent two-edge detours bounding a $2$-simplex $(u, v, w)$;
- the **lower Laplacian** $L_n^{\mathrm{down}} = d^{n-1} (d^{n-1})^\dagger$, which on $1$-forms
  compares the net outgoing/incoming flux (divergence) at the two endpoints of $e$.

This formalization establishes both the general $n$-form theory and the explicit $n = 0, 1$
local-difference realizations on the filled triangle $K_3$ vs. hollow cycle $C_3$:

1. **General $n$-form Hodge-Laplace identities**: In any `IntInnerComplex` (positive-definite
   integer inner-product cochain complex with $d^{k+1} \circ d^k = 0$), $\Delta_n$ is
   self-adjoint, satisfies the nonnegative energy identity
   $\langle x, \Delta_n x \rangle = \|d^n x\|^2 + \|(d^{n-1})^\dagger x\|^2 \ge 0$,
   characterizes harmonic $n$-forms by $\Delta_n x = 0 \iff d^n x = 0 \land (d^{n-1})^\dagger x = 0$,
   satisfies pairwise orthogonality among exact, coexact, and harmonic $n$-forms, and commutes
   with both $d^n$ and $(d^{n-1})^\dagger$.
2. **Explicit $n = 0$ and $n = 1$ local-difference formulas on the triangle $K_3$**:
   - $d^1 \circ d^0 = 0$ and the discrete adjoint relations hold exactly;
   - $(\Delta_0 f)(u) = \sum_{v \neq u} (f(u) - f(v))$ (sum of differences with neighbours);
   - $(L_1^{\mathrm{up}} \alpha)(e) = \alpha(e) - \text{(adjacent two-step detour sum)}$ and
     $(L_1^{\mathrm{down}} \alpha)(u, v) = (\mathrm{div}\,\alpha)(v) - (\mathrm{div}\,\alpha)(u)$;
   - On the filled triangle $K_3$, $\Delta_1 \alpha = 3 \alpha$ so $\ker(\Delta_1) = \{0\}$
     ($H^1(K_3) = 0$), whereas on the hollow $3$-cycle $C_3$ (where $L_1^{\mathrm{up}} = 0$),
     the constant circulation $\alpha = (1, 1, 1)$ is a nonzero harmonic $1$-form in
     $\ker(\Delta_1^{\mathrm{hollow}})$ ($H^1(C_3) \neq 0$).
-/

namespace OMA.S_mo_420705

/-- An integer inner-product space (abelian group with a symmetric, bilinear, positive-definite
`Int`-valued inner product). -/
structure IntInnerSpace where
  Vec : Type
  zero : Vec
  add : Vec → Vec → Vec
  neg : Vec → Vec
  inner : Vec → Vec → Int
  add_assoc : ∀ u v w : Vec, add (add u v) w = add u (add v w)
  zero_add : ∀ u : Vec, add zero u = u
  add_zero : ∀ u : Vec, add u zero = u
  add_comm : ∀ u v : Vec, add u v = add v u
  add_left_neg : ∀ u : Vec, add (neg u) u = zero
  inner_symm : ∀ u v : Vec, inner u v = inner v u
  inner_add_left : ∀ u v w : Vec, inner (add u v) w = inner u w + inner v w
  inner_nonneg : ∀ u : Vec, 0 ≤ inner u u
  inner_eq_zero_iff : ∀ u : Vec, inner u u = 0 ↔ u = zero

/-- A cochain complex of integer inner-product spaces with exterior derivative `d k` and
formal adjoint `dAdj k` satisfying `d (k+1) ∘ d k = 0` and `⟨d k x, y⟩ = ⟨x, dAdj k y⟩`. -/
structure IntInnerComplex where
  Omega : Nat → IntInnerSpace
  d : ∀ k : Nat, (Omega k).Vec → (Omega (k + 1)).Vec
  dAdj : ∀ k : Nat, (Omega (k + 1)).Vec → (Omega k).Vec
  d_add : ∀ (k : Nat) (x y : (Omega k).Vec),
    d k ((Omega k).add x y) = (Omega (k + 1)).add (d k x) (d k y)
  dAdj_add : ∀ (k : Nat) (x y : (Omega (k + 1)).Vec),
    dAdj k ((Omega (k + 1)).add x y) = (Omega k).add (dAdj k x) (dAdj k y)
  d_comp_d : ∀ (k : Nat) (x : (Omega k).Vec), d (k + 1) (d k x) = (Omega (k + 2)).zero
  adj : ∀ (k : Nat) (x : (Omega k).Vec) (y : (Omega (k + 1)).Vec),
    (Omega (k + 1)).inner (d k x) y = (Omega k).inner x (dAdj k y)

/-- The `n`-th Hodge-Laplace operator `Δ_n = d_n† d_n + d_{n-1} d_{n-1}†` (with `Δ_0 = d_0† d_0`). -/
def hodgeLap (C : IntInnerComplex) : (n : Nat) → (C.Omega n).Vec → (C.Omega n).Vec
  | 0, x => C.dAdj 0 (C.d 0 x)
  | n + 1, x => (C.Omega (n + 1)).add (C.dAdj (n + 1) (C.d (n + 1) x)) (C.d n (C.dAdj n x))

/-- Explicit `0`-forms (vertex functions), `1`-forms (oriented edge flows), and `2`-forms
(oriented face densities) on the triangle `K_3` with vertices `0, 1, 2` and oriented edges
`e₀ = (0, 1)`, `e₁ = (1, 2)`, `e₂ = (2, 0)`. -/
def triD0 (f : Fin 3 → Int) : Fin 3 → Int :=
  fun e =>
    match e.val with
    | 0 => f 1 - f 0
    | 1 => f 2 - f 1
    | _ => f 0 - f 2

/-- Discrete exterior derivative `d^1 : Ω^1(K_3) → Ω^2(K_3)` computing circulation around the face. -/
def triD1 (α : Fin 3 → Int) : Int :=
  α 0 + α 1 + α 2

/-- Adjoint `d_0† : Ω^1(K_3) → Ω^0(K_3)` (negative discrete divergence at each vertex). -/
def triD0Adj (α : Fin 3 → Int) : Fin 3 → Int :=
  fun v =>
    match v.val with
    | 0 => α 2 - α 0
    | 1 => α 0 - α 1
    | _ => α 1 - α 2

/-- Adjoint `d_1† : Ω^2(K_3) → Ω^1(K_3)`. -/
def triD1Adj (c : Int) : Fin 3 → Int :=
  fun _ => c

/-- `0`-form Hodge-Laplacian `Δ_0 = d_0† d_0` on `K_3`. -/
def triLap0 (f : Fin 3 → Int) : Fin 3 → Int :=
  triD0Adj (triD0 f)

/-- Upper `1`-form Laplacian `L_1^{up} = d_1† d_1` on `K_3`. -/
def triLap1Up (α : Fin 3 → Int) : Fin 3 → Int :=
  triD1Adj (triD1 α)

/-- Lower `1`-form Laplacian `L_1^{down} = d_0 d_0†` on `K_3` (equals `Δ_1` on the hollow cycle `C_3`). -/
def triLap1Down (α : Fin 3 → Int) : Fin 3 → Int :=
  triD0 (triD0Adj α)

/-- Full `1`-form Hodge-Laplacian `Δ_1 = L_1^{up} + L_1^{down}` on the filled triangle `K_3`. -/
def triLap1 (α : Fin 3 → Int) : Fin 3 → Int :=
  fun e => triLap1Up α e + triLap1Down α e

/-- Standard Euclidean inner product on `Fin 3 → Int`. -/
def vec3Inner (u v : Fin 3 → Int) : Int :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/--
Main theorem for MO 420705 (*Interpreting the Higher-order Hodge-Laplace Operator*):

1. **General `n`-form Hodge-Laplace theory**: For every `IntInnerComplex C` and degree `n`:
   - `hodgeLap C n` is self-adjoint;
   - For `n = 0`, `⟨x, Δ_0 x⟩ = ‖d_0 x‖² ≥ 0` and `Δ_0 x = 0 ↔ d_0 x = 0`;
   - For `n + 1`, `⟨x, Δ_{n+1} x⟩ = ‖d_{n+1} x‖² + ‖d_n† x‖² ≥ 0` and
     `Δ_{n+1} x = 0 ↔ d_{n+1} x = 0 ∧ d_n† x = 0`;
   - Exact forms `im(d_n)`, coexact forms `im(d_{n+1}†)`, and harmonic forms `ker(Δ_{n+1})`
     are pairwise orthogonal;
   - `d_n ∘ Δ_n = Δ_{n+1} ∘ d_n` and `d_n† ∘ Δ_{n+1} = Δ_n ∘ d_n†`.
2. **Explicit `n = 0, 1` local-difference formulas on `K_3` and `C_3`**:
   - Complex and adjoint identities: `triD1 (triD0 f) = 0`,
     `vec3Inner (triD0 f) α = vec3Inner f (triD0Adj α)`, and
     `triD1 α * c = vec3Inner α (triD1Adj c)`;
   - `0`-form local neighbour-difference formula:
     `triLap0 f 0 = (f 0 - f 1) + (f 0 - f 2)`, `triLap0 f 1 = (f 1 - f 0) + (f 1 - f 2)`,
     `triLap0 f 2 = (f 2 - f 0) + (f 2 - f 1)`;
   - `1`-form upper detour-difference formula:
     `triLap1Up α 0 = α 0 - (-α 2 - α 1)` (and cyclically for edges `1, 2`), and
     `1`-form lower endpoint-divergence-difference formula:
     `triLap1Down α 0 = triD0Adj α 1 - triD0Adj α 0` (and cyclically);
   - Topological separation: on filled `K_3`, `triLap1 α e = 3 * α e` so
     `triLap1 α = (fun _ => 0) ↔ α = (fun _ => 0)`, whereas on hollow `C_3` there exists
     a nonzero harmonic `1`-form `α ≠ (fun _ => 0)` with `triLap1Down α = (fun _ => 0)`.
-/
theorem main :
    (∀ (C : IntInnerComplex) (n : Nat),
      (∀ x y : (C.Omega n).Vec,
        (C.Omega n).inner (hodgeLap C n x) y = (C.Omega n).inner x (hodgeLap C n y)) ∧
      (∀ x : (C.Omega 0).Vec,
        (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) ∧
        0 ≤ (C.Omega 0).inner x (hodgeLap C 0 x) ∧
        (hodgeLap C 0 x = (C.Omega 0).zero ↔ C.d 0 x = (C.Omega 1).zero)) ∧
      (∀ x : (C.Omega (n + 1)).Vec,
        (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
          (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
          (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) ∧
        0 ≤ (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) ∧
        (hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
          C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero)) ∧
      (∀ (a : (C.Omega n).Vec) (b : (C.Omega (n + 2)).Vec) (h : (C.Omega (n + 1)).Vec),
        hodgeLap C (n + 1) h = (C.Omega (n + 1)).zero →
        (C.Omega (n + 1)).inner (C.d n a) (C.dAdj (n + 1) b) = 0 ∧
        (C.Omega (n + 1)).inner (C.d n a) h = 0 ∧
        (C.Omega (n + 1)).inner (C.dAdj (n + 1) b) h = 0) ∧
      (∀ x : (C.Omega n).Vec, C.d n (hodgeLap C n x) = hodgeLap C (n + 1) (C.d n x)) ∧
      (∀ y : (C.Omega (n + 1)).Vec,
        C.dAdj n (hodgeLap C (n + 1) y) = hodgeLap C n (C.dAdj n y))) ∧
    ((∀ f : Fin 3 → Int, triD1 (triD0 f) = 0) ∧
      (∀ (f α : Fin 3 → Int), vec3Inner (triD0 f) α = vec3Inner f (triD0Adj α)) ∧
      (∀ (α : Fin 3 → Int) (c : Int), triD1 α * c = vec3Inner α (triD1Adj c)) ∧
      (∀ f : Fin 3 → Int,
        triLap0 f 0 = (f 0 - f 1) + (f 0 - f 2) ∧
        triLap0 f 1 = (f 1 - f 0) + (f 1 - f 2) ∧
        triLap0 f 2 = (f 2 - f 0) + (f 2 - f 1)) ∧
      (∀ α : Fin 3 → Int,
        triLap1Up α 0 = α 0 - (-α 2 - α 1) ∧
        triLap1Up α 1 = α 1 - (-α 0 - α 2) ∧
        triLap1Up α 2 = α 2 - (-α 1 - α 0) ∧
        triLap1Down α 0 = triD0Adj α 1 - triD0Adj α 0 ∧
        triLap1Down α 1 = triD0Adj α 2 - triD0Adj α 1 ∧
        triLap1Down α 2 = triD0Adj α 0 - triD0Adj α 2) ∧
      (∀ (α : Fin 3 → Int) (e : Fin 3), triLap1 α e = 3 * α e) ∧
      (∀ α : Fin 3 → Int, triLap1 α = (fun _ => 0) ↔ α = (fun _ => 0)) ∧
      (∃ α : Fin 3 → Int, α ≠ (fun _ => 0) ∧ triLap1Down α = (fun _ => 0))) := by
  sorry

end OMA.S_mo_420705
