import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Basic

/-!
# Problem `mo-366817`: Convergence of iteration of a convex program

Source: https://mathoverflow.net/questions/366817/convergence-of-iteration-of-a-convex-program

Let `V, E ∈ ℝ_+^{n × m}` satisfy `V 1_m = 1_n` (row-stochastic) and `Eᵀ 1_n = 1_m`
(column-stochastic). For `q ∈ ℝ_{>0}^m`, define the convex objective
`Φ(V, E, q, p) = ∑_{j=1}^m p_j - ∑_{i=1}^n (E q)_i log (min_{j : V_{ij} > 0} (p_j / V_{ij}))`,
and let `f(q) = argmin_{p > 0} Φ(V, E, q, p)`. Consider the iteration `p(0) = (1/m, ..., 1/m)`,
`p(t + 1) = f(p(t))`.

MathOverflow #366817 asks for conditions on `(V, E)` guaranteeing convergence of `p(t)`, noting
that random `(V, E)` always seem to converge while the hand-crafted pair `V = I₂`,
`E = !![0, 1; 1, 0]` fails to converge.

We give a complete theoretical answer in four parts:
1. **Simplex invariance & positive homogeneity**: Every positive minimizer `p` of `Φ(V, E, q, ·)`
   preserves the `ℓ¹`-sum (`∑_j p_j = ∑_j q_j`), and `λ p` minimizes `Φ(V, E, λ q, ·)` for all `λ > 0`.
2. **Submodularity & order preservation**: Whenever `0 ≤ (E q)_i ≤ (E q')_i` for all `i` (in
   particular whenever `0 ≤ q ≤ q'`), for any `p, p' > 0`,
   `Φ(V, E, q, p ∧ p') + Φ(V, E, q', p ∨ p') ≤ Φ(V, E, q, p) + Φ(V, E, q', p')`.
   Hence whenever `f(q)` is the unique positive minimizer of `Φ(V, E, q, ·)`, `f` is
   order-preserving (`E q ≤ E q' → f(q) ≤ f(q')`) and positively homogeneous of degree 1.
3. **Sufficient condition for global geometric convergence (`E_{ij} ≥ ε > 0`)**:
   Whenever `E` is strictly positive (`∀ i j, ε ≤ E i j` for some `ε > 0`, which holds with
   probability 1 for random `E`), `f` is a strict contraction in the simplex oscillation
   `ω(q, q') = (max_j (q_j / q'_j)) / (min_j (q_j / q'_j)) - 1` with contraction factor `1 - ε < 1`:
     `ω(f(q), f(q')) ≤ (1 - ε) ω(q, q')`.
   Consequently, for any positive initial point `p₀` on the simplex (in particular `p₀ = (1/m, ..., 1/m)`),
   the iterates `p(t) = f^[t](p₀)` converge geometrically to a limit `p*` at rate `(1 - ε)^t`:
     `∀ t j, |f^[t](p₀) j - p* j| ≤ ((1 - ε)^t / ε) * ω(f(p₀), p₀)`.
4. **Exact analysis of the OP's `2 × 2` counterexample**:
   For `V = I₂` and `E = !![0, 1; 1, 0]`, the unique positive minimizer is `f(q₀, q₁) = (q₁, q₀)`,
   which swaps coordinates and yields non-convergent period-2 orbits whenever `q₀ ≠ q₁`.
-/

open Filter Topology

namespace OMA.S_mo_366817

/-- The minimum ratio `min_{j : V i j > 0} (p j / V i j)` for row `i`. -/
noncomputable def minRatio {n m : ℕ} (V : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin n) : ℝ :=
  sInf ((fun j => p j / V i j) '' {j : Fin m | 0 < V i j})

/-- The convex program objective `∑_j p_j - ∑_i (E q)_i log(min_{j : V_{ij} > 0} (p_j / V_{ij}))`. -/
noncomputable def obj {n m : ℕ} (V E : Fin n → Fin m → ℝ) (q p : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, p j) -
    ∑ i : Fin n, (∑ j : Fin m, E i j * q j) * Real.log (minRatio V p i)

/-- `p` is the unique positive minimizer of `obj V E q` on `ℝ_{>0}^m`. -/
def IsUniquePosMinimizer {n m : ℕ} (V E : Fin n → Fin m → ℝ) (q p : Fin m → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧
  (∀ p' : Fin m → ℝ, (∀ j, 0 < p' j) → obj V E q p ≤ obj V E q p') ∧
  (∀ p' : Fin m → ℝ, (∀ j, 0 < p' j) → obj V E q p' ≤ obj V E q p → p' = p)

/-- Simplex oscillation `ω(q, q') = (max_j (q_j / q'_j)) / (min_j (q_j / q'_j)) - 1` for `m ≥ 1`. -/
noncomputable def simplexOsc {m : ℕ} (hm : 0 < m) (q q' : Fin m → ℝ) : ℝ :=
  let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  (Finset.univ.sup' hne (fun j => q j / q' j)) /
    (Finset.univ.inf' hne (fun j => q j / q' j)) - 1

/-- Main theorem answering `mo-366817`:
1. Simplex invariance, positive homogeneity, submodularity, and monotonicity of `f`.
2. Global geometric convergence at rate `(1 - ε)^t` for any strictly positive `E` (`E i j ≥ ε > 0`).
3. Explicit formula `f(q₀, q₁) = (q₁, q₀)` and non-convergent 2-cycles for the OP's `2 × 2` example. -/
theorem main :
    (∀ {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (V E : Fin n → Fin m → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ)),
      (∀ i j, 0 ≤ V i j) →
      (∀ i, ∑ j : Fin m, V i j = 1) →
      (∀ i j, 0 ≤ E i j) →
      (∀ j, ∑ i : Fin n, E i j = 1) →
      (∀ q : Fin m → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V E q (f q)) →
      -- (1) Simplex invariance & positive homogeneity
      (∀ q : Fin m → ℝ, (∀ j, 0 < q j) → ∑ j : Fin m, f q j = ∑ j : Fin m, q j) ∧
      (∀ (q : Fin m → ℝ) (c : ℝ), (∀ j, 0 < q j) → 0 < c →
        f (fun j => c * q j) = fun j => c * f q j) ∧
      -- (2) Submodularity & monotonicity
      (∀ q q' p p' : Fin m → ℝ,
        (∀ j, 0 ≤ q' j) → (∀ j, q j ≤ q' j) → (∀ j, 0 < p j) → (∀ j, 0 < p' j) →
        obj V E q (fun j => min (p j) (p' j)) + obj V E q' (fun j => max (p j) (p' j)) ≤
          obj V E q p + obj V E q' p') ∧
      (∀ q q' : Fin m → ℝ, (∀ j, 0 < q j) → (∀ j, q j ≤ q' j) → ∀ j, f q j ≤ f q' j) ∧
      -- (3) Strict contraction & global geometric convergence when `E i j ≥ ε > 0`
      (∀ ε : ℝ, 0 < ε → (∀ i j, ε ≤ E i j) →
        ε ≤ 1 ∧
        (∀ q q' : Fin m → ℝ,
          (∀ j, 0 < q j) → (∀ j, 0 < q' j) →
          ∑ j : Fin m, q j = 1 → ∑ j : Fin m, q' j = 1 →
          simplexOsc hm (f q) (f q') ≤ (1 - ε) * simplexOsc hm q q') ∧
        (∀ p0 : Fin m → ℝ, (∀ j, 0 < p0 j) → ∑ j : Fin m, p0 j = 1 →
          ∃ pStar : Fin m → ℝ,
            Tendsto (fun t => f^[t] p0) atTop (𝓝 pStar) ∧
            ∀ (t : ℕ) (j : Fin m),
              |f^[t] p0 j - pStar j| ≤ ((1 - ε) ^ t / ε) * simplexOsc hm (f p0) p0))) ∧
    -- (4) OP's 2×2 counterexample: `V = I₂`, `E = !![0, 1; 1, 0]`
    (let V2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
     let E2 : Fin 2 → Fin 2 → ℝ := fun i j => if i ≠ j then 1 else 0
     let swap2 : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q i => q (1 - i)
     (∀ i j, 0 ≤ V2 i j) ∧ (∀ i, ∑ j : Fin 2, V2 i j = 1) ∧
     (∀ i j, 0 ≤ E2 i j) ∧ (∀ j, ∑ i : Fin 2, E2 i j = 1) ∧
     (∀ q : Fin 2 → ℝ, (∀ j, 0 < q j) → IsUniquePosMinimizer V2 E2 q (swap2 q)) ∧
     (∀ q : Fin 2 → ℝ, q 0 ≠ q 1 → ¬ ∃ L : Fin 2 → ℝ, Tendsto (fun t => swap2^[t] q) atTop (𝓝 L))) := by
  sorry

end OMA.S_mo_366817
