import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# V-Filtration of D-Modules Associated to a Monomial (MO 11662)

Formalizes Saito's computation (Mixed Hodge Modules, Theorem 3.4, p. 280) of the
Kashiwara-Malgrange `V`-filtration of the graph embedding `\tilde{M} = (i_g)_* M = M[∂_t]`
of a right `D_X`-module `M` along a monomial `g = x_1^{m_1} ⋯ x_n^{m_n}`, resolving the
nilpotency of `s - α` on `Gr^V_α \tilde{M}`:

1. **Monomial Weyl algebra identities**: On any right `D_X`-module `M`, the monomial
   operator `g = x^m` satisfies `x_i (∂_i g) = m_i g` and the Euler weight-shift relation
   `(u g) (x_i ∂_i) = (u (x_i ∂_i)) g - m_i (u g)`.
2. **Saito's fundamental identity**: On `\tilde{M} = M[∂_t]` with `s = t ∂_t` and
   `N_i(u) = u (x_i ∂_i - ν_i)`,
   `(u ⊗ ∂_t^j) (x_i ∂_i) = (N_i u + ν_i u) ⊗ ∂_t^j - m_i ((u ⊗ ∂_t^j)(s - j))`,
   which simplifies to `(N_i u) ⊗ ∂_t^j - m_i ((u ⊗ ∂_t^j)(s - α))` whenever `ν_i = m_i (α - j)`.
3. **V-filtration stability and strict drop**: The defining inequalities `ν_i ≤ m_i (α - j)`
   are preserved by `s = t ∂_t`, shifted by `-1` under `t`, shifted by `+1` under `∂_t`,
   and strictly lowered on the active boundary set `I = {i | ν_i = m_i (α - j), m_i > 0}`
   upon multiplying by `∏_{i ∈ I} x_i`.
4. **Nilpotency of `s - α` on `Gr^V_α \tilde{M}`**: For any commuting `K`-linear operators
   `S` and `N_i` (`i ∈ I`) on a vector space `W` with nonzero `m_i ∈ K`, if `N_i^{p_i}(v) = 0`
   for all `i ∈ I` and `(∏_{i ∈ I} (N_i - m_i S))(v) = 0`, then `S^{∑_{i ∈ I} p_i}(v) = 0`.
-/

namespace OMA.S_mo_11662

open scoped BigOperators

/-- A right module structure over the `n`-variable Weyl algebra `D_X` on an abelian group `V`
over a field `K`. `actX i u` denotes `u · x_i` and `actD i u` denotes `u · ∂_i`. -/
structure RightWeylModule (K : Type) [Field K] (n : ℕ) (V : Type) [AddCommGroup V] where
  smul : K → V → V
  smul_add : ∀ (c : K) (u v : V), smul c (u + v) = smul c u + smul c v
  add_smul : ∀ (c d : K) (u : V), smul (c + d) u = smul c u + smul d u
  mul_smul : ∀ (c d : K) (u : V), smul (c * d) u = smul c (smul d u)
  one_smul : ∀ u : V, smul 1 u = u
  actX : Fin n → V → V
  actD : Fin n → V → V
  actX_add : ∀ i u v, actX i (u + v) = actX i u + actX i v
  actX_smul : ∀ i c u, actX i (smul c u) = smul c (actX i u)
  actD_add : ∀ i u v, actD i (u + v) = actD i u + actD i v
  actD_smul : ∀ i c u, actD i (smul c u) = smul c (actD i u)
  actX_comm : ∀ i j u, actX j (actX i u) = actX i (actX j u)
  actD_comm : ∀ i j u, actD j (actD i u) = actD i (actD j u)
  /-- Right-module Weyl commutation: `(u ∂_j) x_i - (u x_i) ∂_j = δ_{ij} u`. -/
  weyl_comm : ∀ i j u, actX i (actD j u) - actD j (actX i u) = if i = j then u else 0

/-- Apply `x_i` repeatedly `k` times on the right. -/
def actXPow {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (i : Fin n) : ℕ → V → V
  | 0, u => u
  | k + 1, u => M.actX i (actXPow M i k u)

/-- Right action of the monomial `g = ∏_{i < k} x_i^{m_i}` by folding over `Fin n`. -/
def actMonomialAux {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) : (k : ℕ) → k ≤ n → V → V
  | 0, _, u => u
  | k + 1, hk, u =>
    actXPow M ⟨k, hk⟩ (m ⟨k, hk⟩) (actMonomialAux M m k (Nat.le_of_succ_le hk) u)

/-- Right action of the monomial `g = x_1^{m_1} ⋯ x_n^{m_n}` on `V`. -/
def actMonomial {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) (u : V) : V :=
  actMonomialAux M m n (le_refl n) u

/-- Right action of the partial derivative `∂_i g = m_i · x^{m - e_i}` on `V`. -/
def actDerivMonomial {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) (u : V) : V :=
  if m i = 0 then 0
  else M.smul (m i : K) (actMonomial M (fun j => if j = i then m i - 1 else m j) u)

/-- Pure tensor `u ⊗ ∂_t^j` in the graph embedding `\tilde{M} = (i_g)_* M = M[∂_t]`,
represented as a coefficient sequence `ℕ → V`. -/
def graphSingle {V : Type} [AddCommGroup V] (u : V) (j : ℕ) : ℕ → V :=
  fun r => if r = j then u else 0

/-- Scalar multiplication on `\tilde{M} = M[∂_t]`. -/
def graphSmul {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (c : K) (f : ℕ → V) : ℕ → V :=
  fun r => M.smul c (f r)

/-- Right action of `x_i` on `\tilde{M}`: `(u ⊗ ∂_t^j) x_i = (u x_i) ⊗ ∂_t^j`. -/
def graphActX {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (i : Fin n) (f : ℕ → V) : ℕ → V :=
  fun r => M.actX i (f r)

/-- Right action of `∂_i` on `\tilde{M}`:
`(u ⊗ ∂_t^j) ∂_i = (u ∂_i) ⊗ ∂_t^j - (u (∂_i g)) ⊗ ∂_t^{j+1}`. -/
def graphActD {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) (f : ℕ → V) : ℕ → V :=
  fun r =>
    match r with
    | 0 => M.actD i (f 0)
    | r' + 1 => M.actD i (f (r' + 1)) - actDerivMonomial M m i (f r')

/-- Right action of `t` on `\tilde{M}`:
`(u ⊗ ∂_t^j) t = (u g) ⊗ ∂_t^j + j u ⊗ ∂_t^{j-1}`. -/
def graphActT {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) (f : ℕ → V) : ℕ → V :=
  fun r => actMonomial M m (f r) + M.smul ((r + 1 : ℕ) : K) (f (r + 1))

/-- Right action of `∂_t` on `\tilde{M}`: `(u ⊗ ∂_t^j) ∂_t = u ⊗ ∂_t^{j+1}`. -/
def graphActDt {V : Type} [AddCommGroup V] (f : ℕ → V) : ℕ → V :=
  fun r =>
    match r with
    | 0 => 0
    | r' + 1 => f r'

/-- Right action of the Euler operator `s = t ∂_t` on `\tilde{M}`. -/
def graphActS {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) (f : ℕ → V) : ℕ → V :=
  graphActDt (graphActT M m f)

/-- Iterated composition `T^p` of an endomorphism `T : W → W`. -/
def iterEnd {W : Type*} (T : W → W) : ℕ → W → W
  | 0, v => v
  | p + 1, v => T (iterEnd T p v)

/-- Finite product of commuting endomorphisms `∏_{i ∈ I} F i` applied to `v`,
defined by folding over `Fin n` with filter `i ∈ I`. -/
def applyProdAux {W : Type*} {n : ℕ} (I : Finset (Fin n)) (F : Fin n → W → W) :
    (k : ℕ) → k ≤ n → W → W
  | 0, _, v => v
  | k + 1, hk, v =>
    let prev := applyProdAux I F k (Nat.le_of_succ_le hk) v
    if (⟨k, hk⟩ : Fin n) ∈ I then F ⟨k, hk⟩ prev else prev

/-- Product `∏_{i ∈ I} F i` applied to `v`. -/
def applyProd {W : Type*} {n : ℕ} (I : Finset (Fin n)) (F : Fin n → W → W) (v : W) : W :=
  applyProdAux I F n (le_refl n) v

/-- Weight condition for `M^ν ⊗ ∂_t^j` to lie in Saito's `V_α \tilde{M}`. -/
def InVWeight {n : ℕ} (m : Fin n → ℕ) (α : ℚ) (ν : Fin n → ℚ) (j : ℕ) : Prop :=
  ∀ i : Fin n, ν i ≤ (m i : ℚ) * (α - (j : ℚ))

/-- Main theorem formalizing Saito's `V`-filtration computation for a monomial (MO 11662). -/
theorem main :
    -- (1) Monomial Weyl identities: x_i (∂_i g) = m_i g and Euler weight shift by -m_i
    (∀ (K : Type) [Field K] (n : ℕ) (V : Type) [AddCommGroup V]
      (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) (u : V),
      M.actX i (actDerivMonomial M m i u) = M.smul (m i : K) (actMonomial M m u) ∧
      M.actD i (M.actX i (actMonomial M m u)) =
        actMonomial M m (M.actD i (M.actX i u)) - M.smul (m i : K) (actMonomial M m u)) ∧
    -- (2) Saito's identity on \tilde{M} = M[∂_t] and its specialization when ν_i = m_i(α - j)
    (∀ (K : Type) [Field K] (n : ℕ) (V : Type) [AddCommGroup V]
      (M : RightWeylModule K n V) (m : Fin n → ℕ)
      (i : Fin n) (u : V) (j : ℕ) (ν α : K),
      let Niu := M.actD i (M.actX i u) - M.smul ν u
      graphActD M m i (graphActX M i (graphSingle u j)) =
        (fun r => graphSingle Niu j r + graphSmul M ν (graphSingle u j) r -
          graphSmul M (m i : K) (fun r' =>
            graphActS M m (graphSingle u j) r' -
              graphSmul M (j : K) (graphSingle u j) r') r) ∧
      (ν = (m i : K) * (α - (j : K)) →
        graphActD M m i (graphActX M i (graphSingle u j)) =
          fun r => graphSingle Niu j r -
            graphSmul M (m i : K) (fun r' =>
              graphActS M m (graphSingle u j) r' -
                graphSmul M α (graphSingle u j) r') r)) ∧
    -- (3) V-filtration weight shift under t, ∂_t, s = t ∂_t, and strict drop via ∏_{i ∈ I} x_i
    (∀ (n : ℕ) (m : Fin n → ℕ) (α : ℚ) (ν : Fin n → ℚ) (j : ℕ),
      InVWeight m α ν j →
      InVWeight m (α - 1) (fun i => ν i - (m i : ℚ)) j ∧
      (1 ≤ j → InVWeight m (α - 1) ν (j - 1)) ∧
      InVWeight m (α + 1) ν (j + 1) ∧
      InVWeight m α (fun i => ν i - (m i : ℚ)) (j + 1) ∧
      (∀ i : Fin n, ν i = (m i : ℚ) * (α - (j : ℚ)) → 0 < m i →
        ∃ β : ℚ, β < α ∧ ν i - 1 ≤ (m i : ℚ) * (β - (j : ℚ)))) ∧
    -- (4) Commuting-operator nilpotency: (∏_{i ∈ I} (N_i - m_i S))(v) = 0 and N_i^{p_i}(v) = 0
    --     imply S^{∑_{i ∈ I} p_i}(v) = 0
    (∀ (K : Type) [Field K] (W : Type) [AddCommGroup W] (smul : K → W → W)
      (_ : ∀ c u v, smul c (u + v) = smul c u + smul c v)
      (_ : ∀ c d u, smul (c + d) u = smul c u + smul d u)
      (_ : ∀ c d u, smul (c * d) u = smul c (smul d u))
      (_ : ∀ u, smul 1 u = u)
      (n : ℕ) (I : Finset (Fin n)) (m : Fin n → K) (p : Fin n → ℕ)
      (S : W → W) (N : Fin n → W → W) (v : W),
      (∀ u w, S (u + w) = S u + S w) →
      (∀ c u, S (smul c u) = smul c (S u)) →
      (∀ i u w, N i (u + w) = N i u + N i w) →
      (∀ i c u, N i (smul c u) = smul c (N i u)) →
      (∀ i u, S (N i u) = N i (S u)) →
      (∀ i j u, N i (N j u) = N j (N i u)) →
      (∀ i ∈ I, m i ≠ 0) →
      (∀ i ∈ I, iterEnd (N i) (p i) v = 0) →
      applyProd I (fun i u => N i u - smul (m i) (S u)) v = 0 →
      iterEnd S (∑ i ∈ I, p i) v = 0) := by
  sorry

end OMA.S_mo_11662
