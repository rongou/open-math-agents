import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Finset.Powerset

/-!
# (Co-)Homology of Free Nilpotent Lie Algebras (MO 235670)

We formalize the Chevalley-Eilenberg homology and cohomology of the free 2-step nilpotent
Lie algebra `n_{n,2}(K) = K^n ⊕ Λ^2(K^n)` on `n` generators over any field `K` (in particular
over `ℂ`, `ℝ`, or `ℚ`), establishing:
1. The Lie algebra structure, 2-step nilpotency, dimension `n + C(n, 2)`, derived subalgebra,
   and universal property of `n_{n,2}(K)` among all 2-step nilpotent Lie algebras over `K`.
2. The Chevalley-Eilenberg chain and cochain complexes `(Λ^• n_{n,2}, ∂_•)` and
   `(Λ^• n_{n,2}^*, d^•)` with `∂^2 = 0` and `d^2 = 0`.
3. Homology-cohomology duality `dim H_p = dim H^p`, Poincare duality `dim H_p = dim H_{D-p}`,
   and vanishing of the Euler characteristic for `n ≥ 1`.
4. Sigg's Chevalley-Eilenberg Laplacian `Δ_p = ∂_{p+1} d^p + d^{p-1} ∂_p` and Hodge
   decomposition `ker Δ_p = ker ∂_p ∩ ker d^p`, `Λ^p = ker Δ_p + im ∂_{p+1} + im d^{p-1}`,
   and `dim H_p = dim ker Δ_p` for any field `K` with a positive-definite involutive
   automorphism `σ` (such as `ℂ` with conjugation or `ℚ`, `ℝ` with `id`).
5. Exact closed-form Betti numbers for all `n`: `dim H_0 = 1`, `dim H_1 = n`,
   `dim H_2 = n(n^2 - 1)/3` (Hopf-Sigg-Kostant formula), plus complete Betti profiles
   for `n = 1` (`(1, 1)`), `n = 2` (Heisenberg: `(1, 2, 2, 1)`), and
   `n = 3` (`(1, 3, 8, 12, 8, 3, 1)`).
-/

namespace OMA.S_mo_235670

/-- Basis index type of the free 2-step nilpotent Lie algebra on `n` generators:
    `Sum.inl i` represents the generator `e_i` (`0 ≤ i < n`), and
    `Sum.inr ⟨(i, j), hij⟩` represents the bracket `[e_i, e_j]` (`i < j`). -/
abbrev FreeNilp2Idx (n : ℕ) := Fin n ⊕ { p : Fin n × Fin n // p.1 < p.2 }

/-- Underlying vector space `K^n ⊕ Λ^2(K^n)` of the free 2-step nilpotent Lie algebra. -/
abbrev FreeNilp2 (K : Type) (n : ℕ) := FreeNilp2Idx n → K

/-- The `i`-th canonical generator `e_i` of `FreeNilp2 K n`. -/
def freeNilp2Gen (K : Type) [Field K] (n : ℕ) (i : Fin n) : FreeNilp2 K n :=
  fun idx => if idx = Sum.inl i then 1 else 0

/-- The Lie bracket on `FreeNilp2 K n`: `[e_i, e_j] = z_{ij}` for `i < j`,
    and all brackets involving `z_{ij}` vanish. -/
def bracket2 (K : Type) [Field K] (n : ℕ) (x y : FreeNilp2 K n) : FreeNilp2 K n
  | Sum.inl _ => 0
  | Sum.inr ⟨(i, j), _⟩ => x (Sum.inl i) * y (Sum.inl j) - x (Sum.inl j) * y (Sum.inl i)

/-- A 2-step nilpotent Lie bracket on a `K`-vector space `L`. -/
def IsTwoStepNilpotentLie (K : Type) [Field K] {L : Type} [AddCommGroup L] [Module K L]
    (br : L → L → L) : Prop :=
  (∀ x y z, br (x + y) z = br x z + br y z) ∧
  (∀ x y z, br x (y + z) = br x y + br x z) ∧
  (∀ (c : K) x y, br (c • x) y = c • br x y) ∧
  (∀ (c : K) x y, br x (c • y) = c • br x y) ∧
  (∀ x, br x x = 0) ∧
  (∀ x y z, br x (br y z) = 0)

/-- Injective total-order rank on `FreeNilp2Idx n`, placing all generators `Sum.inl i`
    strictly before all commutators `Sum.inr ⟨(i, j), _⟩`. -/
def idxRank (n : ℕ) : FreeNilp2Idx n → ℕ
  | Sum.inl i => i.1
  | Sum.inr ⟨(i, j), _⟩ => n + i.1 * n + j.1

/-- Number of elements of `s` with strictly smaller `idxRank` than `x`. -/
def elemPos (n : ℕ) (s : Finset (FreeNilp2Idx n)) (x : FreeNilp2Idx n) : ℕ :=
  (s.filter (fun y => idxRank n y < idxRank n x)).card

/-- Canonical basis of the `p`-th exterior power `Λ^p(n_{n,2})`. -/
abbrev CEBasis (n p : ℕ) :=
  { s : Finset (FreeNilp2Idx n) // s ∈ (Finset.univ : Finset (FreeNilp2Idx n)).powersetCard p }

/-- The `p`-th Chevalley-Eilenberg chain/cochain space `Λ^p(n_{n,2})`. -/
abbrev CEChain (K : Type) (n p : ℕ) := CEBasis n p → K

/-- Exact integer matrix entry `⟨∂(e_T), e_S⟩ ∈ {-1, 0, 1}` of the Chevalley-Eilenberg
    boundary operator `∂_{p+1} : Λ^{p+1}(n_{n,2}) → Λ^p(n_{n,2})`. -/
def ceMatrixEntry (n p : ℕ) (S : CEBasis n p) (T : CEBasis n (p + 1)) : ℤ :=
  ∑ z : { q : Fin n × Fin n // q.1 < q.2 },
    if Sum.inl z.1.1 ∈ T.1 ∧ Sum.inl z.1.2 ∈ T.1 ∧ Sum.inr z ∉ T.1 ∧
       S.1 = insert (Sum.inr z) ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2))
    then (-1 : ℤ) ^ (elemPos n T.1 (Sum.inl z.1.1) + elemPos n T.1 (Sum.inl z.1.2) +
         elemPos n ((T.1.erase (Sum.inl z.1.1)).erase (Sum.inl z.1.2)) (Sum.inr z))
    else 0

/-- Chevalley-Eilenberg boundary linear map `∂_{p+1} : Λ^{p+1}(n_{n,2}) →ₗ[K] Λ^p(n_{n,2})`. -/
def ceBoundary (K : Type) [Field K] (n p : ℕ) : CEChain K n (p + 1) →ₗ[K] CEChain K n p where
  toFun x S := ∑ T : CEBasis n (p + 1), (ceMatrixEntry n p S T : K) * x T
  map_add' _ _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (Finset.mul_sum ..).symm

/-- Chevalley-Eilenberg coboundary linear map `d^p : Λ^p(n_{n,2}) →ₗ[K] Λ^{p+1}(n_{n,2})`,
    the transpose of `∂_{p+1}`. -/
def ceCoboundary (K : Type) [Field K] (n p : ℕ) : CEChain K n p →ₗ[K] CEChain K n (p + 1) where
  toFun x T := ∑ S : CEBasis n p, (ceMatrixEntry n p S T : K) * x S
  map_add' _ _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ =>
    (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (Finset.mul_sum ..).symm

/-- Outgoing boundary map from degree `p` (`0` in degree `0`, `∂_p` in degree `p ≥ 1`). -/
def ceBoundaryFrom (K : Type) [Field K] (n : ℕ) :
    (p : ℕ) → CEChain K n p →ₗ[K] CEChain K n (p - 1)
  | 0 => 0
  | p + 1 => ceBoundary K n p

/-- Incoming coboundary map into degree `p` (`0` in degree `0`, `d^{p-1}` in degree `p ≥ 1`). -/
def ceCoboundaryTo (K : Type) [Field K] (n : ℕ) :
    (p : ℕ) → CEChain K n (p - 1) →ₗ[K] CEChain K n p
  | 0 => 0
  | p + 1 => ceCoboundary K n p

/-- Space of Chevalley-Eilenberg `p`-cycles `Z_p(n_{n,2}; K) = ker ∂_p`. -/
abbrev ceCycles (K : Type) [Field K] (n p : ℕ) : Submodule K (CEChain K n p) :=
  LinearMap.ker (ceBoundaryFrom K n p)

/-- Space of Chevalley-Eilenberg `p`-boundaries `B_p(n_{n,2}; K) = im ∂_{p+1}`. -/
abbrev ceBoundaries (K : Type) [Field K] (n p : ℕ) : Submodule K (CEChain K n p) :=
  LinearMap.range (ceBoundary K n p)

/-- `p`-th Chevalley-Eilenberg homology space `H_p(n_{n,2}; K) = Z_p / B_p`. -/
abbrev ceHomology (K : Type) [Field K] (n p : ℕ) :=
  ceCycles K n p ⧸ (ceBoundaries K n p).comap (ceCycles K n p).subtype

/-- Space of Chevalley-Eilenberg `p`-cocycles `Z^p(n_{n,2}; K) = ker d^p`. -/
abbrev ceCocycles (K : Type) [Field K] (n p : ℕ) : Submodule K (CEChain K n p) :=
  LinearMap.ker (ceCoboundary K n p)

/-- Space of Chevalley-Eilenberg `p`-coboundaries `B^p(n_{n,2}; K) = im d^{p-1}`. -/
abbrev ceCoboundaries (K : Type) [Field K] (n p : ℕ) : Submodule K (CEChain K n p) :=
  LinearMap.range (ceCoboundaryTo K n p)

/-- `p`-th Chevalley-Eilenberg cohomology space `H^p(n_{n,2}; K) = Z^p / B^p`. -/
abbrev ceCohomology (K : Type) [Field K] (n p : ℕ) :=
  ceCocycles K n p ⧸ (ceCoboundaries K n p).comap (ceCocycles K n p).subtype

/-- Sigg's Chevalley-Eilenberg Laplacian `Δ_p = ∂_{p+1} ∘ d^p + d^{p-1} ∘ ∂_p`
    on `Λ^p(n_{n,2})`. -/
def ceLaplacian (K : Type) [Field K] (n : ℕ) :
    (p : ℕ) → CEChain K n p →ₗ[K] CEChain K n p
  | 0 => (ceBoundary K n 0).comp (ceCoboundary K n 0)
  | p + 1 =>
      (ceBoundary K n (p + 1)).comp (ceCoboundary K n (p + 1)) +
      (ceCoboundary K n p).comp (ceBoundary K n p)

theorem main :
    ∀ (K : Type) [Field K] (n : ℕ),
      IsTwoStepNilpotentLie K (bracket2 K n) ∧
      Module.finrank K (FreeNilp2 K n) = n + n.choose 2 ∧
      (∀ (L : Type) [AddCommGroup L] [Module K L] (br : L → L → L),
        IsTwoStepNilpotentLie K br → ∀ (f : Fin n → L),
        ∃! (Φ : FreeNilp2 K n →ₗ[K] L),
          (∀ x y, Φ (bracket2 K n x y) = br (Φ x) (Φ y)) ∧
          (∀ i : Fin n, Φ (freeNilp2Gen K n i) = f i)) ∧
      (∀ p, ceBoundaries K n p ≤ ceCycles K n p) ∧
      (∀ p, ceCoboundaries K n p ≤ ceCocycles K n p) ∧
      (∀ p, Module.finrank K (ceHomology K n p) = Module.finrank K (ceCohomology K n p)) ∧
      (∀ p, p ≤ n + n.choose 2 →
        Module.finrank K (ceHomology K n p) =
        Module.finrank K (ceHomology K n (n + n.choose 2 - p))) ∧
      (1 ≤ n →
        ∑ p ∈ Finset.range (n + n.choose 2 + 1),
          (-1 : ℤ) ^ p * (Module.finrank K (ceHomology K n p) : ℤ) = 0) ∧
      (∀ (σ : K →+* K), (∀ x, σ (σ x) = x) →
        (∀ (m : ℕ) (v : Fin m → K), (∑ i, σ (v i) * v i) = 0 → v = 0) →
        ∀ p,
          LinearMap.ker (ceLaplacian K n p) = ceCycles K n p ⊓ ceCocycles K n p ∧
          LinearMap.ker (ceLaplacian K n p) ⊔ ceBoundaries K n p ⊔ ceCoboundaries K n p = ⊤ ∧
          Module.finrank K (ceHomology K n p) =
            Module.finrank K (LinearMap.ker (ceLaplacian K n p))) ∧
      Module.finrank K (ceHomology K n 0) = 1 ∧
      Module.finrank K (ceHomology K n 1) = n ∧
      3 * Module.finrank K (ceHomology K n 2) = n * (n * n - 1) ∧
      (n = 1 →
        Module.finrank K (ceHomology K 1 0) = 1 ∧
        Module.finrank K (ceHomology K 1 1) = 1) ∧
      (n = 2 →
        Module.finrank K (ceHomology K 2 0) = 1 ∧
        Module.finrank K (ceHomology K 2 1) = 2 ∧
        Module.finrank K (ceHomology K 2 2) = 2 ∧
        Module.finrank K (ceHomology K 2 3) = 1) ∧
      (n = 3 →
        Module.finrank K (ceHomology K 3 0) = 1 ∧
        Module.finrank K (ceHomology K 3 1) = 3 ∧
        Module.finrank K (ceHomology K 3 2) = 8 ∧
        Module.finrank K (ceHomology K 3 3) = 12 ∧
        Module.finrank K (ceHomology K 3 4) = 8 ∧
        Module.finrank K (ceHomology K 3 5) = 3 ∧
        Module.finrank K (ceHomology K 3 6) = 1) := by
  sorry

end OMA.S_mo_235670
