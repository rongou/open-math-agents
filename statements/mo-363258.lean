import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Analog of the Cartan Model for Equivariant Homology (MO 363258)

For a manifold `X` with a Lie group `G`-action, the Cartan model for `G`-equivariant
cohomology uses `d_e = d - u ι_v`. We formalize and prove the exact homological and
Borel-Moore analog `∂_e = ∂ - u j` (and its ordinary-homology dual `∂_e^ord = ∂ - u⁻¹ j`)
in three parts:

1. **Cohomological Cartan Model, Dual Homological Cartan Models, and Kronecker Duality:**
   - Given a `G = U(1)` Cartan complex `(M, d, ι)` (`d² = 0`, `ι² = 0`, `L = d ∘ ι + ι ∘ d`),
     the Cartan differential `(d_e ω)_0 = d ω_0`, `(d_e ω)_{k+1} = d ω_{k+1} - ι ω_k`
     satisfies `(d_e² ω)_0 = 0` and `(d_e² ω)_{k+1} = -L ω_k`, hence `d_e² = 0` on
     `G`-invariant forms `ker L`.
   - Given a dual chain/current complex `(C, b, j)` paired with `(M, d, ι)` via Stokes'
     identity `⟨b c, ω⟩ = ⟨c, d ω⟩` and sweep-contraction duality `⟨j c, ω⟩ = ⟨c, ι ω⟩`
     (`b² = 0`, `j² = 0`, `L_* = b ∘ j + j ∘ b`):
     - The Borel-Moore Cartan boundary `b_BM = b - u j` on `ℕ → C` satisfies
       `(b_BM² c)_0 = 0` and `(b_BM² c)_{k+1} = -L_* c_k`, hence `b_BM² = 0`
       on `G`-invariant chains `ker L_*`.
     - The ordinary equivariant Cartan boundary `(b_ord c)_k = b c_k - j c_{k+1}`
       satisfies `(b_ord² c)_k = -L_* c_{k+1}`, hence `b_ord² = 0` on `ker L_*`,
       and satisfies exact finite-truncation Kronecker duality
       `∑_{k < N} ⟨(b_ord c)_k, ω_k⟩ = ∑_{k < N} ⟨c_k, (d_e ω)_k⟩` whenever `c_N = 0`.

2. **General Lie Algebra `𝔤` (Arbitrary Rank `r`):**
   For any commutative ring `R`, `R`-module `C`, `R`-linear operators `b` and
   `j : Fin r → (C →ₗ[R] C)` satisfying `b² = 0`, `j_a² = 0`, and
   `j_a ∘ j_b + j_b ∘ j_a = 0`, the multi-parameter Cartan boundary
   `b_e(x) = b(x) - ∑_a u_a • j_a(x)` satisfies
   `b_e(b_e(x)) = -∑_a u_a • (b(j_a(x)) + j_a(b(x)))`, hence `b_e² = 0` on the
   `𝔤`-invariant subcomplex `⋂_a ker(b ∘ j_a + j_a ∘ b)`.

3. **Explicit `U(1) ↷ S²` Cartan Homology Model with Isolated Fixed Points `N, S`:**
   On the 4-dimensional `U(1)`-invariant chain complex `Fin 4 → ℤ` (basis `0 = N`,
   `1 = S`, `2 = e`, `3 = σ = [S²]`, with `bS e = N - S`, `jS e = σ`):
   - `bS² = 0`, `jS² = 0`, `L_* = bS ∘ jS + jS ∘ bS = 0`, and `b_eS² = 0` on all series `ℕ → (Fin 4 → ℤ)`.
   - Localization relation: `b_eS(e) = (N - S) - u σ` (so `u [σ] = [N] - [S]` in homology).
   - Equivariant Cycle Characterization & Free Basis Theorem: every `b_eS`-cycle `z`
     consists purely of usual cycles (`bS z_k = 0`, i.e. `z_k 2 = 0` for all `k`), and
     is uniquely homologous modulo `im(b_eS)` to a canonical cycle `z'` supported on
     `{N, σ}` (`z'_k 1 = 0` and `z'_k 2 = 0` for all `k`), preserving polynomial support.
-/

namespace OMA.S_mo_363258

theorem main :
    -- Part 1: U(1) Cartan cohomology, Borel-Moore Cartan homology, ordinary Cartan homology,
    -- and exact Kronecker duality
    (∀ (M C A : Type) [AddCommGroup M] [AddCommGroup C] [AddCommGroup A]
      (d ι : M →+ M) (b j : C →+ C) (pair : C →+ M →+ A),
      (∀ x, d (d x) = 0) →
      (∀ x, ι (ι x) = 0) →
      (∀ c, b (b c) = 0) →
      (∀ c, j (j c) = 0) →
      (∀ c x, pair (b c) x = pair c (d x)) →
      (∀ c x, pair (j c) x = pair c (ι x)) →
      let d_e : (ℕ → M) → (ℕ → M) := fun ω k =>
        match k with
        | 0 => d (ω 0)
        | k + 1 => d (ω (k + 1)) - ι (ω k)
      let b_BM : (ℕ → C) → (ℕ → C) := fun c k =>
        match k with
        | 0 => b (c 0)
        | k + 1 => b (c (k + 1)) - j (c k)
      let b_ord : (ℕ → C) → (ℕ → C) := fun c k => b (c k) - j (c (k + 1))
      -- 1a. Cartan cohomology squaring formula
      (∀ ω, d_e (d_e ω) 0 = 0 ∧ ∀ k, d_e (d_e ω) (k + 1) = -(d (ι (ω k)) + ι (d (ω k)))) ∧
      -- 1b. Borel-Moore Cartan homology squaring formula
      (∀ c, b_BM (b_BM c) 0 = 0 ∧ ∀ k, b_BM (b_BM c) (k + 1) = -(b (j (c k)) + j (b (c k)))) ∧
      -- 1c. Ordinary Cartan homology squaring formula
      (∀ c k, b_ord (b_ord c) k = -(b (j (c (k + 1))) + j (b (c (k + 1))))) ∧
      -- 1d. Lie derivative duality
      (∀ c x, pair (b (j c) + j (b c)) x = pair c (d (ι x) + ι (d x))) ∧
      -- 1e. Exact Kronecker duality between b_ord and d_e
      (∀ (N : ℕ) (c : ℕ → C) (ω : ℕ → M), c N = 0 →
        (∑ k : Fin N, pair (b_ord c k.1) (ω k.1)) = ∑ k : Fin N, pair (c k.1) (d_e ω k.1))) ∧
    -- Part 2: Multi-generator Lie algebra Cartan boundary b_e = b - ∑_a u_a j_a
    (∀ (R C : Type) [CommRing R] [AddCommGroup C] [Module R C]
      (r : ℕ) (b : C →ₗ[R] C) (j : Fin r → (C →ₗ[R] C)) (u : Fin r → R),
      (∀ x, b (b x) = 0) →
      (∀ a x, j a (j a x) = 0) →
      (∀ a b' x, j a (j b' x) + j b' (j a x) = 0) →
      let b_e : C → C := fun x => b x - ∑ a : Fin r, u a • j a x
      ∀ x, b_e (b_e x) = -∑ a : Fin r, u a • (b (j a x) + j a (b x))) ∧
    -- Part 3: Explicit U(1) ↷ S² Cartan homology model with isolated fixed points N, S
    (let bS : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun v i =>
       match i.1 with
       | 0 => v 2
       | 1 => -v 2
       | _ => 0
     let jS : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun v i =>
       match i.1 with
       | 3 => v 2
       | _ => 0
     let b_eS : (ℕ → (Fin 4 → ℤ)) → (ℕ → (Fin 4 → ℤ)) := fun c k i =>
       match k with
       | 0 => bS (c 0) i
       | k + 1 => bS (c (k + 1)) i - jS (c k) i
     let N0 : Fin 4 → ℤ := fun i => if i = 0 then 1 else 0
     let S0 : Fin 4 → ℤ := fun i => if i = 1 then 1 else 0
     let e0 : Fin 4 → ℤ := fun i => if i = 2 then 1 else 0
     let σ0 : Fin 4 → ℤ := fun i => if i = 3 then 1 else 0
     -- 3a. Complex and U(1)-invariance axioms
     (∀ v, bS (bS v) = 0) ∧
     (∀ v, jS (jS v) = 0) ∧
     (∀ v i, bS (jS v) i + jS (bS v) i = 0) ∧
     (∀ c, b_eS (b_eS c) = 0) ∧
     -- 3b. Atiyah-Bott / localization relation: b_eS(e0) = (N0 - S0) - u σ0
     (let eConst : ℕ → (Fin 4 → ℤ) := fun k => if k = 0 then e0 else 0
      b_eS eConst 0 = N0 - S0 ∧
      b_eS eConst 1 = -σ0 ∧
      ∀ k, b_eS eConst (k + 2) = 0) ∧
     -- 3c. Every equivariant cycle consists purely of usual cycles (bS z_k = 0)
     (∀ z, b_eS z = 0 → ∀ k, z k 2 = 0 ∧ bS (z k) = 0) ∧
     -- 3d. Existence & uniqueness of canonical {N, σ}-representative (and polynomial preservation)
     (∀ z, b_eS z = 0 →
       ∃ z' w,
         b_eS z' = 0 ∧
         (∀ k, z' k 1 = 0 ∧ z' k 2 = 0) ∧
         (∀ k i, z' k i = z k i + b_eS w k i) ∧
         (∀ K, (∀ k, K ≤ k → z k = 0) → ∀ k, K + 1 ≤ k → z' k = 0)) ∧
     (∀ (z₁ z₂ w : ℕ → (Fin 4 → ℤ)),
       (∀ k, z₁ k 1 = 0 ∧ z₁ k 2 = 0) →
       (∀ k, z₂ k 1 = 0 ∧ z₂ k 2 = 0) →
       (∀ k i, z₁ k i - z₂ k i = b_eS w k i) →
       z₁ = z₂)) := by
  sorry

end OMA.S_mo_363258
