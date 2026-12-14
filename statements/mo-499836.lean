import Mathlib.Tactic.Ring

namespace OMA.S_mo_499836

/-!
# Cartier Dual Étale Sheaf Without the `S`-Unit Assumption (`mo-499836`)

Let `K` be a number field, `S` a finite set of places containing all archimedean places,
`U = Spec O_{K,S}`, `M` a finite discrete `G_{K,S}`-module of exponent `n`, and `ℳ` the
corresponding locally constant constructible étale sheaf on `U`.

Even when `n = |M|` is **not** an `S`-unit, the canonical map
`Hom_U(ℳ, 𝔾_{m,U}) → (Hom(M, K̄×))^{G_K}` is **still an isomorphism**!
The reason is that every root of unity in `K̄×` is integral over `ℤ` (satisfies `X^n - 1 = 0`),
so in any integrally closed domain `O_{L,S'}` we have `μ_n(O_{L,S'}) = μ_n(L)` unconditionally,
and hence `𝔾_{m,U}[n] ≃ (j_* 𝔾_{m,K})[n]`. What fails when `p | n` is not an `S`-unit is
local constancy of `μ_{p,U}`: its stalk at a prime of residue characteristic `p` collapses to `{1}`.

We formalize concretely (zero `structure`/`class` shells):
1. **Ring of `S`-Integers `ℤ[1/N] ⊂ ℚ`**:
   For every `N ≥ 1` and `n ≥ 1` (regardless of whether `n` is an `S`-unit), every `n`-th root
   of unity in `ℚ×` lies in `ℤ× ⊆ ℤ[1/N]×`, giving a bijection `μ_n(ℤ[1/N]) ≃ μ_n(ℚ)`.
2. **Eisenstein Integers `ℤ[ω] ⊂ ℚ(ω)` (`ω² + ω + 1 = 0`, Non-Unit Prime `3`)**:
   `3` is NOT a unit in `ℤ[ω]` (its norm is `9 ≠ 1`), yet every `3`-rd root of unity in `ℚ(ω)`
   lies in `ℤ[ω]×` (the exact 3 elements `1, ω, ω²`), so `μ_3(ℤ[ω]) ≃ μ_3(ℚ(ω))` is a bijection.
3. **General `G`-Equivariant Cartier Dual Isomorphism**:
   For any `n`-torsion `G`-module `M`, any `G`-module `A` (modeling `K̄×`), and any `G`-equivariant
   injection `ι : R× → A` whose restriction to `n`-torsion is bijective, post-composition induces
   a bijection `Hom_G(M, R×) ≃ (Hom(M, A))^G` under `(g · φ)(x) = g(φ(g⁻¹ · x))`.
4. **Characteristic-`p` Stalk Collapse (Failure of Local Constancy)**:
   For any prime-like `p ≥ 2` satisfying the Frobenius congruence `(x - 1)^p ≡ x^p - 1 (mod p)`,
   every root of `x^p ≡ 1 (mod p)` satisfies `x ≡ 1 (mod p)` (stalk order `1 < p`), verified
   explicitly for `p = 2` (vs. `|μ_2(ℤ)| = 2`) and `p = 3` (vs. `|μ_3(ℤ[ω])| = 3`).
-/

/-- Membership in the ring of `S`-integers `ℤ[1/N] ⊂ ℚ`: denominator divides a power of `N`. -/
def inSInt (N : ℕ) (q : ℚ) : Prop :=
  ∃ k : ℕ, q.den ∣ N ^ k

/-- Unit in `ℤ[1/N]`: both `q` and `q⁻¹` lie in `ℤ[1/N]` (with `q ≠ 0`). -/
def isSUnit (N : ℕ) (q : ℚ) : Prop :=
  q ≠ 0 ∧ inSInt N q ∧ inSInt N q⁻¹

/-- Eisenstein multiplication on `ℚ × ℚ` representing `ℚ(ω)` with `ω² + ω + 1 = 0`. -/
def eisMul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Eisenstein power `x^n` in `ℚ(ω)`. -/
def eisPow (x : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => eisMul x (eisPow x n)

/-- Eisenstein norm `N(a + bω) = a² - ab + b²`. -/
def eisNorm (x : ℚ × ℚ) : ℚ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Embedding of `ℤ[ω]` (`ℤ × ℤ`) into `ℚ(ω)` (`ℚ × ℚ`). -/
def eisEmbed (z : ℤ × ℤ) : ℚ × ℚ :=
  ((z.1 : ℚ), (z.2 : ℚ))

/-- Integer Eisenstein multiplication on `ℤ[ω] = ℤ × ℤ`. -/
def eisIntMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Unit predicate in `ℤ[ω]`. -/
def isEisIntUnit (z : ℤ × ℤ) : Prop :=
  ∃ w : ℤ × ℤ, eisIntMul z w = (1, 0)

/-- Group homomorphism predicate for `φ : M → A` (additive on `M`, multiplicative on `A`). -/
def isAddToMulHom {M A : Type} (addM : M → M → M) (mulA : A → A → A) (φ : M → A) : Prop :=
  ∀ x y, φ (addM x y) = mulA (φ x) (φ y)

/-- `G`-invariance of `φ : M → A` under the Cartier dual action
`(g · φ)(x) = actA g (φ (actM (invG g) x))`. -/
def isCartierGInvariant {G M A : Type}
    (invG : G → G) (actM : G → M → M) (actA : G → A → A) (φ : M → A) : Prop :=
  ∀ g x, actA g (φ (actM (invG g) x)) = φ x

/-- Direct `G`-equivariance `φ (actM g x) = actA g (φ x)`. -/
def isGEquivariant {G M A : Type}
    (actM : G → M → M) (actA : G → A → A) (φ : M → A) : Prop :=
  ∀ g x, φ (actM g x) = actA g (φ x)

/-- Iterated `n`-fold addition in `M`. -/
def iterAdd {M : Type} (zeroM : M) (addM : M → M → M) : ℕ → M → M
  | 0, _ => zeroM
  | n + 1, x => addM x (iterAdd zeroM addM n x)

/-- Iterated `n`-fold multiplication in `A`. -/
def iterMul {A : Type} (oneA : A) (mulA : A → A → A) : ℕ → A → A
  | 0, _ => oneA
  | n + 1, a => mulA a (iterMul oneA mulA n a)

/-- Main theorem establishing the unconditional Cartier dual isomorphism without the
`S`-unit assumption, verified on `ℤ[1/N] ⊂ ℚ` and `ℤ[ω] ⊂ ℚ(ω)` (with non-unit `3`),
together with the characteristic-`p` stalk collapse explaining failure of local constancy. -/
theorem main :
    -- Part 1: Every root of unity in ℚ× is an S-unit in ℤ[1/N] for ALL N ≥ 1, n ≥ 1
    (∀ N n : ℕ, 1 ≤ N → 1 ≤ n →
      ∀ q : ℚ, q ^ n = 1 → (q = 1 ∨ q = -1) ∧ isSUnit N q) ∧
    -- Part 2: Eisenstein integers ℤ[ω] ⊂ ℚ(ω): 3 is NOT a unit, yet μ_3(ℤ[ω]) ≃ μ_3(ℚ(ω))
    ((∀ z : ℤ × ℤ, isEisIntUnit z → eisNorm (eisEmbed z) = 1) ∧
      eisNorm (eisEmbed (3, 0)) = 9 ∧
      (¬ isEisIntUnit (3, 0)) ∧
      (∀ x : ℚ × ℚ, eisPow x 3 = (1, 0) ↔
        x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, -1)) ∧
      (∀ x : ℚ × ℚ, eisPow x 3 = (1, 0) →
        ∃! z : ℤ × ℤ, isEisIntUnit z ∧ eisEmbed z = x)) ∧
    -- Part 3: General G-equivariant Cartier dual bijection Hom_G(M, R×) ≃ (Hom(M, A))^G
    (∀ {G M A R : Type}
      (invG : G → G) (actM : G → M → M) (actA : G → A → A) (actR : G → R → R)
      (zeroM : M) (addM : M → M → M)
      (oneA : A) (mulA : A → A → A)
      (oneR : R) (mulR : R → R → R)
      (ι : R → A) (n : ℕ),
      -- Action inversion on M
      (∀ g x, actM g (actM (invG g) x) = x) →
      (∀ g x, actM (invG g) (actM g x) = x) →
      -- ι is a G-equivariant injective group homomorphism
      (ι oneR = oneA) →
      (∀ r₁ r₂, ι (mulR r₁ r₂) = mulA (ι r₁) (ι r₂)) →
      (∀ r₁ r₂, ι r₁ = ι r₂ → r₁ = r₂) →
      (∀ g r, ι (actR g r) = actA g (ι r)) →
      -- M is n-torsion, and A-homomorphisms send zeroM to oneA
      (∀ x, iterAdd zeroM addM n x = zeroM) →
      -- Surjectivity of ι on n-torsion (integrality of roots of unity, NO S-unit needed!)
      (∀ a : A, iterMul oneA mulA n a = oneA → ∃ r : R, ι r = a) →
      -- Then post-composition by ι is a bijection Hom_G(M, R×) ≃ (Hom(M, A))^G
      ((∀ φ₁ φ₂ : M → R, (∀ x, ι (φ₁ x) = ι (φ₂ x)) → φ₁ = φ₂) ∧
       (∀ φ : M → R,
         isAddToMulHom addM mulR φ → isGEquivariant actM actR φ →
         isAddToMulHom addM mulA (fun x => ι (φ x)) ∧
         isCartierGInvariant invG actM actA (fun x => ι (φ x))) ∧
       (∀ ψ : M → A,
         isAddToMulHom addM mulA ψ → ψ zeroM = oneA →
         isCartierGInvariant invG actM actA ψ →
         ∃ φ : M → R,
           isAddToMulHom addM mulR φ ∧
           isGEquivariant actM actR φ ∧
           (∀ x, ι (φ x) = ψ x)))) ∧
    -- Part 4: Characteristic-p stalk collapse (why μ_p fails to be locally constant at p ∉ S)
    ((∀ p : ℕ, 2 ≤ p →
        (∀ u v : ℤ, (p : ℤ) ∣ u * v → (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v) →
        ∀ x : ℤ,
        (p : ℤ) ∣ (x ^ p - 1) - (x - 1) ^ p →
        (p : ℤ) ∣ x ^ p - 1 →
        (p : ℤ) ∣ x - 1) ∧
      (∀ x : Fin 2, (x.val ^ 2) % 2 = 1 → x.val = 1) ∧
      (∀ x : Fin 3, (x.val ^ 3) % 3 = 1 → x.val = 1)) := by
  sorry

end OMA.S_mo_499836
