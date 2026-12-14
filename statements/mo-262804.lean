import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Decomposition and inertia groups, and reduction modulo primes

Formalizes MathOverflow question 262804 on generalizing Dedekind's theorem (for
decomposition groups) and Beckmann's theorem (for tame inertia groups) from `ℤ`
to arbitrary Dedekind domains `R`, with particular focus on `R = ℚ[T]`:

1. **General Dedekind Theorem (Decomposition Groups)**:
   For any commutative ring `R`, maximal ideal `𝔭`, integral domain `R`-algebra `S`,
   and maximal ideal `𝔓` of `S` lying over `𝔭`, the reduction homomorphism
   `D(𝔓/𝔭) →* Aut(S/𝔓)` has exact kernel `I(𝔓/𝔭)`. When the roots of `f ∈ R[x]`
   reduce injectively mod `𝔓` (separable reduction) and `D(𝔓/𝔭)` acts faithfully on
   the roots, `I(𝔓/𝔭)` is trivial, reduction is a `D`-equivariant bijection, and
   whenever `D(𝔓/𝔭)` is cyclic (as over finite residue fields), any generator acts
   on each `D`-orbit of size `d` as a single `d`-cycle.
2. **Failure of Cyclic Generation over `R = ℚ[T]`**:
   For `R = ℚ[T]`, `𝔭 = (T)`, and `f(x) = x^4 - 10 x^2 + 1 ∈ (ℚ[T])[x]`, the
   reduction `f̄` is irreducible of degree `4` over `ℚ[T]/(T) ≅ ℚ`, yet in the
   biquadratic splitting extension `S = ℚ[T][√2, √3]` with `𝔓 = (T)S`, the
   decomposition group `D(𝔓/𝔭) ≅ V_4` acts transitively on the `4` roots while every
   element satisfies `σ^2 = 1` — so `D(𝔓/𝔭)` is not cyclic and contains no `4`-cycle.
3. **General Beckmann Theorem (Tame Inertia Groups)**:
   Unlike Dedekind's theorem, Beckmann's theorem generalizes to arbitrary Dedekind
   domains (with no finiteness hypothesis on `R/𝔭`):
   - Any finite tame inertia group embedding into `(S/𝔓)ˣ` via the fundamental
     character is necessarily cyclic.
   - When a finite cyclic inertia group `I` acts faithfully on a root set partitioned
     into `d_i` local Eisenstein `I`-orbits of size `e_i` for each `i ∈ Fin m`,
     `Nat.card I = lcm_i e_i` and every generator of `I` acts as `d_i` disjoint
     `e_i`-cycles for each `i`.
   - Explicitly realized over `R = k[T]` (for any field `k` with a primitive `e`-th
     root of unity, including `e = 2` over `ℚ[T]`) by the tame Eisenstein polynomial
     `x^e - T`.
-/

namespace OMA.S_mo_262804

noncomputable section

/-- The decomposition group `D(𝔓/𝔭) = {σ ∈ Aut_R(S) | σ(𝔓) = 𝔓}`. -/
def decompGroup (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (𝔓 : Ideal S) : Subgroup (S ≃ₐ[R] S) where
  carrier := {σ | ∀ x, x ∈ 𝔓 ↔ σ x ∈ 𝔓}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ x => (hτ x).trans (hσ (τ x))
  inv_mem' := fun {σ} hσ x => by
    have h := hσ (σ.symm x)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm

/-- The inertia group `I(𝔓/𝔭) = {σ ∈ D(𝔓/𝔭) | ∀ s ∈ S, σ(s) - s ∈ 𝔓}`. -/
def inertiaGroup (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (𝔓 : Ideal S) : Subgroup (decompGroup R S 𝔓) where
  carrier := {σ | ∀ s : S, σ.1 s - s ∈ 𝔓}
  one_mem' := fun s => by
    change s - s ∈ 𝔓
    rw [sub_self]
    exact 𝔓.zero_mem
  mul_mem' := fun {σ τ} hσ hτ s => by
    change σ.1 (τ.1 s) - s ∈ 𝔓
    have h1 : σ.1 (τ.1 s) - s = (σ.1 (τ.1 s) - τ.1 s) + (τ.1 s - s) := by ring
    rw [h1]
    exact 𝔓.add_mem (hσ (τ.1 s)) (hτ s)
  inv_mem' := fun {σ} hσ s => by
    change σ.1.symm s - s ∈ 𝔓
    rw [σ.2 (σ.1.symm s - s), map_sub, AlgEquiv.apply_symm_apply, ← neg_sub]
    exact 𝔓.neg_mem (hσ s)

/-- Ring homomorphism `S/𝔓 →+* S/𝔓` induced by `σ ∈ D(𝔓/𝔭)`. -/
def residueHom {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (𝔓 : Ideal S) (σ : decompGroup R S 𝔓) : (S ⧸ 𝔓) →+* (S ⧸ 𝔓) :=
  Ideal.Quotient.lift 𝔓 ((Ideal.Quotient.mk 𝔓).comp σ.1.toRingHom) (fun a ha => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact (σ.2 a).mp ha)

/-- Residue automorphism `S/𝔓 ≃+* S/𝔓` induced by `σ ∈ D(𝔓/𝔭)`. -/
def residueAuto {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (𝔓 : Ideal S) (σ : decompGroup R S 𝔓) : (S ⧸ 𝔓) ≃+* (S ⧸ 𝔓) where
  toFun := residueHom 𝔓 σ
  invFun := residueHom 𝔓 σ⁻¹
  left_inv x := by
    refine Quotient.inductionOn x fun s => ?_
    change Ideal.Quotient.mk 𝔓 (σ.1.symm (σ.1 s)) = Ideal.Quotient.mk 𝔓 s
    rw [AlgEquiv.symm_apply_apply]
  right_inv x := by
    refine Quotient.inductionOn x fun s => ?_
    change Ideal.Quotient.mk 𝔓 (σ.1 (σ.1.symm s)) = Ideal.Quotient.mk 𝔓 s
    rw [AlgEquiv.apply_symm_apply]
  map_mul' := (residueHom 𝔓 σ).map_mul
  map_add' := (residueHom 𝔓 σ).map_add

/-- Reduction group homomorphism `D(𝔓/𝔭) →* Aut(S/𝔓)`. -/
def redHom {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (𝔓 : Ideal S) : decompGroup R S 𝔓 →* ((S ⧸ 𝔓) ≃+* (S ⧸ 𝔓)) where
  toFun := residueAuto 𝔓
  map_one' := by
    ext x
    refine Quotient.inductionOn x fun s => ?_
    rfl
  map_mul' := fun σ τ => by
    ext x
    refine Quotient.inductionOn x fun s => ?_
    rfl

/-- `τ` acts on a finite set `B` of cardinality `e` as a single `e`-cycle. -/
def IsSingleCycle {G α : Type*} [Group G] [MulAction G α]
    (e : ℕ) (τ : G) (B : Finset α) : Prop :=
  B.card = e ∧
  (∀ x ∈ B, (τ ^ e) • x = x) ∧
  (∀ x ∈ B, ∀ t : ℕ, 0 < t → t < e → (τ ^ t) • x ≠ x) ∧
  (∀ x ∈ B, ∀ y ∈ B, ∃ t : ℕ, t < e ∧ (τ ^ t) • x = y)

/-- The biquadratic polynomial `x^4 - 10 x^2 + 1` over `ℚ[T]`. -/
def biquadPoly : Polynomial (Polynomial ℚ) :=
  Polynomial.X ^ 4 - Polynomial.C (10 : Polynomial ℚ) * Polynomial.X ^ 2 + 1

/-- Main theorem answering MathOverflow 262804:
1. General Dedekind theorem: `ker(redHom) = I(𝔓/𝔭)`, trivial inertia and equivariant root
   bijection under separable reduction, and single-cycle action on orbits when `D(𝔓/𝔭)` is cyclic.
2. Concrete failure of cyclic generation over `R = ℚ[T]` for `f(x) = x^4 - 10x^2 + 1` at `(T)`.
3. General Beckmann theorem: tame inertia is always cyclic (no finiteness needed on `R/𝔭`),
   exact `lcm` order and `(deg g_i)` disjoint `e_i`-cycles per factor, and explicit realization
   by `x^e - T` over `k[T]`. -/
theorem main :
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (𝔓 : Ideal S),
      (redHom (R := R) 𝔓).ker = inertiaGroup R S 𝔓) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (𝔓 : Ideal S)
      (roots : Finset S),
      (∀ σ : decompGroup R S 𝔓, ∀ α ∈ roots, σ.1 α ∈ roots) →
      (∀ σ : decompGroup R S 𝔓, (∀ α ∈ roots, σ.1 α = α) → σ = 1) →
      Set.InjOn (Ideal.Quotient.mk 𝔓) (roots : Set S) →
      (∀ σ ∈ inertiaGroup R S 𝔓, σ = 1) ∧
      Function.Injective (redHom (R := R) 𝔓) ∧
      (∀ σ : decompGroup R S 𝔓, ∀ α : S,
        Ideal.Quotient.mk 𝔓 (σ.1 α) = redHom (R := R) 𝔓 σ (Ideal.Quotient.mk 𝔓 α))) ∧
    (∀ (G α : Type) [Group G] [MulAction G α] (τ : G)
      (_ : ∀ g : G, ∃ k : ℤ, τ ^ k = g) (B : Finset α),
      (∀ g : G, ∀ x ∈ B, g • x ∈ B) →
      (∀ x ∈ B, ∀ y ∈ B, ∃ g : G, g • x = y) →
      IsSingleCycle B.card τ B) ∧
    (let 𝔭 : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X};
      Irreducible (biquadPoly.map (Ideal.Quotient.mk 𝔭)) ∧
      (biquadPoly.map (Ideal.Quotient.mk 𝔭)).natDegree = 4 ∧
      ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial ℚ) S)
        (𝔓 : Ideal S) (_ : 𝔓.IsMaximal) (roots : Finset S),
        Ideal.comap (algebraMap (Polynomial ℚ) S) 𝔓 = 𝔭 ∧
        roots.card = 4 ∧
        (∀ α ∈ roots, Polynomial.aeval α biquadPoly = 0) ∧
        Set.InjOn (Ideal.Quotient.mk 𝔓) (roots : Set S) ∧
        (∀ σ : decompGroup (Polynomial ℚ) S 𝔓, ∀ α ∈ roots, σ.1 α ∈ roots) ∧
        (∀ α ∈ roots, ∀ β ∈ roots,
          ∃ σ : decompGroup (Polynomial ℚ) S 𝔓, σ.1 α = β) ∧
        (∀ σ : decompGroup (Polynomial ℚ) S 𝔓, σ * σ = 1) ∧
        ¬ IsCyclic (decompGroup (Polynomial ℚ) S 𝔓) ∧
        (∀ σ : decompGroup (Polynomial ℚ) S 𝔓,
          ¬ ∃ α ∈ roots, σ.1 (σ.1 α) ≠ α)) ∧
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
      (𝔓 : Ideal S) [𝔓.IsMaximal] [Finite (inertiaGroup R S 𝔓)]
      (χ : inertiaGroup R S 𝔓 →* (S ⧸ 𝔓)ˣ),
      Function.Injective χ → IsCyclic (inertiaGroup R S 𝔓)) ∧
    (∀ (I α : Type) [Group I] [Finite I] [MulAction I α]
      (τ : I) (_ : ∀ g : I, ∃ k : ℤ, τ ^ k = g)
      (m : ℕ) (d e : Fin m → ℕ)
      (B : (i : Fin m) → Fin (d i) → Finset α),
      (∀ i, 1 ≤ d i) →
      (∀ i, 1 ≤ e i) →
      (∀ i j, (B i j).card = e i) →
      (∀ i j, ∀ g : I, ∀ x ∈ B i j, g • x ∈ B i j) →
      (∀ i j, ∀ x ∈ B i j, ∀ y ∈ B i j, ∃ g : I, g • x = y) →
      (∀ g : I, (∀ i j, ∀ x ∈ B i j, g • x = x) → g = 1) →
      (∀ i j, IsSingleCycle (e i) τ (B i j)) ∧
      Nat.card I = Finset.univ.lcm e) ∧
    (∀ (k : Type) [Field k] (e : ℕ) (ζ : k),
      1 ≤ e → ζ ^ e = 1 → (∀ t : ℕ, 0 < t → t < e → ζ ^ t ≠ 1) →
      ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra (Polynomial k) S)
        (𝔓 : Ideal S) (_ : 𝔓.IsMaximal) (roots : Finset S)
        (τ : inertiaGroup (Polynomial k) S 𝔓),
        Ideal.comap (algebraMap (Polynomial k) S) 𝔓 = Ideal.span {Polynomial.X} ∧
        roots.card = e ∧
        (∀ α ∈ roots, Polynomial.aeval α
          (Polynomial.X ^ e - Polynomial.C (Polynomial.X : Polynomial k)) = 0) ∧
        (∀ x ∈ roots, (τ.1.1 ^ e) x = x) ∧
        (∀ x ∈ roots, ∀ t : ℕ, 0 < t → t < e → (τ.1.1 ^ t) x ≠ x) ∧
        (∀ x ∈ roots, ∀ y ∈ roots, ∃ t : ℕ, t < e ∧ (τ.1.1 ^ t) x = y)) := by
  sorry

end

end OMA.S_mo_262804
