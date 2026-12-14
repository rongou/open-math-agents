import Mathlib.RingTheory.Nullstellensatz

/-!
# Algebraic Groups and Affine Schemes: Functor of Points vs Closed Points over an Algebraically Closed Field

Formalization of MathOverflow 365126:
When do morphisms of affine schemes (and affine group schemes) over a field `k` get determined by
their action on field-valued points or on `K`-points for an algebraically closed extension `K / k`,
how does the scheme-theoretic image relate to the Zariski closure of the image on `K`-points, and
what fails without reducedness, finite type, or when lifting properties beyond equality of morphisms?

We work contravariantly via commutative `k`-algebras (co-representing affine `k`-schemes):
- A `k`-algebra `A` represents `X = Spec A`, with `R`-points `X(R) = (A →ₐ[k] R)`.
- A morphism `F : Spec A → Spec B` is dual to `φ : B →ₐ[k] A`, inducing `F(R) : X(R) → Y(R)`
  via precomposition `x ↦ x.comp φ`.

The main theorem establishes five parts:
1. **Separation by field-valued points (OP's Proposition, generalized)**:
   For any reduced `k`-algebra `A` and any `k`-algebra `B`, two morphisms `φ, ψ : B →ₐ[k] A`
   are equal iff they agree on `L`-points for every field extension `L / k`.
2. **Separation by `K`-points for reduced finite-type schemes (Hilbert's Nullstellensatz)**:
   For any reduced finite-type `k`-algebra `A`, any `k`-algebra `B`, and any algebraically closed
   field extension `K / k`, two morphisms `φ, ψ : B →ₐ[k] A` are equal iff they agree on `K`-points.
3. **Scheme-theoretic image vs Zariski closure of the image on `K`-points**:
   For any morphism `φ : B →ₐ[k] A` with `A` reduced and of finite type over `k` and `K / k`
   algebraically closed, the ideal of functions in `B` vanishing on the image `{x.comp φ | x : A →ₐ[k] K}`
   equals `RingHom.ker φ.toRingHom`. Hence the `K`-points of the closed subscheme
   `Spec (B / ker φ)` coincide with the Zariski closure of the image of `X(K)` in `Y(K)`.
4. **Sharpness — non-reduced affine group schemes and non-finite-type reduced schemes**:
   - In characteristic `p > 0` (`p` prime), the finite-type affine group scheme
     `α_p = Spec (k[T] / (T^p))` has distinct `k`-algebra endomorphisms (identity vs trivial counit)
     that induce the exact same map on `L`-points for every field extension `L / k`.
   - In arbitrary characteristic, `Spec (k[T] / (T^2))` has distinct morphisms from `Spec k[T]`
     that agree on `L`-points for every field extension `L / k`.
   - Over an algebraically closed field `k`, the reduced `k`-algebra `FractionRing (Polynomial k)`
     has no `k`-points at all, so distinct morphisms from `k[T]` agree vacuously on `k`-points.
5. **Frobenius on `G_a`: bijective (and closed) on `k`-points, yet not an isomorphism of group schemes**:
   Over an algebraically closed field `k` of prime characteristic `p > 0`, the Frobenius
   endomorphism `φ : k[T] →ₐ[k] k[T]` (`T ↦ T^p`) preserves the additive group law on `R`-points
   for every `k`-algebra `R` and induces a bijection on `k`-points `G_a(k) → G_a(k)`, yet `φ` is not
   surjective (so Frobenius is not an isomorphism of group schemes) and fails to be injective on
   `R`-points for `R = k[T] / (T^p)`.
-/

namespace OMA.S_mo_365126

/-- The affine coordinate ring `k[T] / (T^n)` (gives dual numbers for `n = 2` and the
Frobenius kernel `α_p` for `n = p` in characteristic `p`). -/
abbrev TruncPoly (k : Type*) [Field k] (n : ℕ) : Type _ :=
  Polynomial k ⧸ Ideal.span ({Polynomial.X ^ n} : Set (Polynomial k))

/-- The canonical quotient `k`-algebra map `k[T] →ₐ[k] k[T] / (T^n)`. -/
noncomputable def truncPolyMk (k : Type*) [Field k] (n : ℕ) :
    Polynomial k →ₐ[k] TruncPoly k n :=
  Ideal.Quotient.mkₐ k (Ideal.span ({Polynomial.X ^ n} : Set (Polynomial k)))

/-- The counit `k[T] / (T^n) →ₐ[k] k` sending `T ↦ 0` (the identity point of `α_p`). -/
noncomputable def truncPolyCounit (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    TruncPoly k n →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span ({Polynomial.X ^ n} : Set (Polynomial k)))
    (Polynomial.aeval (0 : k)) (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨q, rfl⟩
      simp only [map_mul, map_pow, Polynomial.aeval_X, zero_pow (by omega : n ≠ 0), zero_mul])

/-- The trivial endomorphism `η ∘ ε : k[T] / (T^n) →ₐ[k] k[T] / (T^n)` sending `T ↦ 0`. -/
noncomputable def truncPolyTrivial (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    TruncPoly k n →ₐ[k] TruncPoly k n :=
  (Algebra.ofId k (TruncPoly k n)).comp (truncPolyCounit k hn)

/-- The Frobenius comorphism `k[T] →ₐ[k] k[T]` sending `T ↦ T^p`, dual to `F : G_a → G_a`. -/
noncomputable def frobGaComorphism (k : Type*) [Field k] (p : ℕ) :
    Polynomial k →ₐ[k] Polynomial k :=
  Polynomial.aeval (Polynomial.X ^ p)

/-- The additive group law on `R`-points of `G_a = Spec k[T]` corresponds to addition of
the image of `T` in `R`. -/
noncomputable def gaPointVal {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (x : Polynomial k →ₐ[k] R) : R :=
  x Polynomial.X

theorem main :
    -- Part 1: Reduced affine schemes are separated by field-valued points (OP's Proposition)
    (∀ (k : Type) [Field k] (A B : Type) [CommRing A] [Algebra k A] [IsReduced A]
      [CommRing B] [Algebra k B] (φ ψ : B →ₐ[k] A),
      φ = ψ ↔ ∀ (L : Type) [Field L] [Algebra k L] (x : A →ₐ[k] L), x.comp φ = x.comp ψ) ∧
    -- Part 2: Reduced finite-type affine schemes over k are separated by K-points (K = alg. closed)
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
      (A B : Type) [CommRing A] [Algebra k A] [IsReduced A] [Algebra.FiniteType k A]
      [CommRing B] [Algebra k B] (φ ψ : B →ₐ[k] A),
      φ = ψ ↔ ∀ (x : A →ₐ[k] K), x.comp φ = x.comp ψ) ∧
    -- Part 3: Vanishing ideal of image on K-points equals ker φ (scheme-theoretic image = Zariski closure)
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
      (A B : Type) [CommRing A] [Algebra k A] [IsReduced A] [Algebra.FiniteType k A]
      [CommRing B] [Algebra k B] (φ : B →ₐ[k] A),
      (∀ b : B, (∀ x : A →ₐ[k] K, x (φ b) = 0) ↔ b ∈ RingHom.ker φ.toRingHom) ∧
      (∀ y : B →ₐ[k] K,
        (RingHom.ker φ.toRingHom ≤ RingHom.ker y.toRingHom) ↔
        ∀ b : B, (∀ x : A →ₐ[k] K, x (φ b) = 0) → y b = 0)) ∧
    -- Part 4a: Non-reduced finite-type affine group scheme α_p in char p > 0
    (∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      let hp : 1 ≤ p := Nat.Prime.one_le (Fact.out : p.Prime)
      AlgHom.id k (TruncPoly k p) ≠ truncPolyTrivial k hp ∧
      (∀ (L : Type) [Field L] [Algebra k L] (x : TruncPoly k p →ₐ[k] L),
        x.comp (AlgHom.id k (TruncPoly k p)) = x.comp (truncPolyTrivial k hp))) ∧
    -- Part 4b: Dual numbers Spec(k[T]/(T^2)) in arbitrary characteristic
    (∀ (k : Type) [Field k],
      let φ₀ : Polynomial k →ₐ[k] TruncPoly k 2 :=
        (Algebra.ofId k (TruncPoly k 2)).comp (Polynomial.aeval (0 : k))
      let φ₁ : Polynomial k →ₐ[k] TruncPoly k 2 := truncPolyMk k 2
      φ₀ ≠ φ₁ ∧
      (∀ (L : Type) [Field L] [Algebra k L] (x : TruncPoly k 2 →ₐ[k] L),
        x.comp φ₀ = x.comp φ₁)) ∧
    -- Part 4c: Reduced non-finite-type scheme Spec(Frac(k[T])) over algebraically closed k has no k-points
    (∀ (k : Type) [Field k] [IsAlgClosed k],
      IsEmpty (FractionRing (Polynomial k) →ₐ[k] k) ∧
      ∃ φ ψ : Polynomial k →ₐ[k] FractionRing (Polynomial k),
        φ ≠ ψ ∧ ∀ x : FractionRing (Polynomial k) →ₐ[k] k, x.comp φ = x.comp ψ) ∧
    -- Part 5: Frobenius on G_a over algebraically closed k of char p > 0
    (∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
      (∀ (R : Type) [CommRing R] [Algebra k R] (x y : Polynomial k →ₐ[k] R),
        gaPointVal (x.comp (frobGaComorphism k p)) + gaPointVal (y.comp (frobGaComorphism k p)) =
          (gaPointVal x + gaPointVal y) ^ p) ∧
      Function.Bijective (fun x : Polynomial k →ₐ[k] k => x.comp (frobGaComorphism k p)) ∧
      ¬ Function.Surjective (frobGaComorphism k p) ∧
      ¬ Function.Injective
        (fun x : Polynomial k →ₐ[k] TruncPoly k p => x.comp (frobGaComorphism k p))) := by
  sorry

end OMA.S_mo_365126
