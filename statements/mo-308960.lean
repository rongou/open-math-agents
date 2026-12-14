import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Rat.Defs

/-!
# MathOverflow 308960: The different gradings of a graded ring, and their schemes

Given a commutative ring `A`, we study the family `G_A = { Proj(A, g) | g }` of projective
schemes arising from all `ℕ`-gradings `g` on `A`, how elements of `G_A` relate to one another,
and the algebraic/order structure on the space of gradings:

1. **General scaling invariance & monoid action** (arbitrary `[CommRing A]`): for every
   `ℕ`-grading `g` and every positive integer `m ≥ 1`, scaling degrees by `m` defines a
   multiplicative monoid action `ℕ₊ ↷ Grad(A)` that preserves the irrelevant ideal `A₊`,
   the homogeneous prime spectrum `Proj(A, g)`, and all degree-0 localizations identically.
2. **Irrelevant-ideal refinement preorder**: inclusion of irrelevant ideals `A₊(g₁) ⊆ A₊(g₂)`
   induces a canonical transfer of doubly homogeneous `Proj` points.
3. **Complete trichotomy for monomial `ℕ`-gradings on `ℚ[x, y]`**: every weight grading
   `w = (a, b) ∈ ℕ²` yields one of only three isomorphism types — `∅` when `a = b = 0`,
   `𝔸¹_ℚ` when exactly one weight is positive, and `ℙ¹_ℚ` for *all* positive weights
   `a > 0, b > 0` (witnessed by explicit chart isomorphisms `A_{(x)} ≃+* ℚ[t]`).
4. **Infinitude and birationality of `G_{ℚ[x, y, z]}`**: for `A = ℚ[x, y, z]`, the weighted
   projective planes `ℙ(1, 1, n) = Proj(ℚ[x, y, z], g_{(1, 1, n)})` (`n ≥ 1`) are all
   birational to `ℙ²_ℚ` (each chart `D₊(x)` has coordinate ring `ℚ[u, v]`), yet are
   pairwise non-isomorphic at their vertex chart `D₊(z)` because the Zariski cotangent
   space `𝔪_n / 𝔪_n²` has exact `ℚ`-dimension `n + 1`; moreover, for every `n ≥ 2` the
   chart ring `A_{(z)}` is singular and fails unique factorization.
-/

namespace OMA.S_mo_308960

/-- An `ℕ`-grading on a commutative ring `A`, given by its family of degree-`d` homogeneous
projections `g d : A → A`. -/
def isNatGrading {A : Type*} [CommRing A] (g : ℕ → A → A) : Prop :=
  (∀ d a b, g d (a + b) = g d a + g d b) ∧
  (∀ d e a, g d (g e a) = if d = e then g d a else 0) ∧
  (∀ a, ∃ N : ℕ, (∀ d, N ≤ d → g d a = 0) ∧ (Finset.range N).sum (fun d => g d a) = a) ∧
  g 0 1 = 1 ∧
  (∀ d i j a b, g d (g i a * g j b) = if d = i + j then g i a * g j b else 0)

/-- `a` is homogeneous of degree `d` with respect to `g`. -/
def isHomog {A : Type*} (g : ℕ → A → A) (d : ℕ) (a : A) : Prop :=
  g d a = a

/-- `a` lies in the irrelevant ideal `A₊(g) = ⨁_{d ≥ 1} A_d`, i.e., its degree-`0` part vanishes. -/
def isIrrelevant {A : Type*} [Zero A] (g : ℕ → A → A) (a : A) : Prop :=
  g 0 a = 0

/-- `P` is a point of `Proj(A, g)`: a homogeneous prime ideal of `A` not containing `A₊(g)`. -/
def isProjPoint {A : Type*} [CommRing A] (g : ℕ → A → A) (P : A → Prop) : Prop :=
  P 0 ∧
  (∀ a b, P a → P b → P (a + b)) ∧
  (∀ r a, P a → P (r * a)) ∧
  ¬ P 1 ∧
  (∀ a b, P (a * b) → P a ∨ P b) ∧
  (∀ a, P a → ∀ d, P (g d a)) ∧
  (∃ a, isIrrelevant g a ∧ ¬ P a)

/-- Scaling an `ℕ`-grading `g` by a positive integer `m`: placing `A_d` in degree `m * d`. -/
def scaleGrading {A : Type*} [Zero A] (m : ℕ) (g : ℕ → A → A) : ℕ → A → A :=
  fun d a => if d % m = 0 then g (d / m) a else 0

/-- The monomial `ℕ`-grading on `ℚ[x₀, …, x_{k-1}]` assigned by a weight vector `w : Fin k → ℕ`. -/
noncomputable def weightGrading {k : ℕ} (w : Fin k → ℕ) (d : ℕ)
    (p : MvPolynomial (Fin k) ℚ) : MvPolynomial (Fin k) ℚ :=
  p.support.sum fun m =>
    if (Finset.univ.sum fun i => w i * m i) = d then
      MvPolynomial.monomial m (MvPolynomial.coeff m p)
    else 0

/-- Evaluation `f(x, y) ↦ f(1, y)` from `ℚ[x, y]` to `ℚ[y]`. -/
noncomputable def eval2AtX1 : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 1 else Polynomial.X)

/-- Evaluation `f(x, y, z) ↦ f(1, u, v)` from `ℚ[x, y, z]` to `ℚ[u, v]`. -/
noncomputable def eval3AtX1 : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if i = 0 then 1 else if i = 1 then MvPolynomial.X 0 else MvPolynomial.X 1)

/-- Evaluation `f(x, y, z) ↦ f(x, y, 1)` from `ℚ[x, y, z]` to `ℚ[x, y]`. -/
noncomputable def eval3AtZ1 : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if i = 0 then MvPolynomial.X 0 else if i = 1 then MvPolynomial.X 1 else 1)

/-- Coordinate ring `A_{(x)}` of the affine chart `D₊(x)` of `Proj(ℚ[x, y], g_{(a, b)})`,
realized via `x = 1` as the subring of `ℚ[y]` supported on exponents `j` with `a ∣ b * j`. -/
noncomputable def chart2X (a b : ℕ) : Subring (Polynomial ℚ) where
  carrier := { p : Polynomial ℚ | ∀ j ∈ p.support, a ∣ b * j }
  zero_mem' := by simp
  one_mem' := by
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at hj
    by_cases h0 : j = 0
    · subst h0; simp
    · simp [h0] at hj
  add_mem' := by
    intro p q hp hq j hj
    rcases Finset.mem_union.mp (Polynomial.support_add hj) with h | h
    · exact hp j h
    · exact hq j h
  neg_mem' := by
    intro p hp j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_neg, neg_ne_zero,
      ← Polynomial.mem_support_iff] at hj
    exact hp j hj
  mul_mem' := by
    intro p q hp hq j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hj
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have h1 : x.1 ∈ p.support := Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h2 : x.2 ∈ q.support := Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    rw [← Finset.mem_antidiagonal.mp hx, mul_add]
    exact dvd_add (hp x.1 h1) (hq x.2 h2)

/-- Coordinate ring `A_{(z)}` of the affine chart `D₊(z)` of `ℙ(1, 1, n) = Proj(ℚ[x, y, z], g_{(1, 1, n)})`,
realized via `z = 1` as the `n`-th Veronese subring of `ℚ[x, y]` supported on monomials `x^i y^j`
with `n ∣ (i + j)`. -/
noncomputable def veroneseChart (n : ℕ) : Subring (MvPolynomial (Fin 2) ℚ) where
  carrier := { p : MvPolynomial (Fin 2) ℚ | ∀ m ∈ p.support, n ∣ (m 0 + m 1) }
  zero_mem' := by simp
  one_mem' := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    by_cases h0 : 0 = m
    · subst h0; simp
    · simp [h0] at hm
  add_mem' := by
    intro p q hp hq m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  neg_mem' := by
    intro p hp m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero,
      ← MvPolynomial.mem_support_iff] at hm
    exact hp m hm
  mul_mem' := by
    intro p q hp hq m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have h1 : x.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h2 : x.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    rw [← Finset.mem_antidiagonal.mp hx]
    have hadd : (x.1 + x.2) 0 + (x.1 + x.2) 1 = (x.1 0 + x.1 1) + (x.2 0 + x.2 1) := by
      simp [Finsupp.add_apply]
      omega
    rw [hadd]
    exact dvd_add (hp x.1 h1) (hq x.2 h2)

/-- The maximal ideal `𝔪_n ⊂ A_{(z)}` of the vertex `[0 : 0 : 1]` on `ℙ(1, 1, n)`. -/
def vertexIdeal (n : ℕ) (p : veroneseChart n) : Prop :=
  MvPolynomial.constantCoeff p.1 = 0

/-- Membership in the ideal square `𝔪_n² ⊂ A_{(z)}`. -/
def inVertexIdealSq (n : ℕ) (p : veroneseChart n) : Prop :=
  ∃ (s : Finset ℕ) (a b : ℕ → veroneseChart n),
    (∀ i ∈ s, vertexIdeal n (a i) ∧ vertexIdeal n (b i)) ∧
    p = s.sum (fun i => a i * b i)

theorem main :
    -- (1) General scaling invariance & monoid action on any commutative ring
    (∀ (A : Type) [CommRing A] (g : ℕ → A → A), isNatGrading g →
      scaleGrading 1 g = g ∧
      (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
        scaleGrading m₁ (scaleGrading m₂ g) = scaleGrading (m₁ * m₂) g) ∧
      (∀ m : ℕ, 1 ≤ m →
        isNatGrading (scaleGrading m g) ∧
        (∀ a, isIrrelevant (scaleGrading m g) a ↔ isIrrelevant g a) ∧
        (∀ P, isProjPoint (scaleGrading m g) P ↔ isProjPoint g P) ∧
        (∀ d f k a, isHomog g d f →
          isHomog (scaleGrading m g) (m * d) f ∧
          (isHomog (scaleGrading m g) (k * (m * d)) a ↔ isHomog g (k * d) a)))) ∧
    -- (2) Irrelevant-ideal inclusion preorder on gradings
    (∀ (A : Type) [CommRing A] (g₁ g₂ : ℕ → A → A),
      isNatGrading g₁ → isNatGrading g₂ →
      (∀ a, isIrrelevant g₁ a → isIrrelevant g₂ a) →
      ∀ P, isProjPoint g₁ P → (∀ a, P a → ∀ d, P (g₂ d a)) → isProjPoint g₂ P) ∧
    -- (3) Complete trichotomy for monomial `ℕ`-gradings on `ℚ[x, y]`
    (∀ w : Fin 2 → ℕ, isNatGrading (weightGrading w)) ∧
    (∀ P, ¬ isProjPoint (weightGrading (fun _ : Fin 2 => 0)) P) ∧
    (∀ a : ℕ, 1 ≤ a →
      (∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else 0)) P →
        ¬ P (MvPolynomial.X 0)) ∧
      (∀ p : Polynomial ℚ, p ∈ chart2X a 0)) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) P →
        ¬ P (MvPolynomial.X 0) ∨ ¬ P (MvPolynomial.X 1)) ∧
      (∀ p : Polynomial ℚ, p ∈ chart2X a b ↔
        ∃ (k : ℕ) (f : MvPolynomial (Fin 2) ℚ),
          isHomog (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) (k * a) f ∧
          eval2AtX1 f = p) ∧
      Nonempty (chart2X a b ≃+* Polynomial ℚ)) ∧
    -- (4) Infinitude, birationality, exact cotangent dimension, and singularity on `ℚ[x, y, z]`
    (∀ w : Fin 3 → ℕ, isNatGrading (weightGrading w)) ∧
    (∀ n : ℕ, 1 ≤ n →
      -- Birationality: chart `D₊(x)` of `ℙ(1, 1, n)` is `𝔸²_ℚ`
      (∀ p : MvPolynomial (Fin 2) ℚ,
        ∃ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ),
          isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) k f ∧
          eval3AtX1 f = p) ∧
      -- Exact chart bridge for `D₊(z)`
      (∀ p : MvPolynomial (Fin 2) ℚ, p ∈ veroneseChart n ↔
        ∃ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ),
          isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) (k * n) f ∧
          eval3AtZ1 f = p) ∧
      -- Exact Zariski cotangent dimension `dim_ℚ (𝔪_n / 𝔪_n²) = n + 1`
      (∃ φ : veroneseChart n → (Fin (n + 1) → ℚ),
        (∀ p q, φ (p + q) = φ p + φ q) ∧
        (∀ (c : ℚ) (p : veroneseChart n),
          φ (⟨MvPolynomial.C c, by
            intro m hm
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
            by_cases h0 : 0 = m
            · subst h0; simp
            · simp [h0] at hm⟩ * p) = fun i => c * φ p i) ∧
        (∀ v : Fin (n + 1) → ℚ, ∃ p : veroneseChart n, vertexIdeal n p ∧ φ p = v) ∧
        (∀ p : veroneseChart n, vertexIdeal n p → (φ p = 0 ↔ inVertexIdealSq n p)))) ∧
    -- Pairwise non-isomorphism of vertex charts across all `n ≥ 1`
    (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
      ∀ e : veroneseChart n₁ ≃+* veroneseChart n₂,
        (∀ p, vertexIdeal n₂ (e p) ↔ vertexIdeal n₁ p) → n₁ = n₂) ∧
    -- Failure of unique factorization for every singular surface `ℙ(1, 1, n)` (`n ≥ 2`)
    (∀ n : ℕ, 2 ≤ n →
      ∃ a b c d : veroneseChart n,
        a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
        ¬ IsUnit a ∧ ¬ IsUnit b ∧ ¬ IsUnit c ∧ ¬ IsUnit d ∧
        (∀ u v : veroneseChart n, a = u * v → IsUnit u ∨ IsUnit v) ∧
        (∀ u v : veroneseChart n, b = u * v → IsUnit u ∨ IsUnit v) ∧
        (∀ u v : veroneseChart n, c = u * v → IsUnit u ∨ IsUnit v) ∧
        (∀ u v : veroneseChart n, d = u * v → IsUnit u ∨ IsUnit v) ∧
        a * b = c * d ∧ ¬ (a ∣ c) ∧ ¬ (a ∣ d)) := by
  sorry

end OMA.S_mo_308960
