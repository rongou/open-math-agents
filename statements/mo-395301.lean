import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Lefschetz `sl_2` and Gross's theorem for minuscule Grassmannians

Formalizes the Lefschetz `sl_2` action on Hard Lefschetz graded vector spaces
and its explicit identification with the principal `sl_2` action on minuscule
representations of type `A` (MathOverflow 395301, B. H. Gross).

1. **General Hard Lefschetz `sl_2`-triple theorem**: Over any field `K` of
   characteristic `0`, let `H = ∀ j : Fin (2 * d + 1), V j` be a graded
   `K`-vector space with grading operator `gradingOp` acting by `(j - d)` on
   `V j`, and let `L : Module.End K H` be a degree-`+2` operator satisfying
   the Hard Lefschetz isomorphism `L^(d - k) : V k ≃ V (2 * d - k)` for all
   `0 ≤ k ≤ d`. Then there exists a unique Lie algebra representation
   `ρ : sl_2(K) →ₗ⁅K⁆ Module.End K H` sending `E ↦ L`, `H ↦ gradingOp`, and
   `F` to a degree-`-2` operator `Λ`.
2. **Gross's isomorphism for minuscule Grassmannians `Gr(k, m)`**: For every
   `m ≥ 1` and `k ≤ m`, setting `d = k * (m - k)`:
   - The Schubert-graded cohomology `H*(Gr(k, m), K)` (supported in even
     degrees `2 * (∑ i ∈ I, i - k(k-1)/2)` for `k`-element subsets
     `I ⊆ Fin m`) with the Pieri hyperplane operator `L` satisfies the Hard
     Lefschetz property.
   - The principal `sl_2` representation on `K^m` induces the principal `sl_2`
     action on the `k`-th minuscule representation `∧^k K^m`.
   - The canonical identification of Schubert classes with exterior basis
     vectors yields an `sl_2(K)`-equivariant `K`-linear isomorphism between
     `H*(Gr(k, m), K)` (with its unique Lefschetz `sl_2` action) and `∧^k K^m`
     (with the principal `sl_2` action).
-/

namespace OMA.S_mo_395301

universe u

open LieAlgebra.SpecialLinear

/-- A Lie algebra representation of `sl_2(K)` on a `K`-module `M`, i.e. a
`K`-Lie algebra homomorphism `sl (Fin 2) K →ₗ⁅K⁆ Module.End K M` with the
commutator bracket `[f, g] = f ∘ g - g ∘ f`. -/
abbrev Sl2Rep (K : Type u) [CommRing K] (M : Type u) [AddCommGroup M] [Module K M] : Type u :=
  @LieHom K (sl (Fin 2) K) (Module.End K M) _ _ _
    LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Standard `sl_2(K)` raising generator `E = !![0, 1; 0, 0]`. -/
def sl2E (K : Type u) [CommRing K] : sl (Fin 2) K :=
  ⟨!![0, 1; 0, 0], by simp [sl, Matrix.trace]⟩

/-- Standard `sl_2(K)` Cartan generator `H = !![1, 0; 0, -1]`. -/
def sl2H (K : Type u) [CommRing K] : sl (Fin 2) K :=
  ⟨!![1, 0; 0, -1], by simp [sl, Matrix.trace]⟩

/-- Standard `sl_2(K)` lowering generator `F = !![0, 0; 1, 0]`. -/
def sl2F (K : Type u) [CommRing K] : sl (Fin 2) K :=
  ⟨!![0, 0; 1, 0], by simp [sl, Matrix.trace]⟩

/-- The grading operator `H_op` acting on degree `j` by `(j - d) • id`. -/
def gradingOp (K : Type u) [CommRing K] (d : ℕ)
    (V : Fin (2 * d + 1) → Type u)
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] :
    Module.End K (∀ j : Fin (2 * d + 1), V j) where
  toFun v j := (((j.1 : ℤ) - (d : ℤ) : ℤ) : K) • v j
  map_add' v w := by funext j; simp [smul_add]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_smul, mul_comm]

/-- Predicate that a linear endomorphism of a graded space has degree `+2`. -/
def HasDegreePosTwo {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (L : Module.End K (∀ j : Fin (2 * d + 1), V j)) : Prop :=
  ∀ (j : Fin (2 * d + 1)) (v : V j) (i : Fin (2 * d + 1)),
    i.1 ≠ j.1 + 2 → L (Pi.single j v) i = 0

/-- Predicate that a linear endomorphism of a graded space has degree `-2`. -/
def HasDegreeNegTwo {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (Λ : Module.End K (∀ j : Fin (2 * d + 1), V j)) : Prop :=
  ∀ (j : Fin (2 * d + 1)) (v : V j) (i : Fin (2 * d + 1)),
    i.1 + 2 ≠ j.1 → Λ (Pi.single j v) i = 0

/-- The Hard Lefschetz property: for every `k ≤ d`, the `(d - k)`-th power
`L^(d - k)` induces a bijection from degree `k` to degree `2 * d - k`. -/
def IsHardLefschetz {K : Type u} [CommRing K] {d : ℕ}
    {V : Fin (2 * d + 1) → Type u}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (L : Module.End K (∀ j : Fin (2 * d + 1), V j)) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ d),
    Function.Bijective
      (fun v : V ⟨k, by omega⟩ =>
        (L ^ (d - k)) (Pi.single ⟨k, by omega⟩ v) ⟨2 * d - k, by omega⟩)

/-- The `k`-element subsets of `Fin m`, indexing both the Schubert basis of
`H*(Gr(k, m))` and the standard basis of the `k`-th minuscule representation
`∧^k K^m`. -/
abbrev KSubset (m k : ℕ) : Type :=
  {I : Finset (Fin m) // I.card = k}

/-- Cohomological degree `2 * (∑ i ∈ I, i - k(k - 1)/2)` of the Schubert class
indexed by `I : KSubset m k`. -/
def schubertDeg {m k : ℕ} (I : KSubset m k) : ℕ :=
  2 * ((∑ i ∈ I.1, i.1) - k * (k - 1) / 2)

/-- The degree-`j` homogeneous component of `H*(Gr(k, m), K)` spanned by
Schubert classes of degree `j`. -/
abbrev GrassmannCohomDeg (K : Type u) (m k : ℕ) (j : Fin (2 * (k * (m - k)) + 1)) : Type u :=
  {I : KSubset m k // schubertDeg I = j.1} → K

/-- The `k`-th exterior power `∧^k K^m` in the standard increasing basis
indexed by `KSubset m k`. -/
abbrev MinusculeSpace (K : Type u) (m k : ℕ) : Type u :=
  KSubset m k → K

/-- The Pieri hyperplane operator `L(e_I) = ∑_{i ∈ I, i+1 ∉ I} e_{(I \ {i}) ∪ {i+1}}`
on `MinusculeSpace K m k` (transported to `H*(Gr(k, m), K)` via the Schubert
degree decomposition). -/
def pieriMatrix (K : Type u) [CommRing K] (m k : ℕ) (I J : KSubset m k) : K :=
  if ∃ (i : Fin m) (hi : i.1 + 1 < m),
      i ∈ I.1 ∧ (⟨i.1 + 1, hi⟩ : Fin m) ∉ I.1 ∧
      J.1 = insert ⟨i.1 + 1, hi⟩ (I.1.erase i)
  then 1 else 0

/-- Principal `sl_2` lowering matrix on `∧^k K^m`:
`F(e_I) = ∑_{i ∈ I, i > 0, i-1 ∉ I} i(m - i) e_{(I \ {i}) ∪ {i-1}}`. -/
def principalFMatrix (K : Type u) [CommRing K] (m k : ℕ) (I J : KSubset m k) : K :=
  ∑ i ∈ I.1,
    if hi : 0 < i.1 then
      if (⟨i.1 - 1, by omega⟩ : Fin m) ∉ I.1 ∧
          J.1 = insert ⟨i.1 - 1, by omega⟩ (I.1.erase i)
      then ((i.1 * (m - i.1) : ℕ) : K) else 0
    else 0

/-- Principal `sl_2` Cartan weight on `e_I ∈ ∧^k K^m`:
`∑_{i ∈ I} (2i - (m - 1))`. -/
def principalHWeight {m k : ℕ} (I : KSubset m k) : ℤ :=
  ∑ i ∈ I.1, (2 * (i.1 : ℤ) - ((m : ℤ) - 1))

/-- Principal `sl_2` raising operator on `∧^k K^m`. -/
def principalE (K : Type u) [CommRing K] (m k : ℕ) :
    Module.End K (MinusculeSpace K m k) where
  toFun v J := ∑ I : KSubset m k, pieriMatrix K m k I J * v I
  map_add' v w := by funext J; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by funext J; simp [Finset.mul_sum, mul_left_comm]

/-- Principal `sl_2` Cartan operator on `∧^k K^m`. -/
def principalH (K : Type u) [CommRing K] (m k : ℕ) :
    Module.End K (MinusculeSpace K m k) where
  toFun v I := (principalHWeight I : K) • v I
  map_add' v w := by funext I; simp [mul_add]
  map_smul' a v := by
    funext I
    simp only [Pi.smul_apply, RingHom.id_apply, smul_smul, mul_comm]

/-- Principal `sl_2` lowering operator on `∧^k K^m`. -/
def principalF (K : Type u) [CommRing K] (m k : ℕ) :
    Module.End K (MinusculeSpace K m k) where
  toFun v J := ∑ I : KSubset m k, principalFMatrix K m k I J * v I
  map_add' v w := by funext J; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by funext J; simp [Finset.mul_sum, mul_left_comm]

/-- Main theorem for `mo-395301`:
(1) Every Hard Lefschetz graded vector space over a characteristic-`0` field
    carries a unique Lefschetz `sl_2` representation;
(2) For every minuscule Grassmannian `Gr(k, m)` (`k ≤ m`), the Pieri hyperplane
    operator on `H*(Gr(k, m), K)` satisfies Hard Lefschetz, and its unique
    Lefschetz `sl_2` module is explicitly isomorphic to the `k`-th minuscule
    representation `∧^k K^m` under the principal `sl_2` of `sl_m`. -/
theorem main :
    ∀ (K : Type u) [Field K] [CharZero K],
      -- (1) General Hard Lefschetz sl_2-triple existence and uniqueness
      (∀ (d : ℕ) (V : Fin (2 * d + 1) → Type u)
          [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
          (L : Module.End K (∀ j : Fin (2 * d + 1), V j)),
        HasDegreePosTwo L →
        IsHardLefschetz L →
        ∃! ρ : Sl2Rep K (∀ j : Fin (2 * d + 1), V j),
          ρ (sl2E K) = L ∧
          ρ (sl2H K) = gradingOp K d V ∧
          HasDegreeNegTwo (ρ (sl2F K))) ∧
      -- (2) Gross's theorem for minuscule Grassmannians Gr(k, m)
      (∀ (m k : ℕ), k ≤ m →
        ∃ (L : Module.End K (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j))
          (ρ_lef : Sl2Rep K (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j))
          (ρ_prin : Sl2Rep K (MinusculeSpace K m k))
          (Φ : (∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j) ≃ₗ[K]
            MinusculeSpace K m k),
          HasDegreePosTwo L ∧
          IsHardLefschetz L ∧
          ρ_lef (sl2E K) = L ∧
          ρ_lef (sl2H K) = gradingOp K (k * (m - k)) (GrassmannCohomDeg K m k) ∧
          HasDegreeNegTwo (ρ_lef (sl2F K)) ∧
          ρ_prin (sl2E K) = principalE K m k ∧
          ρ_prin (sl2H K) = principalH K m k ∧
          ρ_prin (sl2F K) = principalF K m k ∧
          (∀ (x : sl (Fin 2) K)
             (v : ∀ j : Fin (2 * (k * (m - k)) + 1), GrassmannCohomDeg K m k j),
            Φ (ρ_lef x v) = ρ_prin x (Φ v))) := by
  sorry

end OMA.S_mo_395301
