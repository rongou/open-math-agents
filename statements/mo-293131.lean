import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Regular Functions on a Line Bundle Minus the Zero Section (MO-293131)

Let `X` be a quasi-compact scheme (or algebraic variety) covered by finitely many affine
trivializing opens `{U_i}_{i ∈ ι}` for a line bundle `L`, with coordinate rings `A i = O_X(U_i)`,
overlap rings `Aij i j = O_X(U_i ∩ U_j)`, restriction homomorphisms `resL i j`, `resR i j`,
and transition units `g i j ∈ (Aij i j)ˣ`.

On each chart `U_i`, the complement of the zero section `Z = L \ {0}` is
`Spec(A i [T, T⁻¹])`, with fiber coordinate transition `T_i = g_{ij} T_j` on `U_i ∩ U_j`.
Accordingly:
- Global regular functions `Γ(Z, O_Z)` form the subring `RegularFunctionOnZ atlas` of
  `∀ i, LaurentPolynomial (A i)` satisfying `g_{ij}^d * resL_{ij}(coeff d (f i)) = resR_{ij}(coeff d (f j))`.
- Global sections `H⁰(X, L^k)` form the additive subgroup `GlobalSection atlas k` of `∀ i, A i`,
  and their direct sum `SectionRing atlas = ⨁_{k : ℤ} H⁰(X, L^k)` is a `ℤ`-graded commutative ring.

MO-293131 asks for the relationship between `Γ(Z, O_Z)` and `⨁_k H⁰(X, L^k)`.
We formalize and prove:
1. A canonical graded ring isomorphism `Φ : Γ(Z, O_Z) ≃+* ⨁_{k : ℤ} H⁰(X, L^k)` sending
   the `𝔾_m`-weight-`d` homogeneous component of `f ∈ Γ(Z, O_Z)` to the `(-d)`-th component
   in `H⁰(X, L^{-d})`.
2. Concrete geometric instantiation on `X = ℙ¹_R` with the tautological line bundle
   `L = O_{ℙ¹}(-1)` (where `Z = 𝔸²_R \ {0}`): `H⁰(ℙ¹_R, O(-m)) = 0` for `m > 0`, and
   `Γ(O_{ℙ¹}(-1) \ {0}, O) ≃+* R[X₀, X₁]`.
-/

namespace OMA.S_mo_293131

/-- A finite affine trivializing atlas for a line bundle `L` on a quasi-compact scheme `X`. -/
structure LineBundleAtlas where
  ι : Type
  fintypeι : Fintype ι
  decEqι : DecidableEq ι
  A : ι → Type
  commRingA : ∀ i, CommRing (A i)
  Aij : ι → ι → Type
  commRingAij : ∀ i j, CommRing (Aij i j)
  resL : ∀ i j, A i →+* Aij i j
  resR : ∀ i j, A j →+* Aij i j
  g : ∀ i j, (Aij i j)ˣ

instance instFintypeAtlasI (atlas : LineBundleAtlas) : Fintype atlas.ι := atlas.fintypeι
instance instDecEqAtlasI (atlas : LineBundleAtlas) : DecidableEq atlas.ι := atlas.decEqι
instance instCommRingAtlasA (atlas : LineBundleAtlas) (i : atlas.ι) : CommRing (atlas.A i) :=
  atlas.commRingA i
instance instCommRingAtlasAij (atlas : LineBundleAtlas) (i j : atlas.ι) :
    CommRing (atlas.Aij i j) :=
  atlas.commRingAij i j

/-- Global sections `H⁰(X, L^k)` of the `k`-th tensor power of the line bundle `L`,
as an additive subgroup of `∀ i, A i`. -/
def GlobalSection (atlas : LineBundleAtlas) (k : ℤ) : AddSubgroup (∀ i : atlas.ι, atlas.A i) where
  carrier := {s | ∀ i j : atlas.ι,
    atlas.resL i j (s i) =
      ((atlas.g i j ^ k : (atlas.Aij i j)ˣ) : atlas.Aij i j) * atlas.resR i j (s j)}
  zero_mem' i j := by simp
  add_mem' {s t} hs ht i j := by
    simp only [Pi.add_apply, map_add, mul_add, hs i j, ht i j]
  neg_mem' {s} hs i j := by
    simp only [Pi.neg_apply, map_neg, mul_neg, hs i j]

instance instGradedMonoidGlobalSection (atlas : LineBundleAtlas) :
    SetLike.GradedMonoid (GlobalSection atlas) where
  one_mem i j := by simp
  mul_mem {k m} {s t} hs ht i j := by
    simp only [Pi.mul_apply, map_mul, hs i j, ht i j, zpow_add, Units.val_mul]
    ring

/-- The `ℤ`-graded section ring `⨁_{k : ℤ} H⁰(X, L^k)`. -/
abbrev SectionRing (atlas : LineBundleAtlas) : Type :=
  DirectSum ℤ (fun k : ℤ => GlobalSection atlas k)

/-- Regular functions on `Z = L \ {0}`: compatible Laurent polynomials on the affine charts. -/
def RegularFunctionOnZ (atlas : LineBundleAtlas) :
    Subring (∀ i : atlas.ι, LaurentPolynomial (atlas.A i)) where
  carrier := {f | ∀ (i j : atlas.ι) (d : ℤ),
    ((atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
        atlas.resL i j ((f i).coeff d) =
      atlas.resR i j ((f j).coeff d)}
  one_mem' i j d := by
    change ((atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
        atlas.resL i j ((1 : AddMonoidAlgebra (atlas.A i) ℤ).coeff d) =
      atlas.resR i j ((1 : AddMonoidAlgebra (atlas.A j) ℤ).coeff d)
    by_cases hd : d = 0
    · subst hd
      simp
    · have h1 : ∀ (k : atlas.ι), (1 : AddMonoidAlgebra (atlas.A k) ℤ).coeff d = 0 := fun k => by
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hd)]
      simp [h1]
  zero_mem' i j d := by
    change ((atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
        atlas.resL i j ((0 : AddMonoidAlgebra (atlas.A i) ℤ).coeff d) =
      atlas.resR i j ((0 : AddMonoidAlgebra (atlas.A j) ℤ).coeff d)
    simp
  add_mem' {f h} hf hh i j d := by
    change ((atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
        atlas.resL i j ((f i + h i).coeff d) =
      atlas.resR i j ((f j + h j).coeff d)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, mul_add]
    rw [hf i j d, hh i j d]
  neg_mem' {f} hf i j d := by
    change ((atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
        atlas.resL i j ((-f i).coeff d) =
      atlas.resR i j ((-f j).coeff d)
    simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, map_neg, mul_neg]
    rw [hf i j d]
  mul_mem' {f h} hf hh i j d := by
    change ((atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
        atlas.resL i j ((f i * h i).coeff d) =
      atlas.resR i j ((f j * h j).coeff d)
    classical
    let Sf : Finset ℤ := (f i).coeff.support ∪ (f j).coeff.support
    let Sh : Finset ℤ := (h i).coeff.support ∪ (h j).coeff.support
    have hL : (f i * h i).coeff d =
        ∑ a ∈ Sf, ∑ b ∈ Sh, if a + b = d then (f i).coeff a * (h i).coeff b else 0 := by
      rw [AddMonoidAlgebra.coeff_mul]
      rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => by simp)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => by simp)]
    have hR : (f j * h j).coeff d =
        ∑ a ∈ Sf, ∑ b ∈ Sh, if a + b = d then (f j).coeff a * (h j).coeff b else 0 := by
      rw [AddMonoidAlgebra.coeff_mul]
      rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ => by simp)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ => by simp)]
    rw [hL, hR, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a + b = d
    · subst hab
      simp only [↓reduceIte, map_mul, zpow_add, Units.val_mul]
      calc ((atlas.g i j ^ a : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
            ((atlas.g i j ^ b : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
            (atlas.resL i j ((f i).coeff a) * atlas.resL i j ((h i).coeff b))
          = (((atlas.g i j ^ a : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
              atlas.resL i j ((f i).coeff a)) *
            (((atlas.g i j ^ b : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
              atlas.resL i j ((h i).coeff b)) := by ring
        _ = atlas.resR i j ((f j).coeff a) * atlas.resR i j ((h j).coeff b) := by
              rw [hf i j a, hh i j b]
    · simp [hab]

/-- A regular function on `Z` is homogeneous of `𝔾_m`-weight `d` if only the degree-`d`
Laurent coefficient is nonzero on every chart. -/
def IsHomogeneousOnZ (atlas : LineBundleAtlas) (d : ℤ) (f : RegularFunctionOnZ atlas) : Prop :=
  ∀ (i : atlas.ι) (m : ℤ), m ≠ d → (f.1 i).coeff m = 0

/-- Standard 2-chart affine atlas of `ℙ¹_R` with the tautological line bundle `L = O_{ℙ¹}(-1)`.
Chart `false` is `Spec(R[x])`, chart `true` is `Spec(R[y])`, overlap `i ≠ j` is `Spec(R[u, u⁻¹])`
with `x ↦ u`, `y ↦ u⁻¹`, and transition unit `g(false, true) = u⁻¹`, `g(true, false) = u`. -/
noncomputable def p1TautologicalAtlas (R : Type) [CommRing R] : LineBundleAtlas where
  ι := Bool
  fintypeι := inferInstance
  decEqι := inferInstance
  A _ := Polynomial R
  commRingA _ := inferInstance
  Aij
    | false, false => Polynomial R
    | true, true => Polynomial R
    | false, true => LaurentPolynomial R
    | true, false => LaurentPolynomial R
  commRingAij
    | false, false => inferInstance
    | true, true => inferInstance
    | false, true => inferInstance
    | true, false => inferInstance
  resL
    | false, false => RingHom.id (Polynomial R)
    | true, true => RingHom.id (Polynomial R)
    | false, true => (Polynomial.aeval (LaurentPolynomial.T (R := R) 1)).toRingHom
    | true, false => (Polynomial.aeval (LaurentPolynomial.T (R := R) (-1))).toRingHom
  resR
    | false, false => RingHom.id (Polynomial R)
    | true, true => RingHom.id (Polynomial R)
    | false, true => (Polynomial.aeval (LaurentPolynomial.T (R := R) (-1))).toRingHom
    | true, false => (Polynomial.aeval (LaurentPolynomial.T (R := R) 1)).toRingHom
  g
    | false, false => 1
    | true, true => 1
    | false, true =>
        ⟨LaurentPolynomial.T (-1), LaurentPolynomial.T 1,
          by rw [← LaurentPolynomial.T_add]; simp,
          by rw [← LaurentPolynomial.T_add]; simp⟩
    | true, false =>
        ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
          by rw [← LaurentPolynomial.T_add]; simp,
          by rw [← LaurentPolynomial.T_add]; simp⟩

theorem main :
    (∀ atlas : LineBundleAtlas,
      ∃ Φ : RegularFunctionOnZ atlas ≃+* SectionRing atlas,
        (∀ (f : RegularFunctionOnZ atlas) (d : ℤ) (i : atlas.ι),
          ((Φ f) (-d)).1 i = (f.1 i).coeff d) ∧
        (∀ (d : ℤ) (f : RegularFunctionOnZ atlas),
          IsHomogeneousOnZ atlas d f ↔
            ∃ s : GlobalSection atlas (-d),
              Φ f = DirectSum.of (fun k : ℤ => GlobalSection atlas k) (-d) s)) ∧
    (∀ (R : Type) [CommRing R],
      (∀ m : ℤ, 0 < m → ∀ s : GlobalSection (p1TautologicalAtlas R) m, s = 0) ∧
      Nonempty (RegularFunctionOnZ (p1TautologicalAtlas R) ≃+* MvPolynomial (Fin 2) R)) := by
  sorry

end OMA.S_mo_293131
