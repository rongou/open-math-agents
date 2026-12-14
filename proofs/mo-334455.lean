import OMAStatements.S_mo_334455
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Algebra

/-
Crux (projective curve degrees for the quintic projection).
For every universe u and every homogeneous quintic G over ℂ in four
variables, let F be a homogeneous polynomial of degree 625 over ℂ in
five variables with F(0, 0, 0, 0, 1) ≠ 0 such that
F(X₀⁵, X₁⁵, X₂⁵, X₃⁵, X₄) equals the product, over all four-tuples
(t₀,t₁,t₂,t₃) of complex fifth roots of unity, of
X₄ − G(t₀ X₀, t₁ X₁, t₂ X₂, t₃ X₃).
Suppose that for every finite extension K ⊆ L of fields in universe u
over ℂ and every x : Fin 4 → L and k : Fin 4, if x k = 1, the x l generate
L as a K-algebra, every (x l)⁵ belongs to K, and G(x) belongs to K,
then [L : K] ≤ 4. For every homogeneous prime Q of height three
containing F, there exists an integer d divisible by five such that
for all sufficiently large j : ℕ, the dimension over ℂ of the
degree-(j+1) piece of S/Q minus that of the degree-j piece equals d.
-/

namespace OMA.MO334455

open OMA.S_mo_334455
open AlgebraicGeometry MvPolynomial HomogeneousLocalization DirectSum IsLocalRing

noncomputable section

universe u

private abbrev HGrade (σ : Type*) := MvPolynomial.homogeneousSubmodule σ ℂ

private instance (σ : Type*) : GradedAlgebra (HGrade σ) := MvPolynomial.gradedAlgebra

private def gradedDimension {σ : Type*} (J : Ideal (MvPolynomial σ ℂ)) (n : ℕ) : ℕ :=
  Module.finrank ℂ ((HGrade σ n).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap)

private instance gradedDimension_finite {σ : Type*} [Finite σ]
    (J : Ideal (MvPolynomial σ ℂ)) (n : ℕ) :
    Module.Finite ℂ ((HGrade σ n).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg (σ := σ) (R := ℂ) n).map _)

private abbrev I := ULift.{u} (Fin 5)
private abbrev S := MvPolynomial (ULift.{u} (Fin 5)) ℂ
private abbrev grading := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 5)) ℂ
private abbrev OpenRing (F : S) := HomogeneousLocalization.Away grading F

private abbrev ProjectivePoint (i : ℕ) :=
  {q : PrimeSpectrum S // q.asIdeal.IsHomogeneous grading ∧ q.asIdeal.height = i}

private abbrev ProjectiveCycles (i : ℕ) := ProjectivePoint i →₀ ℤ

private abbrev hilbertFunction (Q : Ideal S) (j : ℕ) : ℕ := gradedDimension Q j

private def hilbertDifference (Q : Ideal S) (j : ℕ) : ℤ :=
  (hilbertFunction Q (j + 1) : ℤ) - hilbertFunction Q j

private def curveDegree (Q : ProjectivePoint 3) : ℤ := by
  classical
  exact if h : ∃ d, ∀ᶠ j in Filter.atTop, hilbertDifference Q.1.asIdeal j = d
    then Classical.choose h else 0

private def lastPoint (j : ULift.{u} (Fin 5)) : ℂ := if j.down = 4 then 1 else 0

private theorem fivePointInterpolation {K : Type*} [Field K] {k : Fin 4}
    (x : Fin 5 → Fin 4 → K) (hinj : Function.Injective x) (hnormal : ∀ i, x i k = 1)
    (y : Fin 5 → K) :
    ∃ G : MvPolynomial (Fin 4) K, G.IsHomogeneous 5 ∧ ∀ i, eval (x i) G = y i := by
  classical
  have hdifferent (i j : Fin 5) (h : i ≠ j) : ∃ l, x i l ≠ x j l := by
    by_contra! hsame
    exact h (hinj (funext hsame))
  let coord (i j : Fin 5) : Fin 4 :=
    if h : i ≠ j then Classical.choose (hdifferent i j h) else k
  have hcoord (i j : Fin 5) (h : i ≠ j) : x i (coord i j) ≠ x j (coord i j) := by
    simpa [coord, h] using Classical.choose_spec (hdifferent i j h)
  let linear (i j : Fin 5) : MvPolynomial (Fin 4) K :=
    X (coord i j) - C (x j (coord i j)) * X k
  have hlinear (i j : Fin 5) : (linear i j).IsHomogeneous 1 :=
    (isHomogeneous_X K _).sub (isHomogeneous_C_mul_X _ _)
  have heval (i j l : Fin 5) : eval (x l) (linear i j) = x l (coord i j) - x j (coord i j) := by
    simp [linear, hnormal]
  let basis (i : Fin 5) : MvPolynomial (Fin 4) K :=
    X k * ∏ j ∈ Finset.univ.erase i, linear i j
  have hbasis (i : Fin 5) : (basis i).IsHomogeneous 5 := by
    have hp := IsHomogeneous.prod (Finset.univ.erase i) (linear i) (fun _ ↦ 1)
      (fun j _ ↦ hlinear i j)
    simpa [basis] using (isHomogeneous_X K k).mul hp
  have hdiag (i : Fin 5) : eval (x i) (basis i) ≠ 0 := by
    simp only [basis, map_mul, map_prod, eval_X, hnormal, one_mul, Finset.prod_ne_zero_iff]
    intro j hj
    rw [heval]
    exact sub_ne_zero.mpr (hcoord i j (Finset.ne_of_mem_erase hj).symm)
  have hoff (i j : Fin 5) (hij : j ≠ i) : eval (x j) (basis i) = 0 := by
    simp only [basis, map_mul, map_prod, eval_X, hnormal, one_mul]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
      (by simp [heval])
  let term (i : Fin 5) := C (y i / eval (x i) (basis i)) * basis i
  refine ⟨∑ i, term i, IsHomogeneous.sum _ _ _ (fun i _ ↦ (hbasis i).C_mul _), ?_⟩
  intro i
  rw [map_sum, Finset.sum_eq_single i]
  · simp [term, hdiag]
  · intro j _ hji
    simp [term, hoff j i hji.symm]
  · simp

private abbrev QuinticMonomial := {d : Fin 4 →₀ ℕ // d.degree = 5}

private noncomputable instance : Fintype QuinticMonomial :=
  (Finsupp.finite_of_degree_eq 5).fintype

private theorem evalQuintic_sum {K : Type*} [Field K]
    (x : Fin 4 → K) (G : MvPolynomial (Fin 4) K) (hG : G.IsHomogeneous 5) :
    eval x G = ∑ d : QuinticMonomial, coeff d.1 G * d.1.prod (fun l e ↦ x l ^ e) := by
  classical
  conv_lhs => rw [G.as_sum, map_sum]
  simp only [eval_monomial]
  apply Finset.sum_bij_ne_zero (fun d hd _ ↦ ⟨d, by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hG (mem_support_iff.mp hd)⟩)
  · simp
  · intro a ha hza b hb hzb hab
    exact congrArg Subtype.val hab
  · intro d _ hd
    refine ⟨d.1, ?_, hd, rfl⟩
    exact mem_support_iff.mpr (fun he ↦ hd (by rw [he, zero_mul]))
  · simp

private theorem quinticDifferencesSpan {K : Type*} [Field K] {k : Fin 4}
    (x : Fin 5 → Fin 4 → K) (hinj : Function.Injective x) (hnormal : ∀ i, x i k = 1) :
    Submodule.span K (Set.range (fun (d : QuinticMonomial) (i : Fin 4) ↦
      d.1.prod (fun l e ↦ x i.succ l ^ e) - d.1.prod (fun l e ↦ x 0 l ^ e))) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨G, hG, heval⟩ := fivePointInterpolation x hinj hnormal (Fin.cases 0 y)
  have hy (i : Fin 4) : y i = eval (x i.succ) G - eval (x 0) G := by simp [heval]
  let v (d : QuinticMonomial) (i : Fin 4) :=
    d.1.prod (fun l e ↦ x i.succ l ^ e) - d.1.prod (fun l e ↦ x 0 l ^ e)
  have hsum : y = ∑ d, coeff d.1 G • v d := by
    ext i
    simp only [hy, evalQuintic_sum _ G hG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
      mul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  exact Submodule.sum_mem _ (fun d _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩))
open Cardinal

private theorem spanElimination {K : Type*} [Field K] (L : Subfield K)
    {D : Type*} [Fintype D] (v : D → Fin 4 → L)
    (hspan : Submodule.span L (Set.range v) = ⊤)
    (c : D → K) (hvan : ∀ i : Fin 4, ∑ d, c d * (v d i : K) = 0) :
    ∃ t : Set D, ∃ (_ : Fintype t), Fintype.card t = 4 ∧
      ∀ E : Subfield K, L ≤ E → (∀ d ∉ t, c d ∈ E) → ∀ d, c d ∈ E := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' L v
  let t := Set.range a
  let e : κ ≃ t := Equiv.ofInjective a ha
  let B : Module.Basis κ L (Fin 4 → L) := Module.Basis.mk hi (by rw [hs, hspan])
  letI : Fintype κ := Fintype.ofInjective a ha
  letI : Fintype t := Fintype.ofEquiv κ e
  refine ⟨t, inferInstance, ?_, ?_⟩
  · rw [← Fintype.card_congr e, ← Module.finrank_eq_card_basis B, Module.finrank_pi]
    exact Fintype.card_fin 4
  · intro E hLE hc d
    by_cases hd : d ∈ t
    · obtain ⟨j, rfl⟩ := hd
      let f := B.coord j
      have hfun (w : Fin 4 → L) : f w = ∑ i, w i * f (Pi.single i 1) := by
        have hw : (∑ i, w i • Pi.single i (1 : L)) = w := by
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj
            simp [hj, Ne.symm hj]
          · simp
        have hh := congrArg f hw
        simp only [map_sum, map_smul, smul_eq_mul] at hh
        exact hh.symm
      have hsum : ∑ d, c d * (f (v d) : K) = 0 := by
        calc
          _ = ∑ i, (f (Pi.single i 1) : K) * ∑ d, c d * (v d i : K) := by
            have hf (d : D) : (f (v d) : K) =
                ∑ i, (v d i : K) * (f (Pi.single i 1) : K) := by
              change L.subtype (f (v d)) = _
              rw [hfun (v d), map_sum]
              simp only [map_mul, Subfield.subtype_apply]
            simp only [hf, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun d _ ↦ by ring))
          _ = 0 := by simp [hvan]
      have hcoord (j' : κ) : f (v (a j')) = if j' = j then 1 else 0 := by
        rw [← show B j' = v (a j') by exact Module.Basis.mk_apply hi _ _]
        by_cases h : j' = j <;> simp [f, h, Ne.symm, Module.Basis.coord_apply]
      have hself : c (a j) * (f (v (a j)) : K) = c (a j) := by simp [hcoord]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a j)), hself] at hsum
      have hsE : (∑ d ∈ Finset.univ.erase (a j), c d * (f (v d) : K)) ∈ E := by
        apply E.sum_mem
        intro d hd
        by_cases hdt : d ∈ t
        · obtain ⟨j', rfl⟩ := hdt
          have hj' : j' ≠ j := fun he ↦ (Finset.ne_of_mem_erase hd) (congrArg a he)
          simp [hcoord, hj']
        · exact E.mul_mem (hc d hdt) (hLE (f (v d)).property)
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact E.neg_mem hsE
    · exact hc d hd

open scoped IntermediateField.algebraAdjoinAdjoin

private theorem noFiveInQuinticFiber {K : Type*} [Field K] [CharZero K] {k : Fin 4}
    (c : QuinticMonomial → K) (hc : AlgebraicIndependent ℚ c)
    (x : Fin 5 → Fin 4 → K) (hinj : Function.Injective x) (hnormal : ∀ i, x i k = 1)
    (hpow : ∀ i l, (x i l) ^ 5 = (x 0 l) ^ 5)
    (hvalue : ∀ i : Fin 4,
      ∑ d : QuinticMonomial, c d *
        (d.1.prod (fun l e ↦ x i.succ l ^ e) - d.1.prod (fun l e ↦ x 0 l ^ e)) = 0) :
    False := by
  classical
  let Xs := Set.range fun q : Fin 5 × Fin 4 ↦ x q.1 q.2
  let L := (IntermediateField.adjoin ℚ Xs).toSubfield
  let xL (i : Fin 5) (l : Fin 4) : L :=
    ⟨x i l, IntermediateField.subset_adjoin ℚ Xs ⟨(i, l), rfl⟩⟩
  let v (d : QuinticMonomial) (i : Fin 4) :=
    d.1.prod (fun l e ↦ xL i.succ l ^ e) - d.1.prod (fun l e ↦ xL 0 l ^ e)
  have hvspan : Submodule.span L (Set.range v) = ⊤ := by
    apply quinticDifferencesSpan xL
    · intro i j hij
      apply hinj
      funext l
      exact congrArg (fun f : Fin 4 → L ↦ (f l : K)) hij
    · intro i
      exact Subtype.ext (hnormal i)
  obtain ⟨t, htinst, ht, helim⟩ := spanElimination L v hvspan c (by
    intro i
    convert hvalue i using 1
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    change L.subtype (v d i) = _
    simp only [v, map_sub, map_finsuppProd, map_pow, Subfield.subtype_apply, xL])
  letI : Fintype t := htinst
  let C₀ := Set.range fun d : ↥(tᶜ : Set QuinticMonomial) ↦ c d.1
  let X₀ := Set.range fun l : {l : Fin 4 // l ≠ k} ↦ x 0 l.1
  let T := X₀ ∪ C₀
  let A := IntermediateField.adjoin ℚ T
  let E := (algebraicClosure A K).toSubfield
  have hcontains {z : K} (hz : z ∈ T) : z ∈ E := by
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
      (⟨z, IntermediateField.subset_adjoin ℚ T hz⟩ : A))
  have hL : L ≤ E := by
    change IntermediateField.adjoin ℚ Xs ≤ (algebraicClosure A K).restrictScalars ℚ
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i, l⟩, rfl⟩
    have hb : x 0 l ∈ A := by
      by_cases hl : l = k
      · simpa [hl, hnormal] using A.one_mem
      exact IntermediateField.subset_adjoin ℚ T (Or.inl ⟨⟨l, hl⟩, rfl⟩)
    let b : A := ⟨x 0 l, hb⟩
    refine mem_algebraicClosure_iff.mpr ⟨Polynomial.X ^ 5 - Polynomial.C (b ^ 5),
      Polynomial.X_pow_sub_C_ne_zero (by decide) _, ?_⟩
    simp [b, hpow]
  have hall : Set.range c ⊆ (AlgebraicIndependent.matroid ℚ K).closure T := by
    rintro _ ⟨d, rfl⟩
    have hcd := helim E hL (fun d hd ↦ hcontains (Or.inr ⟨⟨d, hd⟩, rfl⟩)) d
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure]
    exact (mem_algebraicClosure_iff.mp hcd : IsAlgebraic A (c d)).restrictScalars (Algebra.adjoin ℚ T)
  have hcard : Cardinal.mk (Set.range c) ≤ Cardinal.mk T := by
    have hind := AlgebraicIndependent.matroid_indep_iff.mpr hc.to_subtype_range
    exact (hind.cardinalMk_le_cRk_of_subset hall).trans (by
      rw [Matroid.cRk_closure]
      exact (AlgebraicIndependent.matroid ℚ K).cRk_le_cardinalMk T)
  have hthree : Fintype.card {l : Fin 4 // l ≠ k} = 3 := by
    rw [Fintype.card_subtype_compl (· = k), Fintype.card_subtype_eq k, Fintype.card_fin]
  have hrest := Fintype.card_compl_set t
  rw [ht] at hrest
  have hX : Cardinal.mk X₀ ≤ 3 := by
    simpa [X₀, mk_fintype, hthree] using
      (mk_range_le_lift (f := fun l : {l : Fin 4 // l ≠ k} ↦ x 0 l.1))
  have hC : Cardinal.mk C₀ ≤ ↑(Fintype.card QuinticMonomial - 4) := by
    simpa [C₀, mk_fintype, hrest] using
      (mk_range_le_lift (f := fun d : ↥(tᶜ : Set QuinticMonomial) ↦ c d.1))
  have hQ : Cardinal.mk (Set.range c) = ↑(Fintype.card QuinticMonomial) := by
    simpa [mk_fintype] using (mk_range_eq_of_injective hc.injective)
  have hm := hcard.trans (mk_union_le X₀ C₀ |>.trans (add_le_add hX hC))
  rw [hQ] at hm
  have hn : 4 ≤ Fintype.card QuinticMonomial :=
    ht ▸ Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  norm_cast at hm
  omega

private theorem existsQuinticCoefficients :
    ∃ c : QuinticMonomial → ℂ, AlgebraicIndependent ℚ c := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have heq := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (le_of_eq mkRat) (by rw [mk_complex]; exact aleph0_lt_continuum)
  have hcard : Cardinal.mk QuinticMonomial ≤ Cardinal.mk t := by
    rw [← heq, mk_complex]
    exact (mk_le_aleph0 (α := QuinticMonomial)).trans aleph0_lt_continuum.le
  obtain ⟨e⟩ := (Cardinal.lift_mk_le' (α := QuinticMonomial) (β := t)).mp (by
    rw [Cardinal.lift_id, Cardinal.lift_id]
    exact hcard)
  exact ⟨(fun a : t ↦ (a : ℂ)) ∘ e, ht.1.comp e e.injective⟩

private def HasSmallQuinticFibers (G : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ {K : Type u} [Field K] [Algebra ℂ K] (k : Fin 4)
    (x : Fin 5 → Fin 4 → K), Function.Injective x → (∀ i, x i k = 1) →
    (∀ i l, (x i l) ^ 5 = (x 0 l) ^ 5) →
    (∀ i, aeval (x i) G = aeval (x 0) G) → False

private theorem existsQuinticProjection :
    ∃ G : MvPolynomial (Fin 4) ℂ, G.IsHomogeneous 5 ∧ HasSmallQuinticFibers.{u} G := by
  classical
  obtain ⟨c, hc⟩ := existsQuinticCoefficients
  let G := ∑ d : QuinticMonomial, monomial d.1 (c d)
  refine ⟨G, IsHomogeneous.sum _ _ _ (fun d _ ↦ ?_), ?_⟩
  · exact isHomogeneous_monomial _ (by simp [← Finsupp.degree_eq_weight_one, d.property, Pi.one_def])
  · intro K _ _ k x hinj hnorm hpow hval
    letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
    let f : ℂ →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ ℂ K
    exact noFiveInQuinticFiber (f ∘ c) (hc.map' f.injective) x hinj hnorm hpow (by
      intro i
      change ∑ d : QuinticMonomial, (algebraMap ℂ K) (c d) *
        (d.1.prod (fun l e ↦ x i.succ l ^ e) - d.1.prod (fun l e ↦ x 0 l ^ e)) = 0
      have h := sub_eq_zero.mpr (hval i.succ)
      simpa only [G, map_sum, aeval_monomial, mul_sub, Finset.sum_sub_distrib] using h)

private theorem projectionFieldDegree {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra ℂ K] [Algebra ℂ L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    {G : MvPolynomial (Fin 4) ℂ} (hfibers : HasSmallQuinticFibers.{u} G)
    (x : Fin 4 → L) (k : Fin 4) (hnormal : x k = 1)
    (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    (hpow : ∀ l, x l ^ 5 ∈ Set.range (algebraMap K L))
    (hval : aeval x G ∈ Set.range (algebraMap K L)) :
    Module.finrank K L ≤ 4 := by
  classical
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let A := AlgebraicClosure K
  let E := L →ₐ[K] A
  have hn : Nat.card E = Module.finrank K L :=
    AlgHom.natCard_of_splits K L A (fun _ ↦ IsAlgClosed.splits _)
  by_contra! h
  letI : Finite E := Nat.finite_of_card_ne_zero (by omega)
  let e : Fin 5 ↪ E :=
    (Fin.castLEEmb (show 5 ≤ Nat.card E by omega)).trans (Finite.equivFin E).symm.toEmbedding
  let y (i : Fin 5) (l : Fin 4) := e i (x l)
  apply hfibers k y
  · intro i j hij
    apply e.injective
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro _ ⟨l, rfl⟩
    exact congrFun hij l
  · intro i
    exact (congrArg (e i) hnormal).trans (map_one _)
  · intro i l
    obtain ⟨a, ha⟩ := hpow l
    change e i (x l) ^ 5 = e 0 (x l) ^ 5
    rw [← map_pow, ← map_pow, ← ha, AlgHom.commutes, AlgHom.commutes]
  · intro i
    obtain ⟨a, ha⟩ := hval
    change aeval (fun l ↦ (e i).restrictScalars ℂ (x l)) G =
      aeval (fun l ↦ (e 0).restrictScalars ℂ (x l)) G
    rw [← comp_aeval_apply, ← comp_aeval_apply]
    change e i (aeval x G) = e 0 (aeval x G)
    rw [← ha, AlgHom.commutes, AlgHom.commutes]

private def projectionMap (G : MvPolynomial (Fin 4) ℂ) :
    S →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  aeval fun j ↦ if h : j.down.val < 4 then X ⟨j.down.val, h⟩ ^ 5 else G

private def firstIndex (i : Fin 4) : I := ⟨i.castSucc⟩
private def lastIndex : I := ⟨4⟩
private abbrev FifthRoot := rootsOfUnity 5 ℂ
private noncomputable instance : Fintype FifthRoot := Fintype.ofFinite _
private def rootVal (r : FifthRoot) : ℂ := ((r : ℂˣ) : ℂ)
private theorem rootVal_mul (r s : FifthRoot) : rootVal (r * s) = rootVal r * rootVal s := rfl
private theorem rootVal_fifth (r : FifthRoot) : rootVal r ^ 5 = 1 :=
  (mem_rootsOfUnity' 5 _).mp r.property

private def powerWeight (j : I) : ℕ := if j.down.val < 4 then 5 else 1
private def normWeight (j : I) : ℕ := if j.down.val < 4 then 1 else 5
private def powerSub : S →ₐ[ℂ] S := aeval fun j ↦ X j ^ powerWeight j

private def rootScalar (t : Fin 4 → FifthRoot) (j : I) : ℂ :=
  if h : j.down.val < 4 then rootVal (t ⟨j.down.val, h⟩) else 1

private def rootSub (t : Fin 4 → FifthRoot) : S →ₐ[ℂ] S :=
  aeval fun j ↦ C (rootScalar t j) * X j

private def normFactor (G : MvPolynomial (Fin 4) ℂ) (t : Fin 4 → FifthRoot) : S :=
  X lastIndex - aeval (fun i ↦ C (rootVal (t i)) * X (firstIndex i)) G

private def normProduct (G : MvPolynomial (Fin 4) ℂ) : S := ∏ t, normFactor G t

private theorem rootSub_factor (G : MvPolynomial (Fin 4) ℂ) (s t : Fin 4 → FifthRoot) :
    rootSub s (normFactor G t) = normFactor G (t * s) := by
  have h (i : Fin 4) : rootScalar s (firstIndex i) = rootVal (s i) := by
    simp [rootScalar, firstIndex, i.isLt]
  have hlast : rootSub s (X lastIndex) = (X lastIndex : S) := by
    simp [rootSub, rootScalar, lastIndex]
  have hsub (i : Fin 4) :
      rootSub s (C (rootVal (t i)) * X (firstIndex i)) =
        C (rootVal ((t * s) i)) * X (firstIndex i) := by
    rw [map_mul]
    change aeval _ (C (rootVal (t i))) * aeval _ (X (firstIndex i)) = _
    rw [aeval_C, aeval_X, h, Pi.mul_apply, rootVal_mul, map_mul, ← mul_assoc]
    rfl
  have heval := comp_aeval_apply (f := fun i ↦ C (rootVal (t i)) * (X (firstIndex i) : S))
    (rootSub s) G
  unfold normFactor
  rw [map_sub, hlast, heval]
  exact congrArg (fun x : Fin 4 → S ↦ X lastIndex - aeval x G) (funext hsub)

private theorem rootSub_product (G : MvPolynomial (Fin 4) ℂ) (s : Fin 4 → FifthRoot) :
    rootSub s (normProduct G) = normProduct G := by
  unfold normProduct
  rw [map_prod]
  simp only [rootSub_factor]
  exact Fintype.prod_equiv (Equiv.mulRight s) _ _ (fun _ ↦ rfl)

private theorem rootSub_monomial (t : Fin 4 → FifthRoot) (d : I →₀ ℕ) (c : ℂ) :
    rootSub t (monomial d c) =
      monomial d (c * d.prod (fun j e ↦ rootScalar t j ^ e)) := by
  rw [rootSub, aeval_monomial, monomial_eq]
  simp only [Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one]
  simp_rw [mul_pow, ← map_pow, Finsupp.prod_mul, Finsupp.prod, ← map_prod, ← mul_assoc, ← map_mul]

private theorem coeff_rootSub (t : Fin 4 → FifthRoot) (d : I →₀ ℕ) (P : S) :
    coeff d (rootSub t P) = coeff d P * d.prod (fun j e ↦ rootScalar t j ^ e) := by
  classical
  by_cases hd : d ∈ P.support
  · conv_lhs => rw [P.as_sum]
    simp only [map_sum, coeff_sum, rootSub_monomial, coeff_monomial]
    rw [Finset.sum_eq_single_of_mem d hd (fun j _ h ↦ if_neg h)]
    simp
  · conv_lhs => rw [P.as_sum]
    simp only [map_sum, coeff_sum, rootSub_monomial, coeff_monomial, notMem_support_iff.mp hd,
      zero_mul]
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (show j ≠ d from fun h ↦ hd (h ▸ hj))]

private theorem normProduct_dvd (G : MvPolynomial (Fin 4) ℂ) (d : I →₀ ℕ)
    (hd : d ∈ (normProduct G).support) (j : I) (hj : j.down.val < 4) : 5 ∣ d j := by
  classical
  let r := Complex.isPrimitiveRoot_exp 5 (by decide)
  let ζ := rootsOfUnity.mkOfPowEq _ r.pow_eq_one
  let i : Fin 4 := ⟨j.down.val, hj⟩
  let t (l : Fin 4) : FifthRoot := if l = i then ζ else 1
  have hs (a : I) : rootScalar t a = if a = j then rootVal ζ else 1 := by
    unfold rootScalar
    split
    · rename_i ha
      have he : (⟨a.down.val, ha⟩ : Fin 4) = i ↔ a = j := by
        constructor
        · intro h
          exact ULift.down_injective (Fin.ext (congrArg (fun a : Fin 4 ↦ a.val) h))
        · rintro rfl
          rfl
      unfold t
      by_cases h : a = j
      · rw [if_pos h, if_pos (he.mpr h)]
      · rw [if_neg h, if_neg (he.not.mpr h)]
        rfl
    · rename_i ha
      simp [show a ≠ j from fun h ↦ ha (h ▸ hj)]
  have hprod : d.prod (fun a e ↦ rootScalar t a ^ e) = rootVal ζ ^ d j := by
    simp only [hs]
    rw [Finsupp.prod_eq_single j]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  have hh := coeff_rootSub t d (normProduct G)
  rw [rootSub_product, hprod] at hh
  apply (r.pow_eq_one_iff_dvd _).mp
  change rootVal ζ ^ d j = 1
  exact (mul_right_inj' (mem_support_iff.mp hd)).mp (hh.symm.trans (mul_one _).symm)

private theorem normFactor_weight (G : MvPolynomial (Fin 4) ℂ) (hG : G.IsHomogeneous 5)
    (t : Fin 4 → FifthRoot) : (normFactor G t).IsWeightedHomogeneous normWeight 5 := by
  unfold normFactor
  refine (show (X lastIndex : S).IsWeightedHomogeneous normWeight 5 from
    isWeightedHomogeneous_X ℂ normWeight lastIndex).sub ?_
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [aeval_monomial]
  have hterm (j : Fin 4) : (C (rootVal (t j)) * X (firstIndex j) : S).IsWeightedHomogeneous
      normWeight 1 := by
    simpa [normWeight, firstIndex, j.isLt] using
      (isWeightedHomogeneous_X ℂ normWeight (firstIndex j)).C_mul (rootVal (t j))
  have hp := IsWeightedHomogeneous.prod d.support
    (fun i ↦ (C (rootVal (t i)) * X (firstIndex i) : S) ^ d i)
    (fun i ↦ d i • (1 : ℕ)) (fun i _ ↦ (hterm i).pow (d i))
  have hh := hG (mem_support_iff.mp hd)
  rw [Finsupp.weight_apply] at hh
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hh
  simpa [Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, Finsupp.prod, hh]
    using hp.C_mul (coeff d G)

private theorem normProduct_weight (G : MvPolynomial (Fin 4) ℂ) (hG : G.IsHomogeneous 5) :
    (normProduct G).IsWeightedHomogeneous normWeight (625 * 5) := by
  have hc : Fintype.card FifthRoot = 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact Complex.card_rootsOfUnity 5
  simpa [normProduct, Fintype.card_fun, hc] using
    IsWeightedHomogeneous.prod Finset.univ (normFactor G) (fun _ ↦ 5)
      (fun t _ ↦ normFactor_weight G hG t)

private def squeeze (d : I →₀ ℕ) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ d j / powerWeight j)

private theorem squeeze_apply (d : I →₀ ℕ) (j : I) :
    squeeze d j = d j / powerWeight j := rfl

private theorem squeeze_pow (G : MvPolynomial (Fin 4) ℂ) (d : I →₀ ℕ)
    (hd : d ∈ (normProduct G).support) (j : I) : powerWeight j * squeeze d j = d j := by
  rw [squeeze_apply, Nat.mul_comm]
  apply Nat.div_mul_cancel
  by_cases hj : j.down.val < 4
  · simpa [powerWeight, hj] using normProduct_dvd G d hd j hj
  · simp [powerWeight, hj]

private theorem powerSub_squeeze (G : MvPolynomial (Fin 4) ℂ) (d : I →₀ ℕ)
    (hd : d ∈ (normProduct G).support) (c : ℂ) :
    powerSub (monomial (squeeze d) c) = monomial d c := by
  letI : Fintype I := Fintype.ofFinite _
  rw [powerSub, aeval_monomial, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one, ← pow_mul,
    squeeze_pow G d hd]

private theorem squeeze_weight (G : MvPolynomial (Fin 4) ℂ) (hG : G.IsHomogeneous 5)
    (d : I →₀ ℕ) (hd : d ∈ (normProduct G).support) :
    Finsupp.weight (fun _ : I ↦ (1 : ℕ)) (squeeze d) = 625 := by
  letI : Fintype I := Fintype.ofFinite _
  have hh := normProduct_weight G hG (mem_support_iff.mp hd)
  change d.sum (fun j e ↦ e • normWeight j) = 625 * 5 at hh
  change (squeeze d).sum (fun _ e ↦ e • (1 : ℕ)) = 625
  rw [Finsupp.sum_fintype d (fun j (e : ℕ) ↦ e • normWeight j) (fun _ ↦ zero_smul ℕ _)] at hh
  rw [Finsupp.sum_fintype (squeeze d) (fun _ (e : ℕ) ↦ e • (1 : ℕ)) (fun _ ↦ zero_smul ℕ _)]
  have hs (j : I) : d j * normWeight j = 5 * squeeze d j := by
    have hv := squeeze_pow G d hd j
    by_cases hj : j.down.val < 4
    · simpa [powerWeight, normWeight, hj] using hv.symm
    · rw [normWeight, if_neg hj, mul_comm]
      simp [powerWeight, hj] at hv
      rw [hv]
  simp only [smul_eq_mul, hs, ← Finset.mul_sum] at hh
  simp only [smul_eq_mul, mul_one]
  omega

private theorem projectionNorm (G : MvPolynomial (Fin 4) ℂ) (hG : G.IsHomogeneous 5) :
    ∃ F : S.{u}, F.IsHomogeneous 625 ∧ powerSub F = normProduct G := by
  classical
  let F := ∑ d ∈ (normProduct G).support, monomial (squeeze d) (coeff d (normProduct G))
  refine ⟨F, IsHomogeneous.sum _ _ _ (fun d hd ↦ isHomogeneous_monomial _ ?_), ?_⟩
  · simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using squeeze_weight G hG d hd
  · change powerSub (Finset.sum _ _) = _
    rw [map_sum]
    conv_rhs => rw [(normProduct G).as_sum]
    exact Finset.sum_congr rfl (fun d hd ↦ powerSub_squeeze G d hd _)

private theorem projectionNormAtPoint (F : S.{u}) (G : MvPolynomial (Fin 4) ℂ)
    (hG : G.IsHomogeneous 5) (hF : powerSub F = normProduct G) : MvPolynomial.eval lastPoint F = 1 := by
  have hcomp : (aeval (lastPoint : I.{u} → ℂ)).comp powerSub = aeval lastPoint := by
    ext j
    have hh (i : I) : (lastPoint i) ^ powerWeight i = lastPoint i := by
      by_cases hj : i.down.val < 4
      · have hn : i.down ≠ 4 := fun h ↦ by simp [h] at hj
        simp [lastPoint, powerWeight, hj, hn]
      · simp [powerWeight, hj]
    simpa [powerSub] using hh j
  have hh := congrArg (MvPolynomial.eval lastPoint) hF
  change (aeval lastPoint) (powerSub F) = (aeval lastPoint) (normProduct G) at hh
  have hp : aeval lastPoint (normProduct G : S.{u}) = 1 := by
    unfold normProduct
    rw [map_prod]
    apply Finset.prod_eq_one
    intro t _
    have hzero (i : Fin 4) : lastPoint (firstIndex i) = 0 := by
      have hi : i.castSucc ≠ 4 := fun h ↦ by
        have he := congrArg (fun j : Fin 5 ↦ j.val) h
        have := i.isLt
        simp at he
        omega
      simp [lastPoint, firstIndex, hi]
    have he : aeval (fun _ : Fin 4 ↦ (0 : ℂ)) G = 0 := by
      rw [aeval_zero']
      change coeff 0 G = 0
      by_contra hn
      have hh := hG hn
      simp at hh
    rw [normFactor, map_sub, comp_aeval_apply]
    have ha : (fun i ↦ (aeval lastPoint : S.{u} →ₐ[ℂ] ℂ)
        (C (rootVal (t i)) * X (firstIndex i))) = fun _ ↦ 0 := by
      funext i
      rw [map_mul, aeval_X, hzero, mul_zero]
    rw [ha, he, aeval_X]
    simp [lastIndex, lastPoint]
  exact (DFunLike.congr_fun hcomp F).symm.trans (hh.trans hp)

private theorem projectionNorm_zero (F : S) (G : MvPolynomial (Fin 4) ℂ)
    (hF : powerSub F = normProduct G) : projectionMap G F = 0 := by
  let A := MvPolynomial (Fin 4) ℂ
  let x (j : I) : A := if h : j.down.val < 4 then X ⟨j.down.val, h⟩ else G
  have hcomp : (aeval x).comp powerSub = projectionMap G := by
    apply MvPolynomial.algHom_ext
    intro j
    change (aeval x) (powerSub (X j)) = projectionMap G (X j)
    rw [show projectionMap G (X j) =
      (if h : j.down.val < 4 then X ⟨j.down.val, h⟩ ^ 5 else G) from aeval_X _ _]
    simp only [powerSub, aeval_X, map_pow]
    by_cases hj : j.down.val < 4 <;> simp [powerWeight, x, hj]
  rw [← hcomp, AlgHom.comp_apply, hF, normProduct, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 4 → FifthRoot))
  rw [normFactor, map_sub, comp_aeval_apply]
  have hv (i : Fin 4) : (aeval x : S →ₐ[ℂ] A) (C (rootVal ((1 : Fin 4 → FifthRoot) i)) *
      X (firstIndex i)) = X i := by
    simp [rootVal, x, firstIndex, i.isLt]
  simp only [hv, aeval_X, x, lastIndex]
  change G - aeval X G = 0
  rw [aeval_X_left_apply, sub_self]

private theorem projectionNorm_lift (F : S) (G : MvPolynomial (Fin 4) ℂ)
    (hF : powerSub F = normProduct G) {L : Type*} [Field L] [Algebra ℂ L]
    (x : Fin 4 → L) (y : L)
    (h : aeval (fun j : I ↦ if hj : j.down.val < 4 then x ⟨j.down.val, hj⟩ ^ 5 else y) F = 0) :
    ∃ z : Fin 4 → L, (∀ i, z i ^ 5 = x i ^ 5) ∧ aeval z G = y := by
  let a (j : I) : L := if hj : j.down.val < 4 then x ⟨j.down.val, hj⟩ else y
  have hcomp : (aeval a).comp powerSub =
      aeval (fun j : I ↦ if hj : j.down.val < 4 then x ⟨j.down.val, hj⟩ ^ 5 else y) := by
    ext j
    by_cases hj : j.down.val < 4 <;> simp [powerSub, powerWeight, a, hj]
  rw [← hcomp, AlgHom.comp_apply, hF, normProduct, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨t, _, ht⟩ := h
  let z (i : Fin 4) : L := algebraMap ℂ L (rootVal (t i)) * x i
  refine ⟨z, fun i ↦ ?_, ?_⟩
  · simp [z, mul_pow, ← map_pow, rootVal_fifth]
  · have hv (i : Fin 4) : (aeval a : S →ₐ[ℂ] L) (C (rootVal (t i)) * X (firstIndex i)) = z i := by
      simp [a, z, firstIndex, i.isLt]
    rw [normFactor, map_sub, comp_aeval_apply] at ht
    rw [aeval_X] at ht
    simp only [hv, a, lastIndex] at ht
    simp at ht
    exact (sub_eq_zero.mp ht).symm

private abbrev ProjectionFiberBound (G : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra ℂ K] [Algebra ℂ L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (x : Fin 4 → L) (k : Fin 4), x k = 1 →
    Algebra.adjoin K (Set.range x) = ⊤ →
    (∀ l, x l ^ 5 ∈ Set.range (algebraMap K L)) →
    aeval x G ∈ Set.range (algebraMap K L) →
    Module.finrank K L ≤ 4

private theorem homogeneous_eval_mul {σ : Type*} {A : Type*} [CommRing A] [Algebra ℂ A]
    {P : MvPolynomial σ ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (v : σ → A) (c : A) :
    aeval (fun i ↦ c * v i) P = c ^ n * aeval v P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [aeval_monomial, aeval_monomial]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hP.degree_eq_sum_deg_support hd]
  ac_rfl

private theorem fifth_root_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra ℂ K] [Algebra ℂ L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ 4) (z : L) (a : K)
    (ha : z ^ 5 = algebraMap K L a) : z ∈ Set.range (algebraMap K L) := by
  have hroot : ∃ b : K, b ^ 5 = a := by
    by_contra! hn
    let p : Polynomial K := Polynomial.X ^ 5 - Polynomial.C a
    have hi : Irreducible p := X_pow_sub_C_irreducible_of_prime (by decide) hn
    have hz : Polynomial.aeval z p = 0 := by simp [p, ha]
    have hm := minpoly.eq_of_irreducible_of_monic hi hz
      (Polynomial.monic_X_pow_sub_C a (by decide : (5 : ℕ) ≠ 0))
    have hle := minpoly.natDegree_le (A := K) z
    rw [← hm, show p.natDegree = 5 from Polynomial.natDegree_X_pow_sub_C] at hle
    omega
  obtain ⟨b, hb⟩ := hroot
  by_cases hb0 : b = 0
  · refine ⟨0, ?_⟩
    have hz : z ^ 5 = 0 := by simpa [← hb, hb0] using ha
    simpa using ((pow_eq_zero_iff (by decide : (5 : ℕ) ≠ 0)).mp hz).symm
  · let w : L := algebraMap K L b
    have hw0 : w ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hb0
    have hr : (z / w) ^ 5 = 1 := by
      rw [div_pow, ha, ← hb, map_pow, div_self (pow_ne_zero _ hw0)]
    let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / 5)
    have hζ : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
    have hζL := hζ.map_of_injective (algebraMap ℂ L).injective
    obtain ⟨j, _, hj⟩ := hζL.eq_pow_of_pow_eq_one hr
    refine ⟨(algebraMap ℂ K ζ) ^ j * b, ?_⟩
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hj]
    exact div_mul_cancel₀ _ hw0

private theorem projectionNorm_lift_base (F : S.{u}) (G : MvPolynomial (Fin 4) ℂ)
    (hG : G.IsHomogeneous 5) (hF : powerSub F = normProduct G)
    (hcover : ProjectionFiberBound.{u} G) {K : Type u} [Field K] [Algebra ℂ K]
    (x : Fin 4 → K) (y : K) (k : Fin 4) (hk : x k = 1)
    (h : aeval (fun j : I ↦ if hj : j.down.val < 4 then x ⟨j.down.val, hj⟩ else y) F = 0) :
    ∃ z : Fin 4 → K, z k = 1 ∧ (∀ i, z i ^ 5 = x i) ∧ aeval z G = y := by
  classical
  let E := AlgebraicClosure K
  choose t ht using fun i ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap K E (x i))
    (by decide : 0 < 5)
  have he : aeval (fun j : I ↦ if hj : j.down.val < 4 then t ⟨j.down.val, hj⟩ ^ 5
      else algebraMap K E y) F = 0 := by
    have hcomp : (IsScalarTower.toAlgHom ℂ K E).comp
        (aeval (fun j : I ↦ if hj : j.down.val < 4 then x ⟨j.down.val, hj⟩ else y)) =
        aeval (fun j : I ↦ if hj : j.down.val < 4 then t ⟨j.down.val, hj⟩ ^ 5
          else algebraMap K E y) := by
      ext j
      by_cases hj : j.down.val < 4 <;> simp [hj, ht]
    rw [← hcomp, AlgHom.comp_apply, h, map_zero]
  obtain ⟨a, ha, hay⟩ := projectionNorm_lift F G hF t (algebraMap K E y) he
  have hp (i : Fin 4) : a i ^ 5 = algebraMap K E (x i) := (ha i).trans (ht i)
  have hpk : a k ^ 5 = 1 := by rw [hp, hk, map_one]
  have hak : a k ≠ 0 := by
    intro hh
    simp [hh] at hpk
  let b (i : Fin 4) : E := (a k)⁻¹ * a i
  have hbk : b k = 1 := inv_mul_cancel₀ hak
  have hbp (i : Fin 4) : b i ^ 5 = algebraMap K E (x i) := by
    simp [b, mul_pow, inv_pow, hpk, hp]
  have hby : aeval b G = algebraMap K E y := by
    rw [homogeneous_eval_mul hG a (a k)⁻¹, inv_pow, hpk, inv_one, one_mul, hay]
  let L := IntermediateField.adjoin K (Set.range b)
  letI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Polynomial.X ^ 5 - Polynomial.C (x i),
        Polynomial.monic_X_pow_sub_C _ (by decide : (5 : ℕ) ≠ 0), by simp [hbp]⟩)
  let v (i : Fin 4) : L := ⟨b i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have hvk : v k = 1 := Subtype.ext hbk
  have hvp (i : Fin 4) : v i ^ 5 = algebraMap K L (x i) := Subtype.ext (hbp i)
  have hvy : aeval v G = algebraMap K L y := by
    apply L.val.injective
    change (L.val.restrictScalars ℂ) (aeval v G) = algebraMap K E y
    rw [comp_aeval_apply]
    exact hby
  have hgen : Algebra.adjoin K (Set.range v) = ⊤ := by
    apply (Subalgebra.map_injective (f := L.val) L.val.injective)
    rw [AlgHom.map_adjoin]
    have hi : L.val '' Set.range v = Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [hi, Algebra.map_top]
    change Algebra.adjoin K (Set.range b) = L.toSubalgebra.val.range
    rw [Subalgebra.range_val]
    exact (IntermediateField.adjoin_toSubalgebra (F := K) (Set.range b)).symm
  have hn := hcover v k hvk hgen (fun i ↦ ⟨x i, (hvp i).symm⟩) ⟨y, hvy.symm⟩
  choose z hz using fun i ↦ fifth_root_mem hn (v i) (x i) (hvp i)
  have hm : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  refine ⟨z, hm (by rw [hz, hvk, map_one]), fun i ↦ hm (by rw [map_pow, hz, hvp]), hm ?_⟩
  change (IsScalarTower.toAlgHom ℂ K L) (aeval z G) = _
  rw [comp_aeval_apply]
  simpa only [IsScalarTower.coe_toAlgHom', Function.comp_def, hz] using hvy


private theorem firstIndex_or_last (j : I) :
    (∃ i : Fin 4, firstIndex i = j) ∨ j = lastIndex := by
  by_cases hj : j.down.val < 4
  · exact Or.inl ⟨⟨j.down.val, hj⟩, ULift.down_injective (Fin.ext rfl)⟩
  · exact Or.inr (ULift.down_injective (Fin.ext (by have := j.down.isLt; simpa [lastIndex] using (show j.down.val = 4 by omega))))

private def normalizedPoint {K : Type u} [Field K] [Algebra ℂ K]
    (φ : S.{u} →ₐ[ℂ] K) (k : Fin 4) (j : I) : K :=
  (φ (X (firstIndex k)))⁻¹ * φ (X j)

private theorem normalizedPoint_lift {K : Type u} [Field K] [Algebra ℂ K]
    (φ : S.{u} →ₐ[ℂ] K) (F : S.{u}) (hdeg : F.IsHomogeneous 625) (G : MvPolynomial (Fin 4) ℂ)
    (hG : G.IsHomogeneous 5) (hF : powerSub F = normProduct G) (hcover : ProjectionFiberBound.{u} G)
    (hφ : φ F = 0) (k : Fin 4) (hk : φ (X (firstIndex k)) ≠ 0) :
    ∃ z : Fin 4 → (IntermediateField.adjoin ℂ (Set.range (normalizedPoint φ k)) : IntermediateField ℂ K),
      z k = 1 ∧
      (∀ i, ((z i : K) ^ 5) = normalizedPoint φ k (firstIndex i)) ∧
      ((aeval z G : IntermediateField.adjoin ℂ (Set.range (normalizedPoint φ k))) : K) =
        normalizedPoint φ k lastIndex := by
  let w := normalizedPoint φ k
  let L := IntermediateField.adjoin ℂ (Set.range w)
  let v (j : I) : L := ⟨w j, IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)⟩
  have hvk : v (firstIndex k) = 1 := Subtype.ext (inv_mul_cancel₀ hk)
  have hv : (fun j : I ↦ if hj : j.down.val < 4 then v (firstIndex ⟨j.down.val, hj⟩)
      else v lastIndex) = v := by
    funext j
    rcases firstIndex_or_last j with ⟨i, rfl⟩ | rfl
    · simp [firstIndex, i.isLt]
    · simp [lastIndex]
  have hvF : aeval v F = 0 := by
    apply L.val.injective
    change L.val (aeval v F) = L.val 0
    rw [comp_aeval_apply, map_zero]
    change aeval w F = 0
    change aeval (fun j ↦ (φ (X (firstIndex k)))⁻¹ * φ (X j)) F = 0
    rw [homogeneous_eval_mul hdeg]
    have hcomp : aeval (fun j ↦ φ (X j)) = φ := by
      ext j
      exact aeval_X _ _
    rw [hcomp, hφ, mul_zero]
  have hvF' : aeval (fun j : I ↦ if hj : j.down.val < 4 then v (firstIndex ⟨j.down.val, hj⟩)
      else v lastIndex) F = 0 := by rw [hv]; exact hvF
  obtain ⟨z, hzk, hzp, hzy⟩ := projectionNorm_lift_base F G hG hF hcover
    (fun i ↦ v (firstIndex i)) (v lastIndex) k hvk hvF'
  exact ⟨z, hzk, fun i ↦ congrArg (fun z : L ↦ (z : K)) (hzp i), congrArg (fun z : L ↦ (z : K)) hzy⟩

private theorem normalizedHilbert {K : Type*} [Field K] [Algebra ℂ K]
    (p : Ideal S) (φ : S →ₐ[ℂ] K) (hp : RingHom.ker φ.toRingHom = p)
    (k : I) (hk : φ (X k) ≠ 0) (n : ℕ) :
    Module.finrank ℂ ((grading n).map (Ideal.Quotient.mkₐ ℂ p).toLinearMap) =
      Module.finrank ℂ ((grading n).map
        (aeval (fun j : I ↦ (φ (X k))⁻¹ * φ (X j))).toLinearMap) := by
  let V := grading n
  let χ : S →ₐ[ℂ] K := aeval (fun j : I ↦ (φ (X k))⁻¹ * φ (X j))
  let f : V →ₗ[ℂ] _ := (Ideal.Quotient.mkₐ ℂ p).toLinearMap.comp V.subtype
  let g : V →ₗ[ℂ] _ := χ.toLinearMap.comp V.subtype
  have he : aeval (fun j : I ↦ φ (X j)) = φ := by
    apply MvPolynomial.algHom_ext
    intro j
    exact aeval_X _ _
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext x
    change Ideal.Quotient.mk p x.1 = 0 ↔ χ x.1 = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hp]
    change φ x.1 = 0 ↔ χ x.1 = 0
    have hx : x.1.IsHomogeneous n := x.property
    change φ x.1 = 0 ↔ aeval (fun j : I ↦ (φ (X k))⁻¹ * φ (X j)) x.1 = 0
    rw [homogeneous_eval_mul hx, he, mul_eq_zero]
    simp [hk]
  have hf : LinearMap.range f = (grading n).map (Ideal.Quotient.mkₐ ℂ p).toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hg : LinearMap.range g = (grading n).map χ.toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hf, ← hg, ← f.quotKerEquivRange.finrank_eq, ← g.quotKerEquivRange.finrank_eq, hker]


private theorem polynomialOriginHeight (σ : Type u) [Finite σ] :
    (RingHom.ker (MvPolynomial.eval (fun _ : σ ↦ (0 : ℂ)))).height = Nat.card σ := by
  classical
  let P := MvPolynomial σ ℂ
  let n := Nat.card σ
  let e : σ ≃ Fin n := Finite.equivFin σ
  let cut (t : Fin (n + 1)) (j : σ) : P := if (e j).val < t.val then 0 else X j
  let sub (t : Fin (n + 1)) : P →ₐ[ℂ] P := aeval (cut t)
  let p (t : Fin (n + 1)) : PrimeSpectrum P := ⟨RingHom.ker (sub t), RingHom.ker_isPrime _⟩
  have hm : Monotone p := by
    intro a b hab
    have hcomp : (sub b).comp (sub a) = sub b := by
      apply MvPolynomial.algHom_ext
      intro j
      change sub b (sub a (X j)) = sub b (X j)
      rw [show sub a (X j) = cut a j from aeval_X _ _, show sub b (X j) = cut b j from aeval_X _ _]
      by_cases h : (e j).val < a.val
      · have hb : (e j).val < b.val := h.trans_le hab
        simp [cut, h, hb]
      · rw [show cut a j = X j by simp [cut, h]]
        exact aeval_X _ _
    intro x hx
    have hh := congrArg (fun h : P →ₐ[ℂ] P ↦ h x) hcomp
    change sub b (sub a x) = sub b x at hh
    change sub a x = 0 at hx
    change sub b x = 0
    rw [← hh, hx, map_zero]
  have hs : StrictMono p := by
    intro a b hab
    have ha : a.val < n := by have := b.isLt; change a.val < b.val at hab; omega
    let j := e.symm ⟨a.val, ha⟩
    have hj : (e j).val = a.val := by simp [j]
    refine lt_of_le_of_ne (hm hab.le) (fun he ↦ ?_)
    have hmem : (X j : P) ∈ (p b).asIdeal := by
      change sub b (X j) = 0
      rw [show sub b (X j) = cut b j from aeval_X _ _]
      simp only [cut, hj, if_pos (show a.val < b.val from hab)]
    rw [← he] at hmem
    change sub a (X j) = 0 at hmem
    rw [show sub a (X j) = cut a j from aeval_X _ _] at hmem
    exact (MvPolynomial.X_ne_zero j) (by simpa only [cut, hj, lt_self_iff_false, if_false] using hmem)
  let seq := LTSeries.mk n p hs
  have hlast : seq.last.asIdeal = RingHom.ker (MvPolynomial.eval (fun _ : σ ↦ (0 : ℂ))) := by
    have hcomp : sub (Fin.last n) =
        (IsScalarTower.toAlgHom ℂ ℂ P).comp (MvPolynomial.aeval (fun _ : σ ↦ (0 : ℂ))) := by
      apply MvPolynomial.algHom_ext
      intro j
      have hj := (e j).isLt
      simp only [AlgHom.comp_apply, sub, aeval_X, cut, Fin.val_last,
        if_pos (show (e j).val < n from hj), map_zero]
    change RingHom.ker (sub (Fin.last n)) = _
    rw [hcomp]
    ext x
    change algebraMap ℂ P (MvPolynomial.eval (fun _ : σ ↦ (0 : ℂ)) x) = 0 ↔ _
    simp
  let p₀ := RingHom.ker (MvPolynomial.eval (fun _ : σ ↦ (0 : ℂ)))
  letI : p₀.IsPrime := RingHom.ker_isPrime _
  apply le_antisymm
  · have h := p₀.height_le_ringKrullDim_of_isPrime
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at h
    exact_mod_cast h
  · rw [← hlast]
    rw [PrimeSpectrum.height_eq_orderHeight]
    exact Order.length_le_height_last (p := seq)

private theorem projection_nonzero_coordinate {F : S.{u}} (hF : F.IsHomogeneous 625)
    (hpoint : MvPolynomial.eval lastPoint F ≠ 0) (Q : ProjectivePoint 3)
    (hmem : F ∈ Q.1.asIdeal) :
    ∃ k : Fin 4, (X (firstIndex k) : S) ∉ Q.1.asIdeal := by
  classical
  let p := Q.1.asIdeal
  letI : p.IsPrime := Q.1.isPrime
  let K := FractionRing (S ⧸ p)
  let φ : S →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ (S ⧸ p) K).comp (Ideal.Quotient.mkₐ ℂ p)
  have hφ (f : S) : φ f = 0 ↔ f ∈ p := by
    change algebraMap (S ⧸ p) K (Ideal.Quotient.mk p f) = 0 ↔ f ∈ p
    rw [map_eq_zero_iff _ (IsFractionRing.injective (S ⧸ p) K), Ideal.Quotient.eq_zero_iff_mem]
  by_contra! hzero
  let w (j : I) : K := if j = lastIndex then 1 else 0
  have hw (j : I) : φ (X j) = φ (X lastIndex) * w j := by
    rcases firstIndex_or_last j with ⟨k, rfl⟩ | rfl
    · have hk : firstIndex.{u} k ≠ lastIndex.{u} := by
        intro he
        have ht := congrArg (fun t : I.{u} ↦ t.down.val) he
        change k.val = 4 at ht
        exact k.isLt.ne ht
      rw [(hφ _).mpr (hzero k)]
      simp only [w, if_neg hk, mul_zero]
    · simp [w]
  have hcomp : φ = aeval (fun j ↦ φ (X lastIndex) * w j) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X, hw]
  have hval : aeval w F = algebraMap ℂ K (MvPolynomial.eval lastPoint F) := by
    have he : aeval w = (IsScalarTower.toAlgHom ℂ ℂ K).comp (aeval lastPoint) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [aeval_X, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
      by_cases hj : j = lastIndex
      · subst j
        simp [w, lastPoint, lastIndex]
      · have hj' : j.down ≠ 4 := fun he ↦ hj (ULift.down_injective he)
        simp [w, lastPoint, hj, hj']
    exact congrArg (fun h : S →ₐ[ℂ] K ↦ h F) he
  have hlast : φ (X lastIndex) = 0 := by
    have hf := (hφ F).mpr hmem
    rw [hcomp, homogeneous_eval_mul hF, hval, mul_eq_zero] at hf
    rcases hf with h | h
    · exact (pow_eq_zero_iff (by decide : (625 : ℕ) ≠ 0)).mp h
    · exact (hpoint ((map_eq_zero_iff _ (algebraMap ℂ K).injective).mp h)).elim
  have hvars (j : I) : (X j : S) ∈ p := by
    rcases firstIndex_or_last j with ⟨k, rfl⟩ | rfl
    · exact hzero k
    · exact (hφ _).mp hlast
  let p₀ := RingHom.ker (MvPolynomial.eval (fun _ : I ↦ (0 : ℂ)))
  have hle : p₀ ≤ p := by
    have ha : p₀ ≤ idealOfVars I ℂ := by
      intro x hx
      change MvPolynomial.eval (fun _ : I ↦ (0 : ℂ)) x = 0 at hx
      rw [eval_zero', constantCoeff_eq] at hx
      rw [← pow_one (idealOfVars I ℂ), mem_pow_idealOfVars_iff']
      intro d hd
      have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      simpa [he] using hx
    exact ha.trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr hvars))
  have hh := Ideal.height_mono hle
  change p₀.height ≤ Q.1.asIdeal.height at hh
  rw [show p₀.height = Nat.card I from polynomialOriginHeight I, Q.2.2] at hh
  have hc : Nat.card I = 5 := by simp [I, Nat.card_congr Equiv.ulift]
  rw [hc] at hh
  exact (by decide : ¬ (5 : ℕ∞) ≤ 3) hh

private def filteredImage {σ K : Type*} [Field K] [Algebra ℂ K]
    (v : σ → K) (n : ℕ) : Submodule ℂ K :=
  (restrictTotalDegree σ ℂ n).map (aeval v).toLinearMap

private instance filteredImage_finite {σ K : Type*} [Finite σ] [Field K] [Algebra ℂ K]
    (w : σ → K) (n : ℕ) : Module.Finite ℂ (filteredImage w n) := by
  apply Module.Finite.iff_fg.mpr
  exact (Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ (restrictTotalDegree σ ℂ n))).map _

private theorem filteredImage_eq_homogeneous {σ K : Type*} [Field K] [Algebra ℂ K]
    {v : σ → K} {k : σ} (hk : v k = 1) (n : ℕ) :
    filteredImage v n = (homogeneousSubmodule σ ℂ n).map (aeval v).toLinearMap := by
  classical
  apply le_antisymm
  · rintro x ⟨P, hP, rfl⟩
    have hdeg (d : σ →₀ ℕ) (hd : d ∈ P.support) : d.degree ≤ n :=
      (MvPolynomial.le_totalDegree hd).trans ((mem_restrictTotalDegree _ _ _).mp hP)
    let term (d : σ →₀ ℕ) := X k ^ (n - d.degree) * monomial d (P.coeff d)
    refine ⟨∑ d ∈ P.support, term d, ?_, ?_⟩
    · apply IsHomogeneous.sum
      intro d hd
      have hm := ((isHomogeneous_X ℂ k).pow (n - d.degree)).mul
        (isHomogeneous_monomial (P.coeff d) (show d.degree = _ from rfl))
      simpa [term, Nat.sub_add_cancel (hdeg d hd)] using hm
    · change aeval v (∑ d ∈ P.support, term d) = aeval v P
      rw [map_sum]
      conv_rhs => rw [P.as_sum, map_sum]
      apply Finset.sum_congr rfl
      intro d hd
      simp [term, hk]
  · rintro x ⟨P, hP, rfl⟩
    refine ⟨P, (mem_restrictTotalDegree _ _ _).mpr ?_, rfl⟩
    exact (show P.IsHomogeneous n from hP).totalDegree_le

private theorem filteredImage_mono {σ K : Type*} [Field K] [Algebra ℂ K]
    (v : σ → K) {m n : ℕ} (h : m ≤ n) : filteredImage v m ≤ filteredImage v n := by
  rintro x ⟨P, hP, rfl⟩
  exact ⟨P, (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hP).trans h), rfl⟩

private theorem filteredImage_mul {σ K : Type*} [Field K] [Algebra ℂ K]
    {v : σ → K} {m n : ℕ} {x y : K} (hx : x ∈ filteredImage v m)
    (hy : y ∈ filteredImage v n) : x * y ∈ filteredImage v (m + n) := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨Q, hQ, rfl⟩ := hy
  refine ⟨P * Q, (mem_restrictTotalDegree _ _ _).mpr ?_, (map_mul (aeval v) P Q)⟩
  exact (totalDegree_mul P Q).trans
    (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp hP) ((mem_restrictTotalDegree _ _ _).mp hQ))

private theorem filteredImage_subset (K : Type*) [Field K] [Algebra ℂ K]
    (z : Fin 4 → K) (w : ULift (Fin 5) → K)
    (hpow : ∀ i : Fin 4, z i ^ 5 = w ⟨i.castSucc⟩)
    (G : MvPolynomial (Fin 4) ℂ) (hG : G.IsHomogeneous 5)
    (hGz : aeval z G = w ⟨4⟩) (n : ℕ) :
    filteredImage w n ≤ filteredImage z (5 * n) := by
  classical
  let sub (j : ULift (Fin 5)) : MvPolynomial (Fin 4) ℂ :=
    if h : j.down.val < 4 then X ⟨j.down.val, h⟩ ^ 5 else G
  have hsub (j : ULift (Fin 5)) : (sub j).totalDegree ≤ 5 := by
    unfold sub
    split
    · exact ((isHomogeneous_X ℂ _).pow 5).totalDegree_le
    · exact hG.totalDegree_le
  have hcomp : (aeval z).comp (aeval sub) = aeval w := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, aeval_X]
    by_cases hj : j.down.val < 4
    · simp only [sub, dif_pos hj, map_pow, aeval_X, hpow]
      congr 1
    · have he : j = ⟨4⟩ := ULift.down_injective (Fin.ext (by have := j.down.isLt; change j.down.val = 4; omega))
      simpa [sub, hj, he] using hGz
  rintro x ⟨P, hP, rfl⟩
  refine ⟨aeval sub P, (mem_restrictTotalDegree _ _ _).mpr ?_, DFunLike.congr_fun hcomp P⟩
  have hdeg (d : ULift (Fin 5) →₀ ℕ) (hd : d ∈ P.support) : d.degree ≤ n :=
    (MvPolynomial.le_totalDegree hd).trans ((mem_restrictTotalDegree _ _ _).mp hP)
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  have hp := totalDegree_finset_prod d.support (fun i ↦ sub i ^ d i)
  unfold Finsupp.prod
  apply hp.trans
  calc
    ∑ i ∈ d.support, (sub i ^ d i).totalDegree ≤ ∑ i ∈ d.support, 5 * d i :=
      Finset.sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans (by
        rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ (hsub i))
    _ ≤ 5 * n := by rw [← Finset.mul_sum, ← Finsupp.degree_apply]; exact Nat.mul_le_mul_left 5 (hdeg d hd)

private theorem clear_finite_denominators {σ τ K : Type*} [Finite τ] [Field K] [Algebra ℂ K]
    (w : σ → K) (a : τ → IntermediateField.adjoin ℂ (Set.range w)) :
    ∃ D : K, D ≠ 0 ∧ ∃ c : ℕ, ∀ r, D * (a r : K) ∈ filteredImage w c := by
  classical
  letI : Fintype τ := Fintype.ofFinite τ
  have hr (r : τ) : ∃ P Q : MvPolynomial σ ℂ,
      aeval w Q ≠ 0 ∧ (a r : K) * aeval w Q = aeval w P := by
    obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_range_iff ℂ w _).mp (a r).property
    by_cases hQ : aeval w Q = 0
    · exact ⟨0, 1, by simp, by simp [h, hQ]⟩
    · exact ⟨P, Q, hQ, (eq_div_iff hQ).mp h⟩
  choose P Q hQ he using hr
  let D := ∏ r, aeval w (Q r)
  let U (r : τ) := (∏ s ∈ Finset.univ.erase r, Q s) * P r
  let c := Finset.univ.sup (fun r ↦ (U r).totalDegree)
  refine ⟨D, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hQ i), c, fun r ↦ ?_⟩
  refine ⟨U r, (mem_restrictTotalDegree _ _ _).mpr (Finset.le_sup (f := fun s ↦ (U s).totalDegree) (Finset.mem_univ r)), ?_⟩
  change aeval w (U r) = D * (a r : K)
  simp only [U, map_mul, map_prod, ← he]
  rw [show D = ∏ s, aeval w (Q s) from rfl, ← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
  ac_rfl

private theorem filteredImage_upper {σ K : Type*} [Field K] [Algebra ℂ K]
    (w : σ → K) (z : Fin 4 → IntermediateField.adjoin ℂ (Set.range w))
    (loc : Fin 4 → σ) (hpow : ∀ i, (z i : K) ^ 5 = w (loc i)) :
    ∃ D : K, D ≠ 0 ∧ ∃ c : ℕ, ∀ n x,
      x ∈ filteredImage (fun i ↦ (z i : K)) (5 * n) →
      D * x ∈ filteredImage w (n + c) := by
  classical
  let a (r : Fin 4 → Fin 5) : IntermediateField.adjoin ℂ (Set.range w) := ∏ i, z i ^ (r i).val
  obtain ⟨D, hD, c, hc⟩ := clear_finite_denominators w a
  refine ⟨D, hD, c, ?_⟩
  intro n x hx
  obtain ⟨P, hP, rfl⟩ := hx
  change D * aeval (fun i ↦ (z i : K)) P ∈ _
  have hdeg (d : Fin 4 →₀ ℕ) (hd : d ∈ P.support) : d.degree ≤ 5 * n :=
    (MvPolynomial.le_totalDegree hd).trans ((mem_restrictTotalDegree _ _ _).mp hP)
  rw [P.as_sum, map_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro d hd
  let q (i : Fin 4) := d i / 5
  let r (i : Fin 4) : Fin 5 := ⟨d i % 5, Nat.mod_lt _ (by decide)⟩
  have hsplit (i : Fin 4) : d i = 5 * q i + (r i).val := by
    dsimp [q, r]
    omega
  have hq : ∑ i, q i ≤ n := by
    have h := hdeg d hd
    rw [Finsupp.degree_eq_sum] at h
    have hh : ∑ i, 5 * q i ≤ ∑ i, d i :=
      Finset.sum_le_sum fun i _ ↦ by rw [hsplit i]; exact Nat.le_add_right _ _
    rw [← Finset.mul_sum] at hh
    omega
  let B : MvPolynomial σ ℂ := ∏ i, X (loc i) ^ q i
  have hB : aeval w B ∈ filteredImage w n := by
    refine ⟨B, (mem_restrictTotalDegree _ _ _).mpr ?_, rfl⟩
    exact (totalDegree_finsetProd _ _).trans (by simpa using hq)
  have hprod : d.prod (fun i e ↦ (z i : K) ^ e) = aeval w B * (a r : K) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp only [B, a, map_prod, map_pow, aeval_X, IntermediateField.coe_prod, IntermediateField.coe_pow]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hsplit i, pow_add, pow_mul, hpow]
  rw [aeval_monomial, hprod]
  change D * (algebraMap ℂ K (P.coeff d) * (aeval w B * (a r : K))) ∈ _
  rw [show D * (algebraMap ℂ K (P.coeff d) * (aeval w B * (a r : K))) =
      (P.coeff d) • (aeval w B * (D * (a r : K))) by rw [Algebra.smul_def]; ac_rfl]
  exact Submodule.smul_mem _ _ (filteredImage_mul hB (hc r))

private theorem filteredImage_finrank_bounds {K : Type*} [Field K] [Algebra ℂ K]
    (w : ULift (Fin 5) → K) (z : Fin 4 → IntermediateField.adjoin ℂ (Set.range w))
    (hpow : ∀ i : Fin 4, (z i : K) ^ 5 = w ⟨i.castSucc⟩)
    (G : MvPolynomial (Fin 4) ℂ) (hG : G.IsHomogeneous 5)
    (hGz : aeval (fun i ↦ (z i : K)) G = w ⟨4⟩) :
    ∃ c : ℕ, ∀ n,
      Module.finrank ℂ (filteredImage w n) ≤
        Module.finrank ℂ (filteredImage (fun i ↦ (z i : K)) (5 * n)) ∧
      Module.finrank ℂ (filteredImage (fun i ↦ (z i : K)) (5 * n)) ≤
        Module.finrank ℂ (filteredImage w (n + c)) := by
  obtain ⟨D, hD, c, hc⟩ := filteredImage_upper w z (fun i ↦ ⟨i.castSucc⟩) hpow
  refine ⟨c, fun n ↦ ⟨?_, ?_⟩⟩
  · apply Submodule.finrank_mono
    exact filteredImage_subset K _ w hpow G hG hGz n
  · let e : K ≃ₗ[ℂ] K := Units.mulLeftLinearEquiv ℂ K (Units.mk0 D hD)
    have he : (filteredImage (fun i ↦ (z i : K)) (5 * n)).map (e : K →ₗ[ℂ] K) ≤
        filteredImage w (n + c) := by
      rintro _ ⟨x, hx, rfl⟩
      change D * x ∈ _
      exact hc n x hx
    simpa only [LinearEquiv.finrank_map_eq] using Submodule.finrank_mono he
private theorem homogeneous_colon {σ : Type*} {J : Ideal (MvPolynomial σ ℂ)}
    (hJ : J.IsHomogeneous (HGrade σ)) {x : MvPolynomial σ ℂ} {d : ℕ}
    (hx : x.IsHomogeneous d) : (J.colon {x}).IsHomogeneous (HGrade σ) := by
  intro i f hf
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf ⊢
  rw [← coe_decompose_mul_add_of_right_mem (HGrade σ) hx]
  exact hJ (i + d) hf

private theorem homogeneous_sup_singleton {σ : Type*} {J : Ideal (MvPolynomial σ ℂ)}
    (hJ : J.IsHomogeneous (HGrade σ)) {x : MvPolynomial σ ℂ} {d : ℕ}
    (hx : x.IsHomogeneous d) : (Ideal.span {x} ⊔ J).IsHomogeneous (HGrade σ) :=
  (Ideal.homogeneous_span (HGrade σ) {x} (by rintro _ rfl; exact ⟨d, hx⟩)).sup hJ

private theorem gradedDimension_step {σ : Type*} [Finite σ] {J : Ideal (MvPolynomial σ ℂ)}
    (hJ : J.IsHomogeneous (HGrade σ)) {x : MvPolynomial σ ℂ} {d : ℕ}
    (hx : x.IsHomogeneous d) (n : ℕ) :
    gradedDimension J (n + d) =
      gradedDimension (J.colon {x}) n + gradedDimension (Ideal.span {x} ⊔ J) (n + d) := by
  let R := MvPolynomial σ ℂ
  let T := Ideal.span {x} ⊔ J
  let U := (HGrade σ (n + d)).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  let V := (HGrade σ (n + d)).map (Ideal.Quotient.mkₐ ℂ T).toLinearMap
  let π : R ⧸ J →ₐ[ℂ] R ⧸ T := Ideal.Quotient.factorₐ ℂ le_sup_right
  let q : U →ₗ[ℂ] V := (π.toLinearMap.comp U.subtype).codRestrict V (by
    rintro ⟨_, f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩)
  have hq : Function.Surjective q := by
    rintro ⟨_, f, hf, rfl⟩
    exact ⟨⟨Ideal.Quotient.mk J f, f, hf, rfl⟩, rfl⟩
  let m : HGrade σ n →ₗ[ℂ] U :=
    { toFun := fun f ↦ ⟨Ideal.Quotient.mk J (f.1 * x), f.1 * x, f.2.mul hx, rfl⟩
      map_add' := fun f g ↦ Subtype.ext (by simp only [Submodule.coe_add, add_mul, map_add])
      map_smul' := fun c f ↦ Subtype.ext (by
        change Ideal.Quotient.mkₐ ℂ J ((c • f.1) * x) = c • Ideal.Quotient.mkₐ ℂ J (f.1 * x)
        rw [smul_mul_assoc, map_smul]) }
  have hker : LinearMap.ker q = LinearMap.range m := by
    ext y
    obtain ⟨f, hf, hy⟩ := y.property
    change Ideal.Quotient.mk J f = y.1 at hy
    change q y = 0 ↔ ∃ z : HGrade σ n, m z = y
    constructor
    · intro h
      have ht : f ∈ T := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have he := congrArg Subtype.val h
        change π y.1 = 0 at he
        rw [← hy] at he
        exact he
      obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp ht
      have he := congrArg (GradedRing.proj (HGrade σ) (n+d)) hab
      simp only [map_add, GradedRing.proj_apply, coe_decompose_mul_add_of_right_mem (HGrade σ) (show x ∈ HGrade σ d from hx),
        decompose_of_mem_same (HGrade σ) hf] at he
      refine ⟨decompose (HGrade σ) a n, Subtype.ext ?_⟩
      change Ideal.Quotient.mk J ((decompose (HGrade σ) a n : R) * x) = y.1
      rw [← hy, ← he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hJ _ hb), add_zero]
    · rintro ⟨z, rfl⟩
      apply Subtype.ext
      change Ideal.Quotient.mk T (z.1 * x) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (show Ideal.span {x} ≤ T from le_sup_left)
        (Ideal.mem_span_singleton'.mpr ⟨z.1, rfl⟩)
  let f : HGrade σ n →ₗ[ℂ] R ⧸ J.colon {x} :=
    (Ideal.Quotient.mkₐ ℂ (J.colon {x})).toLinearMap.comp (HGrade σ n).subtype
  have hm : LinearMap.ker m = LinearMap.ker f := by
    ext z
    change m z = 0 ↔ Ideal.Quotient.mk (J.colon {x}) z.1 = 0
    rw [← Subtype.coe_inj, Ideal.Quotient.eq_zero_iff_mem,
      Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hf : LinearMap.range f = (HGrade σ n).map (Ideal.Quotient.mkₐ ℂ (J.colon {x})).toLinearMap := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hr := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, hker, ← m.quotKerEquivRange.finrank_eq,
    hm, f.quotKerEquivRange.finrank_eq, hf] at hr
  exact hr.symm.trans (Nat.add_comm _ _)

private theorem exists_homogeneous_prime_colon {σ : Type*} [Finite σ]
    {J : Ideal (MvPolynomial σ ℂ)} (hJ : J.IsHomogeneous (HGrade σ)) (hJ' : J ≠ ⊤) :
    ∃ (x : MvPolynomial σ ℂ) (d : ℕ), x.IsHomogeneous d ∧ x ∉ J ∧ (J.colon {x}).IsPrime := by
  let R := MvPolynomial σ ℂ
  let A : Set (Ideal R) := {P | ∃ x : R, (∃ d, x.IsHomogeneous d) ∧ x ∉ J ∧ P = J.colon {x}}
  have ha : A.Nonempty :=
    ⟨J.colon {1}, 1, ⟨0, isHomogeneous_one σ ℂ⟩, fun h ↦ hJ' (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), rfl⟩
  obtain ⟨P, ⟨x, ⟨d, hx⟩, hxJ, rfl⟩, hP⟩ :=
    (IsNoetherian.wf (inferInstance : IsNoetherian R R)).has_min A ha
  refine ⟨x, d, hx, hxJ, ((homogeneous_colon hJ hx).isPrime_iff).mpr ⟨?_, ?_⟩⟩
  · simpa [Submodule.colon_eq_top_iff_subset] using hxJ
  · rintro y z ⟨i, hy⟩ ⟨j, hz⟩ hyz
    by_cases hzP : z ∈ J.colon {x}
    · exact Or.inr hzP
    left
    have hzx : z * x ∉ J := by simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using hzP
    have he : J.colon {x} = J.colon {z * x} := by
      have hle : J.colon {x} ≤ J.colon {z * x} := by
        intro w hw
        simp only [Submodule.mem_colon_singleton, smul_eq_mul] at hw ⊢
        rw [show w * (z * x) = z * (w * x) by ac_rfl]
        exact J.mul_mem_left z hw
      exact hle.eq_of_not_lt (hP _ ⟨z * x, ⟨j + d, hz.mul hx⟩, hzx, rfl⟩)
    rw [he, Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc]
    exact (Submodule.mem_colon_singleton.mp hyz)

private theorem gradedDimension_top {σ : Type*} (n : ℕ) :
    gradedDimension (⊤ : Ideal (MvPolynomial σ ℂ)) n = 0 := by
  exact Module.finrank_zero_of_subsingleton

open TensorProduct LinearMap AlgebraTensorModule IsLocalRing

private def localIntersectionLength {R : Type*} [CommRing R] (q : PrimeSpectrum R) (J : Ideal R) :
    ℕ∞ := by
  letI := q.isPrime
  let A := Localization.AtPrime q.asIdeal
  exact Module.length A (A ⧸ J.map (algebraMap R A))

private theorem localIntersectionLength_step {R : Type*} [CommRing R]
    (q : PrimeSpectrum R) (J : Ideal R) (x : R) :
    localIntersectionLength q J =
      localIntersectionLength q (J.colon {x}) + localIntersectionLength q (Ideal.span {x} ⊔ J) := by
  letI := q.isPrime
  let A := Localization.AtPrime q.asIdeal
  let P := J.colon ({x} : Set R)
  let T := Ideal.span {x} ⊔ J
  let m : R →ₗ[R] R ⧸ J := (Ideal.Quotient.mkₐ R J).toLinearMap.comp (LinearMap.mulRight R x)
  let f : R ⧸ P →ₗ[R] R ⧸ J := P.liftQ m (by
    intro a ha
    change Ideal.Quotient.mk J (a * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp ha))
  let g : R ⧸ J →ₗ[R] R ⧸ T := (Ideal.Quotient.factorₐ R le_sup_right).toLinearMap
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Submodule.mem_colon_singleton.mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective le_sup_right
  have hfg : Function.Exact f g := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk T r = 0 ↔ _ 
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hr
      obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hr
      refine ⟨Ideal.Quotient.mk P a, ?_⟩
      change Ideal.Quotient.mk J (a * x) = Ideal.Quotient.mk J r
      rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]
    · rintro ⟨a, ha⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      change Ideal.Quotient.mk J (s * x) = Ideal.Quotient.mk J r at ha
      suffices Ideal.Quotient.mk T (s * x) = Ideal.Quotient.mk T r by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← this, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩)
      exact congrArg (Ideal.Quotient.factor (show J ≤ T from le_sup_right)) ha
  have h := Module.length_eq_add_of_exact (lTensor A A f) (lTensor A A g)
    (Module.Flat.lTensor_preserves_injective_linearMap f hf)
    (LinearMap.lTensor_surjective A hg) (Module.Flat.lTensor_exact A hfg)
  change Module.length A (A ⧸ J.map (algebraMap R A)) =
    Module.length A (A ⧸ P.map (algebraMap R A)) + Module.length A (A ⧸ T.map (algebraMap R A))
  simpa only [(Algebra.TensorProduct.quotIdealMapEquivTensorQuot A J).toLinearEquiv.length_eq,
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A P).toLinearEquiv.length_eq,
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A T).toLinearEquiv.length_eq] using h

private theorem localIntersectionLength_of_not_le {R : Type*} [CommRing R]
    (q : PrimeSpectrum R) (J : Ideal R) (h : ¬ J ≤ q.asIdeal) :
    localIntersectionLength q J = 0 := by
  letI := q.isPrime
  dsimp only [localIntersectionLength]
  rw [IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime q.asIdeal) h]
  simp

private theorem localIntersectionLength_self {R : Type*} [CommRing R] (q : PrimeSpectrum R) :
    localIntersectionLength q q.asIdeal = 1 := by
  letI := q.isPrime
  let A := Localization.AtPrime q.asIdeal
  dsimp only [localIntersectionLength]
  rw [Localization.AtPrime.map_eq_maximalIdeal]
  letI : IsSimpleModule A (A ⧸ maximalIdeal A) := isSimpleModule_iff_quot_maximal.mpr
    ⟨maximalIdeal A, inferInstance, ⟨LinearEquiv.refl A _⟩⟩
  exact Module.length_eq_one A (A ⧸ maximalIdeal A)

private theorem localIntersectionLength_top {R : Type*} [CommRing R] (q : PrimeSpectrum R) :
    localIntersectionLength q ⊤ = 0 :=
  localIntersectionLength_of_not_le q _ (fun h ↦ q.isPrime.ne_top (top_unique h))

private theorem divisorCoefficient_eq_intersectionLength {R : Type*} [CommRing R]
    (p q : PrimeSpectrum R) (x : R) :
    divisorCoefficient p q (Ideal.Quotient.mk _ x) =
      ((localIntersectionLength q (Ideal.span {x} ⊔ p.asIdeal)).toNat : ℤ) := by
  classical
  unfold divisorCoefficient
  split
  next h =>
    letI := q.isPrime
    let r := Ideal.Quotient.mk p.asIdeal
    let P := q.asIdeal.map r
    letI : P.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
    let A := Localization.AtPrime q.asIdeal
    let B := Localization.AtPrime P
    have hr : Function.Surjective r := Ideal.Quotient.mk_surjective
    have heq : P.comap r = q.asIdeal := by
      rw [Ideal.comap_map_of_surjective _ hr]
      change q.asIdeal ⊔ RingHom.ker r = q.asIdeal
      rw [show RingHom.ker r = p.asIdeal from Ideal.mk_ker, sup_eq_left.mpr h]
    have hc : q.asIdeal.primeCompl.map r = P.primeCompl := by
      have hcp : (P.comap r).primeCompl = q.asIdeal.primeCompl := by
        ext y
        change (y ∉ P.comap r) ↔ y ∉ q.asIdeal
        rw [heq]
      rw [← hcp]
      exact P.map_primeCompl_comap_of_surjective r hr
    let l : A →+* B := IsLocalization.map B r (hc.symm ▸ q.asIdeal.primeCompl.le_comap_map)
    letI : Algebra A B := l.toAlgebra
    letI : IsLocalization (q.asIdeal.primeCompl.map r) B :=
      hc.symm ▸ inferInstanceAs (IsLocalization P.primeCompl B)
    have hl : Function.Surjective l :=
      IsLocalization.map_surjective_of_surjective q.asIdeal.primeCompl A B hr
    have hk : RingHom.ker l = p.asIdeal.map (algebraMap R A) := by
      rw [IsLocalization.ker_map B r hc, show RingHom.ker r = p.asIdeal from Ideal.mk_ker]
    have hlx : l (algebraMap R A x) = algebraMap (R ⧸ p.asIdeal) B (r x) :=
      IsLocalization.map_eq _ _
    let J := Ideal.span {l (algebraMap R A x)}
    let g := (algebraMap B (B ⧸ J)).comp l
    have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hl
    have hkg : RingHom.ker g = (Ideal.span {x} ⊔ p.asIdeal).map (algebraMap R A) := by
      rw [← RingHom.comap_ker, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
      change J.comap l = _
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, ← hk]
      change J.comap l = Ideal.span {algebraMap R A x} ⊔ Ideal.comap l ⊥
      rw [← Ideal.comap_map_of_surjective l hl, Ideal.map_span, Set.image_singleton]
    let e : (A ⧸ RingHom.ker g) ≃ₐ[A] B ⧸ J := {
      g.quotientKerEquivOfSurjective hg with
      commutes' := RingHom.quotientKerEquivOfSurjective_apply_mk hg }
    have hlen := e.toLinearEquiv.length_eq.trans
      (Module.length_eq_of_surjective (M := B ⧸ J) (show Function.Surjective (algebraMap A B) from hl))
    rw [hkg] at hlen
    have hh := congrArg (fun a : B ↦ Module.length B (B ⧸ Ideal.span {a})) hlx
    dsimp only [localIntersectionLength]
    exact congrArg (fun v : ℕ∞ ↦ (v.toNat : ℤ)) (hlen.trans hh).symm
  next h =>
    rw [localIntersectionLength_of_not_le _ _ (fun hl ↦ h (le_sup_right.trans hl))]
    rfl


private theorem gradedPrimeFactors {σ : Type*} [Finite σ] (J : Ideal (MvPolynomial σ ℂ))
    (hJ : J.IsHomogeneous (HGrade σ)) :
    ∃ L : List (Ideal (MvPolynomial σ ℂ) × ℕ),
      (∀ t ∈ L, t.1.IsPrime ∧ t.1.IsHomogeneous (HGrade σ) ∧ J ≤ t.1) ∧
      (∀ᶠ n in Filter.atTop, gradedDimension J n =
        (L.map fun t ↦ gradedDimension t.1 (n - t.2)).sum) ∧
      ∀ q : PrimeSpectrum (MvPolynomial σ ℂ), localIntersectionLength q J =
        (L.map fun t ↦ localIntersectionLength q t.1).sum := by
  classical
  let R := MvPolynomial σ ℂ
  induction J using (IsNoetherian.wf (inferInstance : IsNoetherian R R)).induction with
  | h J ih =>
    by_cases hj : J = ⊤
    · subst J
      exact ⟨[], by simp, Filter.Eventually.of_forall (fun n ↦ gradedDimension_top n), fun q ↦ localIntersectionLength_top q⟩
    obtain ⟨x, d, hx, hxJ, hp⟩ := exists_homogeneous_prime_colon hJ hj
    let T := Ideal.span {x} ⊔ J
    have hlt : J < T := lt_of_le_of_ne le_sup_right fun h ↦
      hxJ (h ▸ (show x ∈ T from (show Ideal.span {x} ≤ T from le_sup_left)
        (Ideal.mem_span_singleton_self _)))
    obtain ⟨L, hL, hf, hlen⟩ := ih T hlt (homogeneous_sup_singleton hJ hx)
    refine ⟨(J.colon {x}, d) :: L, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨hp, homogeneous_colon hJ hx, Ideal.le_colon⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hL t ht
        exact ⟨h₁, h₂, hlt.le.trans h₃⟩
    · filter_upwards [hf, Filter.eventually_ge_atTop d] with n hn hd
      have h := gradedDimension_step hJ hx (n - d)
      rw [Nat.sub_add_cancel hd] at h
      simpa only [List.map_cons, List.sum_cons, ← hn] using h
    · intro q
      simpa only [List.map_cons, List.sum_cons, ← hlen q] using localIntersectionLength_step q J x

private theorem gradedDimension_all_variables {σ : Type*} (J : Ideal (MvPolynomial σ ℂ))
    (hJ : ∀ i : σ, X i ∈ J) {n : ℕ} (hn : 0 < n) : gradedDimension J n = 0 := by
  have he : (HGrade σ n).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨f, hf, rfl⟩
    change (Ideal.Quotient.mk J f) ∈ (⊥ : Submodule ℂ _)
    rw [Submodule.mem_bot]
    change Ideal.Quotient.mk J f = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (show idealOfVars σ ℂ ≤ J from Ideal.span_le.mpr (Set.range_subset_iff.mpr hJ))
    rw [← pow_one (idealOfVars σ ℂ), mem_pow_idealOfVars_iff']
    intro e he
    by_contra hne
    have h : e.degree = n := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
        (show f.IsHomogeneous n from hf) hne
    omega
  unfold gradedDimension
  rw [he]
  exact finrank_bot _ _

private theorem gradedDimension_prime_step {σ : Type*} [Finite σ]
    {J : Ideal (MvPolynomial σ ℂ)} [J.IsPrime] (hJ : J.IsHomogeneous (HGrade σ))
    {x : MvPolynomial σ ℂ} {d : ℕ} (hx : x.IsHomogeneous d) (hxJ : x ∉ J) (n : ℕ) :
    gradedDimension J (n + d) =
      gradedDimension J n + gradedDimension (Ideal.span {x} ⊔ J) (n + d) := by
  have h : J.colon {x} = J := by
    ext a
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact ⟨fun h ↦ (‹J.IsPrime›.mem_or_mem h).resolve_right hxJ, fun h ↦ J.mul_mem_right _ h⟩
  simpa only [h] using gradedDimension_step hJ hx n

private theorem gradedDimension_eventually_monotone {σ : Type*} [Finite σ]
    (J : Ideal (MvPolynomial σ ℂ)) (hJ : J.IsHomogeneous (HGrade σ)) :
    ∃ N, ∀ n ≥ N, gradedDimension J n ≤ gradedDimension J (n + 1) := by
  obtain ⟨L, hL, hf, _⟩ := gradedPrimeFactors J hJ
  have hterm : ∀ t ∈ L, ∀ᶠ n in Filter.atTop,
      gradedDimension t.1 (n - t.2) ≤ gradedDimension t.1 (n + 1 - t.2) := by
    intro t ht
    letI : t.1.IsPrime := (hL t ht).1
    by_cases hi : ∃ i : σ, X i ∉ t.1
    · obtain ⟨i, hi⟩ := hi
      filter_upwards [Filter.eventually_ge_atTop t.2] with n hn
      rw [show n + 1 - t.2 = n - t.2 + 1 by omega,
        gradedDimension_prime_step (hL t ht).2.1 (isHomogeneous_X ℂ i) hi]
      exact Nat.le_add_right _ _
    · push_neg at hi
      filter_upwards [Filter.eventually_ge_atTop (t.2 + 1)] with n hn
      rw [gradedDimension_all_variables _ hi (by omega)]
      exact Nat.zero_le _
  have hsum (M : List (Ideal (MvPolynomial σ ℂ) × ℕ))
      (hm : ∀ t ∈ M, t ∈ L) : ∀ᶠ n in Filter.atTop,
      (M.map fun t ↦ gradedDimension t.1 (n - t.2)).sum ≤
        (M.map fun t ↦ gradedDimension t.1 (n + 1 - t.2)).sum := by
    induction M with
    | nil => simp
    | cons t M ih =>
      filter_upwards [hterm t (hm t (by simp)), ih (fun s hs ↦ hm s (by simp [hs]))] with n ht hM
      exact Nat.add_le_add ht hM
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf.and (hsum L fun _ h ↦ h))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [(hN n hn).1, (hN (n+1) (by omega)).1]
  exact (hN n hn).2

private theorem gradedDimension_const_of_factors {σ : Type*} [Finite σ]
    {J : Ideal (MvPolynomial σ ℂ)} (hJ : J.IsHomogeneous (HGrade σ)) (D : Ideal (MvPolynomial σ ℂ) → ℕ)
    (hD : ∀ P : Ideal (MvPolynomial σ ℂ), P.IsPrime → P.IsHomogeneous (HGrade σ) → J ≤ P →
      ∀ᶠ n in Filter.atTop, gradedDimension P n = D P) :
    ∃ d, ∀ᶠ n in Filter.atTop, gradedDimension J n = d := by
  obtain ⟨L, hL, hf, _⟩ := gradedPrimeFactors J hJ
  refine ⟨(L.map fun t ↦ D t.1).sum, ?_⟩
  have hall (M : List (Ideal (MvPolynomial σ ℂ) × ℕ))
      (hm : ∀ t ∈ M, t ∈ L) : ∀ᶠ n in Filter.atTop,
      (M.map fun t ↦ gradedDimension t.1 (n - t.2)).sum = (M.map fun t ↦ D t.1).sum := by
    induction M with
    | nil => simp
    | cons t M ih =>
      obtain ⟨hp, hh, hle⟩ := hL t (hm t (by simp))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hD t.1 hp hh hle)
      filter_upwards [Filter.eventually_ge_atTop (N + t.2),
        ih (fun s hs ↦ hm s (by simp [hs]))] with n hn hM
      simp only [List.map_cons, List.sum_cons, hM, hN (n-t.2) (by omega)]
  filter_upwards [hf, hall L fun _ h ↦ h] with n hn he
  exact hn.trans he

private theorem homogeneous_le_origin (J : Ideal S) (hJ : J.IsHomogeneous grading)
    (hne : J ≠ ⊤) :
    J ≤ RingHom.ker (MvPolynomial.eval (fun _ : I ↦ (0 : ℂ))) := by
  intro f hf
  change MvPolynomial.eval (fun _ : I ↦ (0 : ℂ)) f = 0
  rw [eval_zero', constantCoeff_eq]
  by_contra hn
  have h0 := hJ 0 hf
  rw [show (DirectSum.decompose grading f 0 : S) = homogeneousComponent 0 f from
    MvPolynomial.decomposition.decompose'_apply f 0] at h0
  rw [homogeneousComponent_zero] at h0
  exact hne (Ideal.eq_top_of_isUnit_mem _ h0 (IsUnit.map C (isUnit_iff_ne_zero.mpr hn)))

private theorem height_five_all_variables (P : Ideal S) [P.IsPrime]
    (hP : P.IsHomogeneous grading) (hht : (5 : ℕ∞) ≤ P.height) (i : I) :
    X i ∈ P := by
  let Q : Ideal S := RingHom.ker (MvPolynomial.eval (fun _ : I ↦ (0 : ℂ)))
  letI : Q.IsPrime := RingHom.ker_isPrime _
  have hQ : Q.height = 5 := by
    rw [polynomialOriginHeight I]
    simp [I, Nat.card_congr Equiv.ulift]
  have hle : P ≤ Q := homogeneous_le_origin P hP ‹P.IsPrime›.ne_top
  have he : P = Q := by
    apply hle.eq_of_not_lt
    intro h
    have hh := Ideal.height_add_one_le_of_lt_of_isPrime h
    rw [hQ] at hh
    exact (by decide : ¬ ((5 : ℕ∞) + 1 ≤ 5)) ((add_le_add_left hht 1).trans hh)
  rw [he]
  exact eval_X i

private theorem gradedDimension_const_height_four (P : Ideal S) [P.IsPrime]
    (hP : P.IsHomogeneous grading) (hht : (4 : ℕ∞) ≤ P.height) :
    ∃ d : ℕ, ∀ᶠ n in Filter.atTop, gradedDimension P n = d := by
  classical
  by_cases hx : ∃ i : I, X i ∉ P
  · obtain ⟨i, hi⟩ := hx
    let J := Ideal.span {X i} ⊔ P
    have he : ∀ᶠ n in Filter.atTop, gradedDimension J n = 0 := by
      obtain ⟨L, hL, hf, _⟩ := gradedPrimeFactors J (homogeneous_sup_singleton hP (isHomogeneous_X ℂ i))
      have hall (M : List (Ideal S × ℕ)) (hm : ∀ t ∈ M, t ∈ L) :
          ∀ᶠ n in Filter.atTop, (M.map fun t ↦ gradedDimension t.1 (n - t.2)).sum = 0 := by
        induction M with
        | nil => simp
        | cons t M ih =>
          obtain ⟨hT, ht, hle⟩ := hL t (hm t (by simp))
          letI := hT
          have hlt : P < t.1 := lt_of_le_of_ne (le_sup_right.trans hle) fun h ↦
            hi (h ▸ hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
          have h₅ : (5 : ℕ∞) ≤ t.1.height :=
            (add_le_add_left hht 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
          filter_upwards [Filter.eventually_ge_atTop (t.2 + 1),
            ih (fun s hs ↦ hm s (by simp [hs]))] with n hn hM
          simp only [List.map_cons, List.sum_cons, hM, add_zero]
          exact gradedDimension_all_variables _ (height_five_all_variables _ ht h₅) (by omega)
      filter_upwards [hf, hall L fun _ h ↦ h] with n hn hzero
      exact hn.trans hzero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
    refine ⟨gradedDimension P N, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, gradedDimension_prime_step hP (isHomogeneous_X ℂ i) hi,
        hN _ (by omega), add_zero]
      exact ih (by omega)
  · push_neg at hx
    exact ⟨0, (Filter.eventually_ge_atTop 1).mono fun n hn ↦ gradedDimension_all_variables _ hx hn⟩

private theorem gradedDifference_height_three (P : Ideal S) [P.IsPrime]
    (hP : P.IsHomogeneous grading) (hht : (3 : ℕ∞) ≤ P.height) :
    ∃ d : ℤ, ∀ᶠ n in Filter.atTop,
      (gradedDimension P (n+1) : ℤ) - gradedDimension P n = d := by
  classical
  by_cases hx : ∃ i : I, X i ∉ P
  · obtain ⟨i, hi⟩ := hx
    let J := Ideal.span {X i} ⊔ P
    let D (T : Ideal S) : ℕ :=
      if h : T.IsPrime ∧ T.IsHomogeneous grading ∧ (4 : ℕ∞) ≤ T.height then
        Classical.choose (@gradedDimension_const_height_four T h.1 h.2.1 h.2.2)
      else 0
    obtain ⟨d, hd⟩ := gradedDimension_const_of_factors
      (homogeneous_sup_singleton hP (isHomogeneous_X ℂ i)) D (by
        intro T hT ht hle
        letI := hT
        have hlt : P < T := lt_of_le_of_ne (le_sup_right.trans hle) fun h ↦
          hi (h ▸ hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
        have h₄ : (4 : ℕ∞) ≤ T.height :=
          (add_le_add_left hht 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
        unfold D
        rw [dif_pos ⟨hT, ht, h₄⟩]
        exact Classical.choose_spec (gradedDimension_const_height_four T ht h₄))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hd
    refine ⟨d, (Filter.eventually_ge_atTop N).mono fun n hn ↦ ?_⟩
    rw [gradedDimension_prime_step hP (isHomogeneous_X ℂ i) hi, hN (n+1) (by omega)]
    push_cast
    omega
  · push_neg at hx
    refine ⟨0, (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
    rw [gradedDimension_all_variables _ hx hn, gradedDimension_all_variables _ hx (by omega)]
    simp

private theorem filteredDifference_eventually_monotone {σ K : Type*} [Finite σ] [Field K]
    [Algebra ℂ K] {v : σ → K} {k : σ} (hk : v k = 1) :
    let b (n : ℕ) : ℤ := Module.finrank ℂ (filteredImage v n)
    ∃ N, ∀ n ≥ N, b (n + 1) - b n ≤ b (n + 2) - b (n + 1) := by
  dsimp only
  let p := RingHom.ker (aeval (R := ℂ) v).toRingHom
  let J := (p.homogeneousCore (HGrade σ)).toIdeal
  have hp : p.IsPrime := RingHom.ker_isPrime _
  letI : J.IsPrime := hp.homogeneousCore
  have hJ : J.IsHomogeneous (HGrade σ) := HomogeneousIdeal.isHomogeneous _
  have hmem {f : MvPolynomial σ ℂ} {n : ℕ} (hf : f ∈ HGrade σ n) :
      f ∈ J ↔ aeval v f = 0 :=
    ⟨fun h ↦ Ideal.toIdeal_homogeneousCore_le _ _ h, fun h ↦
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, hf⟩ h⟩
  have hx : X k ∉ J := fun h ↦ by
    have := (hmem (isHomogeneous_X ℂ k)).mp h
    simpa [hk] using this
  have hdim (n : ℕ) : gradedDimension J n = Module.finrank ℂ (filteredImage v n) := by
    rw [filteredImage_eq_homogeneous hk]
    let V := HGrade σ n
    let f : V →ₗ[ℂ] _ := (Ideal.Quotient.mkₐ ℂ J).toLinearMap.comp V.subtype
    let g : V →ₗ[ℂ] _ := (aeval v).toLinearMap.comp V.subtype
    have hker : LinearMap.ker f = LinearMap.ker g := by
      ext x
      change Ideal.Quotient.mk J x.1 = 0 ↔ aeval v x.1 = 0
      exact Ideal.Quotient.eq_zero_iff_mem.trans (hmem x.2)
    have hf : LinearMap.range f = (HGrade σ n).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hg : LinearMap.range g = (HGrade σ n).map (aeval v).toLinearMap := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [gradedDimension, ← hf, ← hg, ← f.quotKerEquivRange.finrank_eq,
      ← g.quotKerEquivRange.finrank_eq, hker]
  obtain ⟨N, hN⟩ := gradedDimension_eventually_monotone _
    (homogeneous_sup_singleton hJ (isHomogeneous_X ℂ k))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep (i : ℕ) : (gradedDimension J (i + 1) : ℤ) - gradedDimension J i =
      gradedDimension (Ideal.span {X k} ⊔ J) (i + 1) := by
    rw [gradedDimension_prime_step hJ (isHomogeneous_X ℂ k) hx]
    push_cast
    omega
  simp only [← hdim, hstep]
  exact_mod_cast hN (n + 1) (by omega)

private theorem stabilize_difference_of_linear_upper {b : ℕ → ℤ}
    (hm : ∃ N, ∀ n ≥ N, b (n + 1) - b n ≤ b (n + 2) - b (n + 1))
    (hbound : ∃ A B : ℤ, ∀ᶠ n in Filter.atTop, b n ≤ A * (n : ℤ) + B) :
    ∃ d : ℤ, ∀ᶠ n in Filter.atTop, b (n + 1) - b n = d := by
  obtain ⟨N, hN⟩ := hm
  obtain ⟨A, B, hB⟩ := hbound
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hB
  let δ (n : ℕ) := b (n + 1) - b n
  have hmono (a c : ℕ) (ha : N ≤ a) (hac : a ≤ c) : δ a ≤ δ c := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hac
    clear hac
    induction i with
    | zero => simp
    | succ i ih =>
      exact ih.trans (hN (a+i) (by omega))
  have hupper (n : ℕ) (hn : N ≤ n) : δ n ≤ A := by
    by_contra! h
    have h' : A + 1 ≤ δ n := by omega
    have hlin (i : ℕ) : b (n + i) ≥ b n + (A + 1) * (i : ℤ) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hi := hmono n (n+i) hn (Nat.le_add_right _ _)
        change δ n ≤ b (n+i+1) - b (n+i) at hi
        rw [← Nat.add_assoc]
        push_cast
        linarith only [hi, ih, h']
    let i := M + (A * (n : ℤ) + B - b n).natAbs + 1
    have hu := hM (n+i) (by dsimp [i]; omega)
    have hl := hlin i
    have hlarge : A * (n : ℤ) + B - b n < (i : ℤ) := by dsimp [i]; omega
    push_cast at hu
    linarith only [hu, hl, hlarge]
  obtain ⟨d, ⟨k, hk, hδ⟩, hd⟩ := Int.exists_greatest_of_bdd
    (P := fun d ↦ ∃ n ≥ N, δ n = d)
    ⟨A, fun _ ⟨n, hn, he⟩ ↦ he ▸ hupper n hn⟩ ⟨δ N, N, le_rfl, rfl⟩
  refine ⟨d, (Filter.eventually_ge_atTop k).mono fun n hn ↦ ?_⟩
  exact le_antisymm (hd _ ⟨n, hk.trans hn, rfl⟩) (hδ ▸ hmono k n hk hn)


private theorem eventually_affine {f : ℕ → ℤ} {d : ℤ}
    (h : ∀ᶠ n in Filter.atTop, f (n + 1) - f n = d) :
    ∃ b : ℤ, ∀ᶠ n in Filter.atTop, f n = d * (n : ℤ) + b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨f N - d * (N : ℤ), Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiff := hN (N + k) (Nat.le_add_right N k)
    rw [← Nat.add_assoc]
    push_cast at ih ⊢
    linarith only [ih, hdiff]

private theorem hilbert_slope_compare {a b : ℕ → ℤ} {da db : ℤ}
    (ha : ∀ᶠ n in Filter.atTop, a (n + 1) - a n = da)
    (hb : ∀ᶠ n in Filter.atTop, b (n + 1) - b n = db)
    (c : ℕ) (hc : ∀ n, a n ≤ b (5 * n) ∧ b (5 * n) ≤ a (n + c)) :
    da = 5 * db := by
  obtain ⟨a₀, hae⟩ := eventually_affine ha
  obtain ⟨b₀, hbe⟩ := eventually_affine hb
  obtain ⟨Na, haN⟩ := Filter.eventually_atTop.mp hae
  obtain ⟨Nb, hbN⟩ := Filter.eventually_atTop.mp hbe
  have hbounded (n : ℕ) (han : Na ≤ n) (hbn : Nb ≤ n) :
      a₀ - b₀ ≤ (5 * db - da) * (n : ℤ) ∧
        (5 * db - da) * (n : ℤ) ≤ da * (c : ℤ) + a₀ - b₀ := by
    obtain ⟨hl, hu⟩ := hc n
    rw [haN n han, hbN (5 * n) (by omega)] at hl
    rw [haN (n+c) (by omega), hbN (5 * n) (by omega)] at hu
    push_cast at hl hu
    constructor <;> linarith only [hl, hu]
  let t := 5 * db - da
  suffices ht : t = 0 by omega
  by_contra hne
  let n := Na + Nb + (a₀ - b₀).natAbs + (da * (c : ℤ) + a₀ - b₀).natAbs + 1
  obtain ⟨hl, hu⟩ := hbounded n (by dsimp [n]; omega) (by dsimp [n]; omega)
  change a₀ - b₀ ≤ t * (n : ℤ) at hl
  change t * (n : ℤ) ≤ da * (c : ℤ) + a₀ - b₀ at hu
  have h₁ : -(n : ℤ) < a₀ - b₀ := by dsimp [n]; omega
  have h₂ : da * (c : ℤ) + a₀ - b₀ < (n : ℤ) := by dsimp [n]; omega
  obtain hlt | hgt := lt_or_gt_of_ne hne
  · have ht' : t ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_right ht' (Int.natCast_nonneg n)
    linarith only [this, hl, h₁]
  · have ht' : 1 ≤ t := by omega
    have := mul_le_mul_of_nonneg_right ht' (Int.natCast_nonneg n)
    linarith only [this, hu, h₂]


private theorem projectionCurveDegree (G : MvPolynomial (Fin 4) ℂ)
    (hG : G.IsHomogeneous 5) (F : S.{u}) (hF : powerSub F = normProduct G)
    (hdeg : F.IsHomogeneous 625) (hpoint : MvPolynomial.eval lastPoint F ≠ 0)
    (hcover : ProjectionFiberBound.{u} G) :
    ∀ Q : ProjectivePoint 3, F ∈ Q.1.asIdeal →
        ∃ d : ℤ, (5 : ℤ) ∣ d ∧
          ∀ᶠ j in Filter.atTop, hilbertDifference Q.1.asIdeal j = d := by
  intro Q hmem
  classical
  let p := Q.1.asIdeal
  letI : p.IsPrime := Q.1.isPrime
  let K := FractionRing (S ⧸ p)
  let φ : S →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ (S ⧸ p) K).comp (Ideal.Quotient.mkₐ ℂ p)
  have hφ (f : S) : φ f = 0 ↔ f ∈ p := by
    change algebraMap (S ⧸ p) K (Ideal.Quotient.mk p f) = 0 ↔ f ∈ p
    rw [map_eq_zero_iff _ (IsFractionRing.injective (S ⧸ p) K), Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨k, hk⟩ := projection_nonzero_coordinate hdeg hpoint Q hmem
  have hφk : φ (X (firstIndex k)) ≠ 0 := fun h ↦ hk ((hφ _).mp h)
  obtain ⟨z, hzk, hzp, hzy⟩ := normalizedPoint_lift φ F hdeg G hG hF hcover ((hφ F).mpr hmem) k hφk
  let w := normalizedPoint φ k
  let v (i : Fin 4) : K := (z i : K)
  have hw : w (firstIndex k) = 1 := inv_mul_cancel₀ hφk
  have hv : v k = 1 := congrArg (fun a : IntermediateField.adjoin ℂ (Set.range w) ↦ (a : K)) hzk
  have hGv : aeval v G = w lastIndex := by
    let L := IntermediateField.adjoin ℂ (Set.range w)
    have h := comp_aeval_apply (f := z) L.val G
    exact h.symm.trans hzy
  let a (n : ℕ) : ℤ := Module.finrank ℂ (filteredImage w n)
  let b (n : ℕ) : ℤ := Module.finrank ℂ (filteredImage v n)
  have ha (n : ℕ) : a n = hilbertFunction Q.1.asIdeal n := by
    dsimp only [a, hilbertFunction, gradedDimension]
    congr 1
    rw [filteredImage_eq_homogeneous hw n]
    exact (normalizedHilbert p φ (by ext x; exact hφ x) _ hφk n).symm
  obtain ⟨c, hc⟩ := filteredImage_finrank_bounds w z hzp G hG hGv
  have hcomp (n : ℕ) : a n ≤ b (5 * n) ∧ b (5 * n) ≤ a (n + c) := by
    dsimp only [a, b, v]
    exact ⟨Int.ofNat_le.mpr (hc n).1, Int.ofNat_le.mpr (hc n).2⟩
  have hstabilize : ∃ da db : ℤ, (∀ᶠ j in Filter.atTop, a (j + 1) - a j = da) ∧
      (∀ᶠ j in Filter.atTop, b (j + 1) - b j = db) := by
    obtain ⟨da, hda⟩ := gradedDifference_height_three p Q.2.1 (by
      change (3 : ℕ∞) ≤ Q.1.asIdeal.height
      exact le_of_eq Q.2.2.symm)
    have hda' : ∀ᶠ n in Filter.atTop, a (n + 1) - a n = da := by
      filter_upwards [hda] with n hn
      simpa only [ha] using hn
    obtain ⟨e, he⟩ := eventually_affine hda'
    have hbmono : Monotone b := fun l m hlm ↦ by
      dsimp [b]
      exact_mod_cast Submodule.finrank_mono (filteredImage_mono v hlm)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
    have hb : ∃ A B : ℤ, ∀ᶠ n in Filter.atTop, b n ≤ A * (n : ℤ) + B := by
      refine ⟨da, da * (c : ℤ) + e, (Filter.eventually_ge_atTop N).mono fun n hn ↦ ?_⟩
      have hh := (hbmono (show n ≤ 5 * n by omega)).trans (hcomp n).2
      rw [hN (n + c) (by omega)] at hh
      push_cast at hh
      linarith only [hh]
    obtain ⟨db, hdb⟩ := stabilize_difference_of_linear_upper
      (filteredDifference_eventually_monotone hv) hb
    exact ⟨da, db, hda', hdb⟩
  obtain ⟨da, db, hda, hdb⟩ := hstabilize
  refine ⟨da, ⟨db, hilbert_slope_compare hda hdb c hcomp⟩, ?_⟩
  filter_upwards [hda] with j hj
  simpa only [ha, hilbertDifference] using hj

private theorem trentoHypersurface :
    ∃ F : S.{u}, F.IsHomogeneous 625 ∧ MvPolynomial.eval lastPoint F ≠ 0 ∧
      ∀ Q : ProjectivePoint 3, F ∈ Q.1.asIdeal →
        ∃ d : ℤ, (5 : ℤ) ∣ d ∧
          ∀ᶠ j in Filter.atTop, hilbertDifference Q.1.asIdeal j = d := by
  obtain ⟨G, hG, hfibers⟩ := existsQuinticProjection.{u}
  obtain ⟨F, hF, hnorm⟩ := projectionNorm.{u} G hG
  have hpoint : MvPolynomial.eval lastPoint F ≠ 0 := by
    rw [projectionNormAtPoint F G hG hnorm]
    exact one_ne_zero
  exact ⟨F, hF, hpoint, projectionCurveDegree G hG F hnorm hF hpoint
    (fun x k hn hg hp hv ↦ projectionFieldDegree hfibers x k hn hg hp hv)⟩

private theorem curveDegree_eq (Q : ProjectivePoint 3) {d : ℤ}
    (hd : ∀ᶠ j in Filter.atTop, hilbertDifference Q.1.asIdeal j = d) :
    curveDegree Q = d := by
  classical
  unfold curveDegree
  rw [dif_pos ⟨d, hd⟩]
  exact ((Classical.choose_spec (show ∃ d, ∀ᶠ j in Filter.atTop,
    hilbertDifference Q.1.asIdeal j = d from ⟨d, hd⟩)).and hd).exists.elim
      (fun _ h ↦ h.1.symm.trans h.2)

private def constants : ℂ →+* grading 0 where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (ULift.{u} (Fin 5)) c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul MvPolynomial.C x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add MvPolynomial.C x y)

private def openAlgebra (F : S) : Algebra ℂ (OpenRing F) :=
  ((HomogeneousLocalization.fromZeroRingHom grading (Submonoid.powers F)).comp
    constants).toAlgebra

private theorem openDomain {F : S} (hF : F ≠ 0) : IsDomain (OpenRing F) := by
  letI : IsDomain (Localization.Away F) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers F) _
    (by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hF))
  exact Function.Injective.isDomain (algebraMap (OpenRing F) (Localization.Away F))
    (HomogeneousLocalization.val_injective (𝒜 := grading) _)

private instance (F : S) : Algebra ℂ (OpenRing F) := openAlgebra F

private theorem hvar (k : I) : X k ∈ grading 1 := isHomogeneous_X ℂ k

private def ratio (k j : I) : OpenRing (X k) :=
  Away.mk grading (hvar k) 1 (X j) (hvar j)

private theorem ratio_self (k : I) : ratio k k = 1 := by
  apply (val_injective (𝒜 := grading) (Submonoid.powers (X k)))
  rw [ratio, Away.val_mk, val_one]
  rw [show (⟨(X k : S) ^ 1, 1, rfl⟩ : Submonoid.powers (X k : S)) =
    ⟨X k, 1, pow_one _⟩ from Subtype.ext (pow_one _)]
  exact Localization.mk_self (⟨X k, 1, pow_one _⟩ : Submonoid.powers (X k : S))

private theorem chartAdjoin (k : I) :
    Algebra.adjoin (grading 0) (Set.range (ratio k)) = ⊤ := by
  classical
  letI := Fintype.ofFinite I
  have hvars : Algebra.adjoin (grading 0) (Set.range (X : I → S)) = ⊤ := by
    apply eq_top_iff.mpr
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ (constants c)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p j hp => exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  rw [← top_le_iff, ← Away.adjoin_mk_prod_pow_eq_top (hvar k) I X hvars
    (fun _ ↦ 1) hvar, Algebra.adjoin_le_iff]
  rintro _ ⟨n, a, ha, hb, rfl⟩
  have hprod : (∏ i, ratio k i ^ a i) =
      Away.mk grading (hvar k) n (∏ i, (X i : S) ^ a i)
        (ha ▸ SetLike.prod_pow_mem_graded _ _ _ _ (fun i _ ↦ hvar i)) := by
    have hval : Function.Injective (algebraMap (OpenRing (X k)) (Localization.Away (X k : S))) :=
      val_injective (𝒜 := grading) (Submonoid.powers (X k : S))
    apply hval
    simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply, ratio, Away.val_mk, pow_one,
      Localization.mk_pow, Localization.mk_prod]
    congr 2
    apply Subtype.ext
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
      Finset.prod_pow_eq_pow_sum]
    congr 1
    simpa using ha
  rw [← hprod]
  exact prod_mem fun i _ ↦ pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

private def chartEquiv (k : I) :
    MvPolynomial {j : I // j ≠ k} ℂ ≃ₐ[ℂ] OpenRing (X k) := by
  classical
  let B := MvPolynomial {j : I // j ≠ k} ℂ
  let f : B →ₐ[ℂ] OpenRing (X k) := aeval (fun j ↦ ratio k j.1)
  let d : S →ₐ[ℂ] B := aeval fun j ↦ if h : j = k then 1 else X ⟨j, h⟩
  have hk : d (X k) = 1 := by simp [d]
  have hki : d.toRingHom (X k) * 1 = 1 := by simpa using hk
  let d' : Localization.Away (X k : S) →+* B :=
    Localization.awayLift d.toRingHom (X k) (isUnit_iff_exists_inv.mpr ⟨1, hki⟩)
  let g : OpenRing (X k) →+* B := d'.comp (algebraMap _ _)
  have hmk (j : I) : g (ratio k j) = d (X j) := by
    change d' (ratio k j).val = _
    change d' (Localization.mk (X j) ⟨(X k : S) ^ 1, 1, rfl⟩) = _
    exact (Localization.awayLift_mk d.toRingHom (X k) (X j) 1 hki 1).trans (by simp)
  have hleft : g.comp f.toRingHom = RingHom.id B := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change d' ((algebraMap (OpenRing (X k)) _) (f (C c))) = _
      rw [aeval_C]
      change d' (algebraMap S _ (C c)) = _
      change d' (algebraMap S _ (C c)) = C c
      rw [IsLocalization.Away.lift_eq]
      exact aeval_C _ _
    · intro j
      change g (f (X j)) = X j
      rw [show f (X j) = ratio k j.1 from aeval_X _ _, hmk]
      simp [d, j.property]
  have hf_inj : Function.Injective f := by
    apply Function.LeftInverse.injective (g := g)
    intro b
    exact congrArg (fun F : B →+* B ↦ F b) hleft
  have hf_surj : Function.Surjective f := by
    have hc (c : grading 0) : ∃ p : B, f p = fromZeroRingHom grading _ c := by
      have hconst : c.1 = C (coeff 0 c.1) := by
        rw [← homogeneousComponent_zero]
        exact (homogeneousComponent_eq_self c.property).symm
      refine ⟨C (coeff 0 c.1), ?_⟩
      rw [show f (C (coeff 0 c.1)) = algebraMap ℂ _ (coeff 0 c.1) from aeval_C _ _]
      change fromZeroRingHom grading _ (constants _) = _
      exact congrArg (fromZeroRingHom grading _) (Subtype.ext hconst.symm)
    let A : Subalgebra (grading 0) (OpenRing (X k)) :=
      { f.toRingHom.range with algebraMap_mem' := hc }
    have hA : A = ⊤ := by
      rw [← top_le_iff, ← chartAdjoin k, Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = k
      · subst j
        exact ⟨1, by simp [ratio_self]⟩
      · exact ⟨X ⟨j, hj⟩, aeval_X _ _⟩
    intro b
    have hb : b ∈ A := by simp [hA]
    exact hb
  exact AlgEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

private theorem chartCover (F : S) (hF : F ∈ grading 625) :
    Ideal.span (Set.range (fun j : I ↦ Away.isLocalizationElem hF (hvar j))) = ⊤ := by
  classical
  by_contra htop
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ htop
  let q : PrimeSpectrum (OpenRing F) := ⟨Q, hQ.isPrime⟩
  let P := ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading) hF (by decide) q
  have hvars : ∀ j : I, (X j : S) ∈ P := by
    intro j
    apply (ProjIsoSpecTopComponent.FromSpec.mem_carrier_iff_of_mem
      (𝒜 := grading) hF (by decide) q (X j) (hvar j)).mpr
    exact hle (Ideal.subset_span (Set.mem_range_self j))
  have hFspan : F ∈ idealOfVars I ℂ := by
    change F ∈ Ideal.span (Set.range (X : I → S))
    rw [← Set.image_univ, mem_ideal_span_X_image]
    intro d hd
    by_contra! hn
    have he : d = 0 := Finsupp.ext (fun j ↦ hn j trivial)
    subst d
    have hh := (show F.IsHomogeneous 625 from hF) (mem_support_iff.mp hd)
    simp at hh
  have hFP : F ∈ P := (Ideal.span_le.mpr (Set.range_subset_iff.mpr hvars)) hFspan
  exact ProjIsoSpecTopComponent.FromSpec.carrier.denom_notMem
    (𝒜 := grading) hF (by decide) q hFP

private theorem openSmooth (F : S.{u}) (hF : F ∈ grading 625) (_hne : F ≠ 0) :
    Algebra.Smooth ℂ (OpenRing F) := by
  classical
  let B := ULift.{u} ℂ
  let e : B ≃+* ℂ := ULift.ringEquiv
  let f : B →+* OpenRing F := (algebraMap ℂ _).comp e.toRingHom
  let s := Set.range (fun j : I ↦ Away.isLocalizationElem hF (hvar j))
  have h : f.Smooth := by
    apply RingHom.Smooth.ofLocalizationSpanTarget.ofIsLocalization RingHom.Smooth.respectsIso f s
      (chartCover F hF)
    rintro ⟨r, j, rfl⟩
    let hx : F * X j = X j * F := mul_comm _ _
    let T := OpenRing (F * X j)
    letI : Algebra (OpenRing F) T := (awayMap grading (hvar j) rfl).toAlgebra
    letI : Algebra (OpenRing (X j)) T := (awayMap grading hF hx).toAlgebra
    letI : IsLocalization.Away (Away.isLocalizationElem (hvar j) hF) T :=
      Away.isLocalization_mul (hvar j) hF hx (by decide)
    refine ⟨T, inferInstance, inferInstance, Away.isLocalization_mul hF (hvar j) rfl (by decide), ?_⟩
    have hbase : ((algebraMap ℂ (OpenRing (X j))).comp e.toRingHom).Smooth := by
      have hpoly : (algebraMap ℂ (MvPolynomial {i : I // i ≠ j} ℂ)).Smooth := by
        rw [RingHom.smooth_algebraMap]
        letI : Fintype {i : I // i ≠ j} := Fintype.ofFinite _
        exact ⟨inferInstance, inferInstance⟩
      have hchart := RingHom.Smooth.of_bijective
        (f := (chartEquiv j).toRingEquiv.toRingHom) (chartEquiv j).bijective
      have hcomp := (RingHom.Smooth.of_bijective (f := e.toRingHom) e.bijective).comp (hpoly.comp hchart)
      have heq : (chartEquiv j).toRingEquiv.toRingHom.comp
          (algebraMap ℂ (MvPolynomial {i : I // i ≠ j} ℂ)) =
          algebraMap ℂ (OpenRing (X j)) := by
        apply RingHom.ext
        exact (chartEquiv j).commutes
      rwa [heq] at hcomp
    have hloc : (algebraMap (OpenRing (X j)) T).Smooth :=
      RingHom.Smooth.holdsForLocalizationAway T (Away.isLocalizationElem (hvar j) hF)
    convert hbase.comp hloc using 1
    apply RingHom.ext
    intro c
    change (awayMap grading (hvar j) rfl) (fromZeroRingHom grading _ (constants (e c))) =
      (awayMap grading hF hx) (fromZeroRingHom grading _ (constants (e c)))
    rw [awayMap_fromZeroRingHom, awayMap_fromZeroRingHom]
  rw [← RingHom.smooth_algebraMap]
  have hcomp := (RingHom.Smooth.of_bijective (f := e.symm.toRingHom) e.symm.bijective).comp h
  have heq : f.comp e.symm.toRingHom = algebraMap ℂ (OpenRing F) := by
    apply RingHom.ext
    intro c
    change algebraMap ℂ _ (e (e.symm c)) = algebraMap ℂ _ c
    rw [e.apply_symm_apply]
  rwa [heq] at hcomp

private theorem openDimension_le (F : S) (hF : F ∈ grading 625) :
    ringKrullDim (OpenRing F) ≤ 4 := by
  classical
  rw [ringKrullDim_le_iff_height_le]
  intro p hp
  letI := hp
  obtain ⟨r, ⟨j, rfl⟩, hd⟩ := Ideal.exists_disjoint_powers_of_span_eq_top _
    (chartCover F hF) p hp.ne_top
  let z := Away.isLocalizationElem hF (hvar j)
  let w := Away.isLocalizationElem (hvar j) hF
  let T := OpenRing (F * X j)
  letI : Algebra (OpenRing F) T := (awayMap grading (hvar j) rfl).toAlgebra
  letI : Algebra (OpenRing (X j)) T := (awayMap grading hF (mul_comm F (X j))).toAlgebra
  letI : IsLocalization.Away z T := Away.isLocalization_mul hF (hvar j) rfl (by decide)
  letI : IsLocalization.Away w T :=
    Away.isLocalization_mul (hvar j) hF (mul_comm F (X j)) (by decide)
  let P := p.map (algebraMap (OpenRing F) T)
  letI : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers z) T p hp hd.symm
  have he := IsLocalization.height_map_of_disjoint (S := T) (Submonoid.powers z) p hd.symm
  rw [← he]
  let Q := P.under (OpenRing (X j))
  letI : Q.IsPrime := Ideal.comap_isPrime _ P
  rw [← IsLocalization.height_under (Submonoid.powers w) P]
  have hc : Nat.card {i : I // i ≠ j} = 4 := by
    letI := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = j), Fintype.card_subtype_eq j]
    rw [← Nat.card_eq_fintype_card]
    rw [(Nat.card_congr Equiv.ulift).trans (Nat.card_fin 5)]
  calc
    _ ≤ ringKrullDim (OpenRing (X j)) := Q.height_le_ringKrullDim_of_isPrime
    _ = 4 := by
      rw [← (chartEquiv j).toRingEquiv.ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field, hc]
      decide

private theorem openDimension (F : S) (hF : F.IsHomogeneous 625)
    (hne : MvPolynomial.eval lastPoint F ≠ 0) : ringKrullDim (OpenRing F) = 4 := by
  classical
  refine le_antisymm (openDimension_le F hF) ?_
  let j : I := ⟨4⟩
  let σ := {i : I // i ≠ j}
  let w := Away.isLocalizationElem (hvar j) hF
  let z := Away.isLocalizationElem hF (hvar j)
  let T := OpenRing (F * X j)
  letI : Algebra (OpenRing F) T := (awayMap grading (hvar j) rfl).toAlgebra
  letI : Algebra (OpenRing (X j)) T := (awayMap grading hF (mul_comm F (X j))).toAlgebra
  letI : IsLocalization.Away z T := Away.isLocalization_mul hF (hvar j) rfl (by decide)
  letI : IsLocalization.Away w T :=
    Away.isLocalization_mul (hvar j) hF (mul_comm F (X j)) (by decide)
  let e := chartEquiv j
  let ev : S →+* ℂ := MvPolynomial.eval lastPoint
  have hx : ev (X j) = 1 := by simp [ev, lastPoint, j]
  have hu (y : Submonoid.powers (X j : S)) : IsUnit (ev y) := by
    obtain ⟨y, m, rfl⟩ := y
    simp [map_pow, hx]
  let evL : Localization.Away (X j : S) →+* ℂ := IsLocalization.lift hu
  let evA : OpenRing (X j) →+* ℂ := evL.comp (algebraMap _ _)
  have ev_mk (k : ℕ) (G : S) (hG : G ∈ grading (k * 1)) :
      evA (Away.mk grading (hvar j) k G hG) = ev G := by
    change evL ((Away.mk grading (hvar j) k G hG).val) = _
    rw [Away.val_mk]
    change evL (Localization.mk G _) = _
    rw [Localization.mk_eq_mk']
    apply (IsLocalization.lift_mk'_spec hu _ _ _).mpr
    simp [ev, lastPoint, j]
  have he : evA.comp e.toRingHom = MvPolynomial.eval (fun _ : σ ↦ (0 : ℂ)) := by
    have hC (c : ℂ) : (evA.comp e.toRingHom) (C c) = c := by
      change evA (e (C c)) = c
      rw [show e (C c) = algebraMap ℂ (OpenRing (X j)) c from e.commutes c]
      change evL (algebraMap S _ (C c)) = c
      rw [IsLocalization.lift_eq]
      simp [ev]
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa using hC c
    · intro i
      rw [MvPolynomial.eval_X]
      change evA (e (X i)) = 0
      rw [show e (X i) = ratio j i.1 from aeval_X _ _, ratio, ev_mk]
      have hi : i.1.down ≠ 4 := fun h ↦ i.2 (ULift.down_injective h)
      simp [ev, lastPoint, hi]
  let p := RingHom.ker evA
  letI : p.IsPrime := RingHom.ker_isPrime _
  have hw : w ∉ p := by
    intro hh
    change evA w = 0 at hh
    have h := ev_mk 625 (F ^ 1) (by simpa using hF)
    change evA w = ev (F ^ 1) at h
    rw [h, pow_one] at hh
    exact hne hh
  have hd := (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := p) w).mpr hw
  let q := p.map (algebraMap (OpenRing (X j)) T)
  letI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers w) T p inferInstance hd
  let r := q.under (OpenRing F)
  letI : r.IsPrime := Ideal.comap_isPrime _ q
  have hp : p.height = 4 := by
    have hp' : p.comap e.toRingHom = RingHom.ker (MvPolynomial.eval (fun _ : σ ↦ (0 : ℂ))) := by
      rw [← he]
      rfl
    rw [← e.toRingEquiv.height_comap p]
    change (p.comap e.toRingHom).height = 4
    rw [hp', polynomialOriginHeight]
    have hc : Nat.card σ = 4 := by
      letI := Fintype.ofFinite I
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = j), Fintype.card_subtype_eq j]
      have hI : Fintype.card I = 5 := by
        rw [← Nat.card_eq_fintype_card]
        exact (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 5)
      rw [hI]
    exact_mod_cast hc
  have hq : q.height = p.height := IsLocalization.height_map_of_disjoint (Submonoid.powers w) p hd
  have hr : r.height = q.height := IsLocalization.height_under (Submonoid.powers z) q
  have h := r.height_le_ringKrullDim_of_isPrime
  rw [hr, hq, hp] at h
  exact_mod_cast h

private def closurePrime {F : S} (hF : F.IsHomogeneous 625)
    (q : PrimeSpectrum (OpenRing F)) : PrimeSpectrum S :=
  ⟨ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading) hF (by decide) q,
   ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.prime (𝒜 := grading) hF (by decide) q⟩

private theorem closure_homogeneous {F : S} (hF : F.IsHomogeneous 625)
    (q : PrimeSpectrum (OpenRing F)) :
    (closurePrime hF q).asIdeal.IsHomogeneous grading :=
  ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.homogeneous (𝒜 := grading) hF (by decide) q

private abbrev ConeRing (k : I) := Localization.Away (X k : S)

private theorem cone_ratio_mul (k j : I) :
    (algebraMap (OpenRing (X k)) (ConeRing k)) (ratio k j) *
      algebraMap S (ConeRing k) (X k) = algebraMap S (ConeRing k) (X j) := by
  rw [HomogeneousLocalization.algebraMap_apply, ratio, Away.val_mk]
  rw [Localization.mk_eq_mk']
  change IsLocalization.mk' (ConeRing k) (X j)
    (⟨(X k : S) ^ 1, 1, rfl⟩ : Submonoid.powers (X k : S)) *
    algebraMap S (ConeRing k) (X k) = _
  rw [← IsLocalization.mk'_spec (S := ConeRing k) (X j)
    (⟨(X k : S) ^ 1, 1, rfl⟩ : Submonoid.powers (X k : S))]
  simp

private def conePolynomialEquiv (k : I) :
    {e : Localization.Away (Polynomial.X : Polynomial (OpenRing (X k))) ≃+* ConeRing k //
      ∀ b : OpenRing (X k), e (algebraMap (Polynomial (OpenRing (X k))) _
        (Polynomial.C b)) = algebraMap (OpenRing (X k)) (ConeRing k) b} := by
  classical
  let B := OpenRing (X k)
  let U := Localization.Away (Polynomial.X : Polynomial B)
  let V := ConeRing k
  let t : U := algebraMap (Polynomial B) U Polynomial.X
  let v : V := algebraMap S V (X k)
  let bc : B →+* U := (algebraMap (Polynomial B) U).comp Polynomial.C
  let bcV : B →+* V := algebraMap B V
  let x (j : I) : U := bc (ratio k j) * t
  letI : Algebra ℂ U := (bc.comp (algebraMap ℂ B)).toAlgebra
  let f : S →ₐ[ℂ] U := aeval x
  have ht : IsUnit t := IsLocalization.Away.algebraMap_isUnit (S := U) _
  have hv : IsUnit v := IsLocalization.Away.algebraMap_isUnit (S := V) _
  have hfx : f (X k) = t := by rw [aeval_X]; simp [x, ratio_self]
  let f' : V →+* U := Localization.awayLift f.toRingHom (X k) (hfx ▸ ht)
  let g : Polynomial B →+* V := Polynomial.eval₂RingHom bcV v
  have hgt : g Polynomial.X = v := Polynomial.eval₂_X _ _
  let g' : U →+* V := Localization.awayLift g Polynomial.X (hgt ▸ hv)
  have hf (s : S) : f' (algebraMap S V s) = f s := IsLocalization.Away.lift_eq _ _ _
  have hg (p : Polynomial B) : g' (algebraMap (Polynomial B) U p) = g p :=
    IsLocalization.Away.lift_eq _ _ _
  have hgx : g' t = v := (hg _).trans hgt
  have hgb (b : B) : g' (bc b) = bcV b := (hg _).trans (Polynomial.eval₂_C _ _)
  have hfb (b : B) : f' (bcV b) = bc b := by
    let e := chartEquiv k
    have hcomp : f'.comp (bcV.comp e.toRingHom) = bc.comp e.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change f' (bcV (e (C c))) = bc (e (C c))
        rw [show e (C c) = algebraMap ℂ B c from e.commutes c]
        change f' (algebraMap S V (C c)) = algebraMap ℂ U c
        rw [hf, aeval_C]
      · intro j
        change f' (bcV (e (X j))) = bc (e (X j))
        rw [show e (X j) = ratio k j.1 from aeval_X _ _]
        apply ht.mul_left_inj.mp
        calc
          f' (bcV (ratio k j.1)) * t = f' (bcV (ratio k j.1) * v) := by
            rw [map_mul, hf, hfx]
          _ = bc (ratio k j.1) * t := by rw [cone_ratio_mul, hf, aeval_X]
    obtain ⟨p, rfl⟩ := e.surjective b
    exact DFunLike.congr_fun hcomp p
  have hleft : g'.comp f' = RingHom.id V := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X k : S))
    apply MvPolynomial.ringHom_ext
    · intro c
      change g' (f' (algebraMap S V (C c))) = algebraMap S V (C c)
      rw [hf, aeval_C]
      change g' (bc (algebraMap ℂ B c)) = _
      exact hgb _
    · intro j
      change g' (f' (algebraMap S V (X j))) = algebraMap S V (X j)
      rw [hf, aeval_X, show x j = bc (ratio k j) * t from rfl, map_mul, hgb, hgx]
      exact cone_ratio_mul k j
  have hright : f'.comp g' = RingHom.id U := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial B))
    apply Polynomial.ringHom_ext
    · intro b
      change f' (g' (bc b)) = bc b
      rw [hgb, hfb]
    · change f' (g' t) = t
      rw [hgx, hf, hfx]
  exact ⟨RingEquiv.ofRingHom g' f' hleft hright, hgb⟩

private theorem height_polynomial_extension {B : Type*} [CommRing B] [IsNoetherianRing B]
    (q : Ideal B) [q.IsPrime] : (q.map (Polynomial.C : B →+* Polynomial B)).height = q.height := by
  let P := q.map (Polynomial.C : B →+* Polynomial B)
  letI : P.IsPrime := inferInstanceAs (Ideal.map Polynomial.C _).IsPrime
  letI : P.LiesOver q := ⟨by
    ext b
    change b ∈ q ↔ Polynomial.C b ∈ P
    rw [Ideal.mem_map_C_iff]
    constructor
    · intro hb n
      cases n <;> simp [hb]
    · intro hb
      simpa using hb 0⟩
  calc
    P.height = q.height + (P.map (Ideal.Quotient.mk P)).height :=
      Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q P
    _ = _ := by simp [Ideal.map_quotient_self]

private theorem cone_chart_map (k : I) (q : PrimeSpectrum (OpenRing (X k))) :
    (ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading)
      (hvar k) (by decide) q).map (algebraMap S (ConeRing k)) =
      q.asIdeal.map (algebraMap (OpenRing (X k)) (ConeRing k)) := by
  let P := ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading)
    (hvar k) (by decide) q
  let B := OpenRing (X k)
  let V := ConeRing k
  change P.map (algebraMap S V) = q.asIdeal.map (algebraMap B V)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, ←
      (show P.IsHomogeneous grading from ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.homogeneous
        (hvar k) (by decide) q).toIdeal_homogeneousCore_eq_self, Ideal.homogeneousCore,
      HomogeneousIdeal.toIdeal]
    apply Ideal.span_le.mpr
    rintro a ⟨⟨a, n, hn⟩, ha, rfl⟩
    let b := Away.mk grading (hvar k) n a (by simpa using hn)
    have hb : b ∈ q.asIdeal :=
      (ProjIsoSpecTopComponent.FromSpec.num_mem_carrier_iff (hvar k) (by decide) q _).mp ha
    change algebraMap S V a ∈ q.asIdeal.map (algebraMap B V)
    have hu : algebraMap B V b ∈ q.asIdeal.map (algebraMap B V) := Ideal.mem_map_of_mem _ hb
    have he : algebraMap B V b * algebraMap S V ((X k) ^ n) = algebraMap S V a := by
      change (Localization.mk a ⟨(X k : S) ^ n, n, rfl⟩ : V) * _ = _
      rw [Localization.mk_eq_mk']
      exact IsLocalization.mk'_spec V a _
    rw [← he, mul_comm]
    exact Ideal.mul_mem_left _ _ hu
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective b
    have hz := (ProjIsoSpecTopComponent.FromSpec.num_mem_carrier_iff (hvar k) (by decide) q z).mpr hb
    change Localization.mk z.num.1 ⟨z.den.1, z.den_mem⟩ ∈ P.map (algebraMap S V)
    rw [Localization.mk_eq_mk', IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨1, one_mem _, by rw [one_mul]; exact hz⟩

private theorem cone_chart_height (k : I) (q : PrimeSpectrum (OpenRing (X k))) :
    (ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading)
      (hvar k) (by decide) q).height = q.asIdeal.height := by
  let P := ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading)
    (hvar k) (by decide) q
  letI : P.IsPrime := ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.prime (hvar k) (by decide) q
  let B := OpenRing (X k)
  let U := Localization.Away (Polynomial.X : Polynomial B)
  let V := ConeRing k
  let e := (conePolynomialEquiv k).1
  let Q := q.asIdeal.map (Polynomial.C : B →+* Polynomial B)
  letI : Q.IsPrime := inferInstanceAs (Ideal.map Polynomial.C _).IsPrime
  letI : IsNoetherianRing B :=
    isNoetherianRing_of_ringEquiv _ (chartEquiv k).toRingEquiv
  have hxd : Disjoint (Submonoid.powers (X k : S) : Set S) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    have hk := ProjIsoSpecTopComponent.FromSpec.carrier.denom_notMem (hvar k) (by decide) q
    cases n with
    | zero => exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem P hn (by simp))
    | succ n => exact hk (Ideal.IsPrime.mem_of_pow_mem inferInstance _ hn)
  have htd : Disjoint (Submonoid.powers (Polynomial.X : Polynomial B) : Set (Polynomial B)) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    have hh := (Ideal.mem_map_C_iff.mp hn) n
    rw [Polynomial.coeff_X_pow_self] at hh
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hh isUnit_one)
  have hmap := cone_chart_map k q
  change P.map (algebraMap S V) = q.asIdeal.map (algebraMap B V) at hmap
  have he : (Q.map (algebraMap (Polynomial B) U)).map e.toRingHom = q.asIdeal.map (algebraMap B V) := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    ext b
    exact (conePolynomialEquiv k).2 b
  calc
    P.height = (P.map (algebraMap S V)).height :=
      (IsLocalization.height_map_of_disjoint (S := V) (Submonoid.powers (X k : S)) P hxd).symm
    _ = (Q.map (algebraMap (Polynomial B) U)).height := by
      rw [hmap, ← he]
      exact e.height_map _
    _ = Q.height :=
      IsLocalization.height_map_of_disjoint (S := U) (Submonoid.powers (Polynomial.X : Polynomial B)) Q htd
    _ = q.asIdeal.height := height_polynomial_extension q.asIdeal

private theorem carrier_mul {f g z : S} {d e : ℕ} (hf : f ∈ grading d) (hg : g ∈ grading e)
    (hd : 0 < d) (hz : z = f * g) (p : PrimeSpectrum (OpenRing z)) :
    ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading) hf hd
      (PrimeSpectrum.comap (awayMap grading hg hz) p) =
    ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading)
      (hz ▸ SetLike.mul_mem_graded hf hg) (by omega : 0 < d + e) p := by
  subst z
  let hfg := SetLike.mul_mem_graded hf hg
  let P := ProjIsoSpecTopComponent.FromSpec.carrier.asHomogeneousIdeal (𝒜 := grading)
    hf hd (PrimeSpectrum.comap (awayMap grading hg rfl) p)
  let Q := ProjIsoSpecTopComponent.FromSpec.carrier.asHomogeneousIdeal (𝒜 := grading)
    hfg (by omega : 0 < d + e) p
  change P.toIdeal = Q.toIdeal
  apply congrArg HomogeneousIdeal.toIdeal
  apply HomogeneousIdeal.ext'
  intro n a ha
  have hap : a ^ d ∈ grading (n • d) := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded d ha
  let r := PrimeSpectrum.comap (awayMap grading hg rfl) p
  have hp' : P.toIdeal.IsPrime :=
    ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.prime hf hd r
  have hleft : a ^ d ∈ P.toIdeal ↔ Away.mk grading hf n (a ^ d) hap ∈ r.asIdeal :=
    ProjIsoSpecTopComponent.FromSpec.num_mem_carrier_iff hf hd r
      ⟨n • d, ⟨a ^ d, hap⟩, ⟨f ^ n, SetLike.pow_mem_graded n hf⟩, ⟨n, rfl⟩⟩
  change a ∈ P.toIdeal ↔ a ∈ Q.toIdeal
  rw [← hp'.pow_mem_iff_mem d hd, hleft]
  change awayMap grading hg rfl (Away.mk grading hf n (a ^ d) hap) ∈ p.asIdeal ↔ _
  rw [awayMap_mk]
  have hnum : a ^ d * g ^ n ∈ grading (n • (d + e)) := by
    rw [smul_add]
    exact SetLike.mul_mem_graded hap (SetLike.pow_mem_graded n hg)
  let zs : HomogeneousLocalization.NumDenSameDeg grading (Submonoid.powers (f * g)) :=
    ⟨n • (d + e), ⟨a ^ d * g ^ n, hnum⟩,
      ⟨(f * g) ^ n, SetLike.pow_mem_graded n hfg⟩, ⟨n, rfl⟩⟩
  change HomogeneousLocalization.mk zs ∈ p.asIdeal ↔ _
  rw [← ProjIsoSpecTopComponent.FromSpec.num_mem_carrier_iff hfg (by omega) p zs]
  change a ^ d * g ^ n ∈ Q.toIdeal ↔ a ∈ Q.toIdeal
  letI : Q.toIdeal.IsPrime := ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.prime hfg
    (by omega : 0 < d + e) p
  have hgn : g ∉ Q.toIdeal := fun h ↦
    ProjIsoSpecTopComponent.FromSpec.carrier.denom_notMem hfg (by omega) p (Ideal.mul_mem_left _ _ h)
  constructor
  · intro h
    rcases Ideal.IsPrime.mem_or_mem inferInstance h with ha' | hg'
    · exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ ha'
    · exact (hgn (Ideal.IsPrime.mem_of_pow_mem inferInstance _ hg')).elim
  · intro h
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h d hd)

private theorem closure_height {F : S} (hF : F.IsHomogeneous 625)
    (q : PrimeSpectrum (OpenRing F)) :
    (closurePrime hF q).asIdeal.height = q.asIdeal.height := by
  classical
  obtain ⟨r, ⟨j, rfl⟩, hd⟩ := Ideal.exists_disjoint_powers_of_span_eq_top _
    (chartCover F hF) q.asIdeal q.isPrime.ne_top
  let z := Away.isLocalizationElem hF (hvar j)
  let w := Away.isLocalizationElem (hvar j) hF
  let T := OpenRing (F * X j)
  letI : Algebra (OpenRing F) T := (awayMap grading (hvar j) rfl).toAlgebra
  letI : Algebra (OpenRing (X j)) T := (awayMap grading hF (mul_comm F (X j))).toAlgebra
  letI : IsLocalization.Away z T := Away.isLocalization_mul hF (hvar j) rfl (by decide)
  letI : IsLocalization.Away w T :=
    Away.isLocalization_mul (hvar j) hF (mul_comm F (X j)) (by decide)
  let P := q.asIdeal.map (algebraMap (OpenRing F) T)
  letI : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers z) T _
    q.isPrime hd.symm
  let p : PrimeSpectrum T := ⟨P, inferInstance⟩
  let Q := PrimeSpectrum.comap (algebraMap (OpenRing (X j)) T) p
  have hq : PrimeSpectrum.comap (algebraMap (OpenRing F) T) p = q := by
    apply PrimeSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers z) T q.isPrime hd.symm
  have hclosure :
      (closurePrime hF q).asIdeal =
        ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading) (hvar j) (by decide) Q := by
    have hl := carrier_mul hF (hvar j) (by decide) (rfl : F * X j = _) p
    have hr := carrier_mul (hvar j) hF (by decide) (mul_comm F (X j)) p
    change (closurePrime hF (PrimeSpectrum.comap (algebraMap (OpenRing F) T) p)).asIdeal = _ at hl
    rw [hq] at hl
    exact hl.trans hr.symm
  rw [hclosure, cone_chart_height j Q]
  exact (IsLocalization.height_under (Submonoid.powers w) P).trans
    (IsLocalization.height_map_of_disjoint (S := T) (Submonoid.powers z) q.asIdeal hd.symm)

private def curveClosure {F : S} (hF : F.IsHomogeneous 625)
    (q : {q : PrimeSpectrum (OpenRing F) // q.asIdeal.height = 3}) : ProjectivePoint 3 :=
  ⟨closurePrime hF q.1, closure_homogeneous hF q.1, (closure_height hF q.1).trans q.2⟩

private def projectiveDegree : ProjectiveCycles 3 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ curveDegree

private def restrictCycle {F : S} (hF : F.IsHomogeneous 625)
    (c : ProjectiveCycles 3) (z : Cycles (OpenRing F) 3) : Prop :=
  ∀ q, z q = c (curveClosure hF q)

private def primeCurveCycle (T : Ideal S) : ProjectiveCycles 3 := by
  classical
  exact if h : T.IsPrime ∧ T.IsHomogeneous grading ∧ T.height = 3 then
    Finsupp.single ⟨⟨T, h.1⟩, h.2.1, h.2.2⟩ 1 else 0

private theorem primeCurveCycle_apply (q : ProjectivePoint 3) (T : Ideal S) :
    primeCurveCycle T q = if T = q.1.asIdeal then 1 else 0 := by
  classical
  by_cases he : T = q.1.asIdeal
  · subst T
    unfold primeCurveCycle
    rw [dif_pos ⟨q.1.isPrime, q.2.1, q.2.2⟩, if_pos rfl]
    have hq : (⟨⟨q.1.asIdeal, q.1.isPrime⟩, q.2.1, q.2.2⟩ : ProjectivePoint 3) = q :=
      Subtype.ext (PrimeSpectrum.ext rfl)
    simp [hq]
  · rw [if_neg he]
    unfold primeCurveCycle
    split
    next h =>
      apply Finsupp.single_eq_of_ne
      intro hq
      exact he (congrArg (fun z : ProjectivePoint 3 ↦ z.1.asIdeal) hq.symm)
    next => rfl

private theorem primeCurveCycle_degree (T : Ideal S) [T.IsPrime]
    (hT : T.IsHomogeneous grading) (hht : (3 : ℕ∞) ≤ T.height) :
    ∀ᶠ n in Filter.atTop, hilbertDifference T n = projectiveDegree (primeCurveCycle T) := by
  classical
  by_cases he : T.height = 3
  · let q : ProjectivePoint 3 := ⟨⟨T, inferInstance⟩, hT, he⟩
    obtain ⟨d, hd⟩ := gradedDifference_height_three T hT hht
    have hq := curveDegree_eq q hd
    unfold primeCurveCycle
    rw [dif_pos ⟨‹T.IsPrime›, hT, he⟩]
    change ∀ᶠ n in Filter.atTop, hilbertDifference T n =
      projectiveDegree (Finsupp.single q 1)
    simpa [projectiveDegree, hq, hilbertDifference] using hd
  · have h₄ : (4 : ℕ∞) ≤ T.height := by
      exact Order.add_one_le_of_lt (lt_of_le_of_ne hht (Ne.symm he))
    obtain ⟨d, hd⟩ := gradedDimension_const_height_four T hT h₄
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hd
    refine (Filter.eventually_ge_atTop N).mono fun n hn ↦ ?_
    change (gradedDimension T (n+1) : ℤ) - gradedDimension T n = _
    rw [hN (n+1) (by omega), hN n hn, sub_self]
    simp [primeCurveCycle, he]

private theorem primeCurveCycle_length (q : ProjectivePoint 3) (T : Ideal S) [T.IsPrime]
    (hht : (3 : ℕ∞) ≤ T.height) :
    localIntersectionLength q.1 T = if T = q.1.asIdeal then 1 else 0 := by
  classical
  by_cases he : T = q.1.asIdeal
  · subst T
    simpa using localIntersectionLength_self q.1
  · rw [if_neg he]
    apply localIntersectionLength_of_not_le
    intro h
    letI := q.1.isPrime
    have hh := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne h he)
    rw [q.2.2] at hh
    exact (by decide : ¬ ((3 : ℕ∞) + 1 ≤ 3)) ((add_le_add_left hht 1).trans hh)

private theorem intersectionCycle (p : ProjectivePoint 2) (G : S) {d : ℕ}
    (hG : G.IsHomogeneous d) (hGp : G ∉ p.1.asIdeal) :
    ∃ c : ProjectiveCycles 3,
      (∀ q, c q = divisorCoefficient p.1 q.1 (Ideal.Quotient.mk _ G)) ∧
      ∀ᶠ n in Filter.atTop,
        hilbertDifference (Ideal.span {G} ⊔ p.1.asIdeal) n = projectiveDegree c := by
  classical
  let J := Ideal.span {G} ⊔ p.1.asIdeal
  obtain ⟨L, hL, hHilbert, hLength⟩ :=
    gradedPrimeFactors J (homogeneous_sup_singleton p.2.1 hG)
  let C (M : List (Ideal S × ℕ)) : ProjectiveCycles 3 := (M.map fun t ↦ primeCurveCycle t.1).sum
  have hheight (t : Ideal S × ℕ) (ht : t ∈ L) : (3 : ℕ∞) ≤ t.1.height := by
    obtain ⟨hTp, hTh, hJT⟩ := hL t ht
    letI := hTp
    letI := p.1.isPrime
    have hpT : p.1.asIdeal < t.1 := lt_of_le_of_ne (le_sup_right.trans hJT) fun he ↦
      hGp (he ▸ hJT (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
    have hh := Ideal.height_add_one_le_of_lt_of_isPrime hpT
    rw [p.2.2] at hh
    exact hh
  refine ⟨C L, ?_, ?_⟩
  · intro q
    rw [divisorCoefficient_eq_intersectionLength, hLength q.1]
    have hel (M : List (Ideal S × ℕ)) (hM : ∀ t ∈ M, t ∈ L) :
        ∃ k : ℕ, (M.map fun t ↦ localIntersectionLength q.1 t.1).sum = k ∧ C M q = k := by
      induction M with
      | nil => exact ⟨0, by simp, by simp [C]⟩
      | cons t M ih =>
        obtain ⟨k, hk, hc⟩ := ih (fun s hs ↦ hM s (by simp [hs]))
        have ht := hM t (by simp)
        letI := (hL t ht).1
        have hlen := primeCurveCycle_length q t.1 (hheight t ht)
        have hcycle := primeCurveCycle_apply q t.1
        by_cases he : t.1 = q.1.asIdeal
        · refine ⟨1+k, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons, hk, hlen, if_pos he, Nat.cast_add, Nat.cast_one]
          · change (primeCurveCycle t.1 + C M) q = _
            rw [Finsupp.add_apply, hcycle, if_pos he, hc]
            push_cast
            rfl
        · exact ⟨k, by simp [hlen, he, hk],
            by simp [C, hcycle, he, show (M.map fun t ↦ primeCurveCycle t.1).sum q = k from hc]⟩
    obtain ⟨k, hk, hc⟩ := hel L (fun _ h ↦ h)
    simpa [hk] using hc
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hHilbert
    have hsum (M : List (Ideal S × ℕ)) (hm : ∀ t ∈ M, t ∈ L) :
        ∀ᶠ n in Filter.atTop,
          ((M.map fun t ↦ gradedDimension t.1 (n+1-t.2)).sum : ℤ) -
          (M.map fun t ↦ gradedDimension t.1 (n-t.2)).sum = projectiveDegree (C M) := by
      induction M with
      | nil => simp [C]
      | cons t M ih =>
        have ht := hm t (by simp)
        letI := (hL t ht).1
        obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp
          (primeCurveCycle_degree t.1 (hL t ht).2.1 (hheight t ht))
        filter_upwards [Filter.eventually_ge_atTop (D+t.2),
          ih (fun s hs ↦ hm s (by simp [hs]))] with n hn hM
        have hs := hD (n-t.2) (by omega)
        unfold hilbertDifference at hs
        change (gradedDimension t.1 (n-t.2+1) : ℤ) -
          gradedDimension t.1 (n-t.2) = _ at hs
        rw [show n-t.2+1 = n+1-t.2 by omega] at hs
        simp only [C, List.map_cons, List.sum_cons, map_add, Int.natCast_add]
        change _ = projectiveDegree (primeCurveCycle t.1) + projectiveDegree (C M)
        linarith only [hs, hM]
    filter_upwards [Filter.eventually_ge_atTop N, hsum L (fun _ h ↦ h)] with n hn hs
    unfold hilbertDifference
    change (gradedDimension J (n+1) : ℤ) - gradedDimension J n = _
    rw [hN (n+1) (by omega), hN n hn]
    exact hs

-- The difference of the two affine-cone divisors of homogeneous forms of the
-- same degree has total projective degree zero.
private theorem homogeneous_divisor_balance (p : ProjectivePoint 2) (G H : S) (d : ℕ)
    (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hGp : G ∉ p.1.asIdeal) (hHp : H ∉ p.1.asIdeal) :
    ∃ c : ProjectiveCycles 3, projectiveDegree c = 0 ∧
      ∀ q, c q = divisorCoefficient p.1 q.1 (Ideal.Quotient.mk _ G) -
        divisorCoefficient p.1 q.1 (Ideal.Quotient.mk _ H) := by
  obtain ⟨cG, hGcoeff, hGdegree⟩ := intersectionCycle p G hG hGp
  obtain ⟨cH, hHcoeff, hHdegree⟩ := intersectionCycle p H hH hHp
  refine ⟨cG - cH, ?_, fun q ↦ by simp [hGcoeff, hHcoeff]⟩
  letI := p.1.isPrime
  have hfunctions (n : ℕ) (hn : d ≤ n) :
      gradedDimension (Ideal.span {G} ⊔ p.1.asIdeal) n =
        gradedDimension (Ideal.span {H} ⊔ p.1.asIdeal) n := by
    have h₁ := gradedDimension_prime_step p.2.1 hG hGp (n-d)
    have h₂ := gradedDimension_prime_step p.2.1 hH hHp (n-d)
    rw [Nat.sub_add_cancel hn] at h₁ h₂
    omega
  obtain ⟨n, hn, hGn, hHn⟩ :=
    ((Filter.eventually_ge_atTop d).and (hGdegree.and hHdegree)).exists
  rw [map_sub, ← hGn, ← hHn]
  unfold hilbertDifference
  rw [show hilbertFunction (Ideal.span {G} ⊔ p.1.asIdeal) n =
      hilbertFunction (Ideal.span {H} ⊔ p.1.asIdeal) n from hfunctions n hn,
    show hilbertFunction (Ideal.span {G} ⊔ p.1.asIdeal) (n+1) =
      hilbertFunction (Ideal.span {H} ⊔ p.1.asIdeal) (n+1) from hfunctions (n+1) (by omega), sub_self]

private theorem divisorCoefficient_eq_zero_of_not_mem {R : Type*} [CommRing R]
    (p q : PrimeSpectrum R) (x : R) (hx : x ∉ q.asIdeal) :
    divisorCoefficient p q (Ideal.Quotient.mk p.asIdeal x) = 0 := by
  classical
  unfold divisorCoefficient
  split
  next h =>
    let P := q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)
    letI : q.asIdeal.IsPrime := q.isPrime
    letI : P.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
    let A := Localization.AtPrime P
    let y : R ⧸ p.asIdeal := Ideal.Quotient.mk p.asIdeal x
    have hy : y ∈ P.primeCompl := by
      show _ ∉ _
      intro hy
      apply hx
      have he := Ideal.comap_map_of_surjective (Ideal.Quotient.mk p.asIdeal)
        Ideal.Quotient.mk_surjective (I := q.asIdeal)
      change _ = q.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk p.asIdeal) at he
      rw [Ideal.mk_ker, sup_eq_left.mpr h] at he
      rw [← he]
      exact hy
    have hu : IsUnit (algebraMap (R ⧸ p.asIdeal) A y) := IsLocalization.map_units A ⟨y, hy⟩
    change ((Module.length A (A ⧸ Ideal.span {algebraMap (R ⧸ p.asIdeal) A y})).toNat : ℤ) = 0
    rw [Ideal.span_singleton_eq_top.mpr hu]
    simp
  next => rfl

private theorem localIntersectionLength_baseChange {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] (p : PrimeSpectrum A) (P : PrimeSpectrum B)
    (hp : p.asIdeal.map (algebraMap A B) = P.asIdeal)
    (hP : P.asIdeal.comap (algebraMap A B) = p.asIdeal) (I : Ideal A) :
    localIntersectionLength P (I.map (algebraMap A B)) = localIntersectionLength p I := by
  letI := p.isPrime
  letI := P.isPrime
  letI : P.asIdeal.LiesOver p.asIdeal := ⟨hP.symm⟩
  let A' := Localization.AtPrime p.asIdeal
  let B' := Localization.AtPrime P.asIdeal
  letI : Algebra A' B' := Localization.AtPrime.algebraOfLiesOver p.asIdeal P.asIdeal
  letI : IsLocalHom (algebraMap A' B') :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have hm : (maximalIdeal A').map (algebraMap A' B') = maximalIdeal B' := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A B B',
      ← Ideal.map_map, hp, Localization.AtPrime.map_eq_maximalIdeal]
  letI : IsSimpleModule B' (B' ⧸ maximalIdeal B') := isSimpleModule_iff_quot_maximal.mpr
    ⟨maximalIdeal B', inferInstance, ⟨LinearEquiv.refl B' _⟩⟩
  let J := I.map (algebraMap A A')
  have hlen := IsLocalRing.length_baseChange A' B' (A' ⧸ J)
  rw [hm, Module.length_eq_one B' (B' ⧸ maximalIdeal B'), mul_one,
    ← (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B' J).toLinearEquiv.length_eq] at hlen
  change Module.length B' (B' ⧸ (I.map (algebraMap A B)).map (algebraMap B B')) = _
  have he : (I.map (algebraMap A B)).map (algebraMap B B') = J.map (algebraMap A' B') := by
    dsimp only [J]
    rw [Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  exact (congrArg (fun H : Ideal B' ↦ Module.length B' (B' ⧸ H)) he).trans hlen

private theorem localIntersectionLength_localization {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (P : PrimeSpectrum B) (I : Ideal A) :
    localIntersectionLength P (I.map (algebraMap A B)) =
      localIntersectionLength (PrimeSpectrum.comap (algebraMap A B) P) I := by
  letI := IsLocalization.flat B M
  apply localIntersectionLength_baseChange
  · exact IsLocalization.map_under M B P.asIdeal
  · rfl

private theorem cone_flat (j : I) : Module.Flat (OpenRing (X j)) (ConeRing j) := by
  let B := OpenRing (X j)
  let P := Polynomial B
  let V := ConeRing j
  let U := Localization.Away (Polynomial.X : P)
  let e : U ≃ₐ[B] V :=
    { (conePolynomialEquiv j).1 with commutes' := (conePolynomialEquiv j).2 }
  letI : Module.Flat B U := Module.Flat.trans B P U
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

private theorem away_num_spec {f : S} {d : ℕ} (hf : f.IsHomogeneous d)
    (k : ℕ) (G : S) (hG : G.IsHomogeneous (k * d)) :
    algebraMap (OpenRing f) (Localization.Away f) (Away.mk grading hf k G hG) *
      algebraMap S (Localization.Away f) (f ^ k) = algebraMap S (Localization.Away f) G := by
  change (Localization.mk G ⟨f^k, k, rfl⟩ : Localization.Away f) * _ = _
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

private theorem closure_mono_iff {F : S} (hF : F.IsHomogeneous 625)
    (p q : PrimeSpectrum (OpenRing F)) :
    (closurePrime hF p).asIdeal ≤ (closurePrime hF q).asIdeal ↔ p.asIdeal ≤ q.asIdeal := by
  have hnum (r : PrimeSpectrum (OpenRing F)) (z : NumDenSameDeg grading (Submonoid.powers F)) :
      z.num.1 ∈ (closurePrime hF r).asIdeal ↔ HomogeneousLocalization.mk z ∈ r.asIdeal :=
    ProjIsoSpecTopComponent.FromSpec.num_mem_carrier_iff hF (by decide) r z
  constructor
  · intro h x hx
    obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective x
    exact (hnum q z).mp (h ((hnum p z).mpr hx))
  · intro h
    rw [← (closure_homogeneous hF p).toIdeal_homogeneousCore_eq_self,
      Ideal.homogeneousCore, HomogeneousIdeal.toIdeal]
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨a, n, ha⟩, hp, rfl⟩
    let z : NumDenSameDeg grading (Submonoid.powers F) :=
      ⟨n * 625, ⟨a ^ 625, by simpa [nsmul_eq_mul, Nat.mul_comm] using SetLike.pow_mem_graded 625 ha⟩,
        ⟨F ^ n, show (F ^ n).IsHomogeneous (n * 625) from
          by simpa only [Nat.mul_comm] using hF.pow n⟩, ⟨n, rfl⟩⟩
    apply (closurePrime hF q).isPrime.mem_of_pow_mem 625
    exact (hnum q z).mpr (h ((hnum p z).mp ((closurePrime hF p).asIdeal.pow_mem_of_mem hp 625 (by decide))))


private theorem cone_comap_map (j : I) (J : Ideal (OpenRing (X j))) :
    (J.map (algebraMap (OpenRing (X j)) (ConeRing j))).comap
      (algebraMap (OpenRing (X j)) (ConeRing j)) = J := by
  let B := OpenRing (X j)
  let U := Localization.Away (Polynomial.X : Polynomial B)
  let V := ConeRing j
  let e := (conePolynomialEquiv j).1
  let l : U →+* B := Localization.awayLift (Polynomial.evalRingHom (1 : B)) Polynomial.X (by simp)
  let r : V →+* B := l.comp e.symm.toRingHom
  have hr : r.comp (algebraMap B V) = RingHom.id B := by
    apply RingHom.ext
    intro b
    change l (e.symm (algebraMap B V b)) = b
    rw [← (conePolynomialEquiv j).2 b, RingEquiv.symm_apply_apply]
    exact (IsLocalization.Away.lift_eq _ _ _).trans (Polynomial.eval_C : Polynomial.eval 1 (Polynomial.C b) = b)
  apply le_antisymm _ Ideal.le_comap_map
  intro b hb
  change algebraMap B V b ∈ J.map (algebraMap B V) at hb
  have hz := Ideal.mem_map_of_mem r hb
  rw [Ideal.map_map, hr, Ideal.map_id] at hz
  change r (algebraMap B V b) ∈ J at hz
  have he : r (algebraMap B V b) = b := DFunLike.congr_fun hr b
  rwa [he] at hz

private theorem cone_intersection (j : I) (p q : PrimeSpectrum (OpenRing (X j)))
    (G : S) (d : ℕ) (hG : G.IsHomogeneous (d * 1)) :
    let P (r : PrimeSpectrum (OpenRing (X j))) : PrimeSpectrum S :=
      ⟨ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading) (hvar j) (by decide) r,
        ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.prime (hvar j) (by decide) r⟩
    localIntersectionLength (P q) (Ideal.span {G} ⊔ (P p).asIdeal) =
      localIntersectionLength q (Ideal.span {Away.mk grading (hvar j) d G hG} ⊔ p.asIdeal) := by
  dsimp only
  let B := OpenRing (X j)
  let V := ConeRing j
  let P (r : PrimeSpectrum B) : PrimeSpectrum S :=
    ⟨ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading) (hvar j) (by decide) r,
      ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.prime (hvar j) (by decide) r⟩
  let Q := (P q).asIdeal.map (algebraMap S V)
  letI := (P q).isPrime
  have hne : X j ∉ (P q).asIdeal :=
    ProjIsoSpecTopComponent.FromSpec.carrier.denom_notMem (hvar j) (by decide) q
  have hd := (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := (P q).asIdeal) (X j)).mpr hne
  letI : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X j : S)) V _
    (P q).isPrime hd
  let Q' : PrimeSpectrum V := ⟨Q, inferInstance⟩
  have hq : PrimeSpectrum.comap (algebraMap S V) Q' = P q := by
    apply PrimeSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (X j : S)) V (P q).isPrime hd
  letI := cone_flat j
  have hB : q.asIdeal.map (algebraMap B V) = Q'.asIdeal := (cone_chart_map j q).symm
  have hBc : Q'.asIdeal.comap (algebraMap B V) = q.asIdeal := by
    rw [← hB]
    exact cone_comap_map j q.asIdeal
  let a := Away.mk grading (hvar j) d G hG
  have hI : (Ideal.span {G} ⊔ (P p).asIdeal).map (algebraMap S V) =
      (Ideal.span {a} ⊔ p.asIdeal).map (algebraMap B V) := by
    rw [Ideal.map_sup, Ideal.map_sup, cone_chart_map j p, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, ← away_num_spec (hvar j) d G hG,
      Ideal.span_singleton_mul_right_unit]
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := V) (X j : S)).pow d
  have hS := localIntersectionLength_localization (Submonoid.powers (X j : S)) Q'
    (Ideal.span {G} ⊔ (P p).asIdeal)
  rw [hq, hI] at hS
  exact hS.symm.trans (localIntersectionLength_baseChange q Q' hB hBc _)

private theorem awayMap_num_spec {f g z : S} {d e : ℕ}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) (hz : z = f*g)
    (k : ℕ) (G : S) (hG : G.IsHomogeneous (k*d)) :
    algebraMap (OpenRing z) (Localization.Away z)
      (awayMap grading hg hz (Away.mk grading hf k G hG)) *
      algebraMap S (Localization.Away z) (f^k) = algebraMap S (Localization.Away z) G := by
  subst z
  let V := Localization.Away (f*g)
  let t := algebraMap S V
  have hu : IsUnit (t (f*g)) := IsLocalization.Away.algebraMap_isUnit (S := V) _
  have hg' : IsUnit (t (g^k)) := by
    rw [map_pow]
    exact (isUnit_of_mul_isUnit_right (by simpa only [map_mul] using hu)).pow k
  apply hg'.mul_left_inj.mp
  have hfg : (f*g).IsHomogeneous (d+e) := hf.mul hg
  have hnum : (G*g^k).IsHomogeneous (k*(d+e)) := by
    rw [Nat.mul_add]
    exact hG.mul (by simpa only [Nat.mul_comm] using hg.pow k)
  have he : awayMap grading hg (rfl : f*g = f*g) (Away.mk grading hf k G hG) =
      Away.mk grading hfg k (G*g^k) hnum := by
    exact awayMap_mk grading hg rfl k hf G hG
  rw [mul_assoc, ← map_mul, ← mul_pow, he]
  exact (away_num_spec hfg k (G*g^k) hnum).trans (map_mul t G (g^k))

private theorem awayMap_normalized_span {F : S} (hF : F.IsHomogeneous 625) (j : I)
    (k : ℕ) (G : S) (hG : G.IsHomogeneous (k * 625)) :
    let a := Away.mk grading hF k G hG
    let b := Away.mk grading (hvar j) (k*625) G (by simpa using hG)
    Ideal.span {awayMap grading (hvar j) (rfl : F*X j = _) a} =
      Ideal.span {awayMap grading hF (mul_comm F (X j)) b} := by
  dsimp only
  let T := OpenRing (F*X j)
  let V := Localization.Away (F*X j)
  let f := awayMap grading (hvar j) (rfl : F*X j = _)
  let g := awayMap grading hF (mul_comm F (X j))
  let z := Away.isLocalizationElem (hvar j) hF
  let a := Away.mk grading hF k G hG
  let b := Away.mk grading (hvar j) (k*625) G (by simpa using hG)
  letI : Algebra (OpenRing (X j)) T := g.toAlgebra
  letI : IsLocalization.Away z T := Away.isLocalization_mul (hvar j) hF (mul_comm F (X j)) (by decide)
  have hz : IsUnit (g z) := IsLocalization.Away.algebraMap_isUnit (S := T) z
  have he : g b = f a * (g z)^k := by
    apply HomogeneousLocalization.val_injective
    change algebraMap T V (g b) = algebraMap T V (f a * (g z)^k)
    let t := algebraMap S V
    have hu : IsUnit (t (F*X j)) := IsLocalization.Away.algebraMap_isUnit (S := V) _
    have hj : IsUnit (t ((X j : S)^(k*625))) := by
      rw [map_pow]
      exact (isUnit_of_mul_isUnit_right (by simpa only [map_mul] using hu)).pow _
    apply hj.mul_left_inj.mp
    have hb' : algebraMap T V (g b) * t ((X j : S)^(k*625)) = t G :=
      awayMap_num_spec (hvar j) hF (mul_comm F (X j)) (k*625) G (by simpa using hG)
    rw [hb', map_mul, map_pow, mul_assoc]
    have hw : algebraMap T V (g z) * t ((X j : S)^625) = t F := calc
      _ = t (F^1) :=
        awayMap_num_spec (hvar j) hF (mul_comm F (X j)) 625 (F^1) (by simpa using hF)
      _ = _ := congrArg t (pow_one F)
    have hp : t ((X j : S)^(k*625)) = (t ((X j : S)^625))^k := by
      rw [← map_pow, ← pow_mul, Nat.mul_comm]
    rw [hp, ← mul_pow, hw]
    exact (awayMap_num_spec hF (hvar j) rfl k G hG).symm.trans
      (congrArg (fun y ↦ algebraMap T V (f a) * y) (map_pow t F k))
  change Ideal.span {f a} = Ideal.span {g b}
  rw [he, Ideal.span_singleton_mul_right_unit (hz.pow k)]

private theorem chart_intersection {F : S} (hF : F.IsHomogeneous 625)
    (p q : PrimeSpectrum (OpenRing F)) (k : ℕ) (G : S) (hG : G.IsHomogeneous (k * 625))
    (hpq : p.asIdeal ≤ q.asIdeal) :
    localIntersectionLength (closurePrime hF q) (Ideal.span {G} ⊔ (closurePrime hF p).asIdeal) =
      localIntersectionLength q (Ideal.span {Away.mk grading hF k G hG} ⊔ p.asIdeal) := by
  classical
  obtain ⟨r, ⟨j, rfl⟩, hd⟩ := Ideal.exists_disjoint_powers_of_span_eq_top _
    (chartCover F hF) q.asIdeal q.isPrime.ne_top
  let z := Away.isLocalizationElem hF (hvar j)
  let w := Away.isLocalizationElem (hvar j) hF
  let T := OpenRing (F * X j)
  let B := OpenRing (X j)
  let A := OpenRing F
  letI : Algebra A T := (awayMap grading (hvar j) rfl).toAlgebra
  letI : Algebra B T := (awayMap grading hF (mul_comm F (X j))).toAlgebra
  letI : IsLocalization.Away z T := Away.isLocalization_mul hF (hvar j) rfl (by decide)
  letI : IsLocalization.Away w T :=
    Away.isLocalization_mul (hvar j) hF (mul_comm F (X j)) (by decide)
  have hpdis : Disjoint (Submonoid.powers z : Set A) p.asIdeal := hd.symm.mono_right hpq
  let pT : PrimeSpectrum T :=
    ⟨p.asIdeal.map (algebraMap A T),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers z) T _ p.isPrime hpdis⟩
  let qT : PrimeSpectrum T :=
    ⟨q.asIdeal.map (algebraMap A T),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers z) T _ q.isPrime hd.symm⟩
  let pB := PrimeSpectrum.comap (algebraMap B T) pT
  let qB := PrimeSpectrum.comap (algebraMap B T) qT
  have hp : PrimeSpectrum.comap (algebraMap A T) pT = p := by
    apply PrimeSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers z) T p.isPrime hpdis
  have hq : PrimeSpectrum.comap (algebraMap A T) qT = q := by
    apply PrimeSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers z) T q.isPrime hd.symm
  have hclosure (u : PrimeSpectrum T) :
      (closurePrime hF (PrimeSpectrum.comap (algebraMap A T) u)).asIdeal =
        ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal (𝒜 := grading) (hvar j) (by decide)
          (PrimeSpectrum.comap (algebraMap B T) u) := by
    have hl := carrier_mul hF (hvar j) (by decide) (rfl : F * X j = _) u
    have hr := carrier_mul (hvar j) hF (by decide) (mul_comm F (X j)) u
    exact hl.trans hr.symm
  have hPc := hclosure pT
  have hQc := hclosure qT
  rw [hp] at hPc
  rw [hq] at hQc
  have hG' : G.IsHomogeneous ((k*625)*1) := by simpa using hG
  let a := Away.mk grading hF k G hG
  let b := Away.mk grading (hvar j) (k*625) G hG'
  have hcone := cone_intersection j pB qB G (k*625) hG'
  dsimp only at hcone
  have hS : localIntersectionLength (closurePrime hF q)
      (Ideal.span {G} ⊔ (closurePrime hF p).asIdeal) =
      localIntersectionLength qB (Ideal.span {b} ⊔ pB.asIdeal) := by
    have hq' : closurePrime hF q =
        ⟨_, ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal.prime (hvar j) (by decide) qB⟩ :=
      PrimeSpectrum.ext hQc
    rw [hq', hPc]
    exact hcone
  rw [hS]
  have hlt := localIntersectionLength_localization (Submonoid.powers w) qT
    (Ideal.span {b} ⊔ pB.asIdeal)
  have hrt := localIntersectionLength_localization (Submonoid.powers z) qT
    (Ideal.span {a} ⊔ p.asIdeal)
  rw [hq] at hrt
  have hI : (Ideal.span {b} ⊔ pB.asIdeal).map (algebraMap B T) =
      (Ideal.span {a} ⊔ p.asIdeal).map (algebraMap A T) := by
    have hpb : pB.asIdeal.map (algebraMap B T) = p.asIdeal.map (algebraMap A T) :=
      IsLocalization.map_under (Submonoid.powers w) T pT.asIdeal
    rw [Ideal.map_sup, Ideal.map_sup, hpb, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton]
    exact congrArg (fun J : Ideal T ↦ J ⊔ pT.asIdeal) (awayMap_normalized_span hF j k G hG).symm
  rw [hI] at hlt
  exact hlt.symm.trans hrt

private theorem divisorCoefficient_chart {F : S} (hF : F.IsHomogeneous 625)
    (p q : PrimeSpectrum (OpenRing F)) (k : ℕ) (G : S) (hG : G.IsHomogeneous (k * 625)) :
    divisorCoefficient p q (Ideal.Quotient.mk _ (Away.mk grading hF k G hG)) =
      divisorCoefficient (closurePrime hF p) (closurePrime hF q) (Ideal.Quotient.mk _ G) := by
  by_cases hpq : p.asIdeal ≤ q.asIdeal
  · rw [divisorCoefficient_eq_intersectionLength, divisorCoefficient_eq_intersectionLength,
      chart_intersection hF p q k G hG hpq]
  · have h' : ¬ (closurePrime hF p).asIdeal ≤ (closurePrime hF q).asIdeal :=
      fun h ↦ hpq ((closure_mono_iff hF p q).mp h)
    simp [divisorCoefficient, hpq, h']

-- On D₊(F), the affine-cone divisor of G minus that of F^k agrees
-- with the divisor of the fraction G/F^k.
set_option maxHeartbeats 480000 in
private theorem restrict_divisor (F : S) (hF : F.IsHomogeneous 625)
    (p : PrimeSpectrum (OpenRing F)) (hp : p.asIdeal.height + 1 = 3)
    (f : OpenRing F ⧸ p.asIdeal) (hf : f ≠ 0) :
    ∃ (P : ProjectivePoint 2) (k : ℕ) (G : S), G.IsHomogeneous (k * 625) ∧
      G ∉ P.1.asIdeal ∧ F ^ k ∉ P.1.asIdeal ∧
      ∀ q : {q : PrimeSpectrum (OpenRing F) // q.asIdeal.height = 3},
        divisorCoefficient p q.1 f =
          divisorCoefficient P.1 (curveClosure hF q).1 (Ideal.Quotient.mk _ G) -
          divisorCoefficient P.1 (curveClosure hF q).1 (Ideal.Quotient.mk _ (F ^ k)) := by
  have hp' : p.asIdeal.height = 2 :=
    ENat.add_left_injective_of_ne_top (by decide : (1 : ℕ∞) ≠ ⊤) hp
  let P : ProjectivePoint 2 :=
    ⟨closurePrime hF p, closure_homogeneous hF p, (closure_height hF p).trans hp'⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨k, G, hG, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (𝒜 := grading) hF g
  have hnum (q : PrimeSpectrum (OpenRing F)) :
      G ∈ (closurePrime hF q).asIdeal ↔ (Away.mk grading hF k G hG) ∈ q.asIdeal := by
    exact ProjIsoSpecTopComponent.FromSpec.num_mem_carrier_iff
      (𝒜 := grading) hF (by decide) q
      ⟨k * 625, ⟨G, hG⟩, ⟨F ^ k, show (F ^ k).IsHomogeneous (k * 625) from
        by simpa only [Nat.mul_comm] using hF.pow k⟩, ⟨k, rfl⟩⟩
  have hGp : G ∉ P.1.asIdeal := by
    intro h
    exact hf (Ideal.Quotient.eq_zero_iff_mem.mpr ((hnum p).mp h))
  have hFp : F ^ k ∉ P.1.asIdeal := by
    intro h
    exact ProjIsoSpecTopComponent.FromSpec.carrier.denom_notMem
      (𝒜 := grading) hF (by decide) p (P.1.isPrime.mem_of_pow_mem k h)
  refine ⟨P, k, G, hG, hGp, hFp, ?_⟩
  intro q
  have hFq : F ^ k ∉ (curveClosure hF q).1.asIdeal := by
    intro h
    exact ProjIsoSpecTopComponent.FromSpec.carrier.denom_notMem
      (𝒜 := grading) hF (by decide) q.1 ((curveClosure hF q).1.isPrime.mem_of_pow_mem k h)
  rw [divisorCoefficient_eq_zero_of_not_mem P.1 (curveClosure hF q).1 _ hFq, sub_zero]
  exact divisorCoefficient_chart hF p q.1 k G hG

private theorem map_principal_divisor (F : S) (hF : F.IsHomogeneous 625)
    (p : PrimeSpectrum (OpenRing F)) (hp : p.asIdeal.height + 1 = 3)
    (f : OpenRing F ⧸ p.asIdeal) (hf : f ≠ 0) (z : Cycles (OpenRing F) 3)
    (hz : ∀ q, z q = divisorCoefficient p q.1 f) :
    ∃ c : ProjectiveCycles 3, projectiveDegree c = 0 ∧ restrictCycle hF c z := by
  obtain ⟨P, k, G, hG, hGp, hFp, hcoeff⟩ := restrict_divisor F hF p hp f hf
  have hpow : (F ^ k).IsHomogeneous (k * 625) := by simpa only [Nat.mul_comm] using hF.pow k
  obtain ⟨c, hc, hcq⟩ := homogeneous_divisor_balance P G (F ^ k) (k * 625)
    hG hpow hGp hFp
  exact ⟨c, hc, fun q ↦ (hz q).trans ((hcoeff q).trans (hcq (curveClosure hF q)).symm)⟩

private def openDegree {F : S} (hF : F.IsHomogeneous 625) :
    Cycles (OpenRing F) 3 →ₗ[ℤ] ZMod 5 :=
  Finsupp.linearCombination ℤ (fun q ↦ (curveDegree (curveClosure hF q) : ZMod 5))

-- The closure correspondence identifies open curves with projective curves
-- whose generic points lie outside V(F).
private theorem openCurveEquiv (F : S) (hF : F.IsHomogeneous 625) :
    ∃ e : {q : PrimeSpectrum (OpenRing F) // q.asIdeal.height = 3} ≃
        {Q : ProjectivePoint 3 // F ∉ Q.1.asIdeal},
      ∀ q, (e q).1 = curveClosure hF q := by
  classical
  let forward (q : {q : PrimeSpectrum (OpenRing F) // q.asIdeal.height = 3}) :
      {Q : ProjectivePoint 3 // F ∉ Q.1.asIdeal} :=
    ⟨curveClosure hF q,
      ProjIsoSpecTopComponent.FromSpec.carrier.denom_notMem
        (𝒜 := grading) hF (by decide) q.1⟩
  refine ⟨Equiv.ofBijective forward ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · intro p q he
    have hclosure : (closurePrime hF p.1).asIdeal = (closurePrime hF q.1).asIdeal :=
      congrArg (fun x ↦ x.1.1.asIdeal) he
    have hproj : ProjIsoSpecTopComponent.FromSpec.toFun (𝒜 := grading) hF (by decide) p.1 =
        ProjIsoSpecTopComponent.FromSpec.toFun (𝒜 := grading) hF (by decide) q.1 := by
      apply Subtype.ext
      apply ProjectiveSpectrum.ext
      exact HomogeneousIdeal.ext hclosure
    have hh := congrArg (fun x ↦ ProjIsoSpecTopComponent.toSpec grading F x) hproj
    have hp' := ProjIsoSpecTopComponent.toSpec_fromSpec grading hF (by decide) p.1
    have hq' := ProjIsoSpecTopComponent.toSpec_fromSpec grading hF (by decide) q.1
    exact Subtype.ext (hp'.symm.trans (hh.trans hq'))
  · intro Q
    let P : ProjectiveSpectrum grading :=
      ⟨⟨Q.1.1.asIdeal, Q.1.2.1⟩, Q.1.1.isPrime, fun h ↦
        Q.2 (h (HomogeneousIdeal.mem_irrelevant_of_mem grading (by decide : 0 < 625) hF))⟩
    let X : (ProjectiveSpectrum.basicOpen grading F) :=
      ⟨P, (ProjectiveSpectrum.mem_basicOpen _ _ _).mp Q.2⟩
    let q : PrimeSpectrum (OpenRing F) := ProjIsoSpecTopComponent.toSpec grading F X
    have heq := ProjIsoSpecTopComponent.fromSpec_toSpec grading hF (by decide) X
    have hclosure : closurePrime hF q = Q.1.1 := by
      apply PrimeSpectrum.ext
      exact congrArg (fun x ↦ x.1.asHomogeneousIdeal.toIdeal) heq
    have hheight : q.asIdeal.height = 3 := by
      rw [← closure_height hF q, hclosure]
      exact Q.1.2.2
    exact ⟨⟨q, hheight⟩, Subtype.ext (Subtype.ext hclosure)⟩

private def coordinateIdeal (r : ℕ) : Ideal S :=
  Ideal.span (X '' {i : I | i.down.val < r})

private theorem coordinateIdeal_homogeneous (r : ℕ) : (coordinateIdeal r).IsHomogeneous grading := by
  apply Ideal.homogeneous_span
  rintro _ ⟨i, _, rfl⟩
  exact ⟨1, isHomogeneous_X ℂ i⟩

private theorem coordinateIdeal_ker (r : ℕ) :
    coordinateIdeal r =
      RingHom.ker (killCompl (R := ℂ) (f := (Subtype.val : {i : I // r ≤ i.down.val} → I))
        Subtype.val_injective).toRingHom := by
  classical
  let K := killCompl (R := ℂ) (f := (Subtype.val : {i : I // r ≤ i.down.val} → I))
    Subtype.val_injective
  have hr (i : I) : i ∈ Set.range (Subtype.val : {i : I // r ≤ i.down.val} → I) ↔
      r ≤ i.down.val :=
    ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.property, fun h ↦ ⟨⟨i, h⟩, rfl⟩⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change K (X i) = 0
    change i.down.val < r at hi
    simp [K, killCompl, hr, Nat.not_le.mpr hi]
  · intro g hg
    change K g = 0 at hg
    apply mem_ideal_span_X_image.mpr
    intro m hm
    by_contra! h
    have hs : ↑m.support ⊆ Set.range (Subtype.val : {i : I // r ≤ i.down.val} → I) := by
      intro i hi
      apply (hr i).mpr
      by_contra! hi'
      exact (Finsupp.mem_support_iff.mp hi) (h i hi')
    let l := m.comapDomain (Subtype.val : {i : I // r ≤ i.down.val} → I)
      Subtype.val_injective.injOn
    have hl : l.mapDomain Subtype.val = m := m.mapDomain_comapDomain (Subtype.val : {i : I // r ≤ i.down.val} → I) Subtype.val_injective hs
    have he := coeff_killCompl (p := g) (s := l)
      (hf := (Subtype.val_injective : Function.Injective (Subtype.val : {i : I // r ≤ i.down.val} → I)))
    change (K g).coeff l = _ at he
    rw [hg, coeff_zero, hl] at he
    exact (mem_support_iff.mp hm) he.symm

private instance coordinateIdeal_prime (r : ℕ) : (coordinateIdeal.{u} r).IsPrime := by
  rw [coordinateIdeal_ker]
  exact RingHom.ker_isPrime _

private theorem coordinateIdeal_mono : Monotone (coordinateIdeal.{u}) := by
  intro a b hab
  apply Ideal.span_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, (show i.down.val < a from hi).trans_le hab, rfl⟩

private theorem coordinateIdeal_var (r : ℕ) (i : I) :
    X i ∈ coordinateIdeal r ↔ i.down.val < r := by
  classical
  rw [coordinateIdeal, mem_ideal_span_X_image, X, support_monomial, if_neg one_ne_zero]
  constructor
  · rintro h
    obtain ⟨j, hj, hne⟩ := h _ (Finset.mem_singleton_self _)
    by_cases he : j = i
    · exact he ▸ hj
    · exact (hne (Finsupp.single_eq_of_ne he)).elim
  · intro h m hm
    obtain rfl := Finset.mem_singleton.mp hm
    exact ⟨i, h, by simp⟩

private theorem coordinateIdeal_succ (r : ℕ) (hr : r < 5) :
    coordinateIdeal (r+1) = Ideal.span {X (ULift.up (⟨r, hr⟩ : Fin 5) : I)} ⊔ coordinateIdeal r := by
  let i : I := ⟨⟨r, hr⟩⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change j.down.val < r+1 at hj
    by_cases h : j.down.val < r
    · exact Ideal.mem_sup_right ((coordinateIdeal_var r j).mpr h)
    · have he : j = i := ULift.down_injective (Fin.ext (by change j.down.val = r; omega))
      subst j
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · apply sup_le _ (coordinateIdeal_mono (Nat.le_succ r))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (coordinateIdeal_var (r+1) i).mpr (Nat.lt_succ_self r)

private theorem coordinateIdeal_height (r : ℕ) (hr : r ≤ 5) : (coordinateIdeal.{u} r).height = r := by
  classical
  have hle : (coordinateIdeal.{u} r).height ≤ r := by
    have he : coordinateIdeal.{u} r =
        Ideal.span ((Finset.univ.filter (fun i : I ↦ i.down.val < r)).image (X : I → S) : Set S) := by
      simp [coordinateIdeal]
    have hmin : coordinateIdeal.{u} r ∈ (coordinateIdeal.{u} r).minimalPrimes :=
      ⟨⟨inferInstance, le_rfl⟩, fun _ h _ ↦ h.2⟩
    rw [he] at hmin ⊢
    apply (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
    rw [Finset.card_image_of_injective _ X_injective]
    let e : {i : I // i.down.val < r} ≃ Fin r :=
      ⟨fun i ↦ ⟨i.1.down.val, i.2⟩, fun j ↦ ⟨⟨⟨j.val, j.isLt.trans_le hr⟩⟩, j.isLt⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hc := Fintype.card_congr e
    simpa [Fintype.card_subtype] using hc.le
  apply le_antisymm hle
  clear hle
  induction r with
  | zero => simp
  | succ r ih =>
    let i : I := ⟨⟨r, by omega⟩⟩
    have hlt : coordinateIdeal.{u} r < coordinateIdeal.{u} (r+1) :=
      lt_of_le_of_ne (coordinateIdeal_mono (Nat.le_succ r)) (fun h ↦ by
        have hm := (coordinateIdeal_var (r+1) i).mpr (Nat.lt_succ_self r)
        rw [← h, coordinateIdeal_var] at hm
        exact (Nat.lt_irrefl r) hm)
    push_cast
    exact (add_le_add_left (ih (by omega)) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

private theorem coordinateIdeal_lastPoint (r : ℕ) (hr : r ≤ 4) :
    coordinateIdeal.{u} r ≤ RingHom.ker (MvPolynomial.eval lastPoint) := by
  classical
  apply Ideal.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  change i.down.val < r at hi
  change (MvPolynomial.eval lastPoint) (X i) = 0
  rw [eval_X]
  simp [lastPoint, show i.down ≠ 4 from fun h ↦ by
    have he : i.down.val = 4 := congrArg Fin.val h
    omega]

private theorem hilbert_coordinate_point (n : ℕ) :
    gradedDimension (coordinateIdeal.{u} 4) n = 1 := by
  classical
  let J := coordinateIdeal.{u} 4
  let f := (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  let v : S ⧸ J := f (X lastIndex ^ n)
  have hv : v ≠ 0 := by
    intro h
    have hJ := Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk J (X lastIndex ^ n) = 0 from h)
    have he := coordinateIdeal_lastPoint 4 le_rfl hJ
    change MvPolynomial.eval lastPoint (X lastIndex ^ n) = 0 at he
    simpa [lastPoint, lastIndex] using he
  have hV : (grading n).map f = ℂ ∙ v := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      nth_rw 1 [as_sum g]
      rw [map_sum]
      apply Submodule.sum_mem
      intro m hm
      by_cases hs : ∃ i : I, i.down.val < 4 ∧ m i ≠ 0
      · have hz : f (monomial m (g.coeff m)) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          apply mem_ideal_span_X_image.mpr
          rw [support_monomial, if_neg (mem_support_iff.mp hm)]
          simpa using hs
        rw [hz]
        exact Submodule.zero_mem _
      · have hes : m = Finsupp.single lastIndex n := by
          have hdeg : m.degree = n := by
            simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
              (show g.IsHomogeneous n from hg) (mem_support_iff.mp hm)
          have he : m = Finsupp.single lastIndex (m lastIndex) := by
            ext j
            by_cases hj : j = lastIndex
            · simp [hj]
            · have hval : j.down.val < 4 := by
                have h := j.down.isLt
                by_contra! h'
                exact hj (ULift.down_injective (Fin.ext (by change j.down.val = 4; omega)))
              have hz : m j = 0 := not_ne_iff.mp (fun hz ↦ hs ⟨j, hval, hz⟩)
              simp [Finsupp.single_eq_of_ne hj, hz]
          conv at hdeg => lhs; rw [he, Finsupp.degree_single]
          rw [he, hdeg]
        rw [hes, ← C_mul_X_pow_eq_monomial, C_mul']
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact ⟨_, by simpa using (isHomogeneous_X ℂ lastIndex).pow n, rfl⟩
  unfold gradedDimension
  change Module.finrank ℂ ((grading n).map f) = 1
  rw [hV, finrank_span_singleton hv]

private theorem hilbert_coordinate_line (n : ℕ) :
    hilbertDifference (coordinateIdeal.{u} 3) n = 1 := by
  let i : I.{u} := ⟨⟨3, by decide⟩⟩
  have hi : X i ∉ coordinateIdeal 3 := (coordinateIdeal_var 3 i).not.mpr (Nat.lt_irrefl 3)
  have hstep := gradedDimension_prime_step (coordinateIdeal_homogeneous 3) (isHomogeneous_X ℂ i) hi n
  rw [← coordinateIdeal_succ 3 (by decide), hilbert_coordinate_point] at hstep
  unfold hilbertDifference
  change (gradedDimension (coordinateIdeal 3) (n+1) : ℤ) - gradedDimension (coordinateIdeal 3) n = 1
  omega


private theorem closurePrime_exists {F : S} (hF : F.IsHomogeneous 625)
    (P : PrimeSpectrum S) (hP : P.asIdeal.IsHomogeneous grading) (h : F ∉ P.asIdeal) :
    ∃ p : PrimeSpectrum (OpenRing F), closurePrime hF p = P := by
  let Q : ProjectiveSpectrum grading :=
    ⟨⟨P.asIdeal, hP⟩, P.isPrime, fun hl ↦
      h (hl (HomogeneousIdeal.mem_irrelevant_of_mem grading (by decide : 0 < 625) hF))⟩
  let X : (ProjectiveSpectrum.basicOpen grading F) :=
    ⟨Q, (ProjectiveSpectrum.mem_basicOpen _ _ _).mp h⟩
  let p : PrimeSpectrum (OpenRing F) := ProjIsoSpecTopComponent.toSpec grading F X
  refine ⟨p, PrimeSpectrum.ext ?_⟩
  have he := ProjIsoSpecTopComponent.fromSpec_toSpec grading hF (by decide) X
  exact congrArg (fun x ↦ x.1.asHomogeneousIdeal.toIdeal) he

private theorem divisorCoefficient_pow {R : Type*} [CommRing R]
    (p q : PrimeSpectrum R) (x : R) (hx : x ∉ p.asIdeal) (n : ℕ) :
    divisorCoefficient p q (Ideal.Quotient.mk _ (x^n)) =
      (n : ℤ) * divisorCoefficient p q (Ideal.Quotient.mk _ x) := by
  classical
  unfold divisorCoefficient
  split_ifs with h
  · letI := p.isPrime
    letI := q.isPrime
    let J := q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)
    letI : J.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
    let A := Localization.AtPrime J
    let y : A := algebraMap (R ⧸ p.asIdeal) A (Ideal.Quotient.mk _ x)
    have hy : y ≠ 0 := by
      simpa only [y, map_zero] using
        (IsLocalization.injective A J.primeCompl_le_nonZeroDivisors).ne
          (Ideal.Quotient.eq_zero_iff_mem.not.mpr hx)
    change ((Ring.ord A (algebraMap (R ⧸ p.asIdeal) A (Ideal.Quotient.mk _ (x^n)))).toNat : ℤ) =
      (n : ℤ) * ((Ring.ord A y).toNat : ℤ)
    rw [map_pow, map_pow, Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hy), nsmul_eq_mul]
    simp
  · simp

-- The line X₀ = X₁ = X₂ = 0 lies in the plane X₀ = X₁ = 0.
-- On this plane, the fraction X₂^625/F has divisor 625 times the line
-- after restriction to the complement of F. The closure has degree one.
private theorem coordinateLine (F : S) (hF : F.IsHomogeneous 625)
    (hne : MvPolynomial.eval lastPoint F ≠ 0) :
    ∃ q : {q : PrimeSpectrum (OpenRing F) // q.asIdeal.height = 3},
      curveDegree (curveClosure hF q) = 1 ∧
      (625 : ℕ) • (Finsupp.single q (1 : ℤ) : Cycles (OpenRing F) 3)
        ∈ rationalEquivalence (OpenRing F) 3 := by
  classical
  let x : S := X (⟨⟨2, by decide⟩⟩ : I)
  let P : PrimeSpectrum S := ⟨coordinateIdeal 2, inferInstance⟩
  let Q : PrimeSpectrum S := ⟨coordinateIdeal 3, inferInstance⟩
  have hn (r : ℕ) (hr : r ≤ 4) : F ∉ coordinateIdeal r := fun h ↦ hne (coordinateIdeal_lastPoint r hr h)
  obtain ⟨p, hp⟩ := closurePrime_exists hF P (coordinateIdeal_homogeneous 2) (hn 2 (by decide))
  obtain ⟨q, hq⟩ := closurePrime_exists hF Q (coordinateIdeal_homogeneous 3) (hn 3 (by decide))
  have hph := (closure_height hF p).symm.trans
    ((congrArg (fun t : PrimeSpectrum S ↦ t.asIdeal.height) hp).trans (coordinateIdeal_height 2 (by decide)))
  have hqh := (closure_height hF q).symm.trans
    ((congrArg (fun t : PrimeSpectrum S ↦ t.asIdeal.height) hq).trans (coordinateIdeal_height 3 (by decide)))
  let q' : {q : PrimeSpectrum (OpenRing F) // q.asIdeal.height = 3} := ⟨q, hqh⟩
  refine ⟨q', curveDegree_eq _ (Filter.Eventually.of_forall fun n ↦ ?_), ?_⟩
  · change hilbertDifference (closurePrime hF q).asIdeal n = 1
    rw [hq]
    exact hilbert_coordinate_line n
  · let G := x^625
    have hG : G.IsHomogeneous (1*625) := by
      simpa [G, x] using (isHomogeneous_X ℂ (⟨⟨2, by decide⟩⟩ : I)).pow 625
    let g := Away.mk grading hF 1 G hG
    have hx : x ∉ P.asIdeal := (coordinateIdeal_var 2 _).not.mpr (Nat.lt_irrefl 2)
    have hGp : G ∉ P.asIdeal := fun h ↦ hx (P.isPrime.mem_of_pow_mem 625 h)
    have hnG : g ∉ p.asIdeal := by
      intro hg
      have hh := (ProjIsoSpecTopComponent.FromSpec.num_mem_carrier_iff (𝒜 := grading) hF (by decide) p
        ⟨625, ⟨G, by simpa using hG⟩, ⟨F ^ 1, by simpa using hF⟩, ⟨1, rfl⟩⟩).mpr hg
      change G ∈ (closurePrime hF p).asIdeal at hh
      rw [hp] at hh
      exact hGp hh
    apply Submodule.subset_span
    have hh : p.asIdeal.height + 1 = 3 := by rw [hph]; rfl
    refine ⟨p, Ideal.Quotient.mk _ g, hh, Ideal.Quotient.eq_zero_iff_mem.not.mpr hnG, ?_⟩
    · intro s
      rw [divisorCoefficient_chart hF p s.1 1 G hG, hp, divisorCoefficient_pow P _ x hx 625]
      rw [divisorCoefficient_eq_intersectionLength]
      let T := (closurePrime hF s.1).asIdeal
      have hT : T.height = 3 := (closure_height hF s.1).trans s.2
      have he : Ideal.span {x} ⊔ P.asIdeal = Q.asIdeal := (coordinateIdeal_succ 2 (by decide)).symm
      rw [he]
      by_cases hs : s = q'
      · subst s
        change _ = (625 : ℤ) * ↑(localIntersectionLength (closurePrime hF q) Q.asIdeal).toNat
        rw [hq, localIntersectionLength_self]
        simp
      · have hh : ¬ Q.asIdeal ≤ T := by
          letI := (closurePrime hF s.1).isPrime
          intro hl
          have heq : Q.asIdeal = T := hl.eq_of_not_lt fun ht ↦ by
            have hbad := Ideal.height_add_one_le_of_lt_of_isPrime ht
            change (coordinateIdeal 3).height + 1 ≤ T.height at hbad
            rw [coordinateIdeal_height 3 (by decide), hT] at hbad
            exact (by decide : ¬ ((3 : ℕ∞) + 1 ≤ 3)) hbad
          apply hs
          apply Subtype.ext
          have hs' : (closurePrime hF s.1).asIdeal ≤ (closurePrime hF q).asIdeal := by
            rw [hq]
            exact heq.ge
          have hq' : (closurePrime hF q).asIdeal ≤ (closurePrime hF s.1).asIdeal := by
            rw [hq]
            exact heq.le
          apply PrimeSpectrum.ext
          exact le_antisymm ((closure_mono_iff hF s.1 q).mp hs') ((closure_mono_iff hF q s.1).mp hq')
        rw [localIntersectionLength_of_not_le _ _ hh]
        simp [Finsupp.single_eq_of_ne hs]

private theorem openDegree_annihilates (F : S) (hF : F.IsHomogeneous 625)
    (hboundary : ∀ Q : ProjectivePoint 3, F ∈ Q.1.asIdeal → (5 : ℤ) ∣ curveDegree Q) :
    rationalEquivalence (OpenRing F) 3 ≤ LinearMap.ker (openDegree hF) := by
  classical
  rw [rationalEquivalence, Submodule.span_le]
  rintro z ⟨p, f, hp, hf, hz⟩
  change openDegree hF z = 0
  obtain ⟨c, hc, hrestrict⟩ := map_principal_divisor F hF p hp f hf z hz
  obtain ⟨e, he⟩ := openCurveEquiv F hF
  let embedding : {q : PrimeSpectrum (OpenRing F) // q.asIdeal.height = 3} ↪
      ProjectivePoint 3 :=
    ⟨fun q ↦ (e q).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hem (q : {q : PrimeSpectrum (OpenRing F) // q.asIdeal.height = 3}) :
      embedding q = curveClosure hF q := he q
  let L : ProjectiveCycles 3 →ₗ[ℤ] ZMod 5 :=
    Finsupp.linearCombination ℤ (fun Q ↦ (curveDegree Q : ZMod 5))
  have hmap : L (z.embDomain embedding) = openDegree hF z := by
    simp only [L, Finsupp.linearCombination_embDomain, openDegree, Function.comp_def, hem] <;> rfl
  have hcast : L c = (projectiveDegree c : ZMod 5) := by
    simp [L, projectiveDegree, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  have hboundaryDifference : L (c - z.embDomain embedding) = 0 := by
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro Q _
    by_cases hQ : F ∈ Q.1.asIdeal
    · have hmod : (curveDegree Q : ZMod 5) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hboundary Q hQ)
      simp [hmod]
    · let q := e.symm ⟨Q, hQ⟩
      have hq : embedding q = Q := congrArg Subtype.val (e.apply_symm_apply ⟨Q, hQ⟩)
      have hcoeff : c (embedding q) = z q := by simpa only [hem] using (hrestrict q).symm
      simp [← hq, hcoeff]
  rw [map_sub, hcast, hc, Int.cast_zero, hmap, zero_sub, neg_eq_zero] at hboundaryDifference
  exact hboundaryDifference

end

end OMA.MO334455

open OMA.MO334455 OMA.S_mo_334455

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334455.main) := by
  intro assertion
  obtain ⟨F, hF, hFpoint, htrento⟩ := trentoHypersurface
  have hne : F ≠ 0 := fun h ↦ hFpoint (by simp [h])
  letI := openDomain hne
  letI := openAlgebra F
  letI := openSmooth F hF hne
  have hboundary (Q : ProjectivePoint 3) (hQ : F ∈ Q.1.asIdeal) :
      (5 : ℤ) ∣ curveDegree Q := by
    obtain ⟨d, hd, hdeg⟩ := htrento Q hQ
    rwa [curveDegree_eq Q hdeg]
  obtain ⟨q, hq, htorsion⟩ := coordinateLine F hF hFpoint
  let N := rationalEquivalence (OpenRing F) 3
  let c : Cycles (OpenRing F) 3 := Finsupp.single q 1
  let z : ChowGroup (OpenRing F) 3 := N.mkQ c
  have hz : (625 : ℕ) • z = 0 := by
    change (625 : ℕ) • N.mkQ c = 0
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero N).mpr htorsion
  have hkill := assertion (OpenRing F) 4 3 (openDimension F hF hFpoint) (by decide)
    (by decide) z 625 (by decide) hz
  have hc : c ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hkill
  have hzero : openDegree hF c = 0 := openDegree_annihilates F hF hboundary hc
  have hone : openDegree hF c = 1 := by
    simp [openDegree, c, Finsupp.linearCombination_single, hq]
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  exact h10 (hone.symm.trans hzero)
