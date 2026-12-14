import OMAStatements.S_mo_121246
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

open OMA.S_mo_121246
open MvPolynomial DirectSum

namespace OMA.P_mo_121246

lemma euler_hom {K σ : Type} [CommRing K] [Fintype σ]
    {d : ℕ} {f : MvPolynomial σ K} (h : f.IsHomogeneous d) :
    eulerDeriv K σ f = (d : K) • f := by
  classical
  have he := congrFun (map_sum
    (Derivation.coeFnAddMonoidHom (R := K) (A := MvPolynomial σ K)
      (M := MvPolynomial σ K)) (fun i : σ => (X i : MvPolynomial σ K) • pderiv i)
      Finset.univ) f
  have hh : eulerDeriv K σ f = ∑ i : σ, X i * pderiv i f := by
    simpa only [Derivation.coeFnAddMonoidHom_apply, eulerDeriv, Finset.sum_apply,
      Derivation.smul_apply, smul_eq_mul] using he
  rw [hh, h.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

lemma preserves {K σ : Type} [CommRing K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (hI : IsHomogeneousIdeal I)
    (f : MvPolynomial σ K) (hf : f ∈ I) : eulerDeriv K σ f ∈ I := by
  have he : (∑ d ∈ Finset.range (f.totalDegree + 1), eulerDeriv K σ (homogeneousComponent d f))
      = eulerDeriv K σ f := by
    rw [← map_sum, sum_homogeneousComponent]
  rw [← he]
  apply Submodule.sum_mem
  intro d hd
  rw [euler_hom (homogeneousComponent_isHomogeneous d f), Algebra.smul_def]
  exact I.mul_mem_left _ (hI f hf d)

lemma descends {K σ : Type} [CommRing K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (hI : IsHomogeneousIdeal I) :
    ∃ D : Derivation K (MvPolynomial σ K ⧸ I) (MvPolynomial σ K ⧸ I),
      ∀ f, D (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (eulerDeriv K σ f) := by
  let q := Ideal.Quotient.mkₐ K I
  let L := q.toLinearMap.comp (eulerDeriv K σ).toLinearMap
  have hL : I.restrictScalars K ≤ LinearMap.ker L := by
    intro f hf
    exact LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (preserves I hI f hf))
  let D : (MvPolynomial σ K ⧸ I) →ₗ[K] (MvPolynomial σ K ⧸ I) :=
    (I.restrictScalars K).liftQ L hL
  have hD (f : MvPolynomial σ K) : D (Ideal.Quotient.mk I f) = q (eulerDeriv K σ f) := rfl
  refine ⟨⟨D, ?_, ?_⟩, fun f => hD f⟩
  · rw [← (Ideal.Quotient.mk I).map_one, hD, Derivation.map_one_eq_zero, map_zero]
  · intro a b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← (Ideal.Quotient.mk I).map_mul, hD (a * b), hD a, hD b]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    rfl

lemma span_hom {K σ : Type} [CommRing K] {q : MvPolynomial σ K} {n : ℕ}
    (hq : q.IsHomogeneous n) : IsHomogeneousIdeal (Ideal.span {q}) := by
  classical
  intro f hf d
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hf
  have he : q * a = ∑ j ∈ Finset.range (a.totalDegree + 1), q * homogeneousComponent j a := by
    rw [← Finset.mul_sum, sum_homogeneousComponent]
  rw [he, map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [homogeneousComponent_of_mem (hq.mul (homogeneousComponent_isHomogeneous j a))]
  split_ifs
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right q _)
  · exact Submodule.zero_mem _

variable {K : Type} [Field K] [CharZero K]
variable {M : ℤ → Type} [∀ l, AddCommGroup (M l)] [∀ l, Module K (M l)]

lemma weight_of (l : ℤ) (x : M l) :
    weightEulerOp K M (DirectSum.of M l x) = (l : K) • DirectSum.of M l x := by
  rw [← DirectSum.lof_eq_of K, weightEulerOp, DirectSum.toModule_lof, LinearMap.smul_apply]

lemma weight_component (j : ℤ) (m : ⨁ l : ℤ, M l) :
    component K ℤ M j (weightEulerOp K M m) = (j : K) • component K ℤ M j m := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | of l x =>
    rw [weight_of, map_smul]
    by_cases h : l = j
    · subst l
      rfl
    · simp [← DirectSum.lof_eq_of K, DirectSum.component.of, h]
  | add x y hx hy => simp [map_add, smul_add, hx, hy]

lemma eigen (l : ℤ) (m : ⨁ j : ℤ, M j) :
    weightEulerOp K M m = (l : K) • m ↔ ∃ x : M l, m = DirectSum.of M l x := by
  constructor
  · intro h
    refine ⟨component K ℤ M l m, DirectSum.ext_component K fun j => ?_⟩
    by_cases hj : j = l
    · subst j
      simp [← DirectSum.lof_eq_of K]
    · have he := congrArg (component K ℤ M j) h
      rw [weight_component, map_smul] at he
      have hz : ((j : K) - (l : K)) • component K ℤ M j m = 0 := by
        rw [sub_smul, he, sub_self]
      have hc : (j : K) - (l : K) ≠ 0 := sub_ne_zero.mpr (fun e => hj (Int.cast_injective e))
      simp [← DirectSum.lof_eq_of K, DirectSum.component.of, Ne.symm hj,
        (smul_eq_zero.mp hz).resolve_left hc]
  · rintro ⟨x, rfl⟩
    exact weight_of l x

lemma action_rule {σ : Type} [Fintype σ]
    (act : MvPolynomial σ K → (⨁ j : ℤ, M j) → (⨁ j : ℤ, M j))
    (h : IsGradedAction act) (f : MvPolynomial σ K) (m : ⨁ j : ℤ, M j) :
    weightEulerOp K M (act f m) =
      act (eulerDeriv K σ f) m + act f (weightEulerOp K M m) := by
  classical
  obtain ⟨ha, hb, hc, hg⟩ := h
  have h0 (f : MvPolynomial σ K) : act f 0 = 0 := by
    have e := hb f 0 0
    rw [zero_add] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have h1 (m : ⨁ j : ℤ, M j) : act 0 m = 0 := by
    simpa using hc 0 0 m
  have hsingle (d : ℕ) (g : MvPolynomial σ K) (hd : g.IsHomogeneous d) :
      weightEulerOp K M (act g m) =
        act (eulerDeriv K σ g) m + act g (weightEulerOp K M m) := by
    rw [euler_hom hd, hc]
    induction m using DirectSum.induction_on with
    | zero => simp [h0]
    | of l x =>
      have hs : act g ((l : K) • DirectSum.of M l x) = (l : K) • act g (DirectSum.of M l x) := by
        have hz (z : ℤ) : act g (z • DirectSum.of M l x) = z • act g (DirectSum.of M l x) :=
          map_zsmul (⟨⟨act g, h0 g⟩, hb g⟩ : (⨁ j : ℤ, M j) →+ (⨁ j : ℤ, M j)) z _
        simpa only [Int.cast_smul_eq_zsmul] using hz l
      obtain ⟨y, hy⟩ := hg d g hd l x
      rw [weight_of, hs, hy, weight_of, Int.cast_add, Int.cast_natCast, add_smul, add_comm]
    | add x y hx hy =>
      simp only [hb, map_add, smul_add, hx, hy]
      abel
  suffices aux : ∀ (s : Finset ℕ), weightEulerOp K M (act (∑ j ∈ s, homogeneousComponent j f) m) =
      act (eulerDeriv K σ (∑ j ∈ s, homogeneousComponent j f)) m +
        act (∑ j ∈ s, homogeneousComponent j f) (weightEulerOp K M m) by
    simpa only [sum_homogeneousComponent] using aux (Finset.range (f.totalDegree + 1))
  intro s
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, ha, map_add, ih,
      hsingle j _ (homogeneousComponent_isHomogeneous j f)]
    abel

end OMA.P_mo_121246

open OMA.P_mo_121246

theorem OMA.solution : type_of% @OMA.S_mo_121246.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ σ _ d f h
    exact euler_hom h
  · intro K _ σ _ I hI
    exact ⟨preserves I hI, descends I hI⟩
  · intro K _
    have h : (pluckerQuadric24 K).IsHomogeneous 2 :=
      (((isHomogeneous_X K 0).mul (isHomogeneous_X K 5)).sub
        ((isHomogeneous_X K 1).mul (isHomogeneous_X K 4))).add
        ((isHomogeneous_X K 2).mul (isHomogeneous_X K 3))
    exact ⟨h, euler_hom h, span_hom h⟩
  · intro K _ _ M _ _
    refine ⟨eigen, ?_, fun σ _ => action_rule (σ := σ)⟩
    intro T hT
    apply DirectSum.linearMap_ext
    intro l
    apply LinearMap.ext
    intro x
    exact (hT l x).trans (weight_of l x).symm
  · intro K _ p _ hp
    let f := (X 0 : MvPolynomial (Fin 1) K) ^ p
    have h : f.IsHomogeneous p := isHomogeneous_X_pow 0 p
    have hc : (p : K) = 0 := CharP.cast_eq_zero K p
    refine ⟨(euler_hom h).trans (by rw [hc, zero_smul]), fun h' => ?_⟩
    have hf : f ≠ 0 := pow_ne_zero _ (X_ne_zero _)
    apply hf
    change f.IsHomogeneous 0 at h'
    rw [← homogeneousComponent_eq_self h', homogeneousComponent_of_mem h, if_neg hp.ne_zero.symm]
