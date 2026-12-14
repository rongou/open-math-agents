import OMAStatements.S_mo_372510
import Mathlib

open Polynomial TensorProduct

noncomputable abbrev K2 : Type := RatFunc (ZMod 2)

noncomputable abbrev f2 : K2[X] := X ^ 2 - C (RatFunc.X)

lemma not_sq (b : K2) : b ^ 2 ≠ RatFunc.X := by
  intro h
  by_cases hb : b = 0
  · subst hb; simp at h; exact RatFunc.X_ne_zero h.symm
  · have := congrArg RatFunc.intDegree h
    rw [pow_two, RatFunc.intDegree_mul hb hb, RatFunc.intDegree_X] at this
    omega

instance f2_irr : Fact (Irreducible f2) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two not_sq⟩

lemma f2_ne : f2 ≠ 0 := f2_irr.out.ne_zero

lemma two_K2 : (2 : K2) = 0 := by
  have : (2 : K2) = algebraMap (ZMod 2) K2 2 := (map_ofNat (algebraMap (ZMod 2) K2) 2).symm
  rw [this]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, map_zero]

lemma sq_in_base (x : AdjoinRoot f2) : ∃ c : K2, x ^ 2 = algebraMap K2 _ c := by
  have h2 : (2 : AdjoinRoot f2) = 0 := by
    have : (2 : AdjoinRoot f2) = algebraMap K2 _ 2 := (map_ofNat (algebraMap K2 _) 2).symm
    rw [this, two_K2, map_zero]
  have hroot : (AdjoinRoot.root f2) ^ 2 = algebraMap K2 _ RatFunc.X := by
    have := AdjoinRoot.eval₂_root f2
    simp only [f2, eval₂_sub, eval₂_X_pow, eval₂_C] at this
    rw [sub_eq_zero] at this
    exact this
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      refine ⟨a + b, ?_⟩
      rw [map_add, map_add, ← ha, ← hb]
      linear_combination (AdjoinRoot.mk f2 p * AdjoinRoot.mk f2 q) * h2
    | monomial n a =>
      refine ⟨a ^ 2 * RatFunc.X ^ n, ?_⟩
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        map_mul, map_pow, map_pow, ← hroot]
      simp only [AdjoinRoot.algebraMap_eq]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_372510.main := by
  refine ⟨K2, AdjoinRoot f2, inferInstance, inferInstance, inferInstance, ?_⟩
  set A := AdjoinRoot f2
  have : Module.Finite K2 A := (AdjoinRoot.powerBasis f2_ne).finite
  have h2 : (2 : A ⊗[K2] A) = 0 := by
    have : (2 : A ⊗[K2] A) = algebraMap K2 _ 2 := (map_ofNat (algebraMap K2 _) 2).symm
    rw [this, two_K2, map_zero]
  -- every element of the kernel squares to zero
  have hnil : ∀ y ∈ KaehlerDifferential.ideal K2 A, y * y = 0 := by
    intro y hy
    rw [← KaehlerDifferential.span_range_eq_ideal] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨c, hc⟩ := sq_in_base x
      have e1 : ((1 : A) ⊗ₜ[K2] x) * ((1 : A) ⊗ₜ[K2] x) = algebraMap K2 _ c := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_two, hc,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have e2 : (x ⊗ₜ[K2] (1 : A)) * (x ⊗ₜ[K2] (1 : A)) = algebraMap K2 _ c := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_two, hc,
          Algebra.TensorProduct.algebraMap_apply]
      linear_combination e1 + e2 - (((1 : A) ⊗ₜ[K2] x) * (x ⊗ₜ[K2] (1 : A))
        - algebraMap K2 _ c) * h2
    | zero => simp
    | add a b _ _ ha hb => linear_combination ha + hb + (a * b) * h2
    | smul a b _ hb => rw [smul_eq_mul]; linear_combination (a * a) * hb
  -- dimension count
  have hdimA : Module.finrank K2 A = 2 := by
    rw [(AdjoinRoot.powerBasis f2_ne).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  have hdimT : Module.finrank K2 (A ⊗[K2] A) = 4 := by
    rw [Module.finrank_tensorProduct, hdimA]
  have hI : KaehlerDifferential.ideal K2 A ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (Algebra.TensorProduct.lmul' K2 : A ⊗[K2] A →ₐ[K2] A) :=
      (injective_iff_map_eq_zero _).2 fun a ha => by
        have : a ∈ KaehlerDifferential.ideal K2 A := ha
        rw [hbot] at this
        exact this
    have := LinearMap.finrank_le_finrank_of_injective
      (f := (Algebra.TensorProduct.lmul' K2 : A ⊗[K2] A →ₐ[K2] A).toLinearMap) hinj
    omega
  rintro ⟨rs, hreg, hspan⟩
  cases rs with
  | nil =>
    rw [Ideal.ofList_nil] at hspan
    exact hI hspan.symm
  | cons r rs =>
    rw [RingTheory.Sequence.isRegular_cons_iff] at hreg
    have hr : r ∈ KaehlerDifferential.ideal K2 A := by
      change r ∈ RingHom.ker (Algebra.TensorProduct.lmul' K2 : A ⊗[K2] A →ₐ[K2] A)
      rw [← hspan, Ideal.ofList_cons]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self r)
    have hr0 : r = 0 := hreg.1 (by simp only [smul_eq_mul, mul_zero]; exact hnil r hr)
    have hnt : Nontrivial (A ⊗[K2] A) := by
      apply Module.nontrivial_of_finrank_pos (R := K2)
      omega
    obtain ⟨u, v, huv⟩ := exists_pair_ne (A ⊗[K2] A)
    apply huv
    apply hreg.1
    simp [hr0]
