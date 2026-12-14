import OMAStatements.S_mo_120273
import Mathlib

-- Problem: mo-120273
-- Upstream: https://mathoverflow.net/questions/120273
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_120273

open OMA.S_mo_120273
open scoped TensorProduct
open IsLocalRing
open Algebra.TensorProduct

universe u

noncomputable def residueTo {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T]
    (h : Function.Surjective ((residue T).comp (algebraMap k T))) : T →ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (ResidueField T))
    ⟨(algebraMap k (ResidueField T)).injective, h⟩).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom k T (ResidueField T))

lemma residueTo_ker {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] (h : Function.Surjective ((residue T).comp (algebraMap k T))) :
    RingHom.ker (residueTo h) = maximalIdeal T :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨algebraMap k T x, by simp⟩))

lemma algHom_to_field_unique {k T F : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] [Field F] [Algebra k F]
    (p : T →ₐ[k] k) (f : T →ₐ[k] F) (hf : RingHom.ker f = maximalIdeal T) :
    f = (Algebra.ofId k F).comp p := by
  have hp := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p
    (fun x => ⟨algebraMap k T x, by simp⟩))
  ext x
  have hx : x - algebraMap k T (p x) ∈ RingHom.ker f := by
    rw [hf, ← hp, RingHom.mem_ker]
    simp
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at hx
  exact hx

lemma hom_to_k_unique {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] (p f : T →ₐ[k] k) : f = p := by
  have h := algHom_to_field_unique p f
    (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f
      (fun x => ⟨algebraMap k T x, by simp⟩)))
  ext x
  simpa using DFunLike.congr_fun h x

section Tensor

variable {k S A R : Type u} [Field k] [CommRing S] [CommRing A] [CommRing R]
  [Algebra k S] [Algebra k A] [Algebra k R]
  [Algebra S A] [Algebra S R] [IsScalarTower k S A] [IsScalarTower k S R]

noncomputable abbrev leftHom : A →ₐ[k] A ⊗[S] R := includeLeft

noncomputable abbrev rightHom : R →ₐ[k] A ⊗[S] R :=
  (includeRight (R := S) (A := A) (B := R)).restrictScalars k

lemma hom_agree :
    (leftHom (k := k) (S := S) (A := A) (R := R)).comp
      (IsScalarTower.toAlgHom k S A) =
    (rightHom (k := k) (S := S) (A := A) (R := R)).comp
      (IsScalarTower.toAlgHom k S R) := by
  ext x
  change (algebraMap S A x) ⊗ₜ[S] (1 : R) = (1 : A) ⊗ₜ[S] (algebraMap S R x)
  simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

noncomputable def tensorLift {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C)
    (h : f.comp (IsScalarTower.toAlgHom k S A) =
      g.comp (IsScalarTower.toAlgHom k S R)) : A ⊗[S] R →ₐ[k] C := by
  letI : Algebra S C := (f.comp (IsScalarTower.toAlgHom k S A)).toRingHom.toAlgebra
  letI : IsScalarTower k S C := IsScalarTower.of_algebraMap_eq (fun x => by
    change algebraMap k C x = f (algebraMap S A (algebraMap k S x))
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes])
  let f' : A →ₐ[S] C := { f.toRingHom with commutes' := fun _ => rfl }
  let g' : R →ₐ[S] C := { g.toRingHom with commutes' := fun s => (DFunLike.congr_fun h s).symm }
  exact (Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all _ _)).restrictScalars k

lemma tensorLift_tmul {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C) (h) (a : A) (r : R) :
    tensorLift (S := S) f g h (a ⊗ₜ[S] r) = f a * g r := rfl

lemma tensorLift_left {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C) (h) :
    (tensorLift (S := S) f g h).comp leftHom = f := by
  ext a
  change tensorLift f g h (a ⊗ₜ[S] (1 : R)) = f a
  simp [tensorLift_tmul]

lemma tensorLift_right {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C) (h) :
    (tensorLift (S := S) f g h).comp rightHom = g := by
  ext r
  change tensorLift f g h ((1 : A) ⊗ₜ[S] r) = g r
  simp [tensorLift_tmul]

lemma tensorHom_ext {C : Type u} [CommRing C] [Algebra k C]
    {f g : A ⊗[S] R →ₐ[k] C}
    (hl : f.comp leftHom = g.comp leftHom) (hr : f.comp rightHom = g.comp rightHom) :
    f = g := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a r =>
    have h₁ := DFunLike.congr_fun hl a
    have h₂ := DFunLike.congr_fun hr r
    change f (a ⊗ₜ[S] (1 : R)) = g (a ⊗ₜ[S] (1 : R)) at h₁
    change f ((1 : A) ⊗ₜ[S] r) = g ((1 : A) ⊗ₜ[S] r) at h₂
    rw [← show (a ⊗ₜ[S] (1 : R)) * ((1 : A) ⊗ₜ[S] r) = a ⊗ₜ[S] r by simp [tmul_mul_tmul],
      map_mul, map_mul, h₁, h₂]

end Tensor
end OMA.Aux_mo_120273

namespace OMA.Aux_mo_120273
open OMA.S_mo_120273
open scoped TensorProduct
open IsLocalRing
open Algebra.TensorProduct
universe u

lemma residue_surjective_of_hom {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] (p : T →ₐ[k] k) :
    Function.Surjective ((residue T).comp (algebraMap k T)) := by
  intro x
  obtain ⟨t, rfl⟩ := residue_surjective x
  have hp := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p
    (fun a => ⟨algebraMap k T a, by simp⟩))
  refine ⟨p t, ?_⟩
  have h : t - algebraMap k T (p t) ∈ maximalIdeal T := by
    rw [← hp, RingHom.mem_ker]
    simp
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at h
  exact h.symm

section Tensor
variable {k S A R : Type u} [Field k] [CommRing S] [CommRing A] [CommRing R]
  [Algebra k S] [Algebra k A] [Algebra k R]
  [Algebra S A] [Algebra S R] [IsScalarTower k S A] [IsScalarTower k S R]
  [IsLocalRing S] [IsLocalRing R] [IsLocalRing A] [IsArtinianRing A]

lemma tensor_local (pA : A →ₐ[k] k) (pR : R →ₐ[k] k) :
    IsLocalRing (A ⊗[S] R) := by
  let T := A ⊗[S] R
  let p : T →ₐ[k] k := tensorLift pA pR (hom_to_k_unique _ _)
  have hp : (RingHom.ker p).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective p (fun a => ⟨algebraMap k T a, by simp⟩)
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨RingHom.ker p, hp, ?_⟩
  intro Q hQ
  let : Q.IsMaximal := hQ
  let : Field (T ⧸ Q) := Ideal.Quotient.field Q
  let q : T →ₐ[k] T ⧸ Q := Ideal.Quotient.mkₐ k Q
  let f := q.comp (leftHom (S := S) (A := A) (R := R))
  let g := q.comp (rightHom (S := S) (A := A) (R := R))
  have hfprime : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hf : RingHom.ker f = maximalIdeal A :=
    eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime _)
  have hf' := algHom_to_field_unique pA f hf
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ∃ r, g r = q t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add t u ht hu =>
      obtain ⟨r, hr⟩ := ht
      obtain ⟨s, hs⟩ := hu
      exact ⟨r + s, by simp [hr, hs]⟩
    | tmul a r =>
      use algebraMap k R (pA a) * r
      have hfa : f a = algebraMap k (T ⧸ Q) (pA a) := DFunLike.congr_fun hf' a
      rw [map_mul, AlgHom.commutes, ← hfa]
      change q (a ⊗ₜ[S] (1 : R)) * q ((1 : A) ⊗ₜ[S] r) = _
      rw [← map_mul, tmul_mul_tmul, mul_one, one_mul]
  have hg' := algHom_to_field_unique pR g
    (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g hg))
  have heq : q = (Algebra.ofId k (T ⧸ Q)).comp p := by
    apply tensorHom_ext
    · change f = _
      rw [AlgHom.comp_assoc]
      change f = (Algebra.ofId k (T ⧸ Q)).comp ((tensorLift pA pR _).comp leftHom)
      rw [tensorLift_left]
      exact hf'
    · change g = _
      rw [AlgHom.comp_assoc]
      change g = (Algebra.ofId k (T ⧸ Q)).comp ((tensorLift pA pR _).comp rightHom)
      rw [tensorLift_right]
      exact hg'
  ext t
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  change q t = 0 ↔ p t = 0
  rw [heq, AlgHom.comp_apply]
  exact map_eq_zero_iff _ (algebraMap k (T ⧸ Q)).injective

noncomputable abbrev tensorArt [Module.Finite S R]
    (pA : A →ₐ[k] k) (pR : R →ₐ[k] k) : ArtLocalAlg k where
  carrier := A ⊗[S] R
  isLocalRing := tensor_local pA pR
  isArtinianRing := IsArtinianRing.of_finite A _
  residueSurjective := by
    let : IsLocalRing (A ⊗[S] R) := tensor_local (S := S) pA pR
    exact residue_surjective_of_hom (tensorLift (S := S) pA pR (hom_to_k_unique _ _))

end Tensor
end OMA.Aux_mo_120273

namespace OMA.Aux_mo_120273
open OMA.S_mo_120273
open scoped TensorProduct
open IsLocalRing
open Algebra.TensorProduct
universe u

section Rep
variable {k S R : Type u} [Field k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    [IsLocalRing S] [IsLocalRing R] [Module.Finite S R]
    (A : ArtLocalAlg k) [Algebra S A.carrier] [IsScalarTower k S A.carrier]
    (pR : R →ₐ[k] k)

noncomputable abbrev tArt : ArtLocalAlg k :=
  tensorArt (S := S) (residueTo A.residueSurjective) pR

noncomputable abbrev tLeft : A.carrier →ₐ[k] (tArt A (S := S) pR).carrier := leftHom
noncomputable abbrev tRight : R →ₐ[k] (tArt A (S := S) pR).carrier := rightHom

noncomputable def repEquiv (C : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier) :
    { f : (tArt A (S := S) pR).carrier →ₐ[k] C.carrier //
          f.comp (tLeft A (S := S) pR) = g } ≃
    Fiber k (IsScalarTower.toAlgHom k S R) (IsScalarTower.toAlgHom k S A.carrier) C g where
  toFun f := ⟨f.1.comp (tRight A (S := S) pR), by
    change (f.1.comp (tRight A (S := S) pR)).comp (IsScalarTower.toAlgHom k S R) = _
    rw [AlgHom.comp_assoc]
    change f.1.comp (rightHom.comp (IsScalarTower.toAlgHom k S R)) = _
    rw [← hom_agree, ← AlgHom.comp_assoc, f.2]⟩
  invFun e := ⟨tensorLift g e.1 e.2.symm, tensorLift_left g e.1 e.2.symm⟩
  left_inv f := by
    apply Subtype.ext
    apply tensorHom_ext
    · change (tensorLift g (f.1.comp rightHom) (by rw [AlgHom.comp_assoc, ← hom_agree, ← AlgHom.comp_assoc, f.2])).comp leftHom = f.1.comp leftHom
      rw [tensorLift_left]
      exact f.2.symm
    · change (tensorLift g (f.1.comp rightHom) (by rw [AlgHom.comp_assoc, ← hom_agree, ← AlgHom.comp_assoc, f.2])).comp rightHom = f.1.comp rightHom
      exact tensorLift_right _ _ _
  right_inv e := by
    apply Subtype.ext
    change (tensorLift g e.1 e.2.symm).comp rightHom = e.1
    exact tensorLift_right _ _ _

lemma rep_natural (C D : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier)
    (h : C.carrier →ₐ[k] D.carrier)
    (f : { f : (tArt A (S := S) pR).carrier →ₐ[k] C.carrier //
          f.comp (tLeft A (S := S) pR) = g }) :
    (repEquiv A pR D (h.comp g) ⟨h.comp f.1, by rw [AlgHom.comp_assoc, f.2]⟩).1 =
      h.comp (repEquiv A pR C g f).1 := rfl

include pR in
lemma representedFlat
    (B : ArtLocalAlg k) (ι : A.carrier →ₐ[k] B.carrier)
    (hflat : letI : Algebra A.carrier B.carrier := ι.toRingHom.toAlgebra
      Module.Flat A.carrier B.carrier)
    (α : ∀ (C : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier),
      { f : B.carrier →ₐ[k] C.carrier // f.comp ι = g } ≃
        Fiber k (IsScalarTower.toAlgHom k S R) (IsScalarTower.toAlgHom k S A.carrier) C g)
    (hn : ∀ (C D : ArtLocalAlg k) (g : A.carrier →ₐ[k] C.carrier)
          (h : C.carrier →ₐ[k] D.carrier)
          (f : { f : B.carrier →ₐ[k] C.carrier // f.comp ι = g }),
          (α D (h.comp g) ⟨h.comp f.1, by rw [AlgHom.comp_assoc, f.2]⟩).1 =
            h.comp (α C g f).1) :
    Module.Flat A.carrier (A.carrier ⊗[S] R) := by
  let T := tArt A (S := S) pR
  let l := tLeft A (S := S) pR
  let r := tRight A (S := S) pR
  let e := α B ι ⟨AlgHom.id k B.carrier, AlgHom.id_comp _⟩
  let v : T.carrier →ₐ[k] B.carrier := ((repEquiv A pR B ι).symm e).1
  have vl : v.comp l = ι := ((repEquiv A pR B ι).symm e).2
  have vr : v.comp r = e.1 := congrArg Subtype.val ((repEquiv A pR B ι).apply_symm_apply e)
  let er : Fiber k (IsScalarTower.toAlgHom k S R) (IsScalarTower.toAlgHom k S A.carrier) T l :=
    repEquiv A pR T l ⟨AlgHom.id k T.carrier, AlgHom.id_comp _⟩
  let w := (α T l).symm er
  have wr : (α T l w).1 = r := congrArg Subtype.val ((α T l).apply_symm_apply er)
  have we : w.1.comp e.1 = r := by
    have h := hn B T ι w.1 ⟨AlgHom.id k B.carrier, AlgHom.id_comp _⟩
    have h' (g' : A.carrier →ₐ[k] T.carrier) (e' : w.1.comp ι = g') :
        (α T g' ⟨w.1, e'⟩).1 = w.1.comp e.1 := by
      subst g'
      simpa only [AlgHom.comp_id] using h
    exact (h' l w.2).symm.trans wr
  have htv : w.1.comp v = AlgHom.id k T.carrier := by
    apply tensorHom_ext
    · rw [AlgHom.comp_assoc, vl, w.2, AlgHom.id_comp]
    · rw [AlgHom.comp_assoc, vr, we, AlgHom.id_comp]
  have hbv : v.comp w.1 = AlgHom.id k B.carrier := by
    have h := hn T B l v w
    have h' (g' : A.carrier →ₐ[k] B.carrier) (e' : v.comp l = g') :
        (α B g' ⟨v.comp w.1, by rw [AlgHom.comp_assoc, w.2, e']⟩).1 =
          v.comp (α T l w).1 := by
      subst g'
      exact h
    have hh := h' ι vl
    have eq' :
      (⟨v.comp w.1, by rw [AlgHom.comp_assoc, w.2, vl]⟩ :
        { f : B.carrier →ₐ[k] B.carrier // f.comp ι = ι }) =
      ⟨AlgHom.id k B.carrier, AlgHom.id_comp _⟩ := by
      apply (α B ι).injective
      apply Subtype.ext
      change _ = e.1
      rw [hh, wr, vr]
    exact congrArg Subtype.val eq' 
  let : Algebra A.carrier B.carrier := ι.toRingHom.toAlgebra
  have : Module.Flat A.carrier B.carrier := hflat
  let eq : T.carrier ≃ₐ[A.carrier] B.carrier :=
    AlgEquiv.ofBijective
      ({v.toRingHom with commutes' := fun a => DFunLike.congr_fun vl a} :
        T.carrier →ₐ[A.carrier] B.carrier)
      ⟨fun x y h => by
        have h' := congrArg w.1 h
        exact (DFunLike.congr_fun htv x).symm.trans (h'.trans (DFunLike.congr_fun htv y)),
       fun y => ⟨w.1 y, DFunLike.congr_fun hbv y⟩⟩
  exact Module.Flat.of_linearEquiv eq.toLinearEquiv

end Rep
end OMA.Aux_mo_120273

namespace OMA.Aux_mo_120273
open OMA.S_mo_120273
open scoped TensorProduct
open IsLocalRing
open TensorProduct
open Module
universe u

section Criterion
variable {S M : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [AddCommGroup M] [Module S M] [Module.Finite S M]

omit [IsNoetherianRing S] in
lemma powQuot_local (n : ℕ) :
    IsLocalRing (S ⧸ (maximalIdeal S)^ (n+1)) := by
  have : Nontrivial (S ⧸ (maximalIdeal S)^ (n+1)) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top
        (Ideal.pow_le_self (Nat.succ_ne_zero n)))
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

lemma powQuot_artinian (n : ℕ) :
    IsArtinianRing (S ⧸ (maximalIdeal S)^ (n+1)) := by
  let I := (maximalIdeal S)^ (n+1)
  let A := S ⧸ I
  have : IsLocalRing A := powQuot_local n
  let f : S →+* A := Ideal.Quotient.mk I
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalHom f := IsLocalHom.of_surjective f hs
  have heq : (maximalIdeal S).map f = maximalIdeal A := by
    rw [← maximalIdeal_comap f, Ideal.map_comap_of_surjective f hs]
  apply (isArtinianRing_iff_isNilpotent_maximalIdeal A).2
  refine ⟨n+1, ?_⟩
  rw [← heq, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
  exact le_of_eq Ideal.mk_ker.symm

lemma flat_of_powQuot
    (h : ∀ n : ℕ, Module.Flat (S ⧸ (maximalIdeal S)^ (n+1))
      ((S ⧸ (maximalIdeal S)^ (n+1)) ⊗[S] M)) : Module.Flat S M := by
  classical
  let F := ResidueField S
  let b := Module.Free.chooseBasis F (F ⊗[S] M)
  have hs : Function.Surjective (TensorProduct.mk S F M 1) :=
    TensorProduct.mk_surjective S M F Ideal.Quotient.mk_surjective
  obtain ⟨v, hv⟩ := hs.comp_left b
  have hv' (i) : (1 : F) ⊗ₜ[S] v i = b i := congr_fun hv i
  have hvspan : Submodule.span S (Set.range v) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv'
  let ι := Module.Free.ChooseBasisIndex F (F ⊗[S] M)
  have : Finite ι := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite ι
  have hlin : LinearIndependent S v := by
    rw [linearIndependent_iff']
    intro s a ha i hi
    have hmem : ∀ n : ℕ, a i ∈ (maximalIdeal S)^ (n+1) := by
      intro n
      let I := (maximalIdeal S)^ (n+1)
      let A := S ⧸ I
      have : IsLocalRing A := powQuot_local n
      have : Module.Flat A (A ⊗[S] M) := h n
      have : Module.Free A (A ⊗[S] M) := Module.free_of_flat_of_isLocalRing
      let f : A →+* F := Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n))
      let : Algebra A F := f.toAlgebra
      have : IsScalarTower S A F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      let e := TensorProduct.AlgebraTensorModule.cancelBaseChange S A F F M
      have hdim : Module.finrank A (A ⊗[S] M) = Fintype.card ι := by
        rw [← Module.finrank_baseChange (R := F), e.finrank_eq, Module.finrank_eq_card_basis b]
      let v' : ι → A ⊗[S] M := fun j => (1 : A) ⊗ₜ[S] v j
      have hv'span : Submodule.span A (Set.range v') = ⊤ := by
        have hh := congrArg (Submodule.baseChange A) hvspan
        rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at hh
        exact hh
      have hsurj : Function.Surjective (Finsupp.linearCombination A v') := by
        rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hv'span]
      have hbij := OrzechProperty.bijective_of_surjective_of_finrank_le
        (Finsupp.linearCombination A v') hsurj
        (by rw [Module.finrank_finsupp_self, hdim])
      have hl : LinearIndependent A v' := hbij.1
      have ha' : ∑ j ∈ s, (algebraMap S A (a j)) • v' j = 0 := by
        have hh := congrArg (TensorProduct.mk S A M 1) ha
        simp only [map_sum, map_smul, map_zero] at hh
        change ∑ j ∈ s, _ • ((1 : A) ⊗ₜ[S] v j) = 0 at hh
        simpa only [v', IsScalarTower.algebraMap_smul] using hh
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((linearIndependent_iff'.mp hl) s _ ha' i hi)
    have hh : a i ∈ ⨅ n : ℕ, (maximalIdeal S)^n := by
      rw [Submodule.mem_iInf]
      intro n
      cases n with
      | zero => simp
      | succ n => exact hmem n
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top] at hh
    exact hh
  have : Module.Free S M := Module.Free.of_basis (Basis.mk hlin hvspan.ge)
  infer_instance

end Criterion
end OMA.Aux_mo_120273

namespace OMA.Aux_mo_120273
open OMA.S_mo_120273
open scoped TensorProduct
open IsLocalRing
universe u

noncomputable abbrev quotientArt {k S : Type u} [Field k] [CommRing S]
    [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]
    (p : S →ₐ[k] k) (n : ℕ) : ArtLocalAlg k where
  carrier := S ⧸ (maximalIdeal S)^ (n+1)
  isLocalRing := powQuot_local n
  isArtinianRing := powQuot_artinian n
  residueSurjective := by
    let : IsLocalRing (S ⧸ (maximalIdeal S)^ (n+1)) := powQuot_local n
    apply residue_surjective_of_hom
    refine Ideal.Quotient.liftₐ _ p ?_
    intro a ha
    have hp := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p
      (fun x => ⟨algebraMap k S x, by simp⟩))
    exact RingHom.mem_ker.mp (hp.symm ▸ Ideal.pow_le_self (Nat.succ_ne_zero n) ha)

end OMA.Aux_mo_120273

open OMA.S_mo_120273 OMA.Aux_mo_120273 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_120273.main := by
  intro k hk S R hS hSk hSn hSl hR hRk hSR hTower hRl hLocal hFinite hs hr
  let pR := residueTo hr
  constructor
  · intro hflat A ξ
    let : Algebra S A.carrier := ξ.toRingHom.toAlgebra
    have : IsScalarTower k S A.carrier := IsScalarTower.of_algebraMap_eq
      (fun x => (ξ.commutes x).symm)
    let B := tArt A (S := S) pR
    let ι := tLeft A (S := S) pR
    refine ⟨B, ι, ?_⟩
    have heq : ι.toRingHom.toAlgebra = (inferInstance : Algebra A.carrier B.carrier) :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    have hf : Module.Finite A.carrier B.carrier ∧ Module.Flat A.carrier B.carrier :=
      ⟨Module.Finite.base_change S A.carrier R, Module.Flat.baseChange S A.carrier R⟩
    refine ⟨?_, ?_, repEquiv A pR, rep_natural A pR⟩
    · exact heq.symm ▸ hf.1
    · exact heq.symm ▸ hf.2
  · intro H
    apply flat_of_powQuot
    intro n
    let A := quotientArt (residueTo hs) n
    let ξ : S →ₐ[k] A.carrier := IsScalarTower.toAlgHom k S A.carrier
    obtain ⟨B, ι, hf, hflat, α, hn⟩ := H A ξ
    exact representedFlat A pR B ι hflat α hn
