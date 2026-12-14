import OMAStatements.S_mo_335798

/-
Crux (obstruction_vanishes). For every (X : Scheme.{0})
(f : X ⟶ ComplexPoint) (U : AffineCover X) (E : SmallExtension)
(a : DefLT f U E.target),
  obstruction (f := f) (U := U) E a = 0 ↔
    ∃ b : DefLT f U E.source, BaseChangesTo f U E.projection b a.
Here obstruction is the tensor in tangentH2 f U ⊗[ℂ] E.kernel given by
the Čech classes of the defect of a lifted representative of a.
-/

open scoped TensorProduct
open Polynomial

noncomputable local instance ratOfComplexAlgebra (A : Type) [Semiring A] [Algebra ℂ A] :
    Algebra ℚ A :=
  Algebra.compHom A (algebraMap ℚ ℂ)

noncomputable local instance (priority := 2000) ratOfComplexModule (M : Type)
    [AddCommGroup M] [Module ℂ M] : Module ℚ M :=
  Module.compHom M (algebraMap ℚ ℂ)

namespace OMA.Mo335798

private theorem exp_mod_square {R : Type*} [CommRing R] [Algebra ℚ R]
    {J : Ideal R} {b : R} (hb : IsNilpotent b) (h : b ^ 2 ∈ J) :
    IsNilpotent.exp b - (1 + b) ∈ J := by
  let q := Ideal.Quotient.mk J
  have hq : q b ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [map_sub, map_add, map_one, IsNilpotent.map_exp hb q, IsNilpotent.exp_eq_sum hq]
  simp [Finset.sum_range_succ, add_comm]

private theorem exp_surj_nilIdeal {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} (hI : IsNilpotent I) {a : R} (ha : a ∈ I) :
    ∃ d ∈ I, IsNilpotent.exp d = 1 + a := by
  obtain ⟨n, hn⟩ := hI
  have nil (x : R) (hx : x ∈ I) : IsNilpotent x :=
    ⟨n, by simpa [hn] using Ideal.pow_mem_pow hx n⟩
  have approx (k : ℕ) : ∃ d ∈ I, IsNilpotent.exp d - (1 + a) ∈ I ^ (k + 1) := by
    induction k with
    | zero => exact ⟨0, I.zero_mem, by simpa [IsNilpotent.exp_zero] using I.neg_mem ha⟩
    | succ k ih =>
      obtain ⟨d, hd, he⟩ := ih
      let b := (1 + a) * IsNilpotent.exp (-d) - 1
      have hb : b ∈ I ^ (k + 1) := by
        have eq : b = -((IsNilpotent.exp d - (1 + a)) * IsNilpotent.exp (-d)) := by
          rw [sub_mul, IsNilpotent.exp_mul_exp_neg_self (nil d hd)]
          simp [b, neg_sub]
        rw [eq]
        exact (I ^ (k + 1)).neg_mem (Ideal.mul_mem_right _ _ he)
      have hbI : b ∈ I := (Ideal.pow_le_self (by omega : k + 1 ≠ 0)) hb
      have hbsq : b ^ 2 ∈ I ^ (k + 1 + 1) := by
        have hm := Ideal.mul_mem_mul hb hbI
        rw [pow_succ, pow_two]
        exact hm
      have hm := exp_mod_square (nil b hbI) hbsq
      refine ⟨d + b, I.add_mem hd hbI, ?_⟩
      rw [IsNilpotent.exp_add_of_commute (Commute.all _ _) (nil d hd) (nil b hbI)]
      have eq : IsNilpotent.exp d * (1 + b) = 1 + a := by
        dsimp [b]
        rw [add_comm 1, sub_add_cancel, mul_left_comm,
          IsNilpotent.exp_mul_exp_neg_self (nil d hd), mul_one]
      rw [← eq, ← mul_sub]
      exact Ideal.mul_mem_left _ _ hm
  obtain ⟨d, hd, he⟩ := approx n
  have hzero : I ^ (n + 1) = ⊥ := by rw [pow_succ, hn, zero_mul]; rfl
  exact ⟨d, hd, sub_eq_zero.mp ((by simpa [hzero] using he))⟩
   
private abbrev LogPolynomial (n : ℕ) (p : Polynomial ℚ) : Prop :=
  ∀ {R : Type} [Ring R] [Algebra ℚ R] (a : R),
    a ^ n = 0 → IsNilpotent (p.aeval a) ∧ IsNilpotent.exp (p.aeval a) = 1 + a

private theorem exp_polynomial (n : ℕ) : ∃ p : Polynomial ℚ, LogPolynomial n p := by
  classical
  let I : Ideal (Polynomial ℚ) := Ideal.span {X ^ n}
  let Q := Polynomial ℚ ⧸ I
  let x : Q := Ideal.Quotient.mk I X
  have hx : x ^ n = 0 := by
    change (Ideal.Quotient.mk I X) ^ n = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let J : Ideal Q := Ideal.span {x}
  have hJ : IsNilpotent J := ⟨n, by simp [J, Ideal.span_singleton_pow, hx]⟩
  obtain ⟨d, hd, he⟩ := exp_surj_nilIdeal hJ (Ideal.subset_span (Set.mem_singleton x) : x ∈ J)
  have hn : IsNilpotent d := ⟨n, by
    simpa [J, Ideal.span_singleton_pow, hx] using Ideal.pow_mem_pow hd n⟩
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := I) d
  refine ⟨p, ?_⟩
  intro R _ _ a ha
  let e : Q →+* R := Ideal.Quotient.lift I (Polynomial.aeval a).toRingHom
    (by
      intro q hq
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hq
      simp [ha])
  have ep : e d = p.aeval a := by rw [← hp]; rfl
  have ex : e x = a := by
    change (Polynomial.aeval a) X = a
    exact Polynomial.aeval_X _
  refine ⟨ep ▸ hn.map e, ?_⟩
  have H := congrArg e he
  rwa [IsNilpotent.map_exp hn e, map_add, map_one, ep, ex] at H

private theorem exp_eq_one_imp {R : Type*} [Ring R] [Module ℚ R] {a : R}
    (ha : IsNilpotent a) (he : IsNilpotent.exp a = 1) : a = 0 := by
  obtain ⟨n, hn⟩ := ha
  induction n with
  | zero =>
    have h : (1 : R) = 0 := by simpa using hn
    rw [← mul_one a, h, mul_zero]
  | succ n ih =>
    cases n with
    | zero => simpa using hn
    | succ n =>
      apply ih
      have e := congrArg (fun x : R => x * a ^ n) he
      rw [IsNilpotent.exp_eq_sum hn, Finset.sum_mul] at e
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ n + 1 + 1)] at e
      have hz : ∑ i ∈ Finset.Ico 2 (n + 1 + 1),
          ((i.factorial : ℚ)⁻¹ • a ^ i) * a ^ n = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [smul_mul_assoc, ← pow_add, pow_eq_zero_of_le (by
          have := (Finset.mem_Ico.mp hi).1
          omega) hn, smul_zero]
      rw [hz, add_zero] at e
      simp [Finset.sum_range_succ, ← pow_succ] at e
      simpa [pow_succ'] using e

private theorem exp_inj_of_commute {R : Type*} [Ring R] [Module ℚ R] {a b : R}
    (h : Commute a b) (ha : IsNilpotent a) (hb : IsNilpotent b)
    (he : IsNilpotent.exp a = IsNilpotent.exp b) : a = b := by
  apply sub_eq_zero.mp
  apply exp_eq_one_imp (h.isNilpotent_sub ha hb)
  rw [sub_eq_add_neg, IsNilpotent.exp_add_of_commute h.neg_right ha hb.neg, he,
    IsNilpotent.exp_mul_exp_neg_self hb]

private theorem polynomial_commute {R : Type*} [Ring R] [Algebra ℚ R]
    {a b : R} (h : Commute a b) (p : Polynomial ℚ) : Commute (p.aeval a) b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_left hq
  | monomial i r =>
    rw [Polynomial.aeval_monomial]
    exact (show Commute (algebraMap ℚ R r) b from Algebra.commutes r b).mul_left (h.pow_left i)

private theorem polynomial_intertwine {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {a : Module.End ℂ M} {b : Module.End ℂ N}
    (F : M →ₗ[ℂ] N) (h : b.comp F = F.comp a) (p : Polynomial ℚ) :
    (p.aeval b : Module.End ℂ N).comp F = F.comp (p.aeval a) := by
  ext x
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [LinearMap.comp_apply] at hp hq
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, hp, hq]
  | monomial i r =>
    have hi := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h i) x
    simp only [LinearMap.comp_apply] at hi ⊢
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    change (algebraMap ℚ ℂ r) • ((b ^ i) (F x)) =
      F ((algebraMap ℚ ℂ r) • ((a ^ i) x))
    rw [map_smul, hi]

private theorem tensor_sub_pow {R : Type} [CommRing R] [Algebra ℂ R]
    (g : Module.End ℂ R) {n : ℕ} (hn : (g - 1) ^ n = 0) :
    (TensorProduct.map g g - (1 : Module.End ℂ (R ⊗[ℂ] R))) ^ (2 * n + 1) = 0 := by
  let l : Module.End ℂ (R ⊗[ℂ] R) := (g - 1).rTensor R
  let r : Module.End ℂ (R ⊗[ℂ] R) := (g - 1).lTensor R
  have hl : l ^ n = 0 := by
    change (Module.End.rTensorAlgHom ℂ R R (g - 1)) ^ n = 0
    rw [← map_pow, hn, map_zero]
  have hr : r ^ n = 0 := by
    change (Module.End.lTensorAlgHom ℂ R R (g - 1)) ^ n = 0
    rw [← map_pow, hn, map_zero]
  have hc : Commute l r := by
    change (l.comp r : (R ⊗[ℂ] R) →ₗ[ℂ] (R ⊗[ℂ] R)) = r.comp l
    apply TensorProduct.ext'
    intro x y
    simp [l, r]
    abel
  have h1 : 1 + l = g.rTensor R := by
    change 1 + Module.End.rTensorAlgHom ℂ R R (g - 1) = _
    rw [map_sub, map_one]
    simp [add_comm]
    rfl
  have h2 : 1 + r = g.lTensor R := by
    change 1 + Module.End.lTensorAlgHom ℂ R R (g - 1) = _
    rw [map_sub, map_one]
    simp [add_comm]
    rfl
  have H : TensorProduct.map g g - (1 : Module.End ℂ (R ⊗[ℂ] R)) =
      l + (1 + l) * r := by
    calc
      _ = (1 + l) * (1 + r) - 1 := by
        rw [h1, h2]
        rw [show g.rTensor R * g.lTensor R = TensorProduct.map g g from
          LinearMap.rTensor_comp_lTensor R g g]
      _ = _ := by rw [mul_add, mul_one, add_assoc, add_sub_cancel_left]
  have hc' : Commute l ((1 + l) * r) := ((Commute.one_right l).add_right (Commute.refl l)).mul_right hc
  have hr' : ((1 + l) * r) ^ n = 0 := by
    rw [((Commute.one_left r).add_left hc).mul_pow, hr, mul_zero]
  rw [H]
  exact Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hc' hl hr' (by omega)

private theorem polynomial_log_leibniz {R : Type} [CommRing R] [Algebra ℂ R]
    (g : R →ₐ[ℂ] R) {n : ℕ} {p : Polynomial ℚ}
    (hp : LogPolynomial n p)
    (hg : (g.toLinearMap - 1) ^ n = 0)
    (hg' : (TensorProduct.map g.toLinearMap g.toLinearMap -
      (1 : Module.End ℂ (R ⊗[ℂ] R))) ^ n = 0) (x y : R) :
    let d : Module.End ℂ R := p.aeval (g.toLinearMap - 1)
    d (x * y) = x * d y + d x * y := by
  let a : Module.End ℂ R := g.toLinearMap - 1
  let b : Module.End ℂ (R ⊗[ℂ] R) := TensorProduct.map g.toLinearMap g.toLinearMap - 1
  let d : Module.End ℂ R := p.aeval a
  let l : Module.End ℂ (R ⊗[ℂ] R) := d.rTensor R
  let r : Module.End ℂ (R ⊗[ℂ] R) := d.lTensor R
  let m := LinearMap.mul' ℂ R
  have hm : a.comp m = m.comp b := by
    apply TensorProduct.ext'
    intro u v
    simp [a, b, m, map_mul, map_sub]
  have hd : IsNilpotent d := (hp a hg).1
  have hde : IsNilpotent.exp d = g.toLinearMap := by
    simpa [d, a, add_comm] using (hp a hg).2
  have hNilL : IsNilpotent l := hd.map (Module.End.rTensorAlgHom ℂ R R)
  have hNilR : IsNilpotent r := hd.map (Module.End.lTensorAlgHom ℂ R R)
  have hLR : Commute l r := by
    change l.comp r = r.comp l
    apply TensorProduct.ext'
    intro u v
    simp [l, r]
  have hgD : Commute g.toLinearMap d := by
    rw [show g.toLinearMap = 1 + a from by simp [a, add_comm]]
    exact (Commute.one_left d).add_left (polynomial_commute (Commute.refl a) p).symm
  have hbL : Commute b l := by
    change Commute ((TensorProduct.map g.toLinearMap g.toLinearMap :
      Module.End ℂ (R ⊗[ℂ] R)) - 1) l
    refine Commute.sub_left ?_ (Commute.one_left l)
    change (TensorProduct.map g.toLinearMap g.toLinearMap).comp l =
      l.comp (TensorProduct.map g.toLinearMap g.toLinearMap)
    apply TensorProduct.ext'
    intro u v
    simp [l, show g (d u) = d (g u) from LinearMap.congr_fun hgD.eq u]
  have hbR : Commute b r := by
    change Commute ((TensorProduct.map g.toLinearMap g.toLinearMap :
      Module.End ℂ (R ⊗[ℂ] R)) - 1) r
    refine Commute.sub_left ?_ (Commute.one_left r)
    change (TensorProduct.map g.toLinearMap g.toLinearMap).comp r =
      r.comp (TensorProduct.map g.toLinearMap g.toLinearMap)
    apply TensorProduct.ext'
    intro u v
    simp [r, show g (d v) = d (g v) from LinearMap.congr_fun hgD.eq v]
  have he : (p.aeval b : Module.End ℂ (R ⊗[ℂ] R)) = l + r := by
    apply exp_inj_of_commute (polynomial_commute (hbL.add_right hbR) p) (hp b hg').1
      (hLR.isNilpotent_add hNilL hNilR)
    have hbE : IsNilpotent.exp (p.aeval b) = 1 + b := (hp b hg').2
    rw [hbE, IsNilpotent.exp_add_of_commute hLR hNilL hNilR,
      show IsNilpotent.exp l = (IsNilpotent.exp d).rTensor R from
        (IsNilpotent.map_exp hd (Module.End.rTensorAlgHom ℂ R R)).symm,
      show IsNilpotent.exp r = (IsNilpotent.exp d).lTensor R from
        (IsNilpotent.map_exp hd (Module.End.lTensorAlgHom ℂ R R)).symm,
      hde]
    change 1 + b = (g.toLinearMap.rTensor R).comp (g.toLinearMap.lTensor R)
    rw [LinearMap.rTensor_comp_lTensor]
    simp [b, add_comm]
  have H := LinearMap.congr_fun (polynomial_intertwine m hm p) (x ⊗ₜ[ℂ] y)
  rw [he] at H
  simpa [d, m, l, r, add_comm] using H

open CategoryTheory AlgebraicGeometry
open OMA.S_mo_335798


noncomputable section

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ R]

private abbrev baseTensor (q : A →ₐ[ℂ] B) (R : Type) [CommRing R] [Algebra ℂ R] :=
  Algebra.TensorProduct.map q (AlgHom.id ℂ R)

private abbrev thickIdeal (I : Ideal A) (R : Type) [CommRing R] [Algebra ℂ R] :
    Ideal (A ⊗[ℂ] R) :=
  I.map (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] R)

private def BaseLinear (D : Module.End ℂ (A ⊗[ℂ] R)) : Prop :=
  ∀ (a : A) (x : A ⊗[ℂ] R), D ((a ⊗ₜ[ℂ] (1 : R)) * x) = (a ⊗ₜ[ℂ] (1 : R)) * D x

private theorem thickIdeal_mem_iff {I : Ideal A} {x : A ⊗[ℂ] R} :
    x ∈ thickIdeal I R ↔ x ∈ LinearMap.range ((I.restrictScalars ℂ).subtype.rTensor R) := by
  change x ∈ (thickIdeal I R).restrictScalars ℂ ↔ _
  rw [Ideal.map_includeLeft_eq]

private theorem baseLinear_raises {I J : Ideal A} {D : Module.End ℂ (A ⊗[ℂ] R)}
    (hl : BaseLinear D) (hD : ∀ x, D x ∈ thickIdeal J R)
    {x : A ⊗[ℂ] R} (hx : x ∈ thickIdeal I R) : D x ∈ thickIdeal (I * J) R := by
  obtain ⟨t, rfl⟩ := thickIdeal_mem_iff.mp hx
  clear hx
  induction t using TensorProduct.induction_on with
  | zero => simpa using (thickIdeal (I * J) R).zero_mem
  | add x y hx hy => simpa only [map_add] using (thickIdeal (I * J) R).add_mem hx hy
  | tmul a s =>
    change D ((a : A) ⊗ₜ[ℂ] s) ∈ thickIdeal (I * J) R
    rw [show ((a : A) ⊗ₜ[ℂ] s) = ((a : A) ⊗ₜ[ℂ] (1 : R)) * (1 ⊗ₜ[ℂ] s) by
      simp [Algebra.TensorProduct.tmul_mul_tmul], hl]
    change _ ∈ Ideal.map _ (I * J)
    rw [Ideal.map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] R) a.property) (hD _)

private theorem baseLinear_pow_zero {D : Module.End ℂ (A ⊗[ℂ] R)} {I : Ideal A}
    (hD : BaseLinear D) (hI : ∀ x, D x ∈ thickIdeal I R) {n : ℕ} (hn : I ^ n = 0) :
    D ^ n = 0 := by
  apply LinearMap.ext
  intro x
  have h (k : ℕ) : (D ^ k) x ∈ thickIdeal (I ^ k) R := by
    induction k with
    | zero => simp [Ideal.one_eq_top, Ideal.map_top]
    | succ k ih =>
      rw [show D ^ (k + 1) = D * D ^ k from pow_succ' D k, Module.End.mul_apply,
        show I ^ (k + 1) = I ^ k * I from pow_succ I k]
      exact baseLinear_raises hD hI ih
  have hx := h n
  rw [hn] at hx
  simpa [Ideal.zero_eq_bot] using hx

private theorem residue_surj (A : ArtinBase) : Function.Surjective A.residue := by
  intro c
  exact ⟨algebraMap ℂ A.carrier c, by simp⟩

private theorem residue_mem {A : ArtinBase} {R : Type} [CommRing R] [Algebra ℂ R]
    (x : A.carrier ⊗[ℂ] R) :
    x ∈ thickIdeal (RingHom.ker A.residue.toRingHom) R ↔ baseTensor A.residue R x = 0 := by
  have H : RingHom.ker (baseTensor A.residue R) = thickIdeal (RingHom.ker A.residue.toRingHom) R :=
    Algebra.TensorProduct.rTensor_ker _ (residue_surj A)
  rw [← H]
  exact RingHom.mem_ker

private theorem aut_sub_baseLinear {A : ArtinBase} {R : Type} [CommRing R] [Algebra ℂ R]
    (g : (A.carrier ⊗[ℂ] R) ≃ₐ[ℂ] (A.carrier ⊗[ℂ] R))
    (h : ∀ a, g (a ⊗ₜ[ℂ] (1 : R)) = a ⊗ₜ[ℂ] (1 : R)) :
    BaseLinear (g.toLinearMap - 1) := by
  intro a x
  change g ((a ⊗ₜ[ℂ] (1 : R)) * x) - (a ⊗ₜ[ℂ] (1 : R)) * x =
    (a ⊗ₜ[ℂ] (1 : R)) * (g x - x)
  rw [map_mul, h, mul_sub]

private theorem aut_sub_pow_zero {A : ArtinBase} {R : Type} [CommRing R] [Algebra ℂ R]
    (g : (A.carrier ⊗[ℂ] R) ≃ₐ[ℂ] (A.carrier ⊗[ℂ] R))
    (hb : ∀ a, g (a ⊗ₜ[ℂ] (1 : R)) = a ⊗ₜ[ℂ] (1 : R))
    (hf : ∀ x, baseTensor A.residue R (g x) = baseTensor A.residue R x)
    {n : ℕ} (hn : (RingHom.ker A.residue.toRingHom) ^ n = 0) :
    (g.toLinearMap - 1) ^ n = 0 := by
  refine baseLinear_pow_zero (aut_sub_baseLinear g hb) (fun x => (residue_mem _).mpr ?_) hn
  change baseTensor A.residue R (g x - x) = 0
  rw [map_sub, hf, sub_self]

private def tensorDeriv (d : R →ₗ[ℂ] A ⊗[ℂ] R) :
    Module.End ℂ (A ⊗[ℂ] R) :=
  TensorProduct.lift {
    toFun a := (LinearMap.mulLeft ℂ (a ⊗ₜ[ℂ] (1 : R))).comp d
    map_add' a b := by
      ext x
      simp [TensorProduct.add_tmul, add_mul]
    map_smul' c a := by
      ext x
      simp [← TensorProduct.smul_tmul', smul_mul_assoc] }

private theorem tensorDeriv_tmul (d : R →ₗ[ℂ] A ⊗[ℂ] R) (a : A) (x : R) :
    tensorDeriv d (a ⊗ₜ[ℂ] x) = (a ⊗ₜ[ℂ] (1 : R)) * d x := rfl

private theorem tensorDeriv_right (d : R →ₗ[ℂ] A ⊗[ℂ] R) (x : R) :
    tensorDeriv d (1 ⊗ₜ[ℂ] x) = d x := by
  simp [tensorDeriv_tmul, ← Algebra.TensorProduct.one_def]

private theorem baseLinear_ext {D D' : Module.End ℂ (A ⊗[ℂ] R)}
    (hD : BaseLinear D) (hD' : BaseLinear D')
    (h : ∀ x : R, D (1 ⊗ₜ[ℂ] x) = D' (1 ⊗ₜ[ℂ] x)) : D = D' := by
  apply TensorProduct.ext'
  intro a x
  rw [show a ⊗ₜ[ℂ] x = (a ⊗ₜ[ℂ] (1 : R)) * (1 ⊗ₜ[ℂ] x) by
    simp [Algebra.TensorProduct.tmul_mul_tmul], hD, hD', h]

private theorem tensorDeriv_baseLinear (d : R →ₗ[ℂ] A ⊗[ℂ] R) :
    BaseLinear (tensorDeriv d) := by
  intro a x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul b x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorDeriv_tmul, tensorDeriv_tmul,
      ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

private theorem tensorDeriv_leibniz (d : R →ₗ[ℂ] A ⊗[ℂ] R)
    (h : ∀ x y, d (x * y) = (1 ⊗ₜ[ℂ] x) * d y + d x * (1 ⊗ₜ[ℂ] y)) :
    ∀ x y, tensorDeriv d (x * y) = x * tensorDeriv d y + tensorDeriv d x * y := by
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [add_mul, map_add, hx, hz]; abel
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]; abel
    | tmul b y =>
      have hh (c : A) (z : R) :
          (c ⊗ₜ[ℂ] (1 : R)) * (1 ⊗ₜ[ℂ] z) = c ⊗ₜ[ℂ] z := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [Algebra.TensorProduct.tmul_mul_tmul, tensorDeriv_tmul, tensorDeriv_tmul,
        tensorDeriv_tmul, h, mul_add]
      rw [show ((a * b) ⊗ₜ[ℂ] (1 : R)) = (a ⊗ₜ[ℂ] (1 : R)) *
        (b ⊗ₜ[ℂ] (1 : R)) by simp [Algebra.TensorProduct.tmul_mul_tmul]]
      rw [← hh a x, ← hh b y]
      ac_rfl

private theorem rTensor_mul_one_tmul (s : B →ₗ[ℂ] A) (r : R) (x : B ⊗[ℂ] R) :
    s.rTensor R ((1 ⊗ₜ[ℂ] r) * x) = (1 ⊗ₜ[ℂ] r) * s.rTensor R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul b y => simp [Algebra.TensorProduct.tmul_mul_tmul]

private theorem tensor_map_comp_rTensor {A' B' R' : Type}
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup R']
    [Module ℂ A'] [Module ℂ B'] [Module ℂ R']
    (s : A' →ₗ[ℂ] B') (q : R →ₗ[ℂ] R') (x : A' ⊗[ℂ] R) :
    (q.lTensor B') (s.rTensor R x) = s.rTensor R' (q.lTensor A' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b y => simp

private theorem tensorDeriv_rel {A' R' : Type} [CommRing A'] [CommRing R']
    [Algebra ℂ A'] [Algebra ℂ R'] (q : A →ₐ[ℂ] A') (r : R →ₐ[ℂ] R')
    (d : R →ₗ[ℂ] A ⊗[ℂ] R) (D : Module.End ℂ (A' ⊗[ℂ] R'))
    (hD : BaseLinear D)
    (h : ∀ x, (Algebra.TensorProduct.map q r) (d x) = D (1 ⊗ₜ[ℂ] r x)) :
    D.comp (Algebra.TensorProduct.map q r).toLinearMap =
      (Algebra.TensorProduct.map q r).toLinearMap.comp (tensorDeriv d) := by
  apply TensorProduct.ext'
  intro a x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
    tensorDeriv_tmul, map_mul, map_one, h]
  rw [show q a ⊗ₜ[ℂ] r x = (q a ⊗ₜ[ℂ] (1 : R')) * (1 ⊗ₜ[ℂ] r x) by
    simp [Algebra.TensorProduct.tmul_mul_tmul], hD]

private theorem rTensor_rightInverse (q : A →ₗ[ℂ] B) (s : B →ₗ[ℂ] A)
    (h : Function.RightInverse s q) (x : B ⊗[ℂ] R) : q.rTensor R (s.rTensor R x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b y => simp [h b]

end

private theorem exp_apply_intertwine {M N : Type}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {D : Module.End ℂ M} {D' : Module.End ℂ N} (hD : IsNilpotent D) (hD' : IsNilpotent D')
    (q : M →ₗ[ℂ] N) (h : D'.comp q = q.comp D) (x : M) :
    q (IsNilpotent.exp D x) = IsNilpotent.exp D' (q x) := by
  exact (LinearMap.congr_fun (Module.End.commute_exp_left_of_commute hD hD' h) x).symm

private noncomputable def expAlgEquiv {T : Type} [CommRing T] [Algebra ℂ T]
    (D : Module.End ℂ T) (hD : IsNilpotent D)
    (h : ∀ x y, D (x * y) = x * D y + D x * y) : T ≃ₐ[ℂ] T := by
  let e : T ≃ₗ[ℂ] T := {
    toLinearMap := IsNilpotent.exp D
    invFun := fun x => IsNilpotent.exp (-D : Module.End ℂ T) x
    left_inv := fun x => LinearMap.congr_fun (IsNilpotent.exp_neg_mul_exp_self hD) x
    right_inv := fun x => LinearMap.congr_fun (IsNilpotent.exp_mul_exp_neg_self hD) x }
  have hm (x y : T) : e (x * y) = e x * e y :=
    Module.End.exp_mul_of_derivation ℂ T D h hD x y
  refine AlgEquiv.ofLinearEquiv e ?_ hm
  obtain ⟨x, hx⟩ := e.surjective 1
  simpa [hx] using (hm x 1).symm

private theorem polynomial_zero {M : Type} [AddCommGroup M] [Module ℂ M]
    {n : ℕ} {p : Polynomial ℚ} (hp : LogPolynomial n p) (hn : n ≠ 0) :
    (p.aeval (0 : Module.End ℂ M) : Module.End ℂ M) = 0 := by
  obtain ⟨h, he⟩ := hp (0 : Module.End ℂ M) (zero_pow hn)
  exact exp_eq_one_imp h (he.trans (add_zero 1))

private theorem polynomial_sub_intertwine {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {g : Module.End ℂ M} {g' : Module.End ℂ N}
    (q : M →ₗ[ℂ] N) (h : ∀ x, q (g x) = g' (q x)) (p : Polynomial ℚ) :
    (p.aeval (g' - 1) : Module.End ℂ N).comp q = q.comp (p.aeval (g - 1)) := by
  apply polynomial_intertwine
  apply LinearMap.ext
  intro x
  simp [h]

private theorem polynomial_sub_killed {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {g : Module.End ℂ M} (q : M →ₗ[ℂ] N)
    (h : ∀ x, q (g x) = q x) {n : ℕ} {p : Polynomial ℚ}
    (hp : LogPolynomial n p) (hn : n ≠ 0) :
    q.comp (p.aeval (g - 1)) = 0 := by
  have hh : (0 : Module.End ℂ N).comp q = q.comp (g - 1) := by
    ext x
    simp [h]
  simpa only [polynomial_zero hp hn, LinearMap.zero_comp] using
    (polynomial_intertwine q hh p).symm

private theorem polynomial_sub_baseLinear {A : ArtinBase} {R : Type}
    [CommRing R] [Algebra ℂ R]
    (g : (A.carrier ⊗[ℂ] R) ≃ₐ[ℂ] (A.carrier ⊗[ℂ] R))
    (hg : ∀ a, g (a ⊗ₜ[ℂ] (1 : R)) = a ⊗ₜ[ℂ] (1 : R)) (p : Polynomial ℚ) :
    BaseLinear (p.aeval (g.toLinearMap - 1)) := by
  intro a x
  let q := LinearMap.mulLeft ℂ (a ⊗ₜ[ℂ] (1 : R))
  have h (z) : q (g.toLinearMap z) = g.toLinearMap (q z) := by
    simp [q, map_mul, hg]
  exact LinearMap.congr_fun (polynomial_sub_intertwine q h p) x

open CategoryTheory AlgebraicGeometry OMA.S_mo_335798

private theorem automorphism_lifts {X : Scheme.{0}} (f : X ⟶ ComplexPoint)
    (E : SmallExtension) (W : X.Opens) (g : ThickeningAut f E.target W) :
    ∃ G : ThickeningAut f E.source W,
      ∀ (V : X.Opens) (hV : V ≤ W) (x : ThickeningSections f E.source V),
        baseTensor E.projection.hom (SectionRing f V) (G.on V hV x) =
          g.on V hV (baseTensor E.projection.hom (SectionRing f V) x) := by
  classical
  obtain ⟨n, hn⟩ := E.target.nilpotent
  let m := 2 * n + 1
  have hm : m ≠ 0 := by dsimp [m]; omega
  obtain ⟨p, hp⟩ := exp_polynomial m
  obtain ⟨s, hs'⟩ := E.projection.hom.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr E.surjective)
  have hs : Function.RightInverse s E.projection.hom.toLinearMap :=
    LinearMap.congr_fun hs' 
  let T (V : X.Opens) := ThickeningSections f E.target V
  let S (V : X.Opens) := ThickeningSections f E.source V
  let D (V : X.Opens) (hV : V ≤ W) : Module.End ℂ (T V) :=
    p.aeval ((g.on V hV).toLinearMap - 1)
  have dNil (V : X.Opens) (hV : V ≤ W) :
      ((g.on V hV).toLinearMap - 1) ^ n = 0 :=
    aut_sub_pow_zero (g.on V hV) (g.fixesBase V hV) (g.fixesFiber V hV) hn
  have dSpec (V : X.Opens) (hV : V ≤ W) :
      IsNilpotent (D V hV) ∧ IsNilpotent.exp (D V hV) = (g.on V hV).toLinearMap := by
    simpa [D, add_comm] using hp ((g.on V hV).toLinearMap - 1)
      (pow_eq_zero_of_le (show n ≤ m from by dsimp [m]; omega) (dNil V hV))
  have dBase (V : X.Opens) (hV : V ≤ W) : BaseLinear (D V hV) :=
    polynomial_sub_baseLinear _ (g.fixesBase V hV) p
  have dDer (V : X.Opens) (hV : V ≤ W) (x y : T V) :
      D V hV (x * y) = x * D V hV y + D V hV x * y :=
    polynomial_log_leibniz (g.on V hV).toAlgHom hp
      (pow_eq_zero_of_le (show n ≤ m from by dsimp [m]; omega) (dNil V hV))
      (tensor_sub_pow _ (dNil V hV)) x y
  have dFib (V : X.Opens) (hV : V ≤ W) (x : T V) :
      baseTensor E.target.residue (SectionRing f V) (D V hV x) = 0 :=
    LinearMap.congr_fun
      (polynomial_sub_killed (baseTensor E.target.residue (SectionRing f V)).toLinearMap
        (g.fixesFiber V hV) hp hm) x
  let d (V : X.Opens) (hV : V ≤ W) : SectionRing f V →ₗ[ℂ] S V :=
    (s.rTensor (SectionRing f V)).comp
      ((D V hV).comp Algebra.TensorProduct.includeRight.toLinearMap)
  let L (V : X.Opens) (hV : V ≤ W) : Module.End ℂ (S V) := tensorDeriv (d V hV)
  have dRes (V Z : X.Opens) (hZV : Z ≤ V) (hV : V ≤ W) (x : T V) :
      Algebra.TensorProduct.map (AlgHom.id ℂ E.target.carrier) (sectionRestrict f hZV)
          (D V hV x) =
        D Z (hZV.trans hV) (Algebra.TensorProduct.map (AlgHom.id ℂ E.target.carrier)
          (sectionRestrict f hZV) x) :=
    (LinearMap.congr_fun (polynomial_sub_intertwine
      (Algebra.TensorProduct.map (AlgHom.id ℂ E.target.carrier) (sectionRestrict f hZV)).toLinearMap
      (g.compatible V Z hZV hV) p) x).symm
  have lDer (V : X.Opens) (hV : V ≤ W) (x y : S V) :
      L V hV (x * y) = x * L V hV y + L V hV x * y := by
    apply tensorDeriv_leibniz
    intro a b
    change s.rTensor _ (D V hV (1 ⊗ₜ[ℂ] (a * b))) =
      (1 ⊗ₜ[ℂ] a) * s.rTensor _ (D V hV (1 ⊗ₜ[ℂ] b)) +
        s.rTensor _ (D V hV (1 ⊗ₜ[ℂ] a)) * (1 ⊗ₜ[ℂ] b)
    rw [show (1 : E.target.carrier) ⊗ₜ[ℂ] (a * b) =
      (1 ⊗ₜ[ℂ] a) * (1 ⊗ₜ[ℂ] b) by simp [Algebra.TensorProduct.tmul_mul_tmul],
      dDer, map_add, rTensor_mul_one_tmul, mul_comm (D V hV (1 ⊗ₜ[ℂ] a)),
      rTensor_mul_one_tmul, mul_comm (1 ⊗ₜ[ℂ] b)]
  have lRed (V : X.Opens) (hV : V ≤ W) :
      (D V hV).comp (baseTensor E.projection.hom (SectionRing f V)).toLinearMap =
        (baseTensor E.projection.hom (SectionRing f V)).toLinearMap.comp (L V hV) := by
    apply tensorDeriv_rel E.projection.hom (AlgHom.id ℂ (SectionRing f V)) _ _ (dBase V hV)
    intro a
    exact rTensor_rightInverse E.projection.hom.toLinearMap s hs (D V hV (1 ⊗ₜ[ℂ] a))
  have lRes (V Z : X.Opens) (hZV : Z ≤ V) (hV : V ≤ W) :
      let Q := Algebra.TensorProduct.map (AlgHom.id ℂ E.source.carrier) (sectionRestrict f hZV)
      (L Z (hZV.trans hV)).comp Q.toLinearMap = Q.toLinearMap.comp (L V hV) := by
    apply tensorDeriv_rel _ _ _ _ (tensorDeriv_baseLinear _)
    intro a
    change (sectionRestrict f hZV).toLinearMap.lTensor _ (s.rTensor _
      (D V hV (1 ⊗ₜ[ℂ] a))) =
        L Z (hZV.trans hV) (1 ⊗ₜ[ℂ] sectionRestrict f hZV a)
    rw [tensor_map_comp_rTensor, tensorDeriv_right]
    change s.rTensor _ ((Algebra.TensorProduct.map (AlgHom.id ℂ E.target.carrier)
      (sectionRestrict f hZV)) (D V hV (1 ⊗ₜ[ℂ] a))) =
      s.rTensor _ (D Z (hZV.trans hV) (1 ⊗ₜ[ℂ] sectionRestrict f hZV a))
    apply congrArg (s.rTensor (SectionRing f Z))
    simpa only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using
      dRes V Z hZV hV (1 ⊗ₜ[ℂ] a)
  have lFib (V : X.Opens) (hV : V ≤ W) :
      (baseTensor E.source.residue (SectionRing f V)).toLinearMap.comp (L V hV) = 0 := by
    have H : (baseTensor E.source.residue (SectionRing f V)).toLinearMap =
        (baseTensor E.target.residue (SectionRing f V)).toLinearMap.comp
          (baseTensor E.projection.hom (SectionRing f V)).toLinearMap := by
      apply TensorProduct.ext'
      intro a x
      simp [baseTensor, E.projection.commutes a]
    rw [H, LinearMap.comp_assoc, ← lRed, ← LinearMap.comp_assoc]
    have K : (baseTensor E.target.residue (SectionRing f V)).toLinearMap.comp (D V hV) = 0 :=
      LinearMap.ext (dFib V hV)
    rw [K, LinearMap.zero_comp]
  have lNil (V : X.Opens) (hV : V ≤ W) : IsNilpotent (L V hV) := by
    obtain ⟨k, hk⟩ := E.source.nilpotent
    refine ⟨k, baseLinear_pow_zero (tensorDeriv_baseLinear _) (fun x => (residue_mem _).mpr ?_) hk⟩
    exact LinearMap.congr_fun (lFib V hV) x
  refine ⟨{
    on := fun V hV => expAlgEquiv (L V hV) (lNil V hV) (lDer V hV)
    fixesBase := ?_
    fixesFiber := ?_
    compatible := ?_ }, ?_⟩
  · intro V hV a
    have h : (L V hV).comp (Algebra.TensorProduct.includeLeft : E.source.carrier →ₐ[ℂ] S V).toLinearMap =
        (Algebra.TensorProduct.includeLeft : E.source.carrier →ₐ[ℂ] S V).toLinearMap.comp (0 : Module.End ℂ E.source.carrier) := by
      apply LinearMap.ext
      intro b
      have eq : D V hV 1 = 0 := by
        have e : D V hV 1 = D V hV 1 + D V hV 1 := by simpa using dDer V hV 1 1
        exact add_left_cancel (a := D V hV 1) (by simpa only [add_zero] using e.symm)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
      change tensorDeriv (d V hV) (b ⊗ₜ[ℂ] (1 : SectionRing f V)) = 0
      rw [tensorDeriv_tmul]
      change (b ⊗ₜ[ℂ] (1 : SectionRing f V)) *
        s.rTensor _ (D V hV (1 ⊗ₜ[ℂ] (1 : SectionRing f V))) = 0
      simp [← Algebra.TensorProduct.one_def, eq]
    let Q := (Algebra.TensorProduct.includeLeft : E.source.carrier →ₐ[ℂ] S V).toLinearMap
    change IsNilpotent.exp (L V hV) (Q a) = Q a
    simpa only [IsNilpotent.exp_zero, Module.End.one_apply] using
      (exp_apply_intertwine IsNilpotent.zero (lNil V hV) Q h a).symm
  · intro V hV x
    let Q := (baseTensor E.source.residue (SectionRing f V)).toLinearMap
    have h : (0 : Module.End ℂ _).comp Q = Q.comp (L V hV) := by
      simpa [Q] using (lFib V hV).symm
    change Q (IsNilpotent.exp (L V hV) x) = Q x
    simpa only [IsNilpotent.exp_zero, Module.End.one_apply] using
      exp_apply_intertwine (lNil V hV) IsNilpotent.zero Q h x
  · intro V Z hZV hV x
    exact exp_apply_intertwine (lNil V hV) (lNil Z (hZV.trans hV)) _ (lRes V Z hZV hV) x
  · intro V hV x
    have eq := exp_apply_intertwine (lNil V hV) (dSpec V hV).1 _ (lRed V hV) x
    rw [(dSpec V hV).2] at eq
    exact eq

noncomputable section


private theorem thickAut_ext {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {A : ArtinBase}
    {U : X.Opens} {g h : ThickeningAut f A U}
    (e : ∀ V (hV : V ≤ U) x, g.on V hV x = h.on V hV x) : g = h := by
  have he : g.on = h.on := by
    funext V hV
    exact AlgEquiv.ext (e V hV)
  cases g
  cases h
  cases he
  rfl

private def thickAutOne {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {A : ArtinBase}
    {U : X.Opens} : ThickeningAut f A U where
  on _ _ := AlgEquiv.refl
  fixesBase _ _ _ := rfl
  fixesFiber _ _ _ := rfl
  compatible _ _ _ _ _ := rfl

private def thickAutMul {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {A : ArtinBase}
    {U : X.Opens} (g h : ThickeningAut f A U) : ThickeningAut f A U where
  on V hV := (h.on V hV).trans (g.on V hV)
  fixesBase V hV a := by
    change g.on V hV (h.on V hV _) = _
    rw [h.fixesBase, g.fixesBase]
  fixesFiber V hV x := by
    change (Algebra.TensorProduct.map A.residue (AlgHom.id ℂ (SectionRing f V)))
      (g.on V hV (h.on V hV x)) = _
    rw [g.fixesFiber, h.fixesFiber]
  compatible V W hWV hV x := by
    let Q := Algebra.TensorProduct.map (AlgHom.id ℂ A.carrier) (sectionRestrict f hWV)
    change Q (g.on V hV (h.on V hV x)) =
      g.on W (hWV.trans hV) (h.on W (hWV.trans hV) (Q x))
    rw [g.compatible, h.compatible]

private def thickAutInv {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {A : ArtinBase}
    {U : X.Opens} (g : ThickeningAut f A U) : ThickeningAut f A U where
  on V hV := (g.on V hV).symm
  fixesBase V hV a := by
    apply (g.on V hV).injective
    rw [AlgEquiv.apply_symm_apply, g.fixesBase]
  fixesFiber V hV x := by
    simpa only [AlgEquiv.apply_symm_apply] using
      (g.fixesFiber V hV ((g.on V hV).symm x)).symm
  compatible V W hWV hV x := by
    apply (g.on W (hWV.trans hV)).injective
    rw [AlgEquiv.apply_symm_apply, ← g.compatible V W hWV hV, AlgEquiv.apply_symm_apply]

private instance thickAutGroup {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {A : ArtinBase}
    {U : X.Opens} : Group (ThickeningAut f A U) where
  one := thickAutOne
  mul := thickAutMul
  inv := thickAutInv
  mul_assoc _ _ _ := thickAut_ext (fun _ _ _ => rfl)
  one_mul _ := thickAut_ext (fun _ _ _ => rfl)
  mul_one _ := thickAut_ext (fun _ _ _ => rfl)
  inv_mul_cancel g := thickAut_ext fun V hV x => (g.on V hV).symm_apply_apply x

private def thickAutRestrict {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {A : ArtinBase}
    {U V : X.Opens} (h : V ≤ U) : ThickeningAut f A U →* ThickeningAut f A V where
  toFun g := {
    on W hW := g.on W (hW.trans h)
    fixesBase W hW a := g.fixesBase W (hW.trans h) a
    fixesFiber W hW x := g.fixesFiber W (hW.trans h) x
    compatible W Z hZW hW x := g.compatible W Z hZW (hW.trans h) x }
  map_one' := rfl
  map_mul' _ _ := rfl

section Change

variable {A B R C : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ R] [Algebra ℂ C]

private theorem tensorAlgHom_ext_right {u v : A ⊗[ℂ] R →ₐ[ℂ] C}
    (ha : ∀ a, u (a ⊗ₜ[ℂ] (1 : R)) = v (a ⊗ₜ[ℂ] (1 : R)))
    (hr : ∀ r, u ((1 : A) ⊗ₜ[ℂ] r) = v ((1 : A) ⊗ₜ[ℂ] r)) : u = v :=
  Algebra.TensorProduct.ext (AlgHom.ext ha) (AlgHom.ext hr)

private def bcHom (q : A →ₐ[ℂ] B) (g : A ⊗[ℂ] R →ₐ[ℂ] A ⊗[ℂ] R) :
    B ⊗[ℂ] R →ₐ[ℂ] B ⊗[ℂ] R :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    ((baseTensor q R).comp (g.comp Algebra.TensorProduct.includeRight))
    (fun _ _ => Commute.all _ _)

private theorem bcHom_left (q : A →ₐ[ℂ] B) (g : A ⊗[ℂ] R →ₐ[ℂ] A ⊗[ℂ] R)
    (b : B) : bcHom q g (b ⊗ₜ[ℂ] (1 : R)) = b ⊗ₜ[ℂ] (1 : R) := by
  simp [bcHom, ← Algebra.TensorProduct.one_def]

private theorem bcHom_right (q : A →ₐ[ℂ] B) (g : A ⊗[ℂ] R →ₐ[ℂ] A ⊗[ℂ] R)
    (r : R) : bcHom q g (1 ⊗ₜ[ℂ] r) = baseTensor q R (g (1 ⊗ₜ[ℂ] r)) := by
  simp [bcHom, ← Algebra.TensorProduct.one_def]

private theorem bcHom_intertwine (q : A →ₐ[ℂ] B) (g : A ⊗[ℂ] R →ₐ[ℂ] A ⊗[ℂ] R)
    (hg : ∀ a, g (a ⊗ₜ[ℂ] (1 : R)) = a ⊗ₜ[ℂ] (1 : R)) (x : A ⊗[ℂ] R) :
    baseTensor q R (g x) = bcHom q g (baseTensor q R x) := by
  have H : (baseTensor q R).comp g = (bcHom q g).comp (baseTensor q R) := by
    apply tensorAlgHom_ext_right
    · intro a
      simp [baseTensor, hg, bcHom_left]
    · intro a
      simp [baseTensor, bcHom_right]
  exact AlgHom.congr_fun H x

private def bcEquiv (q : A →ₐ[ℂ] B) (g : (A ⊗[ℂ] R) ≃ₐ[ℂ] (A ⊗[ℂ] R))
    (hg : ∀ a, g (a ⊗ₜ[ℂ] (1 : R)) = a ⊗ₜ[ℂ] (1 : R)) :
    (B ⊗[ℂ] R) ≃ₐ[ℂ] (B ⊗[ℂ] R) := by
  have hInv (a : A) : g.symm (a ⊗ₜ[ℂ] (1 : R)) = a ⊗ₜ[ℂ] (1 : R) :=
    g.injective (by rw [g.apply_symm_apply, hg])
  apply AlgEquiv.ofAlgHom (bcHom q g.toAlgHom) (bcHom q g.symm.toAlgHom)
  · apply tensorAlgHom_ext_right
    · intro a
      simp only [AlgHom.id_apply, AlgHom.comp_apply, bcHom_left]
    · intro a
      change bcHom q g.toAlgHom (bcHom q g.symm.toAlgHom (1 ⊗ₜ[ℂ] a)) = _
      rw [bcHom_right, ← bcHom_intertwine q g.toAlgHom hg]
      simp [baseTensor]
  · apply tensorAlgHom_ext_right
    · intro a
      simp only [AlgHom.id_apply, AlgHom.comp_apply, bcHom_left]
    · intro a
      change bcHom q g.symm.toAlgHom (bcHom q g.toAlgHom (1 ⊗ₜ[ℂ] a)) = _
      rw [bcHom_right, ← bcHom_intertwine q g.symm.toAlgHom hInv]
      simp [baseTensor]

private theorem bcEquiv_apply (q : A →ₐ[ℂ] B) (g : (A ⊗[ℂ] R) ≃ₐ[ℂ] (A ⊗[ℂ] R))
    (hg : ∀ a, g (a ⊗ₜ[ℂ] (1 : R)) = a ⊗ₜ[ℂ] (1 : R)) (x : B ⊗[ℂ] R) :
    bcEquiv q g hg x = bcHom q g.toAlgHom x := rfl

private theorem baseTensor_comp {D : Type} [CommRing D] [Algebra ℂ D]
    (q : A →ₐ[ℂ] B) (q' : B →ₐ[ℂ] D) (x : A ⊗[ℂ] R) :
    baseTensor q' R (baseTensor q R x) = baseTensor (q'.comp q) R x := by
  have H : (baseTensor q' R).comp (baseTensor q R) = baseTensor (q'.comp q) R := by
    apply Algebra.TensorProduct.ext'
    intro a r
    simp [baseTensor]
  exact AlgHom.congr_fun H x

private theorem baseTensor_section_comm {R' : Type} [CommRing R'] [Algebra ℂ R']
    (q : A →ₐ[ℂ] B) (r : R →ₐ[ℂ] R') (x : A ⊗[ℂ] R) :
    Algebra.TensorProduct.map (AlgHom.id ℂ B) r (baseTensor q R x) =
      baseTensor q R' (Algebra.TensorProduct.map (AlgHom.id ℂ A) r x) := by
  have H : (Algebra.TensorProduct.map (AlgHom.id ℂ B) r).comp (baseTensor q R) =
      (baseTensor q R').comp (Algebra.TensorProduct.map (AlgHom.id ℂ A) r) := by
    apply Algebra.TensorProduct.ext'
    intro a r
    simp [baseTensor]
  exact AlgHom.congr_fun H x

end Change

section AutomorphismChange

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {A B : ArtinBase} {W : X.Opens}

private def thickAutChange (q : BaseMap A B) (g : ThickeningAut f A W) :
    ThickeningAut f B W where
  on V hV := bcEquiv q.hom (g.on V hV) (g.fixesBase V hV)
  fixesBase V hV a := bcHom_left _ _ a
  fixesFiber V hV x := by
    let Q := baseTensor B.residue (SectionRing f V)
    let e := bcHom q.hom (g.on V hV).toAlgHom
    have H : Q.comp e = Q := by
      apply tensorAlgHom_ext_right
      · intro a
        simp only [AlgHom.comp_apply, e, bcHom_left]
      · intro r
        simp only [AlgHom.comp_apply, e, bcHom_right]
        have eq : B.residue.comp q.hom = A.residue := AlgHom.ext q.commutes
        rw [show Q = baseTensor B.residue (SectionRing f V) from rfl, baseTensor_comp, eq]
        change baseTensor A.residue (SectionRing f V) (g.on V hV (1 ⊗ₜ[ℂ] r)) = _
        rw [g.fixesFiber V hV]
        simp [Q, baseTensor]
    exact AlgHom.congr_fun H x
  compatible V Z hZV hV x := by
    let Q := Algebra.TensorProduct.map (AlgHom.id ℂ B.carrier) (sectionRestrict f hZV)
    let P := Algebra.TensorProduct.map (AlgHom.id ℂ A.carrier) (sectionRestrict f hZV)
    let e := bcHom q.hom (g.on V hV).toAlgHom
    let e' := bcHom q.hom (g.on Z (hZV.trans hV)).toAlgHom
    have H : Q.comp e = e'.comp Q := by
      apply tensorAlgHom_ext_right
      · intro a
        simp [Q, e, e', bcHom_left]
      · intro r
        change Q (bcHom q.hom (g.on V hV).toAlgHom (1 ⊗ₜ[ℂ] r)) =
          e' (1 ⊗ₜ[ℂ] sectionRestrict f hZV r)
        rw [bcHom_right, baseTensor_section_comm]
        change baseTensor q.hom (SectionRing f Z) (P (g.on V hV (1 ⊗ₜ[ℂ] r))) = _
        rw [g.compatible]
        simp [P, e', bcHom_right]
    exact AlgHom.congr_fun H x

private theorem thickAutChange_intertwine (q : BaseMap A B) (g : ThickeningAut f A W)
    (V : X.Opens) (hV : V ≤ W) (x : ThickeningSections f A V) :
    baseTensor q.hom (SectionRing f V) (g.on V hV x) =
      (thickAutChange q g).on V hV (baseTensor q.hom (SectionRing f V) x) :=
  bcHom_intertwine q.hom (g.on V hV).toAlgHom (g.fixesBase V hV) x

private theorem thickAutChange_unique (q : BaseMap A B) (g : ThickeningAut f A W)
    (h : ThickeningAut f B W)
    (e : ∀ (V : X.Opens) (hV : V ≤ W) (x : ThickeningSections f A V),
      baseTensor q.hom (SectionRing f V) (g.on V hV x) =
        h.on V hV (baseTensor q.hom (SectionRing f V) x)) : thickAutChange q g = h := by
  apply thickAut_ext
  intro V hV
  have H : ((thickAutChange q g).on V hV).toAlgHom = (h.on V hV).toAlgHom := by
    apply tensorAlgHom_ext_right
    · exact fun a => ((thickAutChange q g).fixesBase V hV a).trans (h.fixesBase V hV a).symm
    · intro r
      have eq := (thickAutChange_intertwine q g V hV (1 ⊗ₜ[ℂ] r)).symm.trans
        (e V hV (1 ⊗ₜ[ℂ] r))
      simpa [baseTensor] using eq
  exact AlgHom.congr_fun H

private def thickAutChangeHom (q : BaseMap A B) : ThickeningAut f A W →* ThickeningAut f B W where
  toFun := thickAutChange q
  map_one' := thickAutChange_unique q 1 1 (fun _ _ _ => rfl)
  map_mul' g h := by
    apply thickAutChange_unique
    intro V hV x
    let Q := baseTensor q.hom (SectionRing f V)
    change Q (g.on V hV (h.on V hV x)) =
      (thickAutChange q g).on V hV ((thickAutChange q h).on V hV (Q x))
    dsimp only [Q]
    rw [thickAutChange_intertwine, thickAutChange_intertwine q h]

private theorem thickAutChange_restrict (q : BaseMap A B) {V : X.Opens} (h : V ≤ W)
    (g : ThickeningAut f A W) :
    thickAutChange q (thickAutRestrict h g) = thickAutRestrict h (thickAutChange q g) :=
  thickAut_ext (fun _ _ _ => rfl)

end AutomorphismChange

end

noncomputable section

section Kernel

variable (E : SmallExtension) {R : Type} [CommRing R] [Algebra ℂ R]

private abbrev extIdeal := RingHom.ker E.projection.hom.toRingHom

private abbrev maxIdeal := RingHom.ker E.source.residue.toRingHom

private theorem extIdeal_le : extIdeal E ≤ maxIdeal E := by
  intro a ha
  change E.source.residue a = 0
  rw [← E.projection.commutes, show E.projection.hom a = 0 from ha, map_zero]

private theorem small_mul_ideal : maxIdeal E * extIdeal E = ⊥ :=
  le_antisymm ((Ideal.mul_le).mpr fun a ha b hb => E.small a b ha hb) bot_le

private abbrev inKerTensor := E.kernel.subtype.rTensor R

private theorem inKerTensor_injective : Function.Injective (inKerTensor E (R := R)) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

private theorem extIdeal_mem (x : E.source.carrier ⊗[ℂ] R) :
    x ∈ thickIdeal (extIdeal E) R ↔ baseTensor E.projection.hom R x = 0 := by
  have H : RingHom.ker (baseTensor E.projection.hom R) = thickIdeal (extIdeal E) R :=
    Algebra.TensorProduct.rTensor_ker _ E.surjective
  rw [← H]
  exact RingHom.mem_ker

private theorem inKerTensor_range (x : E.source.carrier ⊗[ℂ] R) :
    x ∈ LinearMap.range (inKerTensor E (R := R)) ↔
      baseTensor E.projection.hom R x = 0 :=
  (thickIdeal_mem_iff (I := extIdeal E) (x := x)).symm.trans (extIdeal_mem E x)

private theorem small_mul_tensor {x y : E.source.carrier ⊗[ℂ] R}
    (hx : x ∈ thickIdeal (maxIdeal E) R)
    (hy : y ∈ thickIdeal (extIdeal E) R) : x * y = 0 := by
  have H := Ideal.mul_mem_mul hx hy
  change x * y ∈ thickIdeal (maxIdeal E) R * thickIdeal (extIdeal E) R at H
  rw [← Ideal.map_mul, small_mul_ideal, Ideal.map_bot, Ideal.mem_bot] at H
  exact H

private theorem ext_tensor_le : thickIdeal (extIdeal E) R ≤ thickIdeal (maxIdeal E) R :=
  Ideal.map_mono (extIdeal_le E)

private def pullKerTensor (z : LinearMap.ker (baseTensor E.projection.hom R).toLinearMap) :
    E.kernel ⊗[ℂ] R :=
  (LinearEquiv.ofInjective (inKerTensor E (R := R)) (inKerTensor_injective E)).symm
    ⟨z.val, (inKerTensor_range E z.val).mpr z.property⟩

private theorem inKerTensor_pull (z : LinearMap.ker (baseTensor E.projection.hom R).toLinearMap) :
    inKerTensor E (pullKerTensor E z) = z.val := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (inKerTensor E (R := R)) (inKerTensor_injective E)).apply_symm_apply
      ⟨z.val, (inKerTensor_range E z.val).mpr z.property⟩)

private def pullKerTensorLinear :
    LinearMap.ker (baseTensor E.projection.hom R).toLinearMap →ₗ[ℂ] E.kernel ⊗[ℂ] R where
  toFun := pullKerTensor E
  map_add' x y := inKerTensor_injective E (by
    rw [inKerTensor_pull, map_add, inKerTensor_pull, inKerTensor_pull]
    rfl)
  map_smul' r x := inKerTensor_injective E (by
    rw [inKerTensor_pull, map_smul, inKerTensor_pull]
    rfl)

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {W : X.Opens}

private def autDelta (g : ThickeningAut f E.source W) (V : X.Opens) (hV : V ≤ W) :
    Module.End ℂ (ThickeningSections f E.source V) := (g.on V hV).toLinearMap - 1

private theorem autDelta_base (g : ThickeningAut f E.source W) (V : X.Opens) (hV : V ≤ W) :
    BaseLinear (autDelta E g V hV) := aut_sub_baseLinear _ (g.fixesBase V hV)

private theorem autDelta_max (g : ThickeningAut f E.source W) (V : X.Opens) (hV : V ≤ W)
    (x : ThickeningSections f E.source V) : autDelta E g V hV x ∈
      thickIdeal (maxIdeal E) (SectionRing f V) := by
  apply (residue_mem _).mpr
  change baseTensor E.source.residue (SectionRing f V) (g.on V hV x - x) = 0
  rw [map_sub, g.fixesFiber, sub_self]

private theorem autDelta_small (g : ThickeningAut f E.source W)
    (hg : thickAutChangeHom E.projection g = 1) (V : X.Opens) (hV : V ≤ W)
    (x : ThickeningSections f E.source V) : autDelta E g V hV x ∈
      thickIdeal (extIdeal E) (SectionRing f V) := by
  apply (extIdeal_mem E _).mpr
  change baseTensor E.projection.hom (SectionRing f V) (g.on V hV x - x) = 0
  rw [map_sub, thickAutChange_intertwine]
  change (thickAutChangeHom E.projection g).on V hV _ - _ = 0
  rw [hg]
  exact sub_self _

private theorem autDelta_comp_zero (g h : ThickeningAut f E.source W)
    (hh : thickAutChangeHom E.projection h = 1) (V : X.Opens) (hV : V ≤ W)
    (x : ThickeningSections f E.source V) :
    autDelta E g V hV (autDelta E h V hV x) = 0 ∧
      autDelta E h V hV (autDelta E g V hV x) = 0 := by
  have L := baseLinear_raises (autDelta_base E g V hV) (autDelta_max E g V hV)
    (autDelta_small E h hh V hV x)
  have R := baseLinear_raises (autDelta_base E h V hV) (autDelta_small E h hh V hV)
    (autDelta_max E g V hV x)
  rw [mul_comm (extIdeal E), small_mul_ideal] at L
  rw [small_mul_ideal] at R
  exact ⟨by simpa [thickIdeal] using L, by simpa [thickIdeal] using R⟩

private theorem smallAut_central (g h : ThickeningAut f E.source W)
    (hh : thickAutChangeHom E.projection h = 1) : g * h = h * g := by
  apply thickAut_ext
  intro V hV x
  obtain ⟨L, R⟩ := autDelta_comp_zero E g h hh V hV x
  simp only [autDelta, LinearMap.sub_apply, Module.End.one_apply, AlgEquiv.toLinearMap_apply,
    map_sub] at L R
  change g.on V hV (h.on V hV x) = h.on V hV (g.on V hV x)
  linear_combination L - R

end Kernel

end
noncomputable section

section KernelCoordinates

variable (E : SmallExtension) {R : Type} [CommRing R] [Algebra ℂ R]

private def tensorCoordinate (ℓ : E.kernel →ₗ[ℂ] ℂ) : E.kernel ⊗[ℂ] R →ₗ[ℂ] R :=
  (TensorProduct.lid ℂ R).toLinearMap.comp (ℓ.rTensor R)

private theorem tensorCoordinate_tmul (ℓ : E.kernel →ₗ[ℂ] ℂ) (a : E.kernel) (x : R) :
    tensorCoordinate E ℓ (a ⊗ₜ[ℂ] x) = ℓ a • x := rfl

private theorem tensorCoordinate_mul (ℓ : E.kernel →ₗ[ℂ] ℂ) (r : R) (z : E.kernel ⊗[ℂ] R) :
    tensorCoordinate E ℓ
      (pullKerTensor E ⟨(1 ⊗ₜ[ℂ] r) * inKerTensor E z, by
        change baseTensor E.projection.hom R ((1 ⊗ₜ[ℂ] r) * inKerTensor E z) = 0
        rw [map_mul, (inKerTensor_range E _).mp (LinearMap.mem_range_self _ z), mul_zero]⟩) =
      r * tensorCoordinate E ℓ z := by
  have H : pullKerTensor E ⟨(1 ⊗ₜ[ℂ] r) * inKerTensor E z, by
      change baseTensor E.projection.hom R ((1 ⊗ₜ[ℂ] r) * inKerTensor E z) = 0
      rw [map_mul, (inKerTensor_range E _).mp (LinearMap.mem_range_self _ z), mul_zero]⟩ =
        (LinearMap.mulLeft ℂ r).lTensor E.kernel z := by
    apply inKerTensor_injective E
    rw [inKerTensor_pull]
    change (1 ⊗ₜ[ℂ] r) * inKerTensor E z =
      inKerTensor E ((LinearMap.mulLeft ℂ r).lTensor E.kernel z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul a x => simp [Algebra.TensorProduct.tmul_mul_tmul, inKerTensor]
  rw [H]
  clear H
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul a x =>
    simp [tensorCoordinate_tmul, mul_smul_comm]

private theorem tensorCoordinate_map {R' : Type} [CommRing R'] [Algebra ℂ R']
    (ℓ : E.kernel →ₗ[ℂ] ℂ) (r : R →ₐ[ℂ] R') (z : E.kernel ⊗[ℂ] R) :
    tensorCoordinate E ℓ (r.toLinearMap.lTensor E.kernel z) =
      r (tensorCoordinate E ℓ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, tensorCoordinate_tmul]
    exact (r.toLinearMap.map_smul _ _).symm

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {W : X.Opens}

private abbrev SmallAut := (thickAutChangeHom (f := f) (W := W) E.projection).ker

private def kernelDelta (g : SmallAut (f := f) (W := W) E) (V : X.Opens) (hV : V ≤ W) :
    SectionRing f V →ₗ[ℂ] E.kernel ⊗[ℂ] SectionRing f V :=
  (pullKerTensorLinear E).comp (((autDelta E g.val V hV).comp
    Algebra.TensorProduct.includeRight.toLinearMap).codRestrict
      (LinearMap.ker (baseTensor E.projection.hom (SectionRing f V)).toLinearMap)
      (fun a => (extIdeal_mem E _).mp (autDelta_small E g.val g.property V hV _)))

private theorem kernelDelta_apply (g : SmallAut (f := f) (W := W) E)
    (V : X.Opens) (hV : V ≤ W) (a : SectionRing f V) :
    inKerTensor E (kernelDelta E g V hV a) = g.val.on V hV (1 ⊗ₜ[ℂ] a) - (1 ⊗ₜ[ℂ] a) :=
  inKerTensor_pull E _

private theorem kernelDelta_leibniz (g : SmallAut (f := f) (W := W) E)
    (V : X.Opens) (hV : V ≤ W) (a b : SectionRing f V) :
    inKerTensor E (kernelDelta E g V hV (a * b)) =
      (1 ⊗ₜ[ℂ] a) * inKerTensor E (kernelDelta E g V hV b) +
        (1 ⊗ₜ[ℂ] b) * inKerTensor E (kernelDelta E g V hV a) := by
  have ha := autDelta_small E g.val g.property V hV (1 ⊗ₜ[ℂ] a)
  have hb := autDelta_small E g.val g.property V hV (1 ⊗ₜ[ℂ] b)
  have hz := small_mul_tensor E (ext_tensor_le E ha) hb
  change (g.val.on V hV (1 ⊗ₜ[ℂ] a) - (1 ⊗ₜ[ℂ] a)) *
    (g.val.on V hV (1 ⊗ₜ[ℂ] b) - (1 ⊗ₜ[ℂ] b)) = 0 at hz
  simp only [kernelDelta_apply]
  rw [show (1 : E.source.carrier) ⊗ₜ[ℂ] (a * b) =
    (1 ⊗ₜ[ℂ] a) * (1 ⊗ₜ[ℂ] b) by simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul]
  linear_combination hz

private def kernelDerivation (g : SmallAut (f := f) (W := W) E) (ℓ : E.kernel →ₗ[ℂ] ℂ)
    (V : X.Opens) (hV : V ≤ W) : Derivations f V :=
  Derivation.mk' ((tensorCoordinate E ℓ).comp (kernelDelta E g V hV)) (by
    intro a b
    change tensorCoordinate E ℓ (kernelDelta E g V hV (a * b)) =
      a * tensorCoordinate E ℓ (kernelDelta E g V hV b) +
        b * tensorCoordinate E ℓ (kernelDelta E g V hV a)
    rw [← tensorCoordinate_mul, ← tensorCoordinate_mul, ← map_add]
    congr 1
    apply inKerTensor_injective E
    rw [map_add, inKerTensor_pull, inKerTensor_pull, kernelDelta_leibniz])

private theorem kernelDelta_restrict (g : SmallAut (f := f) (W := W) E)
    (V Z : X.Opens) (hZV : Z ≤ V) (hV : V ≤ W) (a : SectionRing f V) :
    (sectionRestrict f hZV).toLinearMap.lTensor E.kernel (kernelDelta E g V hV a) =
      kernelDelta E g Z (hZV.trans hV) (sectionRestrict f hZV a) := by
  apply inKerTensor_injective E
  rw [← tensor_map_comp_rTensor, kernelDelta_apply, kernelDelta_apply]
  change Algebra.TensorProduct.map (AlgHom.id ℂ E.source.carrier) (sectionRestrict f hZV)
    (g.val.on V hV (1 ⊗ₜ[ℂ] a) - (1 ⊗ₜ[ℂ] a)) = _
  rw [map_sub, g.val.compatible V Z hZV hV]
  simp

private def kernelTangent (g : SmallAut (f := f) (W := W) E) (ℓ : E.kernel →ₗ[ℂ] ℂ) :
    Tangent f W :=
  ⟨fun V => kernelDerivation E g ℓ V.val V.property, by
    intro V Z hZV a
    change sectionRestrict f hZV (tensorCoordinate E ℓ (kernelDelta E g V.val V.property a)) =
      tensorCoordinate E ℓ (kernelDelta E g Z.val Z.property (sectionRestrict f hZV a))
    rw [← tensorCoordinate_map E ℓ, kernelDelta_restrict E g V.val Z.val hZV V.property]⟩

private theorem kernelDelta_mul (g h : SmallAut (f := f) (W := W) E)
    (V : X.Opens) (hV : V ≤ W) (a : SectionRing f V) :
    kernelDelta E (g * h) V hV a = kernelDelta E g V hV a + kernelDelta E h V hV a := by
  apply inKerTensor_injective E
  rw [map_add, kernelDelta_apply, kernelDelta_apply, kernelDelta_apply]
  have L := (autDelta_comp_zero E g.val h.val h.property V hV (1 ⊗ₜ[ℂ] a)).1
  simp only [autDelta, LinearMap.sub_apply, Module.End.one_apply, AlgEquiv.toLinearMap_apply,
    map_sub] at L
  change g.val.on V hV (h.val.on V hV (1 ⊗ₜ[ℂ] a)) - (1 ⊗ₜ[ℂ] a) = _
  linear_combination L

private theorem kernelTangent_mul (g h : SmallAut (f := f) (W := W) E) (ℓ : E.kernel →ₗ[ℂ] ℂ) :
    kernelTangent E (g * h) ℓ = kernelTangent E g ℓ + kernelTangent E h ℓ := by
  apply Subtype.ext
  funext V
  apply Derivation.ext
  intro a
  change tensorCoordinate E ℓ (kernelDelta E (g * h) V.val V.property a) =
    tensorCoordinate E ℓ (kernelDelta E g V.val V.property a) +
      tensorCoordinate E ℓ (kernelDelta E h V.val V.property a)
  rw [kernelDelta_mul E g h V.val V.property a, map_add]

end KernelCoordinates

end
noncomputable section

section Naturality

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {W : X.Opens}
variable {E E' : SmallExtension}

private theorem thickAutChange_square (q : ExtensionMap E E')
    (g : ThickeningAut f E.source W) :
    thickAutChange E'.projection (thickAutChange q.upper g) =
      thickAutChange q.lower (thickAutChange E.projection g) := by
  let C : BaseMap E.source E'.target :=
    ⟨E'.projection.hom.comp q.upper.hom, fun a =>
      (E'.projection.commutes (q.upper.hom a)).trans (q.upper.commutes a)⟩
  let D : BaseMap E.source E'.target :=
    ⟨q.lower.hom.comp E.projection.hom, fun a =>
      (q.lower.commutes (E.projection.hom a)).trans (E.projection.commutes a)⟩
  have eq : C = D := by
    have eq' : C.hom = D.hom := AlgHom.ext q.commutes
    change (BaseMap.mk _ _) = (BaseMap.mk _ _)
    congr 1
  have composition {A B C : ArtinBase} (u : BaseMap A B) (v : BaseMap B C)
      (z : ThickeningAut f A W) :
      thickAutChange ⟨v.hom.comp u.hom, fun a => (v.commutes _).trans (u.commutes _)⟩ z =
        thickAutChange v (thickAutChange u z) := by
    apply thickAutChange_unique
    intro V hV x
    change baseTensor (v.hom.comp u.hom) (SectionRing f V) (z.on V hV x) =
      (thickAutChange v (thickAutChange u z)).on V hV
        (baseTensor (v.hom.comp u.hom) (SectionRing f V) x)
    rw [← baseTensor_comp, thickAutChange_intertwine u, thickAutChange_intertwine v,
      baseTensor_comp]
  exact (composition q.upper E'.projection g).symm.trans
    ((congrArg (fun c => thickAutChange c g) eq).trans (composition E.projection q.lower g))

private def smallAutChange (q : ExtensionMap E E') :
    SmallAut (f := f) (W := W) E →* SmallAut (f := f) (W := W) E' where
  toFun g := ⟨thickAutChange q.upper g.val, by
    change thickAutChange E'.projection (thickAutChange q.upper g.val) = 1
    rw [thickAutChange_square q]
    change thickAutChangeHom q.lower (thickAutChangeHom E.projection g.val) = 1
    rw [g.property, map_one]⟩
  map_one' := Subtype.ext ((thickAutChangeHom q.upper).map_one)
  map_mul' g h := Subtype.ext ((thickAutChangeHom q.upper).map_mul g.val h.val)

private theorem tensorKernelMap (q : ExtensionMap E E') {R : Type} [CommRing R] [Algebra ℂ R]
    (z : E.kernel ⊗[ℂ] R) :
    inKerTensor E' (q.onKernel.rTensor R z) =
      baseTensor q.upper.hom R (inKerTensor E z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => rfl

private theorem kernelDelta_change (q : ExtensionMap E E')
    (g : SmallAut (f := f) (W := W) E) (V : X.Opens) (hV : V ≤ W) (x : SectionRing f V) :
    kernelDelta E' (smallAutChange q g) V hV x =
      q.onKernel.rTensor _ (kernelDelta E g V hV x) := by
  apply inKerTensor_injective E'
  rw [kernelDelta_apply, tensorKernelMap, kernelDelta_apply, map_sub, thickAutChange_intertwine]
  simp [baseTensor]
  rfl

private theorem tensorCoordinate_comp (q : E.kernel →ₗ[ℂ] E'.kernel)
    (ℓ : E'.kernel →ₗ[ℂ] ℂ) {R : Type} [CommRing R] [Algebra ℂ R]
    (z : E.kernel ⊗[ℂ] R) :
    tensorCoordinate E' ℓ (q.rTensor R z) = tensorCoordinate E (ℓ.comp q) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => rfl

private theorem kernelTangent_change (q : ExtensionMap E E')
    (g : SmallAut (f := f) (W := W) E) (ℓ : E'.kernel →ₗ[ℂ] ℂ) :
    kernelTangent E' (smallAutChange q g) ℓ = kernelTangent E g (ℓ.comp q.onKernel) := by
  apply Subtype.ext
  funext V
  apply Derivation.ext
  intro x
  change tensorCoordinate E' ℓ (kernelDelta E' (smallAutChange q g) V.val V.property x) =
    tensorCoordinate E (ℓ.comp q.onKernel) (kernelDelta E g V.val V.property x)
  rw [kernelDelta_change q g V.val V.property x, tensorCoordinate_comp]

end Naturality

end
noncomputable section

section Gluing

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {U : AffineCover X}
variable {A B : ArtinBase}

private theorem transition_eq (g : TransitionCocycle f U A) (i j k : Fin U.size)
    {V : X.Opens} (hi : V ≤ U.opens i) (hj : V ≤ U.opens j) (hk : V ≤ U.opens k) :
    thickAutRestrict (le_inf hi hj) (g.transition i j) *
      thickAutRestrict (le_inf hj hk) (g.transition j k) =
      thickAutRestrict (le_inf hi hk) (g.transition i k) := by
  apply thickAut_ext
  intro Z hZ x
  exact g.cocycle i j k Z (hZ.trans hi) (hZ.trans hj) (hZ.trans hk) x

private def transitionChange (q : BaseMap A B) (g : TransitionCocycle f U A) :
    TransitionCocycle f U B where
  transition i j := thickAutChange q (g.transition i j)
  cocycle i j k V hi hj hk x := by
    have H := congrArg (thickAutChangeHom (f := f) (W := V) q) (transition_eq g i j k hi hj hk)
    rw [map_mul] at H
    change thickAutChange q (thickAutRestrict _ (g.transition i j)) *
      thickAutChange q (thickAutRestrict _ (g.transition j k)) =
      thickAutChange q (thickAutRestrict _ (g.transition i k)) at H
    rw [thickAutChange_restrict, thickAutChange_restrict, thickAutChange_restrict] at H
    exact congrArg (fun e : ThickeningAut f B V => e.on V le_rfl x) H

private theorem transitionChange_same (q : BaseMap A B) {g g' : TransitionCocycle f U A}
    (h : SameDeformation f U g g') :
    SameDeformation f U (transitionChange q g) (transitionChange q g') := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun i => thickAutChange q (c i), ?_⟩
  intro i j V hi hj x
  have eq : thickAutRestrict (le_inf hi hj) (g'.transition i j) * thickAutRestrict hj (c j) =
      thickAutRestrict hi (c i) * thickAutRestrict (le_inf hi hj) (g.transition i j) := by
    apply thickAut_ext
    intro Z hZ z
    exact hc i j Z (hZ.trans hi) (hZ.trans hj) z
  have H := congrArg (thickAutChangeHom (f := f) (W := V) q) eq
  simp only [map_mul] at H
  change thickAutChange q (thickAutRestrict _ (g'.transition i j)) *
    thickAutChange q (thickAutRestrict _ (c j)) =
    thickAutChange q (thickAutRestrict _ (c i)) *
      thickAutChange q (thickAutRestrict _ (g.transition i j)) at H
  simp only [thickAutChange_restrict] at H
  exact congrArg (fun e : ThickeningAut f B V => e.on V le_rfl x) H

private def defChange (q : BaseMap A B) : DefLT f U A → DefLT f U B :=
  Quot.map (transitionChange q) (fun _ _ h => transitionChange_same q h)

private theorem baseChangesTo_iff (q : BaseMap A B) (a : DefLT f U A) (b : DefLT f U B) :
    BaseChangesTo f U q a b ↔ defChange q a = b := by
  constructor
  · rintro ⟨g, h, rfl, rfl, eq⟩
    have H : (transitionChange q g).transition = h.transition := by
      funext i j
      exact thickAutChange_unique q (g.transition i j) (h.transition i j) (eq i j)
    have hh : transitionChange q g = h := by
      cases hc : transitionChange q g
      rw [hc] at H
      cases h
      cases H
      rfl
    change Quot.mk (SameDeformation f U) (transitionChange q g) = _
    rw [hh]
  · refine Quot.inductionOn a ?_ b
    intro g b e
    subst b
    exact ⟨g, transitionChange q g, rfl, rfl,
      fun i j => thickAutChange_intertwine q (g.transition i j)⟩

variable (E : SmallExtension)

private abbrev Lift (g : TransitionCocycle f U E.target) :=
  { h : (i j : Fin U.size) → ThickeningAut f E.source (U.opens i ⊓ U.opens j) //
    ∀ i j, thickAutChangeHom E.projection (h i j) = g.transition i j }

private theorem lift_exists (g : TransitionCocycle f U E.target) : Nonempty (Lift E g) := by
  have H (i j : Fin U.size) : ∃ h : ThickeningAut f E.source (U.opens i ⊓ U.opens j),
      thickAutChangeHom E.projection h = g.transition i j := by
    obtain ⟨h, hh⟩ := automorphism_lifts f E _ (g.transition i j)
    exact ⟨h, thickAutChange_unique E.projection h (g.transition i j) hh⟩
  choose h hh using H
  exact ⟨⟨h, hh⟩⟩

private theorem lift_res_change {g : TransitionCocycle f U E.target} (h : Lift E g)
    (i j : Fin U.size) {V : X.Opens} (hV : V ≤ U.opens i ⊓ U.opens j) :
    thickAutChangeHom E.projection (thickAutRestrict hV (h.val i j)) =
      thickAutRestrict hV (g.transition i j) :=
  (thickAutChange_restrict E.projection hV _).trans (congrArg (thickAutRestrict hV) (h.property i j))

private def defect {g : TransitionCocycle f U E.target} (h : Lift E g)
    (i j k : Fin U.size) {V : X.Opens} (hi : V ≤ U.opens i) (hj : V ≤ U.opens j)
    (hk : V ≤ U.opens k) : SmallAut (f := f) (W := V) E :=
  ⟨thickAutRestrict (le_inf hi hj) (h.val i j) * thickAutRestrict (le_inf hj hk) (h.val j k) *
    (thickAutRestrict (le_inf hi hk) (h.val i k))⁻¹, by
      change thickAutChangeHom E.projection (_ * _ * _⁻¹) = 1
      rw [map_mul, map_mul, map_inv, lift_res_change, lift_res_change, lift_res_change,
        transition_eq g i j k hi hj hk, mul_inv_cancel]⟩

private theorem defect_assoc {g : TransitionCocycle f U E.target} (h : Lift E g)
    (i j k l : Fin U.size) {V : X.Opens} (hi : V ≤ U.opens i) (hj : V ≤ U.opens j)
    (hk : V ≤ U.opens k) (hl : V ≤ U.opens l) :
    defect E h i j k hi hj hk * defect E h i k l hi hk hl =
      defect E h j k l hj hk hl * defect E h i j l hi hj hl := by
  let a := thickAutRestrict (le_inf hi hj) (h.val i j)
  let b := thickAutRestrict (le_inf hj hk) (h.val j k)
  let c := thickAutRestrict (le_inf hk hl) (h.val k l)
  let d := thickAutRestrict (le_inf hi hk) (h.val i k)
  let e := thickAutRestrict (le_inf hj hl) (h.val j l)
  let t := thickAutRestrict (le_inf hi hl) (h.val i l)
  have comm : a * (b * c * e⁻¹) = (b * c * e⁻¹) * a :=
    smallAut_central E a (defect E h j k l hj hk hl).val (defect E h j k l hj hk hl).property
  apply Subtype.ext
  change (a * b * d⁻¹) * (d * c * t⁻¹) = (b * c * e⁻¹) * (a * e * t⁻¹)
  calc
    _ = a * (b * c) * t⁻¹ := by group
    _ = a * (b * c * e⁻¹) * e * t⁻¹ := by group
    _ = _ := by rw [comm]; group

private theorem kernelTangent_restrict (V W : X.Opens) (h : V ≤ W)
    (a : SmallAut (f := f) (W := W) E) (ℓ : E.kernel →ₗ[ℂ] ℂ) :
    tangentRestrict f h (kernelTangent E a ℓ) =
      kernelTangent E ⟨thickAutRestrict h a.val, by
        change thickAutChangeHom E.projection (thickAutRestrict h a.val) = 1
        rw [show thickAutChangeHom E.projection (thickAutRestrict h a.val) =
          thickAutRestrict h (thickAutChangeHom E.projection a.val) from
            thickAutChange_restrict E.projection h a.val, a.property, map_one]⟩ ℓ := rfl

private def defectCochain {g : TransitionCocycle f U E.target} (h : Lift E g)
    (ℓ : E.kernel →ₗ[ℂ] ℂ) : CechTwo f U :=
  fun i j k => kernelTangent E (defect E h i j k (by order) (by order) (by order)) ℓ

private theorem defectCochain_closed {g : TransitionCocycle f U E.target} (h : Lift E g)
    (ℓ : E.kernel →ₗ[ℂ] ℂ) : defectCochain E h ℓ ∈ LinearMap.ker (cechDTwo f U) := by
  change cechDTwo f U (defectCochain E h ℓ) = 0
  funext i j k l
  let V := U.opens i ⊓ U.opens j ⊓ U.opens k ⊓ U.opens l
  have hi : V ≤ U.opens i := by dsimp [V]; order
  have hj : V ≤ U.opens j := by dsimp [V]; order
  have hk : V ≤ U.opens k := by dsimp [V]; order
  have hl : V ≤ U.opens l := by dsimp [V]; order
  have H := congrArg (fun x => kernelTangent E x ℓ) (defect_assoc E h i j k l hi hj hk hl)
  simp only [kernelTangent_mul] at H
  have G : kernelTangent E (defect E h j k l hj hk hl) ℓ -
      kernelTangent E (defect E h i k l hi hk hl) ℓ +
      kernelTangent E (defect E h i j l hi hj hl) ℓ -
      kernelTangent E (defect E h i j k hi hj hk) ℓ = 0 := by
    calc
      _ = (kernelTangent E (defect E h j k l hj hk hl) ℓ +
        kernelTangent E (defect E h i j l hi hj hl) ℓ) -
        (kernelTangent E (defect E h i k l hi hk hl) ℓ +
          kernelTangent E (defect E h i j k hi hj hk) ℓ) := by abel
      _ = 0 := by rw [← H]; abel
  exact G

end Gluing

end
noncomputable section

section ChangeLift

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {U : AffineCover X} (E : SmallExtension)
variable {g g' : TransitionCocycle f U E.target}

private theorem kernelTangent_one {W : X.Opens} (ℓ : E.kernel →ₗ[ℂ] ℂ) :
    kernelTangent E (1 : SmallAut (f := f) (W := W) E) ℓ = 0 := by
  have eq := kernelTangent_mul E (1 : SmallAut (f := f) (W := W) E) 1 ℓ
  rw [mul_one] at eq
  exact add_left_cancel (a := kernelTangent E 1 ℓ) (by simpa only [add_zero] using eq.symm)

private theorem kernelTangent_inv {W : X.Opens} (a : SmallAut (f := f) (W := W) E)
    (ℓ : E.kernel →ₗ[ℂ] ℂ) : kernelTangent E a⁻¹ ℓ = -kernelTangent E a ℓ := by
  have eq := kernelTangent_mul E a⁻¹ a ℓ
  rw [inv_mul_cancel, kernelTangent_one] at eq
  calc
    _ = (kernelTangent E a⁻¹ ℓ + kernelTangent E a ℓ) - kernelTangent E a ℓ := by abel
    _ = _ := by rw [← eq, zero_sub]

private def restrictSmall {V W : X.Opens} (h : V ≤ W)
    (a : SmallAut (f := f) (W := W) E) : SmallAut (f := f) (W := V) E :=
  ⟨thickAutRestrict h a.val, by
    change thickAutChangeHom E.projection (thickAutRestrict h a.val) = 1
    rw [show thickAutChangeHom E.projection (thickAutRestrict h a.val) =
      thickAutRestrict h (thickAutChangeHom E.projection a.val) from
        thickAutChange_restrict E.projection h a.val, a.property, map_one]⟩

private abbrev SmallCochain :=
  (i j : Fin U.size) → SmallAut (f := f) (W := U.opens i ⊓ U.opens j) E

private def adjustLift (h : Lift E g) (a : SmallCochain (f := f) (U := U) E) : Lift E g :=
  ⟨fun i j => (a i j).val * h.val i j, fun i j => by
    rw [map_mul, (a i j).property, one_mul, h.property]⟩

private theorem defect_adjust (h : Lift E g) (a : SmallCochain (f := f) (U := U) E)
    (i j k : Fin U.size) {V : X.Opens} (hi : V ≤ U.opens i) (hj : V ≤ U.opens j)
    (hk : V ≤ U.opens k) :
    defect E (adjustLift E h a) i j k hi hj hk =
      restrictSmall E (le_inf hi hj) (a i j) * restrictSmall E (le_inf hj hk) (a j k) *
        (restrictSmall E (le_inf hi hk) (a i k))⁻¹ * defect E h i j k hi hj hk := by
  let ai := restrictSmall E (le_inf hi hj) (a i j)
  let aj := restrictSmall E (le_inf hj hk) (a j k)
  let ak := restrictSmall E (le_inf hi hk) (a i k)
  let x := thickAutRestrict (le_inf hi hj) (h.val i j)
  let y := thickAutRestrict (le_inf hj hk) (h.val j k)
  let z := thickAutRestrict (le_inf hi hk) (h.val i k)
  apply Subtype.ext
  change thickAutRestrict (le_inf hi hj) ((a i j).val * h.val i j) *
    thickAutRestrict (le_inf hj hk) ((a j k).val * h.val j k) *
    (thickAutRestrict (le_inf hi hk) ((a i k).val * h.val i k))⁻¹ =
      ai.val * aj.val * ak.val⁻¹ * (x * y * z⁻¹)
  simp only [map_mul]
  change (ai.val * x) * (aj.val * y) * (ak.val * z)⁻¹ =
    ai.val * aj.val * ak.val⁻¹ * (x * y * z⁻¹)
  have hj' := smallAut_central E x aj.val aj.property
  have hk' := smallAut_central E (x * y * z⁻¹) (ak⁻¹).val (ak⁻¹).property
  change (x * y * z⁻¹) * ak.val⁻¹ = ak.val⁻¹ * (x * y * z⁻¹) at hk'
  calc
    _ = ai.val * (x * aj.val) * y * z⁻¹ * ak.val⁻¹ := by group
    _ = (ai.val * aj.val) * ((x * y * z⁻¹) * ak.val⁻¹) := by rw [hj']; group
    _ = _ := by rw [hk']; group

private def differenceLift (h k : Lift E g) : SmallCochain (f := f) (U := U) E :=
  fun i j => ⟨k.val i j * (h.val i j)⁻¹, by
    change thickAutChangeHom E.projection (_ * _⁻¹) = 1
    rw [map_mul, map_inv, k.property, h.property, mul_inv_cancel]⟩

private theorem adjust_difference (h k : Lift E g) :
    adjustLift E h (differenceLift E h k) = k := by
  apply Subtype.ext
  funext i j
  change (k.val i j * (h.val i j)⁻¹) * h.val i j = k.val i j
  group

private def smallCochainCoord (a : SmallCochain (f := f) (U := U) E)
    (ℓ : E.kernel →ₗ[ℂ] ℂ) : CechOne f U := fun i j => kernelTangent E (a i j) ℓ

private theorem defectCochain_adjust (h : Lift E g) (a : SmallCochain (f := f) (U := U) E)
    (ℓ : E.kernel →ₗ[ℂ] ℂ) :
    defectCochain E (adjustLift E h a) ℓ =
      defectCochain E h ℓ + cechDOne f U (smallCochainCoord E a ℓ) := by
  funext i j k
  let V := U.opens i ⊓ U.opens j ⊓ U.opens k
  have hi : V ≤ U.opens i := by dsimp [V]; order
  have hj : V ≤ U.opens j := by dsimp [V]; order
  have hk : V ≤ U.opens k := by dsimp [V]; order
  have H := congrArg (fun x => kernelTangent E x ℓ) (defect_adjust E h a i j k hi hj hk)
  simp only [kernelTangent_mul, kernelTangent_inv] at H
  change kernelTangent E (defect E (adjustLift E h a) i j k hi hj hk) ℓ = _
  rw [H]
  change _ = kernelTangent E (defect E h i j k hi hj hk) ℓ +
    (kernelTangent E (restrictSmall E (le_inf hj hk) (a j k)) ℓ -
      kernelTangent E (restrictSmall E (le_inf hi hk) (a i k)) ℓ +
      kernelTangent E (restrictSmall E (le_inf hi hj) (a i j)) ℓ)
  abel

private theorem gaugeLift_exists (c : (i : Fin U.size) → ThickeningAut f E.target (U.opens i)) :
    ∃ s : (i : Fin U.size) → ThickeningAut f E.source (U.opens i),
      ∀ i, thickAutChangeHom E.projection (s i) = c i := by
  have H (i : Fin U.size) : ∃ s : ThickeningAut f E.source (U.opens i),
      thickAutChangeHom E.projection s = c i := by
    obtain ⟨s, hs⟩ := automorphism_lifts f E _ (c i)
    exact ⟨s, thickAutChange_unique E.projection s (c i) hs⟩
  choose s hs using H
  exact ⟨s, hs⟩

private def gaugeLift (h : Lift E g)
    (c : (i : Fin U.size) → ThickeningAut f E.target (U.opens i))
    (hc : ∀ i j (V : X.Opens) (hi : V ≤ U.opens i) (hj : V ≤ U.opens j)
      (x : ThickeningSections f E.target V),
      (g'.transition i j).on V (le_inf hi hj) ((c j).on V hj x) =
        (c i).on V hi ((g.transition i j).on V (le_inf hi hj) x))
    (s : (i : Fin U.size) → ThickeningAut f E.source (U.opens i))
    (hs : ∀ i, thickAutChangeHom E.projection (s i) = c i) : Lift E g' := by
  refine ⟨fun i j => thickAutRestrict inf_le_left (s i) * h.val i j *
    (thickAutRestrict inf_le_right (s j))⁻¹, ?_⟩
  intro i j
  rw [map_mul, map_mul, map_inv, h.property]
  change thickAutChange E.projection (thickAutRestrict inf_le_left (s i)) * g.transition i j *
    (thickAutChange E.projection (thickAutRestrict inf_le_right (s j)))⁻¹ = _
  simp only [thickAutChange_restrict]
  have hs' i : thickAutChange E.projection (s i) = c i := hs i
  rw [hs', hs']
  symm
  apply (eq_mul_inv_iff_mul_eq).2
  apply thickAut_ext
  intro V hV x
  exact hc i j V (hV.trans inf_le_left) (hV.trans inf_le_right) x

private theorem gaugeLift_defect (h : Lift E g)
    (c : (i : Fin U.size) → ThickeningAut f E.target (U.opens i)) (hc)
    (s : (i : Fin U.size) → ThickeningAut f E.source (U.opens i)) (hs)
    (i j k : Fin U.size) {V : X.Opens} (hi : V ≤ U.opens i) (hj : V ≤ U.opens j)
    (hk : V ≤ U.opens k) :
    defect E (gaugeLift E (g' := g') h c hc s hs) i j k hi hj hk =
      defect E h i j k hi hj hk := by
  let x := thickAutRestrict (le_inf hi hj) (h.val i j)
  let y := thickAutRestrict (le_inf hj hk) (h.val j k)
  let z := thickAutRestrict (le_inf hi hk) (h.val i k)
  let a := thickAutRestrict hi (s i)
  let b := thickAutRestrict hj (s j)
  let d := thickAutRestrict hk (s k)
  apply Subtype.ext
  simp only [defect, gaugeLift, map_mul, map_inv]
  change (a * x * b⁻¹) * (b * y * d⁻¹) * (a * z * d⁻¹)⁻¹ = x * y * z⁻¹
  have H := smallAut_central E a (defect E h i j k hi hj hk).val
    (defect E h i j k hi hj hk).property
  change a * (x * y * z⁻¹) = (x * y * z⁻¹) * a at H
  calc
    _ = a * (x * y * z⁻¹) * a⁻¹ := by group
    _ = _ := by rw [H]; group

private def liftChange (q : ExtensionMap E E') (h : Lift E g) :
    Lift E' (transitionChange q.lower g) :=
  ⟨fun i j => thickAutChange q.upper (h.val i j), fun i j => by
    change thickAutChange E'.projection (thickAutChange q.upper (h.val i j)) = _
    rw [thickAutChange_square]
    exact congrArg (thickAutChange q.lower) (h.property i j)⟩

private theorem defect_change (q : ExtensionMap E E') (h : Lift E g)
    (i j k : Fin U.size) {V : X.Opens} (hi : V ≤ U.opens i) (hj : V ≤ U.opens j)
    (hk : V ≤ U.opens k) :
    defect E' (liftChange E q h) i j k hi hj hk =
      smallAutChange q (defect E h i j k hi hj hk) := by
  apply Subtype.ext
  change thickAutRestrict _ (thickAutChange q.upper (h.val i j)) *
    thickAutRestrict _ (thickAutChange q.upper (h.val j k)) *
      (thickAutRestrict _ (thickAutChange q.upper (h.val i k)))⁻¹ =
    thickAutChangeHom q.upper (thickAutRestrict (le_inf hi hj) (h.val i j) *
      thickAutRestrict (le_inf hj hk) (h.val j k) *
        (thickAutRestrict (le_inf hi hk) (h.val i k))⁻¹)
  simp only [map_mul, map_inv]
  change _ = thickAutChange q.upper (thickAutRestrict (le_inf hi hj) (h.val i j)) *
    thickAutChange q.upper (thickAutRestrict (le_inf hj hk) (h.val j k)) *
      (thickAutChange q.upper (thickAutRestrict (le_inf hi hk) (h.val i k)))⁻¹
  simp only [thickAutChange_restrict]

end ChangeLift

end
noncomputable section

section Represent

private instance baseModuleFinite (A : ArtinBase) : Module.Finite ℂ A.carrier := A.finite

private def kernelBasis (E : SmallExtension) :=
  Module.finBasis ℂ E.kernel

variable (E : SmallExtension) {M : Type} [AddCommGroup M] [Module ℂ M]

private def tensorEval (ℓ : E.kernel →ₗ[ℂ] ℂ) : M ⊗[ℂ] E.kernel →ₗ[ℂ] M :=
  (TensorProduct.rid ℂ M).toLinearMap.comp (ℓ.lTensor M)

private theorem tensorEval_tmul (ℓ : E.kernel →ₗ[ℂ] ℂ) (x : M) (a : E.kernel) :
    tensorEval E ℓ (x ⊗ₜ[ℂ] a) = ℓ a • x := rfl

private theorem tensorEval_ext (x y : M ⊗[ℂ] E.kernel)
    (h : ∀ i, tensorEval E ((kernelBasis E).coord i) x =
      tensorEval E ((kernelBasis E).coord i) y) : x = y := by
  have expand (z : M ⊗[ℂ] E.kernel) :
      (∑ i, tensorEval E ((kernelBasis E).coord i) z ⊗ₜ[ℂ] kernelBasis E i) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
    | tmul m a =>
      simp only [tensorEval_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
      congr 1
      exact (kernelBasis E).sum_repr a
  rw [← expand x, ← expand y]
  exact Finset.sum_congr rfl (fun i _ => by rw [h i])

private theorem tensorEval_natural {E' : SmallExtension} (q : E.kernel →ₗ[ℂ] E'.kernel)
    (ℓ : E'.kernel →ₗ[ℂ] ℂ) (z : M ⊗[ℂ] E.kernel) :
    tensorEval E' ℓ (q.lTensor M z) = tensorEval E (ℓ.comp q) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x a => rfl

private def tensorFromFunctional (F : (E.kernel →ₗ[ℂ] ℂ) →ₗ[ℂ] M) :
    M ⊗[ℂ] E.kernel :=
  ∑ i, F ((kernelBasis E).coord i) ⊗ₜ[ℂ] kernelBasis E i

private theorem tensorEval_fromFunctional (F : (E.kernel →ₗ[ℂ] ℂ) →ₗ[ℂ] M)
    (ℓ : E.kernel →ₗ[ℂ] ℂ) : tensorEval E ℓ (tensorFromFunctional E F) = F ℓ := by
  simp only [tensorFromFunctional, map_sum, tensorEval_tmul, ← map_smul]
  rw [← map_sum]
  congr 1
  ext a
  conv_rhs => rw [← (kernelBasis E).sum_repr a]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Module.Basis.coord_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem tensorCoordinate_ext {R : Type} [CommRing R] [Algebra ℂ R]
    (x y : E.kernel ⊗[ℂ] R)
    (h : ∀ i, tensorCoordinate E ((kernelBasis E).coord i) x =
      tensorCoordinate E ((kernelBasis E).coord i) y) : x = y := by
  apply (TensorProduct.comm ℂ E.kernel R).injective
  apply tensorEval_ext E
  have H (ℓ : E.kernel →ₗ[ℂ] ℂ) (z : E.kernel ⊗[ℂ] R) :
      tensorEval E ℓ (TensorProduct.comm ℂ E.kernel R z) = tensorCoordinate E ℓ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x => rfl
  intro i
  simpa only [H] using h i

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {W : X.Opens}

private theorem kernelTangent_separates (a b : SmallAut (f := f) (W := W) E)
    (h : ∀ i, kernelTangent E a ((kernelBasis E).coord i) =
      kernelTangent E b ((kernelBasis E).coord i)) : a = b := by
  apply Subtype.ext
  apply thickAut_ext
  intro V hV x
  have H : autDelta E a.val V hV = autDelta E b.val V hV := by
    apply baseLinear_ext (autDelta_base E a.val V hV) (autDelta_base E b.val V hV)
    intro r
    have G : kernelDelta E a V hV r = kernelDelta E b V hV r := by
      apply tensorCoordinate_ext E
      intro i
      exact congrArg (fun z : Tangent f W => z.val ⟨V, hV⟩ r) (h i)
    exact (kernelDelta_apply E a V hV r).symm.trans (by rw [G, kernelDelta_apply]; rfl)
  have hh := LinearMap.congr_fun H x
  change a.val.on V hV x - x = b.val.on V hV x - x at hh
  linear_combination hh

private theorem tensorCoordinate_add_fn {R : Type} [CommRing R] [Algebra ℂ R]
    (ℓ k : E.kernel →ₗ[ℂ] ℂ) (z : E.kernel ⊗[ℂ] R) :
    tensorCoordinate E (ℓ + k) z = tensorCoordinate E ℓ z + tensorCoordinate E k z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a x => simp [tensorCoordinate_tmul, add_smul]

private theorem tensorCoordinate_smul_fn {R : Type} [CommRing R] [Algebra ℂ R]
    (c : ℂ) (ℓ : E.kernel →ₗ[ℂ] ℂ) (z : E.kernel ⊗[ℂ] R) :
    tensorCoordinate E (c • ℓ) z = c • tensorCoordinate E ℓ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul a x => simp [tensorCoordinate_tmul, smul_smul]

private theorem kernelTangent_add_fn (a : SmallAut (f := f) (W := W) E)
    (ℓ k : E.kernel →ₗ[ℂ] ℂ) :
    kernelTangent E a (ℓ + k) = kernelTangent E a ℓ + kernelTangent E a k := by
  apply Subtype.ext
  funext V
  apply Derivation.ext
  intro x
  exact tensorCoordinate_add_fn E ℓ k (kernelDelta E a V.val V.property x)

private theorem kernelTangent_smul_fn (a : SmallAut (f := f) (W := W) E)
    (c : ℂ) (ℓ : E.kernel →ₗ[ℂ] ℂ) :
    kernelTangent E a (c • ℓ) = c • kernelTangent E a ℓ := by
  apply Subtype.ext
  funext V
  apply Derivation.ext
  intro x
  exact tensorCoordinate_smul_fn E c ℓ (kernelDelta E a V.val V.property x)

end Represent

end
noncomputable section

section Realize

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {W : X.Opens} (E : SmallExtension)

private abbrev KernelIndex := Fin (Module.finrank ℂ E.kernel)

private def realizeDelta (d : KernelIndex E → Tangent f W) (V : X.Opens) (hV : V ≤ W) :
    SectionRing f V →ₗ[ℂ] E.kernel ⊗[ℂ] SectionRing f V :=
  ∑ i, (TensorProduct.mk ℂ _ _ (kernelBasis E i)).comp ((d i).val ⟨V, hV⟩).toLinearMap

private theorem realizeDelta_apply (d : KernelIndex E → Tangent f W) (V : X.Opens) (hV : V ≤ W)
    (x : SectionRing f V) :
    realizeDelta E d V hV x = ∑ i, kernelBasis E i ⊗ₜ[ℂ] (d i).val ⟨V, hV⟩ x := by
  simp [realizeDelta]

private def realizeL (d : KernelIndex E → Tangent f W) (V : X.Opens) (hV : V ≤ W) :
    Module.End ℂ (ThickeningSections f E.source V) :=
  tensorDeriv ((inKerTensor E).comp (realizeDelta E d V hV))

private theorem realizeL_image (d : KernelIndex E → Tangent f W) (V : X.Opens) (hV : V ≤ W)
    (x : ThickeningSections f E.source V) :
    realizeL E d V hV x ∈ thickIdeal (extIdeal E) (SectionRing f V) := by
  induction x using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (thickIdeal (extIdeal E) (SectionRing f V)).zero_mem
  | add x y hx hy => simpa only [map_add] using (thickIdeal (extIdeal E) (SectionRing f V)).add_mem hx hy
  | tmul a x =>
    apply (extIdeal_mem E _).mpr
    rw [realizeL, tensorDeriv_tmul, LinearMap.comp_apply, map_mul,
      (inKerTensor_range E _).mp (LinearMap.mem_range_self _ _), mul_zero]

private theorem realizeL_der (d : KernelIndex E → Tangent f W) (V : X.Opens) (hV : V ≤ W)
    (x y : ThickeningSections f E.source V) :
    realizeL E d V hV (x * y) = x * realizeL E d V hV y + realizeL E d V hV x * y := by
  apply tensorDeriv_leibniz
  intro a b
  simp only [LinearMap.comp_apply, realizeDelta_apply, inKerTensor, Derivation.leibniz,
    smul_eq_mul, TensorProduct.tmul_add, map_sum, map_add, LinearMap.rTensor_tmul, Submodule.subtype_apply,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]
  simp only [mul_comm b]

private theorem realizeL_sq (d : KernelIndex E → Tangent f W) (V : X.Opens) (hV : V ≤ W) :
    realizeL E d V hV ^ 2 = 0 := by
  apply LinearMap.ext
  intro x
  have h := baseLinear_raises (tensorDeriv_baseLinear _) (realizeL_image E d V hV)
    (ext_tensor_le E (realizeL_image E d V hV x))
  rw [small_mul_ideal] at h
  simpa [thickIdeal, pow_two, Module.End.mul_apply, realizeL] using h

private def realizeEquiv (d : KernelIndex E → Tangent f W) (V : X.Opens) (hV : V ≤ W) :
    ThickeningSections f E.source V ≃ₐ[ℂ] ThickeningSections f E.source V := by
  let T := ThickeningSections f E.source V
  let D := realizeL E d V hV
  have sq (x : T) : D (D x) = 0 := LinearMap.congr_fun (realizeL_sq E d V hV) x
  let e : T ≃ₗ[ℂ] T := {
    toLinearMap := 1 + D
    invFun := fun x => x - D x
    left_inv := fun x => by
      change x + D x - D (x + D x) = x
      rw [map_add, sq, add_zero, add_sub_cancel_right]
    right_inv := fun x => by
      change x - D x + D (x - D x) = x
      rw [map_sub, sq, sub_zero, sub_add_cancel] }
  refine AlgEquiv.ofLinearEquiv e ?_ ?_
  · change 1 + D 1 = 1
    rw [show (1 : T) = (1 : E.source.carrier) ⊗ₜ[ℂ] (1 : SectionRing f V) from
      Algebra.TensorProduct.one_def]
    simp [D, realizeL, tensorDeriv_tmul, realizeDelta_apply]
  · intro x y
    change x * y + D (x * y) = (x + D x) * (y + D y)
    have h : D x * D y = 0 :=
      small_mul_tensor E (ext_tensor_le E (realizeL_image E d V hV x)) (realizeL_image E d V hV y)
    rw [realizeL_der E d V hV x y]
    linear_combination -h

private theorem realizeEquiv_apply (d : KernelIndex E → Tangent f W) (V : X.Opens) (hV : V ≤ W)
    (x : ThickeningSections f E.source V) :
    realizeEquiv E d V hV x = x + realizeL E d V hV x := rfl

private theorem realizeL_res (d : KernelIndex E → Tangent f W) (V Z : X.Opens)
    (hZV : Z ≤ V) (hV : V ≤ W) (x : ThickeningSections f E.source V) :
    let Q := Algebra.TensorProduct.map (AlgHom.id ℂ E.source.carrier) (sectionRestrict f hZV)
    Q (realizeL E d V hV x) = realizeL E d Z (hZV.trans hV) (Q x) := by
  let Q := Algebra.TensorProduct.map (AlgHom.id ℂ E.source.carrier) (sectionRestrict f hZV)
  have H : (realizeL E d Z (hZV.trans hV)).comp Q.toLinearMap =
      Q.toLinearMap.comp (realizeL E d V hV) := by
    apply tensorDeriv_rel _ _ _ _ (tensorDeriv_baseLinear _)
    intro a
    change Q (inKerTensor E (realizeDelta E d V hV a)) =
      realizeL E d Z (hZV.trans hV) (1 ⊗ₜ[ℂ] sectionRestrict f hZV a)
    rw [realizeL, tensorDeriv_right, LinearMap.comp_apply]
    simp only [realizeDelta_apply, map_sum, LinearMap.rTensor_tmul, Submodule.subtype_apply,
      Q, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [(d i).property ⟨V, hV⟩ ⟨Z, hZV.trans hV⟩ hZV a]
  exact (LinearMap.congr_fun H x).symm

private def realizeAut (d : KernelIndex E → Tangent f W) : ThickeningAut f E.source W where
  on := realizeEquiv E d
  fixesBase V hV a := by
    rw [realizeEquiv_apply, realizeL, tensorDeriv_tmul, LinearMap.comp_apply, realizeDelta_apply]
    simp
  fixesFiber V hV x := by
    rw [realizeEquiv_apply, map_add,
      (residue_mem _).mp (ext_tensor_le E (realizeL_image E d V hV x)), add_zero]
  compatible V Z hZV hV x := by
    rw [realizeEquiv_apply, realizeEquiv_apply, map_add, realizeL_res E d V Z hZV hV x]

private def realizeSmall (d : KernelIndex E → Tangent f W) : SmallAut (f := f) (W := W) E :=
  ⟨realizeAut E d, by
    apply thickAutChange_unique
    intro V hV x
    change baseTensor E.projection.hom (SectionRing f V) (realizeEquiv E d V hV x) =
      baseTensor E.projection.hom (SectionRing f V) x
    rw [realizeEquiv_apply, map_add, (extIdeal_mem E _).mp (realizeL_image E d V hV x), add_zero]⟩

private theorem realizeSmall_coord (d : KernelIndex E → Tangent f W) (i : KernelIndex E) :
    kernelTangent E (realizeSmall E d) ((kernelBasis E).coord i) = d i := by
  apply Subtype.ext
  funext V
  apply Derivation.ext
  intro x
  have H : kernelDelta E (realizeSmall E d) V.val V.property x =
      realizeDelta E d V.val V.property x := by
    apply inKerTensor_injective E
    rw [kernelDelta_apply E (realizeSmall E d) V.val V.property x]
    change realizeEquiv E d V.val V.property (1 ⊗ₜ[ℂ] x) - (1 ⊗ₜ[ℂ] x) = _
    have hh : realizeL E d V.val V.property (1 ⊗ₜ[ℂ] x) =
        inKerTensor E (realizeDelta E d V.val V.property x) := tensorDeriv_right _ _
    rw [realizeEquiv_apply E d V.val V.property, hh]
    abel
  change tensorCoordinate E ((kernelBasis E).coord i)
    (kernelDelta E (realizeSmall E d) V.val V.property x) = (d i).val V x
  rw [H, realizeDelta_apply E d V.val V.property x, map_sum]
  simp [tensorCoordinate_tmul, Module.Basis.coord_apply, Finsupp.single_apply, ite_smul]

end Realize

end
noncomputable section

section Obstruction

variable {X : Scheme.{0}} {f : X ⟶ ComplexPoint} {U : AffineCover X} (E : SmallExtension)
variable {g g' : TransitionCocycle f U E.target}

private def defectClosed (h : Lift E g) (ℓ : E.kernel →ₗ[ℂ] ℂ) : CechCocycles f U :=
  ⟨defectCochain E h ℓ, defectCochain_closed E h ℓ⟩

private def defectClosedLinear (h : Lift E g) : (E.kernel →ₗ[ℂ] ℂ) →ₗ[ℂ] CechCocycles f U where
  toFun := defectClosed E h
  map_add' ℓ k := by
    apply Subtype.ext
    funext i j k'
    exact kernelTangent_add_fn E _ ℓ k
  map_smul' c ℓ := by
    apply Subtype.ext
    funext i j k
    exact kernelTangent_smul_fn E _ c ℓ

set_option maxHeartbeats 2500000 in
private abbrev cohomologyProjection : CechCocycles f U →ₗ[ℂ] tangentH2 f U :=
  @Submodule.mkQ ℂ (CechCocycles f U) inferInstance inferInstance inferInstance (cechCoboundaries f U)

set_option maxHeartbeats 1000000 in
private def defectClass (h : Lift E g) : (E.kernel →ₗ[ℂ] ℂ) →ₗ[ℂ] tangentH2 f U where
  toFun ℓ := cohomologyProjection (f := f) (U := U) (defectClosed E h ℓ)
  map_add' ℓ k := by
    let q := cohomologyProjection (f := f) (U := U)
    have e := (defectClosedLinear E h).map_add ℓ k
    change defectClosed E h (ℓ + k) = defectClosed E h ℓ + defectClosed E h k at e
    change q (defectClosed E h (ℓ + k)) = q (defectClosed E h ℓ) + q (defectClosed E h k)
    exact (congrArg q e).trans (q.map_add _ _)
  map_smul' c ℓ := by
    let q := cohomologyProjection (f := f) (U := U)
    have e := (defectClosedLinear E h).map_smul c ℓ
    change defectClosed E h (c • ℓ) = c • defectClosed E h ℓ at e
    change q (defectClosed E h (c • ℓ)) = c • q (defectClosed E h ℓ)
    exact (congrArg q e).trans (q.map_smul _ _)

private theorem defectClass_zero (h : Lift E g) (ℓ : E.kernel →ₗ[ℂ] ℂ) :
    defectClass E h ℓ = 0 ↔ ∃ a : CechOne f U, cechDOne f U a = defectCochain E h ℓ :=
  @Submodule.Quotient.mk_eq_zero ℂ (CechCocycles f U) (defectClosed E h ℓ)
    inferInstance inferInstance inferInstance (cechCoboundaries f U)

private theorem defectClass_independent (h k : Lift E g) : defectClass E h = defectClass E k := by
  apply LinearMap.ext
  intro ℓ
  have H := defectCochain_adjust E h (differenceLift E h k) ℓ
  rw [adjust_difference] at H
  have hz : defectClosed E k ℓ - defectClosed E h ℓ ∈ cechCoboundaries f U := by
    refine ⟨smallCochainCoord E (differenceLift E h k) ℓ, ?_⟩
    change cechDOne f U _ = defectCochain E k ℓ - defectCochain E h ℓ
    rw [H]
    abel
  exact ((@Submodule.Quotient.eq ℂ (CechCocycles f U)
    inferInstance inferInstance inferInstance (cechCoboundaries f U)
    (defectClosed E k ℓ) (defectClosed E h ℓ)).mpr hz).symm

private def chosenLift (g : TransitionCocycle f U E.target) : Lift E g :=
  Classical.choice (lift_exists E g)

set_option maxHeartbeats 1500000 in
private def obstruction (E : SmallExtension) : DefLT f U E.target → tangentH2 f U ⊗[ℂ] E.kernel :=
  Quot.lift (fun g => tensorFromFunctional E (defectClass E (chosenLift E g))) (by
    intro g g' h
    obtain ⟨c, hc⟩ := h
    obtain ⟨s, hs⟩ := gaugeLift_exists E c
    let k := gaugeLift E (chosenLift E g) c hc s hs
    have ek := defectClass_independent E (chosenLift E g') k
    rw [ek]
    apply congrArg (tensorFromFunctional E)
    apply LinearMap.ext
    intro ℓ
    change (cohomologyProjection (f := f) (U := U)) (defectClosed E (chosenLift E g) ℓ) =
      (cohomologyProjection (f := f) (U := U)) (defectClosed E k ℓ)
    apply congrArg (cohomologyProjection (f := f) (U := U))
    apply Subtype.ext
    funext i j k'
    exact congrArg (fun z => kernelTangent E z ℓ)
      (gaugeLift_defect E (chosenLift E g) c hc s hs i j k' (by order) (by order) (by order)).symm)

set_option maxHeartbeats 1500000 in
private theorem obstruction_mk (h : Lift E g) :
    obstruction (f := f) (U := U) E (Quot.mk _ g) = tensorFromFunctional E (defectClass E h) :=
  congrArg (tensorFromFunctional E (M := tangentH2 f U))
    (defectClass_independent E (chosenLift E g) h)

set_option maxHeartbeats 1000000 in
private theorem obstruction_natural {E' : SmallExtension} (q : ExtensionMap E E')
    (a : DefLT f U E.target) (a' : DefLT f U E'.target)
    (ha : BaseChangesTo f U q.lower a a') :
    q.onKernel.lTensor (tangentH2 f U) (obstruction E a) = obstruction E' a' := by
  rw [baseChangesTo_iff] at ha
  subst a'
  induction a using Quot.inductionOn with
  | _ g =>
    let h := chosenLift E g
    change q.onKernel.lTensor (tangentH2 f U) (obstruction E (Quot.mk _ g)) =
      obstruction E' (Quot.mk _ (transitionChange q.lower g))
    rw [obstruction_mk E h, obstruction_mk E' (liftChange E q h)]
    apply tensorEval_ext E'
    intro b
    rw [tensorEval_natural, tensorEval_fromFunctional, tensorEval_fromFunctional]
    let ℓ := (kernelBasis E').coord b
    change (cohomologyProjection (f := f) (U := U)) (defectClosed E h (ℓ.comp q.onKernel)) =
      (cohomologyProjection (f := f) (U := U)) (defectClosed E' (liftChange E q h) ℓ)
    apply congrArg (cohomologyProjection (f := f) (U := U))
    apply Subtype.ext
    funext i j k
    change kernelTangent E (defect E h i j k (by order) (by order) (by order)) (ℓ.comp q.onKernel) =
      kernelTangent E' (defect E' (liftChange E q h) i j k (by order) (by order) (by order)) ℓ
    rw [defect_change, kernelTangent_change]

set_option maxHeartbeats 1000000 in
private theorem obstruction_vanishes (a : DefLT f U E.target) :
    obstruction E a = 0 ↔ ∃ b : DefLT f U E.source, BaseChangesTo f U E.projection b a := by
  constructor
  · induction a using Quot.inductionOn with
    | _ g =>
      intro ha
      let h := chosenLift E g
      rw [obstruction_mk E h] at ha
      have hc (i : KernelIndex E) : ∃ z : CechOne f U,
          cechDOne f U z = defectCochain E h ((kernelBasis E).coord i) := by
        apply (defectClass_zero E h _).mp
        have hz := congrArg (tensorEval E ((kernelBasis E).coord i)) ha
        simpa only [tensorEval_fromFunctional, map_zero] using hz
      choose z hz using hc
      let a : SmallCochain (f := f) (U := U) E :=
        fun i j => realizeSmall E (fun b => -(z b i j))
      let k := adjustLift E h a
      have hk (b : KernelIndex E) : defectCochain E k ((kernelBasis E).coord b) = 0 := by
        rw [defectCochain_adjust]
        have he : smallCochainCoord E a ((kernelBasis E).coord b) = -z b := by
          funext i j
          exact realizeSmall_coord E _ b
        rw [he, map_neg, hz, add_neg_cancel]
      let t : TransitionCocycle f U E.source := {
        transition := k.val
        cocycle := fun i j l V hi hj hl x => by
          let W := U.opens i ⊓ U.opens j ⊓ U.opens l
          have hw : V ≤ W := le_inf (le_inf hi hj) hl
          have H : defect E k i j l (V := W) (by dsimp [W]; order) (by dsimp [W]; order)
              (by dsimp [W]; order) = 1 := by
            apply kernelTangent_separates E
            intro b
            rw [kernelTangent_one]
            exact congrFun (congrFun (congrFun (hk b) i) j) l
          have e := congrArg (fun v : SmallAut (f := f) (W := W) E => v.val.on V hw) H
          have p := congrArg (fun u : ThickeningSections f E.source V ≃ₐ[ℂ] _ =>
            u ((k.val i l).on V (le_inf hi hl) x)) e
          change (k.val i j).on V (le_inf hi hj) ((k.val j l).on V (le_inf hj hl)
            (((k.val i l).on V (le_inf hi hl)).symm ((k.val i l).on V (le_inf hi hl) x))) =
              (k.val i l).on V (le_inf hi hl) x at p
          simpa only [AlgEquiv.symm_apply_apply] using p }
      refine ⟨Quot.mk _ t, ?_⟩
      refine ⟨t, g, rfl, rfl, ?_⟩
      intro i j V hV x
      have H := thickAutChange_intertwine E.projection (t.transition i j) V hV x
      change _ = (thickAutChangeHom E.projection (k.val i j)).on V hV _ at H
      rwa [k.property] at H
  · rintro ⟨b, hb⟩
    rw [baseChangesTo_iff] at hb
    subst a
    induction b using Quot.inductionOn with
    | _ t =>
      let h : Lift E (transitionChange E.projection t) := ⟨t.transition, fun _ _ => rfl⟩
      change obstruction E (Quot.mk _ (transitionChange E.projection t)) = 0
      rw [obstruction_mk E h]
      apply tensorEval_ext E
      intro b
      rw [tensorEval_fromFunctional, map_zero]
      apply (defectClass_zero E h _).mpr
      refine ⟨0, ?_⟩
      rw [map_zero]
      funext i j k
      have H : ∀ (V : X.Opens) (hi : V ≤ U.opens i) (hj : V ≤ U.opens j) (hk : V ≤ U.opens k),
          defect E h i j k hi hj hk = 1 := by
        intro V hi hj hk
        apply Subtype.ext
        change thickAutRestrict (le_inf hi hj) (t.transition i j) *
          thickAutRestrict (le_inf hj hk) (t.transition j k) *
          (thickAutRestrict (le_inf hi hk) (t.transition i k))⁻¹ = 1
        rw [transition_eq t i j k hi hj hk, mul_inv_cancel]
      exact (kernelTangent_one E _).symm.trans (congrArg (fun d => kernelTangent E d _) (H _ (by order) (by order) (by order))).symm

end Obstruction

end
end OMA.Mo335798

open CategoryTheory AlgebraicGeometry OMA.S_mo_335798

theorem OMA.solution : type_of% @OMA.S_mo_335798.main := by
  intro X f _ _ _ U
  classical
  exact ⟨OMA.Mo335798.obstruction, OMA.Mo335798.obstruction_vanishes,
    fun E _ => OMA.Mo335798.obstruction_natural E⟩
