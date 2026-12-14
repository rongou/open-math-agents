import OMAStatements.S_mo_295356

/-
Crux. For every n : ℕ, let Polynomials n act on Weyl n by
f • T = multiplyPolynomial n f * T. Then the family of derivative
monomials indexed by a : Fin n →₀ ℕ is a basis over Polynomials n.
Precisely, for every n : ℕ and T : Weyl n there exists a unique
finitely supported family c : (Fin n →₀ ℕ) →₀ Polynomials n such that
T = ∑ a ∈ c.support, multiplyPolynomial n (c a) * ∂^a,
where ∂^a is the composition of a i copies of ∂ᵢ for every i : Fin n.
On the monomial of degree b divided by its multi-index factorial,
∂^a shifts b to b - a if a ≤ b and gives zero otherwise.
-/

open scoped TensorProduct BigOperators
open OMA.S_mo_295356
open TensorProduct.AlgebraTensorModule (cancelBaseChange)
open Module

namespace OMA

private abbrev Index (n : ℕ) := Fin n →₀ ℕ

private noncomputable def factorialProduct {n : ℕ} (a : Index n) : ℂ :=
  ∏ i : Fin n, (Nat.factorial (a i) : ℂ)

private theorem factorialProduct_ne_zero {n : ℕ} (a : Index n) :
    factorialProduct a ≠ 0 := by
  unfold factorialProduct
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private noncomputable def dividedMonomials (n : ℕ) : Basis (Index n) ℂ (Polynomials n) :=
  (MvPolynomial.basisMonomials (Fin n) ℂ).unitsSMul
    (fun a => (Units.mk0 (factorialProduct a) (factorialProduct_ne_zero a))⁻¹)

private theorem dividedMonomials_apply {n : ℕ} (a : Index n) :
    dividedMonomials n a = MvPolynomial.monomial a (factorialProduct a)⁻¹ := by
  rw [dividedMonomials, Basis.unitsSMul_apply, MvPolynomial.coe_basisMonomials]
  change (factorialProduct a)⁻¹ • MvPolynomial.monomial a 1 = _
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private theorem dividedMonomials_zero {n : ℕ} : dividedMonomials n 0 = 1 := by
  simp [dividedMonomials_apply, factorialProduct, MvPolynomial.monomial_zero']

private theorem factorialProduct_sub {n : ℕ} (a : Index n) (i : Fin n)
    (h : 1 ≤ a i) :
    factorialProduct a = (a i : ℂ) * factorialProduct (a - Finsupp.single i 1) := by
  classical
  let f : Fin n → ℂ := fun j => Nat.factorial (a j)
  let g : Fin n → ℂ := fun j => Nat.factorial (((a - Finsupp.single i 1) : Index n) j)
  have hfg : ∏ j ∈ Finset.univ.erase i, f j = ∏ j ∈ Finset.univ.erase i, g j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [f, g, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  have hfi : f i = (a i : ℂ) * g i := by
    dsimp [f, g]
    rw [Finsupp.single_eq_same]
    have ha : a i = (a i - 1) + 1 := by omega
    exact_mod_cast (show Nat.factorial (a i) = a i * Nat.factorial (a i - 1) by
      conv_lhs => rw [ha, Nat.factorial_succ]
      rw [← ha])
  change (∏ j, f j) = (a i : ℂ) * ∏ j, g j
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ g (Finset.mem_univ i), hfg, hfi, mul_assoc]

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 110000 in
private theorem pderiv_dividedMonomials {n : ℕ} (i : Fin n) (a : Index n) :
    MvPolynomial.pderiv (R := ℂ) i (dividedMonomials n a) =
      if Finsupp.single i 1 ≤ a then dividedMonomials n (a - Finsupp.single i 1) else 0 := by
  classical
  have hs : Finsupp.single i 1 ≤ a ↔ 1 ≤ a i := Finsupp.single_le_iff
  by_cases h : 1 ≤ a i
  · rw [if_pos (hs.mpr h), dividedMonomials_apply, MvPolynomial.pderiv_monomial,
      dividedMonomials_apply]
    congr 1
    rw [factorialProduct_sub a i h, mul_inv_rev, mul_assoc, inv_mul_cancel₀, mul_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  · have ha : a i = 0 := by omega
    simp [if_neg (hs.not.mpr h), dividedMonomials_apply, ha]

private noncomputable def derivativeMonomial {n : ℕ} (a : Index n) : Module.End ℂ (Polynomials n) :=
  (dividedMonomials n).constr ℂ (fun b => if a ≤ b then dividedMonomials n (b - a) else 0)

private theorem derivativeMonomial_apply {n : ℕ} (a b : Index n) :
    derivativeMonomial a (dividedMonomials n b) =
      if a ≤ b then dividedMonomials n (b - a) else 0 :=
  Basis.constr_basis _ _ _ _

private theorem derivativeMonomial_zero {n : ℕ} :
    derivativeMonomial (0 : Index n) = 1 := by
  apply (dividedMonomials n).ext
  intro b
  rw [derivativeMonomial_apply]
  simp

private theorem pderiv_mul_derivativeMonomial {n : ℕ} (i : Fin n) (a : Index n) :
    (MvPolynomial.pderiv i).toLinearMap * derivativeMonomial a =
      derivativeMonomial (a + Finsupp.single i 1) := by
  apply (dividedMonomials n).ext
  intro b
  change MvPolynomial.pderiv i (derivativeMonomial a (dividedMonomials n b)) =
    derivativeMonomial (a + Finsupp.single i 1) (dividedMonomials n b)
  rw [derivativeMonomial_apply, derivativeMonomial_apply]
  by_cases hab : a ≤ b
  · rw [if_pos hab, pderiv_dividedMonomials]
    simp only [le_tsub_iff_right hab, add_comm (Finsupp.single i 1) a, tsub_tsub]
  · rw [if_neg hab, map_zero, if_neg]
    exact fun h => hab (le_trans le_self_add h)

private def order {n : ℕ} (a : Index n) : ℕ := ∑ i : Fin n, a i

private theorem order_lt_of_lt {n : ℕ} {a b : Index n} (h : a < b) : order a < order b := by
  apply Finset.sum_lt_sum (fun j _ => h.le j)
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h'
    exact h.ne (Finsupp.ext h')
  exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h.le i) hi⟩

private theorem derivativeMonomial_mem_weyl {n : ℕ} (a : Index n) :
    derivativeMonomial a ∈ weylSubalgebra n := by
  classical
  induction a using (measure (@order n)).wf.induction with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      rw [derivativeMonomial_zero]
      exact (weylSubalgebra n).one_mem
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (Finsupp.ext h)
    have hle : Finsupp.single i 1 ≤ a :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hlt : a - Finsupp.single i 1 < a := by
      refine lt_of_le_of_ne tsub_le_self ?_
      intro he
      have hv := congrArg (fun m : Index n => m i) he
      simp [Finsupp.tsub_apply] at hv
      omega
    have he := pderiv_mul_derivativeMonomial i (a - Finsupp.single i 1)
    rw [tsub_add_cancel_of_le hle] at he
    rw [← he]
    exact (weylSubalgebra n).mul_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
      (ih _ (order_lt_of_lt hlt))

private noncomputable instance (n : ℕ) : Module (Polynomials n) (Weyl n) :=
  Module.compHom _ (multiplyPolynomial n).toRingHom

private instance (n : ℕ) : IsScalarTower ℂ (Polynomials n) (Weyl n) :=
  multiplicationScalarTower (multiplyPolynomial n)

private noncomputable def derivOp {n : ℕ} (i : Fin n) : Weyl n :=
  ⟨(MvPolynomial.pderiv i).toLinearMap, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩

private noncomputable def diffOp {n : ℕ} (a : Index n) : Weyl n :=
  ⟨derivativeMonomial a, derivativeMonomial_mem_weyl a⟩

private theorem diffOp_zero {n : ℕ} : diffOp (0 : Index n) = 1 :=
  Subtype.ext derivativeMonomial_zero

private theorem derivOp_mul_diffOp {n : ℕ} (i : Fin n) (a : Index n) :
    derivOp i * diffOp a = diffOp (a + Finsupp.single i 1) :=
  Subtype.ext (pderiv_mul_derivativeMonomial i a)

private theorem derivOp_mul_smul {n : ℕ} (i : Fin n) (f : Polynomials n) (z : Weyl n) :
    derivOp i * (f • z) = MvPolynomial.pderiv i f • z + f • (derivOp i * z) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro g
  exact MvPolynomial.pderiv_mul

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 110000 in
private theorem diffOp_spans (n : ℕ) :
    Submodule.span (Polynomials n) (Set.range (@diffOp n)) = ⊤ := by
  let S := Submodule.span (Polynomials n) (Set.range (@diffOp n))
  have hdiff (a : Index n) : diffOp a ∈ S := Submodule.subset_span ⟨a, rfl⟩
  have hderiv (i : Fin n) (z : Weyl n) (hz : z ∈ S) : derivOp i * z ∈ S := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [derivOp_mul_diffOp]
      exact hdiff _
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using S.add_mem hx hy
    | smul f z hz ih =>
      rw [derivOp_mul_smul]
      exact S.add_mem (S.smul_mem _ hz) (S.smul_mem _ ih)
  have preserves (w : Weyl n) : ∀ z ∈ S, w * z ∈ S := by
    obtain ⟨w, hw⟩ := w
    refine Algebra.adjoin_induction
      (p := fun x hx => ∀ z ∈ S, (⟨x, hx⟩ : Weyl n) * z ∈ S) ?_ ?_ ?_ ?_ hw
    · rintro x (⟨f, rfl⟩ | ⟨i, rfl⟩) z hz
      · exact S.smul_mem f hz
      · exact hderiv i z hz
    · intro c z hz
      change (algebraMap ℂ (Weyl n) c) * z ∈ S
      have h := S.smul_mem (algebraMap ℂ (Polynomials n) c) hz
      change multiplyPolynomial n (algebraMap ℂ (Polynomials n) c) * z ∈ S at h
      rw [(multiplyPolynomial n).commutes] at h
      exact h
    · intro x y hx hy ihx ihy z hz
      change ((⟨x, hx⟩ : Weyl n) + ⟨y, hy⟩) * z ∈ S
      rw [add_mul]
      exact S.add_mem (ihx z hz) (ihy z hz)
    · intro x y hx hy ihx ihy z hz
      change ((⟨x, hx⟩ : Weyl n) * ⟨y, hy⟩) * z ∈ S
      rw [mul_assoc]
      exact ihx _ (ihy z hz)
  have hone : (1 : Weyl n) ∈ S := diffOp_zero (n := n) ▸ hdiff 0
  exact top_unique fun x _ => by simpa using preserves x 1 hone

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 110000 in
private theorem diffOp_independent (n : ℕ) : LinearIndependent (Polynomials n) (@diffOp n) := by
  classical
  let comb := Finsupp.linearCombination (Polynomials n) (@diffOp n)
  change Function.Injective comb
  have hzero (l : Index n →₀ Polynomials n) (hl : comb l = 0) : l = 0 := by
    change Finsupp.linearCombination (Polynomials n) (@diffOp n) l = 0 at hl
    by_contra hne
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image l.support order
      (Finsupp.support_nonempty_iff.mpr hne)
    let eval : Weyl n →ₗ[ℂ] Polynomials n :=
      (LinearMap.applyₗ (dividedMonomials n a)).comp (weylSubalgebra n).val.toLinearMap
    have heval (b : Index n) (f : Polynomials n) :
        eval (f • diffOp b) = f * derivativeMonomial b (dividedMonomials n a) := rfl
    have hsum := congrArg eval hl
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero,
      Finset.sum_eq_single a] at hsum
    · apply (Finsupp.mem_support_iff.mp ha)
      simpa [heval, derivativeMonomial_apply, dividedMonomials_zero] using hsum
    · intro b hb hba
      have hnle : ¬ b ≤ a := fun hle =>
        (not_lt_of_ge (hmin b hb)) (order_lt_of_lt (lt_of_le_of_ne hle hba))
      simp [heval, derivativeMonomial_apply, hnle]
    · exact fun hn => (hn ha).elim
  intro l m h
  apply sub_eq_zero.mp (hzero (l - m) ?_)
  rw [map_sub, h, sub_self]

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 110000 in
private noncomputable def weylBasis (n : ℕ) : Basis (Index n) (Polynomials n) (Weyl n) :=
  Basis.mk (diffOp_independent n) (diffOp_spans n).ge

open CategoryTheory CategoryTheory.Limits

universe u

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 110000 in
private theorem higherTor (V : Type u) [AddCommGroup V] [Module ℂ V]
    (b : Basis (Fin (Module.finrank ℂ V) →₀ ℕ)
      (Functions (Module.finrank ℂ V)) (Forward (Module.finrank ℂ V))) :
    positiveTorVanishes V := by
  let n := Module.finrank ℂ V
  let R := ULift.{u} (Functions n)
  letI : AddCommGroup (Forward n) :=
    TensorProduct.addCommGroup (R := ℂ) (M := Weyl n) (N := Polynomials n)
  letI : Module R (Backward V) := ULift.module
  letI : Module R (Forward n) := ULift.module
  letI : AddCommGroup (ULift.{u} (Forward n)) := ULift.addCommGroup
  letI : Module R (ULift.{u} (Forward n)) := ULift.module'
  let b' : Basis (Fin n →₀ ℕ) R (Forward n) :=
    b.mapCoeffs ((ULift.ringEquiv : R ≃+* Functions n).symm) (fun _ _ => rfl)
  let b'' : Basis (Fin n →₀ ℕ) R (ULift.{u} (Forward n)) :=
    b'.map ULift.moduleEquiv.symm
  let X := ModuleCat.of R (Backward V)
  let Y := ModuleCat.of R (ULift.{u} (Forward n))
  haveI : Projective Y := ModuleCat.projective_of_free b''
  intro i
  exact isZero_Tor_succ_of_projective (ModuleCat R) X Y i

section
variable {A B W Y : Type} [CommSemiring A] [CommSemiring B] [Semiring W] [Semiring Y]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ W] [Algebra ℂ Y]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private theorem externalTower (g : B →ₐ[ℂ] Y) :
    letI : Module (A ⊗[ℂ] B) (A ⊗[ℂ] Y) :=
      Module.compHom _ (Algebra.TensorProduct.map (AlgHom.id ℂ A) g).toRingHom
    IsScalarTower A (A ⊗[ℂ] B) (A ⊗[ℂ] Y) := by
  letI : Module (A ⊗[ℂ] B) (A ⊗[ℂ] Y) :=
    Module.compHom _ (Algebra.TensorProduct.map (AlgHom.id ℂ A) g).toRingHom
  apply IsScalarTower.of_algebraMap_smul
  intro a t
  change Algebra.TensorProduct.map (AlgHom.id ℂ A) g (algebraMap A (A ⊗[ℂ] B) a) * t = a • t
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self_apply]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private noncomputable def externalReorder (f : A →ₐ[ℂ] W) :
    letI : Module A W := Module.compHom W f.toRingHom
    letI : IsScalarTower ℂ A W := multiplicationScalarTower f
    ((A ⊗[ℂ] Y) ⊗[A] W) ≃ₗ[A] (W ⊗[ℂ] Y) :=
  letI : Module A W := Module.compHom W f.toRingHom
  letI : IsScalarTower ℂ A W := multiplicationScalarTower f
  (TensorProduct.comm A _ _).trans (cancelBaseChange ℂ A A W Y)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private theorem externalReorder_tmul (f : A →ₐ[ℂ] W) (a : A) (y : Y) (w : W) :
    letI : Module A W := Module.compHom W f.toRingHom
    externalReorder f ((a ⊗ₜ[ℂ] y) ⊗ₜ[A] w) = (f a * w) ⊗ₜ[ℂ] y := rfl

section
variable [Module (A ⊗[ℂ] B) (A ⊗[ℂ] Y)]
  [IsScalarTower A (A ⊗[ℂ] B) (A ⊗[ℂ] Y)]
  [Module (A ⊗[ℂ] B) (W ⊗[ℂ] Y)]
  (f : A →ₐ[ℂ] W) (g : B →ₐ[ℂ] Y)
  (hleft : ∀ (r : A ⊗[ℂ] B) (z : A ⊗[ℂ] Y),
    r • z = Algebra.TensorProduct.map (AlgHom.id ℂ A) g r * z)
  (hright : ∀ (r : A ⊗[ℂ] B) (z : W ⊗[ℂ] Y), r • z = Algebra.TensorProduct.map f g r * z)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private noncomputable def externalBaseChange :
    letI : Module A W := Module.compHom W f.toRingHom
    ((A ⊗[ℂ] Y) ⊗[A] W) ≃ₗ[A ⊗[ℂ] B] (W ⊗[ℂ] Y) := by
  letI : Module A W := Module.compHom W f.toRingHom
  letI : IsScalarTower ℂ A W := multiplicationScalarTower f
  change ((A ⊗[ℂ] Y) ⊗[A] W) ≃ₗ[A ⊗[ℂ] B] (W ⊗[ℂ] Y)
  refine { __ := (externalReorder f).toAddEquiv, map_smul' := ?_ }
  intro r z
  change externalReorder f (r • z) = r • externalReorder f z
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r s hr hs => simp only [add_smul, map_add, hr, hs]
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z t hz ht => simp only [smul_add, map_add, hz, ht]
    | tmul r w =>
      rw [TensorProduct.smul_tmul']
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add r s hr hs => simp only [smul_add, TensorProduct.add_tmul, map_add, hr, hs]
      | tmul c d =>
        rw [hleft, hright]
        change externalReorder f
            ((Algebra.TensorProduct.map (AlgHom.id ℂ A) g (a ⊗ₜ[ℂ] b) *
               (c ⊗ₜ[ℂ] d)) ⊗ₜ[A] w) =
          Algebra.TensorProduct.map f g (a ⊗ₜ[ℂ] b) *
            externalReorder f ((c ⊗ₜ[ℂ] d) ⊗ₜ[A] w)
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, externalReorder_tmul, map_mul, mul_assoc]

end
end
set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private instance (n : ℕ) : IsScalarTower ℂ (Functions n) (Forward n) :=
  multiplicationScalarTower (R := Functions n) (A := Forward n) (forwardFunctions n)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private theorem backwardCore_smul (a b c : Polynomials n) (q : (Weyl n)ᵐᵒᵖ) :
    (a ⊗ₜ[ℂ] b : Functions n) • (c ⊗ₜ[ℂ] q : BackwardCore n) =
      (a * c) ⊗ₜ[ℂ] (multiplyPolynomialOpposite n b * q) := by
  change backwardFunctions n (a ⊗ₜ[ℂ] b) * (c ⊗ₜ[ℂ] q) = _
  simp [backwardFunctions, Algebra.TensorProduct.tmul_mul_tmul]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private noncomputable def forwardBaseEquiv (n : ℕ) :
    (Functions n ⊗[Polynomials n] Weyl n) ≃ₗ[Functions n] Forward n := by
  refine externalBaseChange (A := Polynomials n) (B := Polynomials n)
    (W := Weyl n) (Y := Polynomials n) (multiplyPolynomial n)
    (AlgHom.id ℂ (Polynomials n)) ?_ ?_
  · intro r z
    rw [Algebra.TensorProduct.map_id, AlgHom.id_apply, smul_eq_mul]
  · intro r z
    rfl

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private theorem forwardBaseEquiv_symm_tmul {n : ℕ} (w : Weyl n) (b : Polynomials n) :
    (forwardBaseEquiv n).symm (w ⊗ₜ[ℂ] b) =
      ((1 : Polynomials n) ⊗ₜ[ℂ] b) ⊗ₜ[Polynomials n] w := by
  apply (forwardBaseEquiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = externalReorder (A := Polynomials n) (W := Weyl n) (Y := Polynomials n)
    (multiplyPolynomial n) _
  rw [externalReorder_tmul, map_one, one_mul]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private instance (n : ℕ) : IsScalarTower (Polynomials n) (Functions n) (BackwardCore n) :=
  externalTower (A := Polynomials n) (B := Polynomials n) (Y := (Weyl n)ᵐᵒᵖ)
    (multiplyPolynomialOpposite n)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private noncomputable def productBaseEquiv (n : ℕ) :
    (BackwardCore n ⊗[Polynomials n] Weyl n) ≃ₗ[Functions n] ProductWeylCoordinates n :=
  externalBaseChange (A := Polynomials n) (B := Polynomials n)
    (W := Weyl n) (Y := (Weyl n)ᵐᵒᵖ) (multiplyPolynomial n) (multiplyPolynomialOpposite n)
    (fun _ _ => rfl) (fun _ _ => rfl)

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private theorem productBaseEquiv_tmul {n : ℕ} (a : Polynomials n) (r : (Weyl n)ᵐᵒᵖ)
    (w : Weyl n) :
    productBaseEquiv n ((a ⊗ₜ[ℂ] r) ⊗ₜ[Polynomials n] w) =
      (multiplyPolynomial n a * w) ⊗ₜ[ℂ] r :=
  externalReorder_tmul (A := Polynomials n) (W := Weyl n) (Y := (Weyl n)ᵐᵒᵖ)
    (multiplyPolynomial n) a r w

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private noncomputable def transferCoreEquiv (n : ℕ) :
    BackwardCore n ⊗[Functions n] Forward n ≃ₗ[Functions n] ProductWeylCoordinates n :=
  (TensorProduct.congr (LinearEquiv.refl (Functions n) (BackwardCore n))
    (forwardBaseEquiv n).symm).trans
    ((cancelBaseChange (Polynomials n) (Functions n) (Functions n) (BackwardCore n) (Weyl n)).trans
      (productBaseEquiv n))

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private theorem transferCoreEquiv_tmul {n : ℕ} (a b : Polynomials n) (q : (Weyl n)ᵐᵒᵖ)
    (w : Weyl n) :
    transferCoreEquiv n ((a ⊗ₜ[ℂ] q : BackwardCore n) ⊗ₜ[Functions n] (w ⊗ₜ[ℂ] b)) =
      (multiplyPolynomial n a * w) ⊗ₜ[ℂ] (multiplyPolynomialOpposite n b * q) := by
  rw [transferCoreEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, forwardBaseEquiv_symm_tmul, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, backwardCore_smul]
  rw [productBaseEquiv_tmul, one_mul]

section
variable (V : Type u) [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private noncomputable def transferEquiv :
    Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) ≃ₗ[
      Functions (Module.finrank ℂ V)] TwistedWeyl V :=
  let n := Module.finrank ℂ V
  (TensorProduct.AlgebraTensorModule.rightComm (Functions n) ℂ (Functions n)
    (BackwardCore n) (Determinant V) (Forward n)).trans
    (TensorProduct.AlgebraTensorModule.congr (transferCoreEquiv n)
      (LinearEquiv.refl ℂ (Determinant V)))


set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private theorem transferEquiv_tmul (a b : Polynomials (Module.finrank ℂ V))
    (r : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ) (w : Weyl (Module.finrank ℂ V))
    (d : Determinant V) :
    transferEquiv V (((a ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d) ⊗ₜ[Functions (Module.finrank ℂ V)] (w ⊗ₜ[ℂ] b)) =
      (((multiplyPolynomial _ a * w) ⊗ₜ[ℂ] (multiplyPolynomialOpposite _ b * r)) ⊗ₜ[ℂ] d) := by
  rw [transferEquiv, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.rightComm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, transferCoreEquiv_tmul]

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 35000 in
private theorem transferEquiv_action (q p : Weyl (Module.finrank ℂ V))
    (z : Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V)) :
    transferEquiv V (TensorProduct.map (backwardAction q) (forwardAction _ p) z) =
      productAction q p (transferEquiv V z) := by
  let n := Module.finrank ℂ V
  let L := (transferEquiv V).toLinearMap.comp (TensorProduct.map (backwardAction q) (forwardAction n p))
  let R := (productAction q p).comp (transferEquiv V).toLinearMap
  change L z = R z
  induction z using TensorProduct.induction_on with
  | zero => rw [L.map_zero, R.map_zero]
  | add z z' hz hz' => rw [L.map_add, R.map_add, hz, hz']
  | tmul m w =>
    induction m using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, L.map_zero, R.map_zero]
    | add m m' hm hm' => rw [TensorProduct.add_tmul, L.map_add, R.map_add, hm, hm']
    | tmul c d =>
      induction c using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, L.map_zero, R.map_zero]
      | add c c' hc hc' => rw [TensorProduct.add_tmul, TensorProduct.add_tmul, L.map_add, R.map_add, hc, hc']
      | tmul a r =>
        induction w using TensorProduct.induction_on with
        | zero => rw [TensorProduct.tmul_zero, L.map_zero, R.map_zero]
        | add w w' hw hw' => rw [TensorProduct.tmul_add, L.map_add, R.map_add, hw, hw']
        | tmul w b =>
          have hb : backwardAction q ((a ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d) =
              (a ⊗ₜ[ℂ] (r * MulOpposite.op q)) ⊗ₜ[ℂ] d := by
            change (((a ⊗ₜ[ℂ] r : BackwardCore n) * (1 ⊗ₜ[ℂ] MulOpposite.op q)) ⊗ₜ[ℂ] d) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          have hf : forwardAction n p (w ⊗ₜ[ℂ] b) = (w * p) ⊗ₜ[ℂ] b := by
            change (w ⊗ₜ[ℂ] b : Forward n) * (p ⊗ₜ[ℂ] 1) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          have hp (x : Weyl n) (y : (Weyl n)ᵐᵒᵖ) :
              productAction q p ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] d) =
                ((x * p) ⊗ₜ[ℂ] (y * MulOpposite.op q)) ⊗ₜ[ℂ] d := by
            change (((x ⊗ₜ[ℂ] y : ProductWeylCoordinates n) *
              (p ⊗ₜ[ℂ] MulOpposite.op q)) ⊗ₜ[ℂ] d) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul]
          dsimp only [L, R, LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [TensorProduct.map_tmul, hb, hf, transferEquiv_tmul, transferEquiv_tmul, hp]
          simp only [mul_assoc]

end

end OMA

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 35000 in
theorem OMA.solution : type_of% @OMA.S_mo_295356.main := by
  intro V _ _ _
  let n := Module.finrank ℂ V
  let b := ((OMA.weylBasis n).baseChange (Functions n)).map (OMA.forwardBaseEquiv n)
  exact ⟨OMA.higherTor V b, ⟨OMA.transferEquiv V, OMA.transferEquiv_action V⟩⟩
