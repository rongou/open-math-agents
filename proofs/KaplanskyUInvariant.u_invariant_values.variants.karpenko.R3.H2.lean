import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3
import Mathlib

/-!
The polynomial straightening and Clifford-frame obstruction below come from the
merged proof of positive even u-invariants, in
proofs/KaplanskyUInvariant.u_invariant_values.variants.even.lean, blob
f466b5fbae58d6f1fe2ac516f7994d008f522338. Algebraic independence of the pencil
parameters identifies the precise multivariate fraction field used in R3.H2.
-/

namespace KarpenkoPencil
section

namespace KaplanskyTrans
open Polynomial
open scoped TensorProduct

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]

/-- The coefficientwise embedding of an algebra polynomial ring into its
scalar extension by the rational function field. -/
noncomputable def polynomialImage : A[X] →ₐ[K] RatFunc K ⊗[K] A :=
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  f.comp e.toAlgHom

theorem polynomialImage_injective : Function.Injective (polynomialImage K A) := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f := Algebra.TensorProduct.map s (AlgHom.id K A)
  let e := (polyEquivTensor K A).trans (Algebra.TensorProduct.comm K A K[X])
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) s.toLinearMap (RatFunc.algebraMap_injective K)
  exact hf.comp e.injective

theorem polynomialImage_C (a : A) : polynomialImage K A (C a) = (1 : RatFunc K) ⊗ₜ[K] a := by
  simp [polynomialImage,Algebra.TensorProduct.includeLeft_apply]

theorem polynomialImage_map (p : K[X]) : polynomialImage K A (p.map (algebraMap K A)) =
    (algebraMap K[X] (RatFunc K) p) ⊗ₜ[K] (1:A) := by
  have h : polyEquivTensor K A (p.map (algebraMap K A)) = (1:A) ⊗ₜ[K] p := by
    apply (polyEquivTensor K A).symm.injective
    rw [AlgEquiv.symm_apply_apply,polyEquivTensor_symm_apply_tmul_eq_smul,one_smul]
  simp [polynomialImage, h]

theorem polynomialImage_X : polynomialImage K A X = RatFunc.X ⊗ₜ[K] (1:A) := by
  simpa using polynomialImage_map K A X

theorem polynomialImage_quadratic (a b : A) :
    polynomialImage K A (C a*X^2+C b) =
      ((1:RatFunc K) ⊗ₜ[K] a) * (RatFunc.X ⊗ₜ[K] (1:A))^2 + (1:RatFunc K) ⊗ₜ[K] b := by
  rw [map_add,map_mul,map_pow, polynomialImage_C, polynomialImage_C, polynomialImage_X]

/-- A finite list of rational scalar extensions admits one nonzero scalar polynomial
whose product with every member belongs to the polynomial algebra. -/
theorem polynomialImage_clear (xs : List (RatFunc K ⊗[K] A)) :
    ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q =
      algebraMap (RatFunc K) _ (algebraMap K[X] (RatFunc K) p) * x := by
  let s := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let j := polynomialImage K A
  have mult (p : K[X]) (u : A[X]) :
      j (p.map (algebraMap K A)*u) = s p • j u := by
    rw [map_mul, Algebra.smul_def]
    exact congrArg (· * j u) (polynomialImage_map K A p)
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : A[X]), p ≠ 0 ∧ j b = s p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1,0,one_ne_zero,by simp⟩
    | tmul r d =>
      refine ⟨r.denom,r.num.map (algebraMap K A) * C d,r.denom_ne_zero,?_⟩
      have den : s r.denom * r = s r.num := by
        have nz : s r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [mult, show j (C d) = _ from polynomialImage_C K A d, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,den]
    | add a b ha hb =>
      obtain ⟨p,u,hp,hu⟩ := ha
      obtain ⟨q,v,hq,hv⟩ := hb
      refine ⟨p*q, q.map (algebraMap K A)*u + p.map (algebraMap K A)*v,mul_ne_zero hp hq,?_⟩
      rw [map_add,mult,mult,hu,hv,smul_smul,smul_smul,mul_comm (s q),map_mul,smul_add]
  suffices ∃ p : K[X], p ≠ 0 ∧ ∀ x ∈ xs, ∃ q : A[X], j q = s p • x by
    obtain ⟨p,hp,h⟩ := this
    refine ⟨p,hp,?_⟩
    intro x hx
    obtain ⟨q,hq⟩ := h x hx
    refine ⟨q,?_⟩
    rw [show polynomialImage K A q = s p • x from hq,Algebra.smul_def]
    rfl
  induction xs with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,u,hp,hu⟩ := clear x
    obtain ⟨q,hq,htail⟩ := ih
    refine ⟨p*q, mul_ne_zero hp hq,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨q.map (algebraMap K A)*u,by rw [mult,hu,smul_smul,mul_comm (s q),map_mul]⟩
    · obtain ⟨v,hv⟩ := htail y hy
      exact ⟨p.map (algebraMap K A)*v,by rw [mult,hv,smul_smul,map_mul]⟩


/-- The same common denominator as a central nonzero element of the tensor algebra. -/
theorem polynomialImage_clear_central [Nontrivial A] (xs : List (RatFunc K ⊗[K] A)) :
    ∃ z : RatFunc K ⊗[K] A, z ≠ 0 ∧ (∀ x, Commute z x) ∧
      (∀ x ∈ xs, ∃ q : A[X], polynomialImage K A q = z*x) ∧
      ∃ p : K[X], polynomialImage K A (p.map (algebraMap K A)) = z := by
  obtain ⟨p,hp,h⟩ := polynomialImage_clear K A xs
  let z := algebraMap (RatFunc K) (RatFunc K ⊗[K] A) (algebraMap K[X] (RatFunc K) p)
  have eq : polynomialImage K A (p.map (algebraMap K A)) = z := polynomialImage_map K A p
  have nz : z ≠ 0 := by
    intro hz
    have zeroP := polynomialImage_injective K A (eq.trans (hz.trans (map_zero _).symm))
    apply hp
    exact Polynomial.map_injective (algebraMap K A) (algebraMap K A).injective
      (zeroP.trans (Polynomial.map_zero _).symm)
  exact ⟨z,nz,Algebra.commutes _,h,p,eq⟩

end KaplanskyTrans

end

section

namespace KaplanskyTrans
open Polynomial
open scoped TensorProduct

/-- Purely transcendental extension preserves the absence of zero divisors,
including for noncommutative coefficient algebras. -/
theorem ratFunc_noZeroDivisors (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [NoZeroDivisors A] : NoZeroDivisors (RatFunc K ⊗[K] A) := by
  classical
  let j : K[X] →ₐ[K] RatFunc K := IsScalarTower.toAlgHom K K[X] (RatFunc K)
  let f : K[X] ⊗[K] A →ₐ[K] RatFunc K ⊗[K] A := Algebra.TensorProduct.map j (AlgHom.id K A)
  have hf : Function.Injective f := by
    exact Module.Flat.rTensor_preserves_injective_linearMap (M := A) j.toLinearMap
      (RatFunc.algebraMap_injective K)
  let eqv := (Algebra.TensorProduct.comm K K[X] A).trans (polyEquivTensor K A).symm
  let _ : NoZeroDivisors (K[X] ⊗[K] A) :=
    Function.Injective.noZeroDivisors eqv eqv.injective (map_zero _) (map_mul _)
  have scal (p : K[X]) (a : K[X] ⊗[K] A) : f (p • a) = j p • f a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul q d =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, f, Algebra.TensorProduct.map_tmul,
        map_mul, AlgHom.id_apply]
    | add _ _ ih ih' => rw [smul_add, map_add, ih, ih', map_add, smul_add]
  have clear (a : RatFunc K ⊗[K] A) : ∃ (p : K[X]) (b : K[X] ⊗[K] A),
      p ≠ 0 ∧ f b = j p • a := by
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul r d =>
      refine ⟨r.denom, r.num ⊗ₜ[K] d, r.denom_ne_zero, ?_⟩
      have den : j r.denom * r = j r.num := by
        have nz : j r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
        exact (mul_comm _ _).trans ((eq_div_iff nz).mp (RatFunc.num_div_denom r).symm)
      rw [TensorProduct.smul_tmul', smul_eq_mul, den]
      rfl
    | add a b ha hb =>
      obtain ⟨p,u,hp,hu⟩ := ha
      obtain ⟨q,v,hq,hv⟩ := hb
      refine ⟨p*q, q • u + p • v, mul_ne_zero hp hq, ?_⟩
      rw [map_add, scal, scal, hu,hv, smul_smul, smul_smul, mul_comm (j q), map_mul, smul_add]
  constructor
  intro x y xy
  obtain ⟨p,u,hp,hu⟩ := clear x
  obtain ⟨q,v,hq,hv⟩ := clear y
  have uv : u*v=0 := hf (by
    rw [map_mul,hu,hv,map_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,xy,smul_zero,smul_zero])
  rcases eq_zero_or_eq_zero_of_mul_eq_zero uv with h | h
  · exact Or.inl ((smul_eq_zero.mp (hu.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hp))
  · exact Or.inr ((smul_eq_zero.mp (hv.symm.trans (h ▸ map_zero f))).resolve_left
      (RatFunc.algebraMap_ne_zero hq))

end KaplanskyTrans

end

section



open Polynomial
namespace KaplanskyTower

/-- A nonzero additive subgroup of the polynomial ring over a division ring, closed under
right multiplication, is generated on the right by a monic polynomial. -/
theorem polynomial_right_principal {D : Type*} [DivisionRing D] (I : AddSubgroup D[X])
    (nonzero : ∃ p ∈ I, p ≠ 0) (right : ∀ p ∈ I, ∀ q : D[X], p*q ∈ I) :
    ∃ u ∈ I, u.Monic ∧ ∀ p ∈ I, ∃ q, p = u*q := by
  classical
  let property (n : ℕ) := ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = n
  have inhabited : ∃ n, property n := by
    obtain ⟨p,hp,notzero⟩ := nonzero
    exact ⟨p.natDegree,p,hp,notzero,rfl⟩
  obtain ⟨p,hp,np,degr⟩ := Nat.find_spec inhabited
  let u := p * C p.leadingCoeff⁻¹
  have mon : u.Monic := monic_mul_leadingCoeff_inv np
  have inI : u ∈ I := right p hp _
  have du : u.natDegree = Nat.find inhabited := by
    dsimp [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr np)),degr]
  refine ⟨u,inI,mon,?_⟩
  intro v hv
  have sum := modByMonic_add_div v u
  have inside : v %ₘ u ∈ I := by
    have h := I.sub_mem hv (right u inI (v /ₘ u))
    rw [eq_sub_of_add_eq sum]
    exact h
  have zero : v %ₘ u = 0 := by
    by_contra ne
    have low := natDegree_lt_natDegree ne (degree_modByMonic_lt v mon)
    have high : Nat.find inhabited ≤ (v %ₘ u).natDegree :=
      Nat.find_min' inhabited ⟨v %ₘ u,inside,ne,rfl⟩
    omega
  exact ⟨v /ₘ u,by simpa [zero] using sum.symm⟩

/-- A fractional right polynomial ideal over a division ring is principal whenever it admits
a common left denominator. No centrality assumption on that denominator is needed. -/
theorem principal_fractional_lattice {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x*j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c*x) :
    ∃ u ∈ L, u ≠ 0 ∧ ∀ x ∈ L, ∃ p : D[X], x = u*j p := by
  classical
  obtain ⟨c,hc,denom⟩ := clear
  let I : AddSubgroup D[X] :=
    { carrier := {p | c⁻¹ * j p ∈ L}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change c⁻¹ * j (x+y) ∈ L
        simpa only [map_add,mul_add] using L.add_mem hx hy
      neg_mem' := by
        intro x hx
        change c⁻¹ * j (-x) ∈ L
        simpa only [map_neg,mul_neg] using L.neg_mem hx }
  have stable (p : D[X]) (hp : p ∈ I) (q : D[X]) : p*q ∈ I := by
    change c⁻¹ * j (p*q) ∈ L
    rw [map_mul,← mul_assoc]
    exact right _ hp _
  have inhabited : ∃ p ∈ I,p ≠ 0 := by
    obtain ⟨x,hx,xne⟩ := nonzero
    obtain ⟨a,ha⟩ := denom _ hx
    refine ⟨a,?_,?_⟩
    · change c⁻¹*j a ∈ L
      rwa [ha,inv_mul_cancel_left₀ hc]
    · intro az
      rw [az,map_zero] at ha
      exact (mul_ne_zero hc xne) ha.symm
  obtain ⟨p,hp,mon,gen⟩ := polynomial_right_principal I inhabited stable
  have nonzeroP : j p ≠ 0 := fun h => mon.ne_zero (inj ((map_zero j).symm ▸ h))
  refine ⟨c⁻¹*j p,hp,mul_ne_zero (inv_ne_zero hc) nonzeroP,?_⟩
  intro x hx
  obtain ⟨v,hv⟩ := denom x hx
  have eq : c⁻¹*j v = x := by rw [hv,inv_mul_cancel_left₀ hc]
  have mem : v ∈ I := by change c⁻¹*j v ∈ L; rwa [eq]
  obtain ⟨q,hq⟩ := gen v mem
  exact ⟨q, by rw [← eq,hq,map_mul,mul_assoc]⟩

/-- A family preserving the same fractional lattice can be conjugated simultaneously
into the polynomial ring. -/
theorem simultaneous_polynomial {D E : Type*} [DivisionRing D] [DivisionRing E]
    (j : D[X] →+* E) (inj : Function.Injective j) (L : AddSubgroup E)
    (nonzero : ∃ x ∈ L, x ≠ 0) (right : ∀ x ∈ L, ∀ p : D[X], x*j p ∈ L)
    (clear : ∃ c : E, c ≠ 0 ∧ ∀ x ∈ L, ∃ p, j p = c*x)
    (Y : Set E) (stable : ∀ y ∈ Y, ∀ x ∈ L, y*x ∈ L) :
    ∃ u : E, u ≠ 0 ∧ ∀ y ∈ Y, ∃ p : D[X], j p = u⁻¹*y*u := by
  obtain ⟨u,hu,une,gen⟩ := principal_fractional_lattice j inj L nonzero right clear
  refine ⟨u,une,?_⟩
  intro y hy
  obtain ⟨p,eq⟩ := gen (y*u) (stable y hy u hu)
  exact ⟨p,by rw [mul_assoc,eq,inv_mul_cancel_left₀ une]⟩

end KaplanskyTower

namespace KaplanskyStraight

/-- Ordered products of an anticommuting family are stable, up to central
coefficients, under left multiplication by every family member. -/
theorem stable_words {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (ys : List E) (anti : ys.Pairwise fun a b => b*a = -(a*b))
    (square : ∀ y∈ys,∃ c:R,y*y=algebraMap R E c) :
    ∃ words : List E, 1∈words ∧ ∀ y∈ys, ∀ u∈words,
      ∃ v∈words,∃ c:R,y*u=v*algebraMap R E c := by
  induction ys with
  | nil => exact ⟨[1],by simp,by simp⟩
  | cons a ys ih =>
    obtain ⟨comm,rest⟩ := List.pairwise_cons.mp anti
    obtain ⟨tail,one,stable⟩ := ih rest (fun _ h => square _ (List.mem_cons_of_mem _ h))
    let all := tail ++ tail.map (fun v => a*v)
    have old {v:E} (h:v∈tail) : v∈all := List.mem_append_left _ h
    have new {v:E} (h:v∈tail) : a*v∈all := List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩)
    refine ⟨all,old one,?_⟩
    intro y hy u hu
    have hu' := List.mem_append.mp hu
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases hu' with h | h
      · exact ⟨y*u,new h,1,by simp⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨c,hc⟩ := square y (List.mem_cons_self)
        exact ⟨v,old hv,c,by rw [←mul_assoc,hc,Algebra.commutes]⟩
    · rcases hu' with h | h
      · obtain ⟨v,hv,c,hc⟩ := stable y hy u h
        exact ⟨v,old hv,c,hc⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨w,hw,c,hc⟩ := stable y hy v hv
        exact ⟨a*w,new hw,-c,by rw [←mul_assoc,comm y hy,neg_mul,mul_assoc,hc,←mul_assoc,map_neg,mul_neg]⟩

end KaplanskyStraight

namespace KaplanskyStraight
open Polynomial

/-- The right polynomial span of the finite Clifford monomials is a
nonzero stable lattice with a common denominator. -/
theorem stable_lattice {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : Polynomial D →+* E) (as_poly : ∀ r:R, ∃p, j p = algebraMap R E r)
    (clear : ∀ w : List E,∃c:E,c≠0 ∧ ∀v∈w,∃p,j p=c*v)
    (ys : List E) (anti : ys.Pairwise fun a b => b*a = -(a*b))
    (square : ∀ y∈ys,∃ c:R,y*y=algebraMap R E c) :
    ∃ L : AddSubgroup E, (1:E)∈L ∧
      (∀ x∈L,∀p : Polynomial D,x*j p∈L) ∧
      (∃c:E,c≠0 ∧ ∀x∈L,∃p,j p=c*x) ∧
      ∀y∈ys,∀x∈L,y*x∈L := by
  classical
  obtain ⟨words,one,stable⟩ := stable_words ys anti square
  let A : Set E := {x | ∃ v∈words, ∃ p : Polynomial D, x = v*j p}
  let L := AddSubgroup.closure A
  have term (v : E) (hv:v∈words) (p : Polynomial D) : v*j p∈L :=
    AddSubgroup.subset_closure ⟨v,hv,p,rfl⟩
  obtain ⟨c,nz,clears⟩ := clear words
  refine ⟨L,by simpa using term 1 one 1,?_,⟨c,nz,?_⟩,?_⟩
  · intro x hx p
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      simpa [map_mul,mul_assoc] using term v hv (q*p)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact L.add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact L.neg_mem hx
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      obtain ⟨p,hp⟩ := clears v hv
      exact ⟨p*q,by rw [map_mul,hp,mul_assoc]⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p,hp⟩ := hx
      obtain ⟨q,hq⟩ := hy
      exact ⟨p+q,by rw [map_add,hp,hq,mul_add]⟩
    | neg x _ hx =>
      obtain ⟨p,hp⟩ := hx
      exact ⟨-p,by rw [map_neg,hp,mul_neg]⟩
  · intro y hy x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v,hv,q,rfl⟩ := hx
      obtain ⟨w,hw,b,hb⟩ := stable y hy v hv
      obtain ⟨p,hp⟩ := as_poly b
      rw [←mul_assoc,hb,←hp,mul_assoc,←map_mul]
      exact term w hw _
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add]; exact L.add_mem hx hz
    | neg x _ hx => rw [mul_neg]; exact L.neg_mem hx

end KaplanskyStraight

namespace KaplanskyStraight
open Polynomial

theorem constant_of_square {D : Type*} [DivisionRing D] (q : D[X]) (a : D)
    (h : q*q = C a) : q = C (q.coeff 0) := by
  by_cases q0 : q=0
  · simp [q0]
  have deg := natDegree_mul q0 q0
  rw [h,natDegree_C] at deg
  exact eq_C_of_natDegree_eq_zero (by omega)

set_option maxHeartbeats 700000 in
theorem components_of_square {D : Type*} [DivisionRing D] (p : D[X]) (u v : D)
    (h : p*p = C u * X^2+C v) :
    p.coeff 1*p.coeff 1 = u ∧ p.coeff 0*p.coeff 0 = v ∧
      p.coeff 1*p.coeff 0 = -(p.coeff 0*p.coeff 1) := by
  have le : p.natDegree ≤ 1 := by
    by_cases p0 : p=0
    · simp [p0]
    have hd := natDegree_mul p0 p0
    have bound : (C u * X^2+C v).natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le
      (natDegree_C_mul_X_pow_le u 2) (by rw [natDegree_C]; omega))
    rw [←h,hd] at bound
    omega
  have hi : p.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have first := congrArg (fun z : D[X] => z.coeff 0) h
  have second := congrArg (fun z : D[X] => z.coeff 1) h
  have third := congrArg (fun z : D[X] => z.coeff 2) h
  simp only [coeff_add, C_mul_X_pow_eq_monomial] at first second third
  simp [coeff_mul, Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ] at third
  change p.coeff 0*p.coeff 2 + p.coeff 1*p.coeff 1 + p.coeff 2*p.coeff 0 = u at third
  simp [hi] at third
  simp [mul_coeff_one, coeff_monomial] at second
  simp [coeff_monomial] at first
  exact ⟨third,first,eq_neg_of_add_eq_zero_left (by rwa [add_comm])⟩

end KaplanskyStraight

namespace KaplanskyStraight
open Polynomial

theorem step {D E R : Type*} [DivisionRing D] [DivisionRing E] [CommRing R] [Algebra R E]
    (j : D[X] →+* E) (inj : Function.Injective j)
    (as_poly : ∀r : R,∃p,j p=algebraMap R E r)
    (clear : ∀w : List E,∃c:E,c≠0 ∧ ∀v∈w,∃p,j p=c*v)
    {m : ℕ} (a : Fin m → D) (u v : D) (old : Fin m → E) (y : E)
    (scalar : ∀i,∃c:R,j (C (a i))=algebraMap R E c)
    (curScalar : ∃c:R,j (C u*X^2+C v)=algebraMap R E c)
    (osq : ∀i,old i*old i=j (C (a i))) (ysq : y*y=j (C u*X^2+C v))
    (anti : ∀i k,i≠k → old i*old k=-(old k*old i)) (cross : ∀i,old i*y=-(y*old i)) :
    ∃g : Fin m → D,∃b c:D, (∀i,g i*g i=a i) ∧ b*b=u ∧ c*c=v ∧ b*c=-(c*b) ∧
      (∀i k,i≠k → g i*g k=-(g k*g i)) ∧ (∀i,g i*b=-(b*g i)) ∧ (∀i,g i*c=-(c*g i)) := by
  classical
  let ys := y :: List.ofFn old
  have hanti : ys.Pairwise fun a b => b*a = -(a*b) := List.pairwise_cons.mpr ⟨by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact cross i, List.pairwise_ofFn.mpr fun {_ _} h => anti _ _ h.ne'⟩
  have hsquare (w : E) (hw : w ∈ ys) : ∃r:R,w*w=algebraMap R E r := by
    rcases List.mem_cons.mp hw with rfl | ht
    · rwa [ysq]
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      rw [osq]; exact scalar i
  obtain ⟨L,one,closed,den,stable⟩ := stable_lattice j as_poly clear ys hanti hsquare
  obtain ⟨k,k0,hk⟩ := KaplanskyTower.simultaneous_polynomial j inj L ⟨1,one,one_ne_zero⟩ closed den {z | z∈ys} stable
  let conj (z : E) := k⁻¹*z*k
  have mul (x z : E) : conj x*conj z = conj (x*z) := by simp [conj,mul_assoc,k0]
  have neg (x : E) : conj (-x) = -conj x := by simp [conj]
  have center (p : D[X]) (hp : ∃c:R,j p=algebraMap R E c) : conj (j p)=j p := by
    obtain ⟨c,hc⟩ := hp
    rw [hc]
    change k⁻¹ * algebraMap R E c * k = _
    rw [mul_assoc,Algebra.commutes,←mul_assoc,inv_mul_cancel₀ k0,one_mul]
  obtain ⟨Y,hY⟩ := hk y (List.mem_cons_self)
  choose Q hQ using fun i => hk (old i) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have Qsq (i : Fin m) : Q i * Q i=C (a i) := by
    apply inj
    rw [map_mul,hQ]
    exact (mul _ _).trans ((congrArg conj (osq i)).trans (center _ (scalar i)))
  have Ysq : Y*Y=C u*X^2+C v := by
    apply inj
    rw [map_mul,hY]
    exact (mul _ _).trans ((congrArg conj ysq).trans (center _ curScalar))
  let g (i : Fin m) := (Q i).coeff 0
  have Qc (i : Fin m) : Q i = C (g i) := constant_of_square _ _ (Qsq i)
  have lifted {p q : D[X]} {x z : E} (hp : j p=conj x) (hq : j q=conj z) (xz:x*z=-(z*x)) :
      p*q=-(q*p) := by
    apply inj
    rw [map_neg,map_mul,map_mul,hp,hq,mul,mul,xz,neg]
  obtain ⟨b2,c2,bc⟩ := components_of_square Y u v Ysq
  refine ⟨g,Y.coeff 1,Y.coeff 0,fun i => ?_,b2,c2,bc,?_,?_,?_⟩
  · simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (Qsq i)
  · intro i l hil
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) (hQ l) (anti i l hil))
  · intro i
    have eqn := lifted (hQ i) hY (cross i)
    rw [Qc] at eqn
    simpa using congrArg (fun p : D[X] => p.coeff 1) eqn
  · intro i
    simpa [g] using congrArg (fun p : D[X] => p.coeff 0) (lifted (hQ i) hY (cross i))

end KaplanskyStraight

open scoped TensorProduct
open Polynomial
namespace KaplanskyStraight

/-- Over a rational-function extension of a finite division algebra, an anticommuting
family with one quadratic square specializes to a family with two more constant terms. -/
theorem ratFunc_step {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] {m : ℕ} (c : Fin m → K) (b a : K)
    (old : Fin m → RatFunc K ⊗[K] D) (y : RatFunc K ⊗[K] D)
    (osq : ∀ i, old i*old i = algebraMap (RatFunc K) _ (RatFunc.C (c i)))
    (ysq : y*y = algebraMap (RatFunc K) _ (RatFunc.C b*RatFunc.X^2+RatFunc.C a))
    (anti : ∀ i k, i ≠ k → old i*old k = -(old k*old i))
    (cross : ∀ i, old i*y = -(y*old i)) :
    ∃ g : Fin m → D, ∃ v w : D,
      (∀ i, g i*g i=algebraMap K D (c i)) ∧ v*v=algebraMap K D b ∧ w*w=algebraMap K D a ∧
      v*w=-(w*v) ∧ (∀ i k, i ≠ k → g i*g k=-(g k*g i)) ∧
      (∀ i, g i*v=-(v*g i)) ∧ (∀ i, g i*w=-(w*g i)) := by
  let E := RatFunc K ⊗[K] D
  let j := (KaplanskyTrans.polynomialImage K D).toRingHom
  let f := (algebraMap (RatFunc K) E).comp (algebraMap K[X] (RatFunc K))
  let : Algebra K[X] E := f.toAlgebra' (fun p z => Algebra.commutes _ _)
  have central (p : K[X]) : j (p.map (algebraMap K D)) = algebraMap K[X] E p :=
    KaplanskyTrans.polynomialImage_map K D p
  have i1 (k : K) : j (C (algebraMap K D k)) = algebraMap (RatFunc K) E (RatFunc.C k) := by
    have h := central (C k)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C] using h
  have i2 : j (C (algebraMap K D b)*X^2+C (algebraMap K D a)) =
      algebraMap (RatFunc K) E (RatFunc.C b*RatFunc.X^2+RatFunc.C a) := by
    have h := central (C b*X^2+C a)
    simpa [f, RingHom.algebraMap_toAlgebra', RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have one_ne : (1:E) ≠ 0 := fun h => one_ne_zero
    (KaplanskyTrans.polynomialImage_injective K D (((map_one j).trans h).trans (map_zero j).symm))
  let : Nontrivial E := nontrivial_of_ne 1 0 one_ne
  let : NoZeroDivisors E := KaplanskyTrans.ratFunc_noZeroDivisors K D
  let : IsDomain E := NoZeroDivisors.to_isDomain E
  let : DivisionRing E := divisionRingOfFiniteDimensional (RatFunc K) E
  apply step (R := K[X]) j (KaplanskyTrans.polynomialImage_injective K D)
    (fun p => ⟨_,central p⟩) ?_ (fun i => algebraMap K D (c i))
    (algebraMap K D b) (algebraMap K D a) old y ?_ ?_ ?_ ?_ anti cross
  · intro words
    obtain ⟨z,nz,hc,mem,p,hp⟩ := KaplanskyTrans.polynomialImage_clear_central K D words
    exact ⟨z,nz,mem⟩
  · intro i
    exact ⟨C (c i), by simpa using central (C (c i))⟩
  · refine ⟨C b*X^2+C a,?_⟩
    rw [i2]
    change _ = algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) _)
    simp [RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  · intro i
    exact (osq i).trans (i1 _).symm
  · exact ysq.trans i2.symm

end KaplanskyStraight

end

section

open scoped TensorProduct
open Polynomial

namespace KaplanskyTrans

universe u

/-- A list of square roots with the Clifford anticommutation relations. -/
abbrev Frame {K A : Type u} [Field K] [Ring A] [Algebra K A] {n : ℕ} (c : Fin n → K) :=
  ∃ g : Fin n → A, (∀ i, g i*g i = algebraMap K A (c i)) ∧
    ∀ i j, i ≠ j → g i*g j = -(g j*g i)

theorem noncomm_basechange (K S T A : Type u) [Field K] [Field S] [Field T]
    [Ring A] [Algebra K A] [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower K S T] :
    Nonempty ((T ⊗[K] A) ≃ₐ[T] T ⊗[S] (S ⊗[K] A)) :=
  ⟨AlgEquiv.ofLinearEquiv
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K S T T A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)⟩

/-- Unfold the variables of a diagonal affine pencil, preserving the
algebra and recovering a whole Clifford frame from one square root. -/
theorem pencil_induction
    (step : ∀ (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
        [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K),
      Frame (A := RatFunc K ⊗[K] A)
        (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
          (fun i => algebraMap K (RatFunc K) (c i))) →
      Frame (A := A) (Fin.cons a (Fin.cons b c))) (n : ℕ) (K A : Type u)
    [Field K] [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A]
    (a : K) (c : Fin n → K) :
    ∃ (T : Type u) (_ : Field T) (_ : Algebra K T) (t : Fin n → T) (δ : T),
      NoZeroDivisors (T ⊗[K] A) ∧
      δ = algebraMap K T a + ∑ i, algebraMap K T (c i) * t i ^ 2 ∧
      AlgebraicIndependent K t ∧
      (∀ x : T ⊗[K] A, x*x = algebraMap T _ δ → Frame (A := A) (Fin.cons a c)) := by
  induction n generalizing K A with
  | zero =>
    let e := Algebra.TensorProduct.lid K A
    refine ⟨K, inferInstance, inferInstance, Fin.elim0, a,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), by simp, algebraicIndependent_empty_type, ?_⟩
    intro x hx
    refine ⟨fun _ => e x, ?_, ?_⟩
    · intro i
      have hi : i=0 := Fin.ext (by omega)
      subst i
      change e x * e x = algebraMap K A a
      rw [←map_mul, hx,e.commutes]
    · intro i j ne
      exact (ne (Fin.ext (by omega))).elim
  | succ n ih =>
    let S := RatFunc K
    let B := S ⊗[K] A
    let k := algebraMap K S
    let a' : S := k (c 0) * RatFunc.X ^ 2 + k a
    let c' (i : Fin n) := k (c i.succ)
    let _ : NoZeroDivisors B := ratFunc_noZeroDivisors K A
    let _ : Nontrivial B := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right
      K S A k.injective
    obtain ⟨T, fT, algS, ts, δ, hd, value, hts, lift⟩ := ih S B a' c'
    let j := algebraMap S T
    let _ : Algebra K T := (j.comp k).toAlgebra
    let _ : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨e⟩ := noncomm_basechange K S T A
    let _ := hd
    refine ⟨T, fT, inferInstance, Fin.cons (j RatFunc.X) ts, δ,
      Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _), ?_, ?_, ?_⟩
    · rw [value, Fin.sum_univ_succ]
      simp only [a', c', map_add, map_mul, map_pow, Fin.cons_zero, Fin.cons_succ]
      change j (k (c 0))*j RatFunc.X^2 + j (k a) + _ = j (k a) + (j (k (c 0))*j RatFunc.X^2 + _)
      ac_rfl
    · have hX : AlgebraicIndependent K (fun _ : Fin 1 => (RatFunc.X : S)) :=
        (algebraicIndependent_unique_type_iff (ι := Fin 1)).mpr RatFunc.transcendental_X
      have hh := hX.sumElim_comp hts
      let e : Fin (n + 1) → Fin n ⊕ Fin 1 := Fin.cases (Sum.inr 0) Sum.inl
      have he : Function.Injective e := by
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j <;> simp [e]
        · refine Fin.cases ?_ (fun j => ?_) j <;> simp [e]
      convert hh.comp e he using 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    · intro x hx
      have found := lift (e x) (by rw [←map_mul,hx,e.commutes])
      have descent := step K A a (c 0) (fun i => c i.succ) found
      have tu : Fin.cons (c 0) (fun i => c i.succ) = c := Fin.cons_self_tail c
      rwa [tu] at descent

end KaplanskyTrans

end

section

namespace KaplanskyTrans

theorem anticommuting_cons {A : Type*} [Ring A] {n : ℕ} (a : A) (v : Fin n → A)
    (old : ∀ i j, i ≠ j → v i * v j = -(v j * v i))
    (cross : ∀ i, v i * a = -(a * v i)) :
    let g : Fin (n+1) → A := Fin.cons a v
    ∀ i j, i ≠ j → g i * g j = -(g j * g i) := by
  intro g i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h
    exact False.elim (h rfl)
  · intro _
    exact (neg_neg _).symm.trans (congrArg Neg.neg (cross j)).symm
  · intro _
    exact cross i
  · intro h
    exact old i j fun eq => h (congrArg Fin.succ eq)

universe u

theorem frame_of_parts {K A : Type u} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (a b : K) (r : Fin n → K) (g : Fin n → A) (v u : A)
    (old : ∀ i, g i*g i=algebraMap K A (r i)) (sqv : v*v=algebraMap K A b)
    (squ : u*u=algebraMap K A a) (pair : v*u=-(u*v))
    (anti : ∀ i j, i ≠ j → g i*g j=-(g j*g i))
    (yv : ∀ i, g i*v=-(v*g i)) (yu : ∀ i, g i*u=-(u*g i)) :
    Frame (A := A) (Fin.cons a (Fin.cons b r)) := by
  let h : Fin (n+1) → A := Fin.cons v g
  refine ⟨Fin.cons u h, ?_, anticommuting_cons u h (anticommuting_cons v g anti yv) ?_⟩
  · exact Fin.cases squ (Fin.cases sqv old)
  · exact Fin.cases pair yu

end KaplanskyTrans

end

section

namespace KaplanskyTrans
open scoped TensorProduct
universe u

theorem frame_step (K A : Type u) [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    [FiniteDimensional K A] [NoZeroDivisors A] {n : ℕ} (a b : K) (c : Fin n → K) :
    Frame (A := RatFunc K ⊗[K] A)
      (Fin.cons (algebraMap K (RatFunc K) b * RatFunc.X^2 + algebraMap K (RatFunc K) a)
        (fun i => algebraMap K (RatFunc K) (c i))) →
    Frame (A := A) (Fin.cons a (Fin.cons b c)) := by
  rintro ⟨g, sqs, anti⟩
  let _ := NoZeroDivisors.to_isDomain A
  let _ := divisionRingOfFiniteDimensional K A
  obtain ⟨h, v, u, hh, hv, hu, pair, ha, hy, hz⟩ := KaplanskyStraight.ratFunc_step
    c b a (fun i => g i.succ) (g 0)
    (fun i => sqs i.succ) (sqs 0)
    (fun i j ne => anti i.succ j.succ (fun h => ne (Fin.succ_injective n h)))
    (fun i => anti i.succ 0 i.succ_ne_zero)
  exact frame_of_parts a b c h v u hh hv hu pair ha hy hz

end KaplanskyTrans

end

section

namespace KaplanskyQuadric

/-- Over a division ring, a central quadratic extension has no zero divisors
exactly when its radicand has no square root in the division ring. This
coordinate calculation uses the coefficient order arising from a central
indeterminate and does not require the division ring to commute. -/
theorem quadratic_pair_criterion {D : Type*} [DivisionRing D] (δ : D) :
    (∀ a b c d : D, a * c + b * δ * d = 0 → a * d + b * c = 0 →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0)) ↔ (∀ u : D, u * u ≠ δ) := by
  constructor
  · intro nozero u square
    have first : -u * u + 1 * δ * 1 = 0 := by simp [square]
    have second : -u * 1 + 1 * u = 0 := by simp
    rcases nozero (-u) 1 u 1 first second with zero | zero <;> exact one_ne_zero zero.2
  · intro nosquare a b c d hre him
    by_cases hb : b = 0
    · subst b
      by_cases ha : a = 0
      · exact Or.inl ⟨ha, rfl⟩
      · right
        exact ⟨(mul_eq_zero.mp (by simpa using hre)).resolve_left ha,
          (mul_eq_zero.mp (by simpa using him)).resolve_left ha⟩
    let u := b⁻¹ * a
    have bu : b * u = a := by simp [u, hb]
    have real : u * c + δ * d = 0 := by
      apply (mul_eq_zero.mp (show b * (u * c + δ * d) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using hre)).resolve_left hb
    have imag : u * d + c = 0 := by
      apply (mul_eq_zero.mp (show b * (u * d + c) = 0 by
        simpa only [mul_add, ← mul_assoc, bu] using him)).resolve_left hb
    have ceq : c = -(u * d) := (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using imag))
    have cancel : (δ - u * u) * d = 0 := by
      rw [ceq, mul_neg, ← mul_assoc] at real
      rw [sub_mul, sub_eq_neg_add]
      exact real
    have dz : d = 0 := (mul_eq_zero.mp cancel).resolve_left
      (sub_ne_zero.mpr (nosquare u).symm)
    exact Or.inr ⟨by simpa [dz] using ceq, dz⟩

end KaplanskyQuadric

end

section

namespace KaplanskyQuadric
open scoped TensorProduct

/-- Scalar extension to a quadratic algebra preserves division precisely
when the radicand has no square root in the original division algebra. -/
theorem nosquare_iff_quadratic_tensor {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (δ : K) :
    NoZeroDivisors (QuadraticAlgebra K δ 0 ⊗[K] D) ↔
      ∀ u : D, u * u ≠ algebraMap K D δ := by
  let Q := QuadraticAlgebra K δ 0
  let w : Q := QuadraticAlgebra.omega
  let pair (a b : D) : Q ⊗[K] D := (1 : Q) ⊗ₜ[K] a + w ⊗ₜ[K] b
  let re : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.reₗ δ 0).rTensor D)
  let im : Q ⊗[K] D →ₗ[K] D :=
    (TensorProduct.lid K D).toLinearMap.comp ((QuadraticAlgebra.imₗ δ 0).rTensor D)
  have parts (a b : D) : re (pair a b) = a ∧ im (pair a b) = b := by
    have re1 : (1 : Q).re = 1 := rfl
    have im1 : (1 : Q).im = 0 := rfl
    simp [pair, re, im, w, re1, im1]
  have zero (a b : D) : pair a b = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      exact ⟨(parts a b).1.symm.trans ((congrArg re h).trans (map_zero re)),
        (parts a b).2.symm.trans ((congrArg im h).trans (map_zero im))⟩
    · rintro ⟨rfl, rfl⟩
      simp [pair]
  have decompose (x : Q ⊗[K] D) : ∃ a b, x = pair a b := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, ((zero 0 0).2 ⟨rfl, rfl⟩).symm⟩
    | tmul v d =>
      obtain ⟨r, s⟩ := v
      refine ⟨r • d, s • d, ?_⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, TensorProduct.add_tmul]
      simp [pair, w, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      exact ⟨a + c, b + d, by simp only [pair, TensorProduct.tmul_add]; abel⟩
  have product (a b c d : D) :
      pair a b * pair c d = pair (a*c+b*algebraMap K D δ*d) (a*d+b*c) := by
    have ww : w*w = δ • (1 : Q) := by simp [w, Q, QuadraticAlgebra.omega_mul_omega_eq_add]
    have scalar : b * algebraMap K D δ * d = δ • (b*d) := by
      rw [← Algebra.commutes δ b, ← Algebra.smul_def, smul_mul_assoc]
    simp only [pair, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ww, scalar, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    abel
  rw [← quadratic_pair_criterion]
  constructor
  · intro domain a b c d hre him
    have z : pair a b * pair c d = 0 := (product a b c d).trans ((zero _ _).2 ⟨hre,him⟩)
    exact (domain.eq_zero_or_eq_zero_of_mul_eq_zero z).imp (zero a b).mp (zero c d).mp
  · intro criterion
    constructor
    intro x y h
    obtain ⟨a, b, rfl⟩ := decompose x
    obtain ⟨c, d, rfl⟩ := decompose y
    obtain ⟨hre, him⟩ := (zero _ _).mp ((product a b c d).symm.trans h)
    exact (criterion a b c d hre him).imp (zero a b).mpr (zero c d).mpr

end KaplanskyQuadric

end

section

namespace KaplanskyIndex
open Finset

/-- Nonzero simultaneous eigenvectors with distinct eigenvalue profiles are
linearly independent. The operators need only be diagonal on the given family. -/
theorem independent_of_profiles {K A I J : Type*} [Field K] [AddCommGroup A] [Module K A]
    (v : I → A) (nz : ∀ i, v i ≠ 0) (T : J → A →ₗ[K] A) (χ : I → J → K)
    (eig : ∀ i j, T j (v i) = χ i j • v i)
    (sep : ∀ {i i'}, i ≠ i' → ∃ j, χ i j ≠ χ i' j) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro c zero i hi
    by_cases possible : ∃ b ∈ S, b ≠ i
    · obtain ⟨b,hb,ne⟩ := possible
      obtain ⟨j,dist⟩ := sep ne.symm
      let U : A →ₗ[K] A := T j - χ b j • LinearMap.id
      have action (a : I) : U (v a) = (χ a j - χ b j) • v a := by
        simp [U,eig,sub_smul]
      have rel := congrArg U zero
      simp only [map_sum,map_smul,action,smul_smul,map_zero] at rel
      have erased : ∑ a ∈ S.erase b, (c a * (χ a j - χ b j)) • v a = 0 := by
        rwa [← Finset.sum_erase_add _ _ hb,sub_self,mul_zero,zero_smul,add_zero] at rel
      exact (mul_eq_zero.mp (ih (S.erase b) (Finset.erase_ssubset hb) _ erased i
        (Finset.mem_erase.mpr ⟨ne.symm,hi⟩))).resolve_right (sub_ne_zero.mpr dist)
    · have single : S = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun b hb => by by_contra bad; exact possible ⟨b,hb,bad⟩⟩
      rw [single,Finset.sum_singleton] at zero
      exact (smul_eq_zero.mp zero).resolve_right (nz i)

end KaplanskyIndex

end

section

namespace KaplanskyIndex

/-- On an even set, the parities of all single-element erasures determine
a subset. For the empty ambient set this says its powerset is a singleton. -/
theorem even_erasure_parity_injective {I : Type*} [Fintype I] [DecidableEq I]
    (ev : Fintype.card I % 2 = 0) :
    Function.Injective (fun S : Finset I => fun k => (S.erase k).card % 2) := by
  intro S T eq
  have relation (k : I) := congrFun eq k
  have info (U : Finset I) (k : I) :
      (U.erase k).card + (if k ∈ U then 1 else 0) = U.card := by
    split_ifs with h
    · exact Finset.card_erase_add_one h
    · simp [Finset.erase_eq_of_notMem h]
  by_cases par : S.card % 2 = T.card % 2
  · ext k
    have a := info S k
    have b := info T k
    have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
    by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all <;> omega
  · have comp : S = Tᶜ := by
      ext k
      have a := info S k
      have b := info T k
      have h : (S.erase k).card % 2 = (T.erase k).card % 2 := relation k
      by_cases s : k ∈ S <;> by_cases t : k ∈ T <;> simp_all
      all_goals omega
    have sum : S.card + T.card = Fintype.card I := by rw [comp,Finset.card_compl_add_card]
    omega

end KaplanskyIndex

end

section

namespace KaplanskyIndex

/-- For any even number of anticommuting units, the ordered Clifford monomials
are linearly independent; in particular the algebra has the stated dimension bound. -/
theorem pow_card_le_finrank_of_anticommuting {K A I : Type*} [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (g : I → Aˣ)
    (anti : ∀ i j, i ≠ j → (g i : A) * g j = -(g j * (g i : A) : A)) :
    2 ^ Fintype.card I ≤ Module.finrank K A := by
  classical
  let flip (k : I) (l : List (I)) := l.foldr (fun j b => if j = k then b else !b) false
  let letters (m : Finset I) := m.toList
  let word (l : List (I)) := (l.map g).prod
  have move (k : I) (l : List (I)) :
      (g k : A) * (word l : A) = if flip k l then -((word l : A) * (g k : A))
        else (word l : A) * (g k : A) := by
    induction l with
    | nil => simp [flip,word]
    | cons j l ih =>
      change (g k : A) * ((g j : A) * (word l : A)) = _
      have split : flip k (j::l) = if j = k then flip k l else !flip k l := rfl
      rw [split]
      change (g k : A) * ((g j : A) * (word l : A)) = if _ then
        -((g j : A) * (word l : A) * (g k : A)) else (g j : A) * (word l : A) * (g k : A)
      by_cases eq : j = k
      · subst j
        calc
          _ = (g k : A) * (if flip k l then -((word l : A) * (g k : A))
                  else (word l : A) * (g k : A)) := congrArg (fun z : A => (g k : A) * z) ih
          _ = _ := by cases flip k l <;> simp [mul_assoc]
      · rw [← mul_assoc,anti k j (Ne.symm eq),neg_mul,mul_assoc,ih]
        cases flip k l <;> simp [eq,mul_assoc]
  let v (m : Finset I) : A := word (letters m)
  let T (k : I) : A →ₗ[K] A := {
    toFun := fun x => (g k : A) * x * ((g k)⁻¹ : Aˣ)
    map_add' := fun _ _ => by simp [mul_add,add_mul]
    map_smul' := fun r x => by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
  }
  let χ (m : Finset I) (k : I) : K := if flip k (letters m) then -1 else 1
  have eig (m : Finset I) (k : I) : T k (v m) = χ m k • v m := by
    change ((g k : A) * (word _ : A)) * ((g k)⁻¹ : Aˣ) = _
    rw [move]
    cases h : flip k (letters m) <;> simp [χ,v,h,mul_assoc,neg_mul]
  have count (k : I) (l : List I) :
      (if flip k l then 1 else 0 : ℕ) = l.countP (fun j => decide (j ≠ k)) % 2 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change (if (if j = k then flip k l else !flip k l) then 1 else 0) = _
      by_cases e : j = k
      · simp [e,ih]
      · cases h : flip k l <;> simp [e,h] at ih ⊢ <;> omega
  have erase (k : I) (m : Finset I) : (if flip k (letters m) then 1 else 0 : ℕ) =
      (m.erase k).card % 2 := by
    rw [count]
    have c := m.nodup_toList.card_eq_countP (P := fun j => j ≠ k)
    rw [Finset.toList_toFinset,Finset.filter_ne'] at c
    exact congrArg (· % 2) c.symm
  have sep {a b : Finset I} (ne : a ≠ b) : ∃ k, χ a k ≠ χ b k := by
    by_contra! same
    have flags : (fun k => flip k (letters a)) = (fun k => flip k (letters b)) := by
      funext k
      have eq := same k
      have diff : (-1 : K) ≠ 1 := by
        intro bad
        exact NeZero.ne (2 : K) (by linear_combination -bad)
      cases ha : flip k (letters a) <;> cases hb : flip k (letters b)
      · rfl
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq.symm))
      · exact False.elim (diff (by simpa [χ,ha,hb] using eq))
      · rfl
    apply ne (even_erasure_parity_injective ev ?_)
    funext k
    change (a.erase k).card % 2 = (b.erase k).card % 2
    rw [← erase k a,← erase k b]
    exact congrArg (fun t : Bool => if t then 1 else 0) (congrFun flags k)
  have indep := independent_of_profiles v (fun m => (word (letters m)).ne_zero) T χ eig sep
  simpa using indep.fintype_card_le_finrank

end KaplanskyIndex

end

section

namespace KaplanskyIndex

/-- A sufficiently small algebra cannot represent a diagonal Clifford system
with invertible scalar squares. -/
theorem no_frame_below_pow {K A I : Type*} [Field K] [NeZero (2 : K)] [Ring A]
    [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [Fintype I]
    (ev : Fintype.card I % 2 = 0) (bound : Module.finrank K A < 2 ^ Fintype.card I)
    (w : I → K) (nz : ∀ i, w i ≠ 0) :
    ¬ ∃ x : I → A, (∀ i, x i ^ 2 = algebraMap K A (w i)) ∧
        ∀ i j, i ≠ j → x i * x j = -(x j * x i) := by
  rintro ⟨x,sq,anti⟩
  have unit (i : I) : IsUnit (x i) := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [sq]
    exact (isUnit_iff_ne_zero.mpr (nz i)).map (algebraMap K A)
  exact (not_le_of_gt bound) (pow_card_le_finrank_of_anticommuting (K := K) ev
    (fun i => (unit i).unit) (fun i j ne => by simpa using anti i j ne))

end KaplanskyIndex

end

open scoped TensorProduct

/-- Transport the no-square conclusion from the iterated rational pencils to
the fraction field with the named multivariate coordinates. -/
theorem coordinate_pencil (r : ℕ) (K A : Type) [Field K] [NeZero (2 : K)]
    [Ring A] [Nontrivial A] [Algebra K A] [FiniteDimensional K A] [NoZeroDivisors A]
    (hbound : Module.finrank K A < 2 ^ (2 * r + 2)) (a : K) (ha : a ≠ 0)
    (c : Fin (2 * r + 1) → K) (hc : ∀ i, c i ≠ 0) :
    let R := MvPolynomial (Fin (2 * r + 1)) K
    let L := FractionRing R
    let δ : L := algebraMap K L a +
      ∑ i, algebraMap K L (c i) * (algebraMap R L (MvPolynomial.X i)) ^ 2
    NoZeroDivisors (L ⊗[K] A) ∧
      ∀ x : L ⊗[K] A, x * x ≠ algebraMap L _ δ := by
  dsimp only
  let R := MvPolynomial (Fin (2 * r + 1)) K
  let L := FractionRing R
  let δ : L := algebraMap K L a +
    ∑ i, algebraMap K L (c i) * (algebraMap R L (MvPolynomial.X i)) ^ 2
  obtain ⟨T, hT, algT, t, δT, hdom, hδT, ht, hextract⟩ :=
    KaplanskyTrans.pencil_induction (@KaplanskyTrans.frame_step) (2 * r + 1) K A a c
  let v : R →ₐ[K] T := MvPolynomial.aeval t
  have hv : Function.Injective v := ht
  let φ : L →ₐ[K] T := IsFractionRing.liftAlgHom hv
  have hX (i : Fin (2 * r + 1)) :
      φ (algebraMap R L (MvPolynomial.X i)) = t i := by
    simp only [φ, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X t i
  have hφδ : φ δ = δT := by
    rw [hδT]
    simp only [δ, map_add, map_sum, map_mul, map_pow, AlgHom.commutes, hX]
  let e : L ⊗[K] A →ₐ[K] T ⊗[K] A := Algebra.TensorProduct.map φ (AlgHom.id K A)
  have hinj : Function.Injective e :=
    TensorProduct.map_injective_of_flat_flat φ.toLinearMap (LinearMap.id (R := K) (M := A))
      φ.injective Function.injective_id
  let _ : NoZeroDivisors (T ⊗[K] A) := hdom
  refine ⟨Function.Injective.noZeroDivisors e hinj (map_zero e) (map_mul e), ?_⟩
  intro x hx
  have heδ : e (algebraMap L (L ⊗[K] A) δ) = algebraMap T (T ⊗[K] A) δT := by
    change e (δ ⊗ₜ[K] (1 : A)) = δT ⊗ₜ[K] (1 : A)
    simp [e, hφδ]
  have hsq : e x * e x = algebraMap T (T ⊗[K] A) δT := by
    rw [← map_mul, hx, heδ]
  obtain ⟨g, hg, hanti⟩ := hextract (e x) hsq
  apply KaplanskyIndex.no_frame_below_pow (K := K) (A := A) (I := Fin (2 * r + 2))
    (by rw [Fintype.card_fin]; omega) (by simpa using hbound) (Fin.cons a c)
    (Fin.cases ha hc)
  exact ⟨g, (by simpa only [pow_two] using hg), hanti⟩

end KarpenkoPencil

open scoped TensorProduct

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.H2 := by
  intro r _ K A _ _ _ _ _ _ _ hbound b hb_an
  dsimp only
  let R := MvPolynomial (Fin (2 * r + 1)) K
  let L := FractionRing R
  let pivot : Fin (2 * r + 3) := Fin.castSucc (Fin.last (2 * r + 1))
  let constant : Fin (2 * r + 3) := Fin.last (2 * r + 2)
  let factor : K := -(b pivot)⁻¹
  let a : K := factor * b constant
  let c (i : Fin (2 * r + 1)) : K := factor * b i.castSucc.castSucc
  let δ : L := - (algebraMap K L (b pivot))⁻¹ *
    (algebraMap K L (b constant) +
      ∑ i : Fin (2 * r + 1), algebraMap K L (b i.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X i)) ^ 2)
  let Q := QuadraticAlgebra L δ 0
  change NoZeroDivisors (Q ⊗[K] A)
  have hb :=
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.anisotropic_coeff_ne_zero b hb_an
  have hfactor : factor ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hb pivot))
  obtain ⟨hdom, hnosq⟩ := KarpenkoPencil.coordinate_pencil r K A hbound a
    (mul_ne_zero hfactor (hb constant)) c (fun i => mul_ne_zero hfactor (hb i.castSucc.castSucc))
  let B := L ⊗[K] A
  let _ : Nontrivial B :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right K L A
      (algebraMap K L).injective
  let _ : NoZeroDivisors B := hdom
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  letI : DivisionRing B := divisionRingOfFiniteDimensional L B
  have hδ : δ = algebraMap K L a +
      ∑ i, algebraMap K L (c i) * (algebraMap R L (MvPolynomial.X i)) ^ 2 := by
    simp only [δ, a, c, factor, map_mul, map_neg, map_inv₀, mul_add]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  have hnosq' (x : B) : x * x ≠ algebraMap L B δ := by
    rw [hδ]
    exact hnosq x
  let _ : Fact (∀ x : L, x ^ 2 ≠ δ + 0 * x) :=
    ⟨OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.quadric_radicand_not_sq_gen
      (2 * r) b hb⟩
  let _ : NoZeroDivisors (Q ⊗[L] B) :=
    (KarpenkoPencil.KaplanskyQuadric.nosquare_iff_quadratic_tensor (K := L) (D := B) δ).2
      hnosq'
  obtain ⟨e⟩ := KarpenkoPencil.KaplanskyTrans.noncomm_basechange K L Q A
  exact Function.Injective.noZeroDivisors e e.injective (map_zero e) (map_mul e)
