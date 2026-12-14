import OMAStatements.S_mo_224985

/-!
Apply the orbit polynomial to each coordinate symbol. This puts a pure
power of each coordinate in the Hilbert ideal. Group orbit sums of
bounded-degree monomials and these coordinate powers give a finite
presentation. The pairing weights the matching coefficients by their
multi-index factorial. In this pairing multiplication by a coordinate
is adjoint to ordinary partial differentiation. The inverse-system map
sends the dual of a monomial quotient basis to an explicit harmonic basis.
The final plane calculation checks the simultaneous-negation counterexample.
-/

noncomputable section
open OMA.S_mo_224985
namespace OMA.S_mo_224985

section
open Polynomial
open scoped Polynomial

variable {G R K : Type*} [Group G] [Fintype G] [CommRing R] [CommRing K]

variable [MulSemiringAction G R]

theorem nilpotent_coordinate (aug : R →+* K) (includeK : K →+* R)
    (sectionK : ∀ c, aug (includeK c) = c)
    (fixedK : ∀ (g : G) c, g • includeK c = includeK c)
    (y : R) (orb : ∀ g : G, aug (g • y) = 0) :
    y ^ Nat.card (G ⧸ MulAction.stabilizer G y) ∈ hilbertIdeal G aug := by
  classical
  let I := hilbertIdeal G aug
  let q : R →+* (R ⧸ I) := Ideal.Quotient.mk I
  let P := prodXSubSMul G R y
  let d := Fintype.card (G ⧸ MulAction.stabilizer G y)
  have same (r : R) (hr : ∀ g : G, g • r = r) : q r = q (includeK (aug r)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    apply Ideal.subset_span
    exact ⟨fun g => by rw [smul_sub,hr,fixedK],by simp [sectionK]⟩
  have reduced : P.map aug = (X : K[X])^d := by
    have hor (t : G ⧸ MulAction.stabilizer G y) : aug (MulAction.ofQuotientStabilizer G y t) = 0 := by
      obtain ⟨g,h⟩ := MulAction.ofQuotientStabilizer_mem_orbit G y t
      rw [← h,orb]
    simp [P,prodXSubSMul,Polynomial.map_prod,Polynomial.map_sub,hor,d]
  have lifted : P.map q = (P.map aug).map (q.comp includeK) := by
    ext i
    simp only [Polynomial.coeff_map,RingHom.comp_apply]
    exact same _ (fun g => prodXSubSMul.coeff G R y g i)
  have vanish := prodXSubSMul.eval G R y
  change P.eval y = 0 at vanish
  have hv : (P.map q).eval (q y) = 0 := by simp [vanish]
  rw [lifted,reduced] at hv
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  simpa [q,d,Nat.card_eq_fintype_card] using hv

end

section
open MvPolynomial Finset

variable {ι K : Type*} [Field K]

theorem monomial_overflow (I : Ideal (MvPolynomial ι K)) (d : ι → ℕ)
    (h : ∀ i, (X i : MvPolynomial ι K)^(d i) ∈ I)
    (u : ι →₀ ℕ) (c : K) (i : ι) (hi : d i ≤ u i) :
    monomial u c ∈ I := by
  have hs : Finsupp.single i (d i) ≤ u := Finsupp.single_le_iff.mpr hi
  have hz := I.mul_mem_left (monomial (u - Finsupp.single i (d i)) c) (h i)
  simpa only [← monomial_add_single,tsub_add_cancel_of_le hs] using hz

def boxPart [Fintype ι] (d : ι → ℕ) (p : MvPolynomial ι K) : MvPolynomial ι K := by
  classical exact ∑ u ∈ p.support, if ∀ i, u i < d i then monomial u (coeff u p) else 0

theorem box_representative [Fintype ι] (I : Ideal (MvPolynomial ι K)) (d : ι → ℕ)
    (h : ∀ i, (X i : MvPolynomial ι K)^(d i) ∈ I) (p : MvPolynomial ι K) :
    Ideal.Quotient.mk I (boxPart d p) = Ideal.Quotient.mk I p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [boxPart,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  split
  · rfl
  · rename_i hu
    push_neg at hu
    obtain ⟨i,hi⟩ := hu
    rw [map_zero, eq_comm,Ideal.Quotient.eq_zero_iff_mem]
    exact monomial_overflow I d h u (coeff u p) i hi

end

section
open MvPolynomial Finset
open scoped BigOperators

theorem weight_ne_zero {n : ℕ} (u : Ex n) : weight u ≠ 0 := by
  unfold weight
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem weight_succ {n : ℕ} (u : Ex n) (i : Fin n) :
    weight (u + Finsupp.single i 1) = ((u i : ℂ)+1) * weight u := by
  classical
  have step (j : Fin n) : ((u j + (Finsupp.single i (1:ℕ)) j).factorial : ℂ) =
      (if i = j then (u i : ℂ)+1 else 1) * ((u j).factorial : ℂ) := by
    by_cases h : i = j
    · subst j
      simp [Nat.factorial_succ]
    · simp [Finsupp.single_eq_of_ne (Ne.symm h),h]
  simp only [weight,Finsupp.add_apply,step,Finset.prod_mul_distrib]
  simp

theorem pair_mono {n : ℕ} (p : Poly n) (u : Ex n) :
    pair p (monomial u 1) = weight u * coeff u p := by
  change pair p ((basisMonomials (Fin n) ℂ) u) = _
  exact Module.Basis.constr_basis ..

theorem on_monomials {n : ℕ} {f g : Poly n →ₗ[ℂ] ℂ}
    (h : ∀ u, f (monomial u 1) = g (monomial u 1)) : f = g :=
  (basisMonomials (Fin n) ℂ).ext h

theorem pair_add {n : ℕ} (p h : Poly n) : pair (p+h) = pair p + pair h := by
  apply on_monomials
  intro u
  simp [pair_mono,mul_add]

theorem pair_smul {n : ℕ} (c : ℂ) (p : Poly n) : pair (c • p) = c • pair p := by
  apply on_monomials
  intro u
  simp [pair_mono,mul_left_comm]

theorem pair_injective {n : ℕ} : Function.Injective (pair (n:=n)) := by
  intro p h e
  ext u
  exact mul_left_cancel₀ (weight_ne_zero u) (by simpa [pair_mono] using DFunLike.congr_fun e (monomial u 1))

theorem pair_zero {n : ℕ} : pair (0 : Poly n) = 0 := by
  apply on_monomials
  simp [pair_mono]

theorem partial_pair {n : ℕ} (i : Fin n) (p r : Poly n) :
    pair (pderiv i p) r = pair p (r * X i) := by
  let f := (pair p).comp (LinearMap.mulRight ℂ (X i : Poly n))
  have hf : pair (pderiv i p) = f := by
    apply on_monomials
    intro u
    simp only [f,LinearMap.comp_apply,LinearMap.mulRight_apply]
    rw [show monomial u (1:ℂ) * X i = monomial (u + Finsupp.single i 1) 1 by simpa using (monomial_add_single (s:=u) (n:=i) (a:=(1:ℂ)) (e:=1)).symm, pair_mono,pair_mono,coeff_pderiv,weight_succ]
    ring
  exact DFunLike.congr_fun hf r

end

section
open MvPolynomial

theorem symbol_exists {n : ℕ} (q p : Poly n) :
    ∃ h : Poly n, ∀ r, pair h r = pair p (r*q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c • p,fun r => ?_⟩
    rw [mul_comm r,← smul_eq_C_mul,pair_smul,map_smul]
    rfl
  | add q t hq ht =>
    obtain ⟨a,ha⟩ := hq
    obtain ⟨b,hb⟩ := ht
    refine ⟨a+b,fun r => ?_⟩
    rw [pair_add,LinearMap.add_apply,ha,hb,mul_add,map_add]
  | mul_X q i hq =>
    obtain ⟨a,ha⟩ := hq
    refine ⟨pderiv i a,fun r => ?_⟩
    rw [partial_pair,ha]
    congr 1; ring

theorem adjoint {n : ℕ} (q p r : Poly n) : pair (differential q p) r = pair p (r*q) :=
  by classical
     unfold differential
     rw [dif_pos (symbol_exists q p)]
     exact (symbol_exists q p).choose_spec r

theorem differential_unique {n : ℕ} {q p h : Poly n}
    (hh : ∀ r, pair h r = pair p (r*q)) : differential q p = h := by
  apply pair_injective
  apply LinearMap.ext
  intro r
  exact (adjoint q p r).trans (hh r).symm

theorem differential_X {n : ℕ} (i : Fin n) (p : Poly n) :
    differential (X i) p = pderiv i p := differential_unique (partial_pair i p)

theorem differential_C {n : ℕ} (c : ℂ) (p : Poly n) :
    differential (C c) p = c • p := by
  apply differential_unique
  intro r
  rw [mul_comm r,← smul_eq_C_mul,pair_smul,map_smul]
  rfl

theorem differential_add {n : ℕ} (q t p : Poly n) :
    differential (q+t) p = differential q p + differential t p := by
  apply differential_unique
  intro r
  simp [pair_add,adjoint,mul_add]

theorem differential_mul {n : ℕ} (q t p : Poly n) :
    differential (q*t) p = differential q (differential t p) := by
  apply differential_unique
  intro r
  simp only [adjoint,mul_assoc]

theorem harmonic_ideal {n : ℕ} (G : Type*) [Group G] [MulSemiringAction G (Poly n)] (p : Poly n) :
    Harmonic G p ↔ ∀ q ∈ hilbertIdeal G (constantCoeff (σ:=Fin n) (R:=ℂ)), pair p q = 0 := by
  constructor
  · intro h
    let J : Ideal (Poly n) := {
      carrier := {q | ∀ r, pair p (r*q) = 0}
      zero_mem' := by simp
      add_mem' := by intro a b ha hb r; simp [mul_add,ha r,hb r]
      smul_mem' := by intro a b hb r; change pair p (r*(a*b)) = 0; rw [← mul_assoc]; exact hb _ }
    have hj : hilbertIdeal G (constantCoeff (σ:=Fin n) (R:=ℂ)) ≤ J := by
      apply Ideal.span_le.mpr
      intro q hq r
      rw [← adjoint,h q hq,pair_zero,LinearMap.zero_apply]
    intro q hq
    simpa using hj hq 1
  · intro h q hq
    apply pair_injective
    rw [pair_zero]
    apply LinearMap.ext
    intro r
    rw [adjoint]
    exact h _ (Ideal.mul_mem_left _ r (Ideal.subset_span hq))

theorem literal_harmonics {n : ℕ} (G : Type*) [Group G] [MulSemiringAction G (Poly n)]
    {p : Poly n} (h : ∀ q : Poly n, (∀ g : G, g • q = q) → differential q p = 0) : p = 0 := by
  have h1 := h 1 (fun g => smul_one g)
  rw [← map_one (C : ℂ →+* Poly n),differential_C,one_smul] at h1
  exact h1

end

section
open MvPolynomial Finset Module

theorem mem_exponents {n : ℕ} (d : Fin n → ℕ) (u : Ex n) :
    u ∈ exponents d ↔ ∀ i, u i < d i := by
  classical
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
    subst u
    exact fun i => (a i).isLt
  · intro h
    exact Finset.mem_image.mpr ⟨fun i => ⟨u i,h i⟩,Finset.mem_univ _,by ext i; rfl⟩

def dualPolynomial {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (L : (Poly n ⧸ I) →ₗ[ℂ] ℂ) : Poly n :=
  ∑ u ∈ exponents d, monomial u (L (Ideal.Quotient.mk I (monomial u 1)) / weight u)

theorem coeff_dual {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) (L : (Poly n ⧸ I) →ₗ[ℂ] ℂ) (u : Ex n) :
    coeff u (dualPolynomial I d L) = L (Ideal.Quotient.mk I (monomial u 1)) / weight u := by
  classical
  simp only [dualPolynomial,coeff_sum,coeff_monomial]
  by_cases h : u ∈ exponents d
  · simp [h]
  · have hn := (mem_exponents d u).not.mp h
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    have hz := (Ideal.Quotient.eq_zero_iff_mem).mpr (monomial_overflow I d hI u 1 i hi)
    simp [h,hz]

theorem pair_dual {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) (L : (Poly n ⧸ I) →ₗ[ℂ] ℂ) :
    pair (dualPolynomial I d L) = L.comp (Ideal.Quotient.mkₐ ℂ I).toLinearMap := by
  apply on_monomials
  intro u
  rw [pair_mono,coeff_dual I d hI]
  change _ = L (Ideal.Quotient.mk I (monomial u 1))
  field_simp [weight_ne_zero]

def quotientFunctional {n : ℕ} (I : Ideal (Poly n)) (p : Poly n)
    (h : ∀ q ∈ I, pair p q = 0) : (Poly n ⧸ I) →ₗ[ℂ] ℂ :=
  (I.restrictScalars ℂ).liftQ (pair p) h

theorem quotientFunctional_mk {n : ℕ} (I : Ideal (Poly n)) (p : Poly n)
    (h : ∀ q ∈ I, pair p q = 0) (q : Poly n) :
    quotientFunctional I p h (Ideal.Quotient.mk I q) = pair p q := rfl

theorem reconstruct {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) (p : Poly n) (h : ∀ q ∈ I, pair p q = 0) :
    dualPolynomial I d (quotientFunctional I p h) = p := by
  apply pair_injective
  rw [pair_dual I d hI]
  apply LinearMap.ext
  intro r
  exact quotientFunctional_mk I p h r

end

section
open MvPolynomial Module

def perpendicular {n : ℕ} (I : Ideal (Poly n)) : Submodule ℂ (Poly n) where
  carrier := {p | ∀ q ∈ I, pair p q = 0}
  zero_mem' := by simp [pair_zero]
  add_mem' := by intro a b ha hb q hq; simp [pair_add,ha q hq,hb q hq]
  smul_mem' := by intro c a ha q hq; simp [pair_smul,ha q hq]

def inverseSystem {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) :
    ((Poly n ⧸ I) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] perpendicular I where
  toFun L := ⟨dualPolynomial I d L, fun q hq => by
    rw [pair_dual I d hI]; change L (Ideal.Quotient.mk I q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq,map_zero]⟩
  invFun p := quotientFunctional I p.val p.prop
  left_inv L := by
    apply LinearMap.ext
    intro z
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun (pair_dual I d hI L) q
  right_inv p := Subtype.ext (reconstruct I d hI p.val p.prop)
  map_add' f g := by
    apply Subtype.ext
    apply pair_injective
    simp only [Submodule.coe_add, pair_add, pair_dual I d hI]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    apply pair_injective
    simp only [Submodule.coe_smul_of_tower, pair_smul, pair_dual I d hI]
    rfl

theorem classes_span {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) :
    Submodule.span ℂ (monomialClasses I d : Set (Poly n ⧸ I)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← box_representative I d hI p]
  simp only [boxPart,map_sum]
  refine Submodule.sum_mem _ fun u _ => ?_
  split
  · rename_i hu
    have hc : Ideal.Quotient.mk I (monomial u 1) ∈ Submodule.span ℂ (monomialClasses I d : Set (Poly n ⧸ I)) :=
      Submodule.subset_span (Finset.mem_image_of_mem _ ((mem_exponents d u).mpr hu))
    convert (Submodule.smul_mem _ (coeff u p) hc) using 1
    change (Ideal.Quotient.mkₐ ℂ I) (monomial u (coeff u p)) = coeff u p • (Ideal.Quotient.mkₐ ℂ I) (monomial u 1)
    rw [← map_smul (Ideal.Quotient.mkₐ ℂ I)]
    simp [smul_monomial]
  · simp

theorem finite_basis {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) :
    ∃ s : Finset (Poly n ⧸ I), s ⊆ monomialClasses I d ∧
      ∃ b : Basis s ℂ (Poly n ⧸ I), ∀ i : s, b i = i.val := by
  classical
  let candidates := monomialClasses I d
  obtain ⟨t,ht,hs,hi⟩ := exists_linearIndependent ℂ (candidates : Set (Poly n ⧸ I))
  have hf := candidates.finite_toSet.subset ht
  let s := hf.toFinset
  have hst : (s : Set (Poly n ⧸ I)) = t := hf.coe_toFinset
  refine ⟨s,fun _ ha => ht (hst ▸ ha),?_⟩
  have hlin : LinearIndependent ℂ (fun i : s => (i : Poly n ⧸ I)) := by
    change LinearIndepOn ℂ id (s : Set (Poly n ⧸ I)); rw [hst]; exact hi
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (fun i : s => (i : Poly n ⧸ I))) := by
    have hr : Set.range (fun i : s => (i : Poly n ⧸ I)) = (s : Set (Poly n ⧸ I)) := Set.ext fun y => ⟨fun ⟨i,hi⟩ => hi ▸ i.property,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
    rw [hr,hst,hs,classes_span I d hI]
  exact ⟨Basis.mk hlin hsp,fun _ => Basis.mk_apply _ _ _⟩

def harmonicBasis {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℂ (Poly n ⧸ I)) :
    Basis κ ℂ (perpendicular I) := b.dualBasis.map (inverseSystem I d hI)

theorem harmonicBasis_formula {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℂ (Poly n ⧸ I)) (i : κ) :
    (harmonicBasis I d hI b i : Poly n) =
      ∑ u ∈ exponents d, monomial u (b.repr (Ideal.Quotient.mk I (monomial u 1)) i / weight u) := by
  change dualPolynomial I d (b.dualBasis i) = _
  simp [dualPolynomial]

end

section
open MvPolynomial

theorem flip_X {n : ℕ} (i : Fin n) : flip n (X i) = -X i := by simp [flip]

theorem flip_C {n : ℕ} (c : ℂ) : flip n (C c) = C c := by simp [flip]

theorem flip_involution {n : ℕ} (p : Poly n) : flip n (flip n p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [flip_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [flip_X,hp]

def jet {n : ℕ} (i : Fin n) (q : Poly n) : ℂ := constantCoeff (pderiv i q)

theorem jet_neg {n : ℕ} (q : Poly n) (i : Fin n) : jet i (flip n q) = -jet i q := by
  have aug (r : Poly n) : constantCoeff (flip n r) = constantCoeff r := by
    induction r using MvPolynomial.induction_on with
    | C _ => simp [flip_C]
    | add _ _ h h' => simp [h,h']
    | mul_X _ j _ => simp [flip_X]
  induction q using MvPolynomial.induction_on with
  | C _ => simp [flip_C,jet]
  | add q r h h' => simpa [jet,neg_add,add_comm] using congrArg₂ (· + ·) h h'
  | mul_X q j _ => simp [jet,flip_X,pderiv_mul,aug]

theorem partial_firstOrder (a b c : ℂ) (i : Fin 2) :
    pderiv i (firstOrder a b c) = C (if i = 0 then b else c) := by
  fin_cases i <;> simp [firstOrder,pderiv_C_mul,pderiv_X,Pi.single_apply]

theorem differential_firstOrder (q : Poly 2) (a b c : ℂ) :
    differential q (firstOrder a b c) =
      firstOrder (constantCoeff q*a + jet 0 q*b + jet 1 q*c) (constantCoeff q*b) (constantCoeff q*c) := by
  induction q using MvPolynomial.induction_on generalizing a b c with
  | C k =>
    rw [differential_C]
    simp [firstOrder,jet,smul_eq_C_mul,mul_add,mul_assoc]
  | add q r h h' =>
    rw [differential_add,h,h']
    simp [firstOrder,jet,add_mul]
    ring
  | mul_X q i h =>
    rw [mul_comm q,differential_mul,differential_X]
    rw [h,partial_firstOrder]
    fin_cases i <;> simp [firstOrder,jet,pderiv_mul,pderiv_X,Pi.single_apply]

theorem constant_of_partials {n : ℕ} {p : Poly n} (h : ∀ i, pderiv i p = 0) :
    p = C (constantCoeff p) := by
  classical
  ext u
  by_cases hu : u = 0
  · subst u; simp [constantCoeff_eq]
  · obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      contrapose! hu; ext i; simp [hu]
    have hs : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.mpr (by omega)
    let v := u - Finsupp.single i 1
    have e : v + Finsupp.single i 1 = u := tsub_add_cancel_of_le hs
    have hz := congrArg (coeff v) (h i)
    simp only [coeff_pderiv,e,coeff_zero] at hz
    rw [coeff_C,if_neg (Ne.symm hu)]
    exact (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast Nat.succ_ne_zero (v i))

theorem firstOrder_of_seconds {p : Poly 2} (h : ∀ i j, pderiv i (pderiv j p) = 0) :
    p = firstOrder (constantCoeff p) (jet 0 p) (jet 1 p) := by
  let a := firstOrder (constantCoeff p) (jet 0 p) (jet 1 p)
  have hz : p-a = C (constantCoeff (p-a)) := by
    apply constant_of_partials
    intro i
    rw [map_sub,constant_of_partials (h · i)]
    change C (jet i p) - pderiv i (firstOrder _ _ _) = 0
    rw [partial_firstOrder]
    fin_cases i <;> simp
  have hc : constantCoeff (p-a) = 0 := by simp [a,firstOrder]
  rw [hc,map_zero,sub_eq_zero] at hz
  exact hz

theorem sign_plane (p : Poly 2) : signHarmonic p ↔ ∃ a b c, p = firstOrder a b c := by
  constructor
  · intro hp
    refine ⟨_,_,_,firstOrder_of_seconds (fun i j => ?_)⟩
    have hh := hp (X i * X j) (by simp [flip_X]) (by simp)
    simpa [differential_mul,differential_X] using hh
  · rintro ⟨a,b,c,rfl⟩ q hq h0
    have hj (i : Fin 2) : jet i q = 0 := by
      have hx := jet_neg q i
      rw [hq] at hx
      linear_combination (norm := ring_nf) (1/2:ℂ) * hx
    rw [differential_firstOrder]
    simp [h0,hj,firstOrder]

end

section
open MvPolynomial

def symbolMap (p : Poly 2) : Poly 2 →ₗ[ℂ] Poly 2 where
  toFun q := differential q p
  map_add' q r := differential_add q r p
  map_smul' c q := by
    rw [smul_eq_C_mul,differential_mul,differential_C]
    rfl

theorem first_jets (a b c : ℂ) : jet 0 (firstOrder a b c) = b ∧ jet 1 (firstOrder a b c) = c := by
  simp [jet,partial_firstOrder]

theorem no_single_generator {p : Poly 2} (hp : signHarmonic p) :
    ∃ h : Poly 2, signHarmonic h ∧
      h ∉ Submodule.span ℂ (Set.range (fun q : Poly 2 => differential q p)) := by
  classical
  obtain ⟨a,b,c,rfl⟩ := (sign_plane p).mp hp
  let f := symbolMap (firstOrder a b c)
  have hspan : Submodule.span ℂ (Set.range (fun q : Poly 2 => differential q (firstOrder a b c))) = LinearMap.range f := by
    change Submodule.span ℂ (LinearMap.range f : Set (Poly 2)) = _
    exact Submodule.span_eq _
  by_contra! hall
  have hm (u v : ℂ) : ∃ q : Poly 2, differential q (firstOrder a b c) = firstOrder 0 u v :=
    by
      change firstOrder 0 u v ∈ LinearMap.range f
      rw [← hspan]
      exact hall _ ((sign_plane _).mpr ⟨0,u,v,rfl⟩)
  obtain ⟨q,hq⟩ := hm 1 0
  obtain ⟨r,hr⟩ := hm 0 1
  rw [differential_firstOrder] at hq hr
  have hb : constantCoeff q*b = 1 := by simpa only [fun a b c => (first_jets a b c).1] using congrArg (jet 0) hq
  have hc : constantCoeff q*c = 0 := by simpa only [fun a b c => (first_jets a b c).2] using congrArg (jet 1) hq
  have hd : constantCoeff r*c = 1 := by simpa only [fun a b c => (first_jets a b c).2] using congrArg (jet 1) hr
  rcases mul_eq_zero.mp hc with h | h
  · simp [h] at hb
  · simp [h] at hd

end

section
open MvPolynomial Finset

variable {n : ℕ} {G : Type*} [Group G] [Fintype G] [MulSemiringAction G (Poly n)]

theorem homogeneous_orbit
    (fixed : ∀ (g : G) (c : ℂ), g • (C c : Poly n) = C c)
    (lin : ∀ (g : G) (i : Fin n), IsHomogeneous (g • (X i : Poly n)) 1)
    (g : G) (u : Ex n) : IsHomogeneous (g • (monomial u 1 : Poly n)) u.degree := by
  have iden (q : Poly n) : g • q = eval₂ C (fun i => g • (X i : Poly n)) q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [fixed]
    | add p q hp hq => simp [smul_add,hp,hq]
    | mul_X p i hp => simp [smul_mul',hp]
  rw [iden]
  simpa only [one_mul] using
    (isHomogeneous_monomial (1:ℂ) (show u.degree = u.degree from rfl)).eval₂ C
      (fun i => g • (X i : Poly n)) (isHomogeneous_C _) (lin g)

theorem aug_zero_of_degree {m : ℕ} {q : Poly n} (hq : IsHomogeneous q m) (hm : m ≠ 0) :
    constantCoeff q = 0 := by
  by_contra h
  have hs : (0 : Ex n) ∈ q.support := MvPolynomial.mem_support_iff.mpr (by simpa [constantCoeff_eq] using h)
  apply hm
  simpa using hq.degree_eq_sum_deg_support hs

theorem power_in_I
    (fixed : ∀ (g : G) (c : ℂ), g • (C c : Poly n) = C c)
    (lin : ∀ (g : G) (i : Fin n), IsHomogeneous (g • (X i : Poly n)) 1) (i : Fin n) :
    (X i : Poly n) ^ orbitSize G i ∈ hilbertIdeal G constantCoeff := by
  apply nilpotent_coordinate (G:=G) (R:=Poly n) (K:=ℂ) constantCoeff C (fun _ => by simp) fixed (X i)
  exact
    (fun g => aug_zero_of_degree (lin g i) one_ne_zero)

theorem orbitSum_fixed (q : Poly n) (g : G) : g • orbitSum G q = orbitSum G q := by
  simp only [orbitSum,Finset.smul_sum,← mul_smul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun z : G => z • q)

theorem high_degree_mem {I : Ideal (Poly n)} {d : Fin n → ℕ}
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) {q : Poly n} {m : ℕ}
    (hq : IsHomogeneous q m) (hm : ∑ i, d i < m) : q ∈ I := by
  classical
  rw [q.as_sum]
  refine I.sum_mem fun u hu => ?_
  have hu' : ∃ i, d i ≤ u i := by
    by_contra! h
    have hd : m = u.degree := hq.degree_eq_sum_deg_support hu
    have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).le)
    rw [Finsupp.degree_eq_sum] at hd
    omega
  obtain ⟨i,hi⟩ := hu'
  exact monomial_overflow I d hI u _ i hi

theorem finite_generators
    (fixed : ∀ (g : G) (c : ℂ), g • (C c : Poly n) = C c)
    (lin : ∀ (g : G) (i : Fin n), IsHomogeneous (g • (X i : Poly n)) 1) :
    Ideal.span (generators (n:=n) G : Set (Poly n)) = hilbertIdeal G constantCoeff := by
  classical
  let d := orbitSize (n:=n) G
  let U := (exponents (fun _ : Fin n => (∑ i, d i)+1)).erase 0
  let J := Ideal.span (generators (n:=n) G : Set (Poly n))
  have gen (r : Poly n) : r ∈ generators G ↔
      (∃ i, (X i : Poly n)^d i = r) ∨ ∃ u ∈ U, orbitSum G (monomial u 1) = r := by
    simp [generators,d,U]
  have powJ (i : Fin n) : (X i : Poly n)^d i ∈ J :=
    Ideal.subset_span ((gen _).mpr (.inl ⟨i,rfl⟩))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro r hr
    rcases (gen r).mp hr with ⟨i,rfl⟩ | ⟨u,hu,rfl⟩
    · exact power_in_I fixed lin i
    · apply Ideal.subset_span
      refine ⟨orbitSum_fixed _ ,?_⟩
      have hdeg : u.degree ≠ 0 := fun h => (Finset.mem_erase.mp hu).1 ((Finsupp.degree_eq_zero_iff _).mp h)
      simp [orbitSum,aug_zero_of_degree (homogeneous_orbit fixed lin _ u) hdeg]
  · apply Ideal.span_le.mpr
    rintro q ⟨hq,h0⟩
    have inJ (u : Ex n) (hu : u ≠ 0) : orbitSum G (monomial u (1:ℂ)) ∈ J := by
      by_cases h : u ∈ U
      · exact Ideal.subset_span ((gen _).mpr (.inr ⟨u,h,rfl⟩))
      · have hlarge : ¬ ∀ i, u i < (∑ j, d j)+1 := fun hlt =>
          h (Finset.mem_erase.mpr ⟨hu, (mem_exponents _ u).mpr hlt⟩)
        push_neg at hlarge
        obtain ⟨i,hi⟩ := hlarge
        have hm := Finsupp.le_degree i u
        exact J.sum_mem fun g _ => high_degree_mem powJ (homogeneous_orbit fixed lin g u) (by omega)
    have ht : orbitSum G q ∈ J := by
      have de (g : G) : g • q = ∑ u ∈ q.support, C (coeff u q) * (g • monomial u 1) := by
        conv_lhs => rw [q.as_sum]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc
          _ = g • (C (coeff u q) * monomial u 1) := by simp [C_mul_monomial]
          _ = _ := by rw [smul_mul',fixed]
      simp only [orbitSum,de]
      rw [Finset.sum_comm]
      refine J.sum_mem fun u hu => ?_
      rw [← Finset.mul_sum]
      apply J.mul_mem_left
      apply inJ
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp hu) (by simpa [constantCoeff_eq] using h0)
    have he : orbitSum G q = C (Fintype.card G : ℂ)*q := by
      simp [orbitSum,hq,nsmul_eq_mul]
    rw [he] at ht
    have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hq' := J.mul_mem_left (C ((Fintype.card G : ℂ)⁻¹)) ht
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at hq'
    exact hq'

end

section
open MvPolynomial Finset

theorem pair_monomial {n : ℕ} (p : Poly n) (u : Ex n) (c : ℂ) :
    pair p (monomial u c) = c*(weight u*coeff u p) := by
  rw [show monomial u c = c • monomial u (1:ℂ) by simp [smul_monomial],map_smul,pair_mono,smul_eq_mul]

theorem pair_product {n : ℕ} (p q : Poly n) (u : Ex n) :
    pair p (monomial u 1 * q) = ∑ v ∈ q.support, coeff v q * (weight (u+v)*coeff (u+v) p) := by
  conv_lhs => rw [q.as_sum]
  simp only [Finset.mul_sum,map_sum,monomial_mul,one_mul,pair_monomial]

theorem finite_system {n : ℕ} (G : Type*) [Group G] [Fintype G] [MulSemiringAction G (Poly n)]
    (fixed : ∀ (g : G) (c : ℂ), g • (C c : Poly n) = C c)
    (lin : ∀ (g : G) (i : Fin n), IsHomogeneous (g • (X i : Poly n)) 1) (p : Poly n) :
    Harmonic G p ↔
      p.support ⊆ exponents (orbitSize G) ∧
      ∀ q ∈ generators G, ∀ u ∈ exponents (orbitSize G),
        ∑ v ∈ q.support, coeff v q * (weight (u+v)*coeff (u+v) p) = 0 := by
  classical
  let d := orbitSize (n:=n) G
  let I := hilbertIdeal G (constantCoeff (σ:=Fin n) (R:=ℂ))
  have hI : ∀ i, (X i : Poly n)^d i ∈ I := power_in_I fixed lin
  have presentation := finite_generators (n:=n) (G:=G) fixed lin
  rw [harmonic_ideal]
  constructor
  · intro hp
    constructor
    · intro u hu
      by_contra hn
      have hh := (mem_exponents d u).not.mp hn
      push_neg at hh
      obtain ⟨i,hi⟩ := hh
      have hz := hp _ (monomial_overflow I d hI u 1 i hi)
      rw [pair_mono] at hz
      exact MvPolynomial.mem_support_iff.mp hu ((mul_eq_zero.mp hz).resolve_left (weight_ne_zero u))
    · intro q hq u _
      rw [← pair_product]
      have hi : q ∈ Ideal.span (↑(generators (n:=n) G) : Set (Poly n)) := Ideal.subset_span hq
      rw [presentation] at hi
      exact hp _ (I.mul_mem_left _ hi)
  · rintro ⟨hs,he⟩
    have rows (q : Poly n) (hq : q ∈ generators G) (u : Ex n) :
        pair p (monomial u 1 * q) = 0 := by
      rw [pair_product]
      by_cases hu : u ∈ exponents d
      · exact he q hq u hu
      · apply Finset.sum_eq_zero
        intro v _
        have hn : u+v ∉ p.support := by
          intro h
          apply hu
          exact (mem_exponents d _).mpr (fun i => lt_of_le_of_lt (by simp)
            ((mem_exponents d (u+v)).mp (hs h) i))
        simp [MvPolynomial.notMem_support_iff.mp hn]
    let J : Ideal (Poly n) := {
      carrier := {q | ∀ r, pair p (r*q) = 0}
      zero_mem' := by simp
      add_mem' := by intro a b ha hb r; simp [mul_add,ha r,hb r]
      smul_mem' := by intro a b hb r; change pair p (r*(a*b)) = 0; rw [← mul_assoc]; exact hb _ }
    have hj : I ≤ J := by
      apply presentation.ge.trans
      apply Ideal.span_le.mpr
      intro q hq
      change ∀ r, pair p (r*q) = 0
      let f := (pair p).comp (LinearMap.mulRight ℂ q)
      have hf : f = 0 := on_monomials (fun u => rows q hq u)
      intro r
      exact DFunLike.congr_fun hf r
    intro r hr
    simpa using hj hr 1

end

section
open MvPolynomial Module

theorem basis_spans {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    (hI : ∀ i, (X i : Poly n)^d i ∈ I) {κ : Type*} [Fintype κ]
    (b : Basis κ ℂ (Poly n ⧸ I)) :
    LinearIndependent ℂ (fromBasis I d b) ∧
    Submodule.span ℂ (Set.range (fromBasis I d b)) = perpendicular I := by
  classical
  let H := harmonicBasis I d hI b
  have he (i : κ) : ((H i).val : Poly n) = fromBasis I d b i := harmonicBasis_formula I d hI b i
  have he' : (perpendicular I).subtype ∘ H = fromBasis I d b := funext he
  constructor
  · rw [← he']
    exact H.linearIndependent.map' _ (Submodule.ker_subtype _)
  · rw [← he',Set.range_comp,← Submodule.map_span,H.span_eq,Submodule.map_top,Submodule.range_subtype]

end

end OMA.S_mo_224985

open OMA.S_mo_224985 MvPolynomial Module

theorem OMA.solution : type_of% @OMA.S_mo_224985.main := by
  refine ⟨?_,fun _ p i => differential_X i p,fun _ p q r c =>
    ⟨differential_C c p,differential_add q r p,differential_mul q r p⟩,
    fun p => ⟨flip_involution p,sign_plane p,no_single_generator⟩⟩
  intro n G _ _ _ fixed lin
  dsimp only
  let I := hilbertIdeal G (constantCoeff (σ:=Fin n) (R:=ℂ))
  let d := orbitSize (n:=n) G
  have hp : ∀ i, (X i : Poly n)^d i ∈ I := power_in_I fixed lin
  refine ⟨finite_generators fixed lin,hp,finite_system G fixed lin,?_,fun _ h => literal_harmonics G h⟩
  obtain ⟨s,hs,b,hb⟩ := finite_basis I d hp
  obtain ⟨hi,he⟩ := basis_spans I d hp b
  refine ⟨s,hs,b,hb,hi,fun p => ?_⟩
  rw [he]
  exact (harmonic_ideal G p).symm
