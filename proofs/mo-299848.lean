import OMAStatements.S_mo_299848
import Mathlib

-- Problem: mo-299848
-- Upstream: https://mathoverflow.net/questions/299848
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_299848
open OMA.S_mo_299848
open scoped BigOperators

variable {k : Type*} [Field k]
variable {n : ℤ}

abbrev total (a : Fin 3 → ℤ) : ℤ := a 0 + a 1 + a 2

noncomputable def mono (a : Fin 3 → ℤ) (c : k) (ha : total a = n) : cechC2 k n :=
  ⟨AddMonoidAlgebra.single a c, by
    intro b hb
    by_cases he : b = a
    · simpa [he, total] using ha
    · exact False.elim (hb (by rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne he))⟩

theorem cochain_ind (P : cechC2 k n → Prop)
    (hz : P 0) (hadd : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ a c ha, P (mono a c ha)) (x : cechC2 k n) : P x := by
  classical
  let f : (Fin 3 → ℤ) →₀ k := x.1.coeff
  have h : ∀ a ∈ f.support, total a = n := fun a ha => x.2 a (Finsupp.mem_support_iff.mp ha)
  let m (a : Fin 3 → ℤ) : cechC2 k n :=
    if ha : total a = n then mono a (f a) ha else 0
  have hm : ∀ a, P (m a) := by
    intro a
    unfold m
    split
    · exact hs _ _ _
    · exact hz
  have he : (∑ a ∈ f.support, m a) = x := by
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro b
    change ((∑ a ∈ f.support, m a).1 : Laurent3 k).coeff b = f b
    rw [Submodule.coe_sum]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    change (∑ a ∈ f.support, (m a).1.coeff b) = f b
    calc
      _ = ∑ a ∈ f.support, (Finsupp.single a (f a)) b := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [m, h a ha, mono, AddMonoidAlgebra.coeff_single]
      _ = f b := by
        simpa only [Finsupp.sum, Finsupp.finsetSum_apply] using congrArg (fun g : (Fin 3 → ℤ) →₀ k => g b) (Finsupp.sum_single f)
  rw [← he]
  exact Finset.sum_induction _ _ hadd hz (fun a _ => hm a)

noncomputable def negMap : cechC2 k n →ₗ[k] (NegTriples n →₀ k) where
  toFun x := Finsupp.subtypeDomain _ x.1.coeff
  map_add' x y := by ext a; rfl
  map_smul' c x := by ext a; rfl

theorem negMap_apply (x : cechC2 k n) (a : NegTriples n) :
    negMap x a = x.1.coeff a.1 := rfl

theorem negMap_mono (a : Fin 3 → ℤ) (c : k) (ha : total a = n) (b : NegTriples n) :
    negMap (mono a c ha) b = if b.1 = a then c else 0 := by
  classical
  rw [negMap_apply]
  simp [mono, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]

theorem range_eq_ker : LinearMap.range (cechDelta1 k n) = (negMap (k:=k) (n:=n)).ker := by
  classical
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    ext a
    rw [negMap_apply]
    have h0 : y.1.1.1.coeff a.1 = 0 := by
      by_contra h
      exact (not_le_of_gt a.2.1) (y.1.2 _ h)
    have h1 : y.2.1.1.1.coeff a.1 = 0 := by
      by_contra h
      exact (not_le_of_gt a.2.2.1) (y.2.1.2 _ h)
    have h2 : y.2.2.1.1.coeff a.1 = 0 := by
      by_contra h
      exact (not_le_of_gt a.2.2.2.1) (y.2.2.2 _ h)
    change y.1.1.1.coeff a.1 - y.2.1.1.1.coeff a.1 + y.2.2.1.1.coeff a.1 = 0
    simp [h0,h1,h2]
  · intro x hx
    let f (a : Fin 3 → ℤ) : cechC2 k n :=
      if ha : total a = n then mono a (x.1.coeff a) ha else 0
    have he : (∑ a ∈ x.1.coeff.support, f a) = x := by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro b
      rw [Submodule.coe_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      change (∑ a ∈ x.1.coeff.support, (f a).1.coeff b) = x.1.coeff b
      calc
        _ = ∑ a ∈ x.1.coeff.support, (Finsupp.single a (x.1.coeff a)) b := by
          apply Finset.sum_congr rfl
          intro a ha
          have hd : total a = n := x.2 a (Finsupp.mem_support_iff.mp ha)
          simp [f, hd, mono, AddMonoidAlgebra.coeff_single]
        _ = x.1.coeff b := by simpa only [Finsupp.sum, Finsupp.finsetSum_apply] using congrArg (fun g : (Fin 3 → ℤ) →₀ k => g b) (Finsupp.sum_single x.1.coeff)
    rw [← he]
    apply Submodule.sum_mem
    intro a ha
    have hd : total a = n := x.2 a (Finsupp.mem_support_iff.mp ha)
    have hn : ¬ (a 0 < 0 ∧ a 1 < 0 ∧ a 2 < 0) := by
      intro hn
      have hz := congrArg (fun z : NegTriples n →₀ k => z ⟨a, hn.1, hn.2.1, hn.2.2, hd⟩) (LinearMap.mem_ker.mp hx)
      exact Finsupp.mem_support_iff.mp ha hz
    simp only [f, dif_pos hd]
    have hc (i : Fin 3) (hi : 0 ≤ a i) : mono a (x.1.coeff a) hd ∈ cechC1Comp k n i := by
      intro b hb
      by_cases h : b = a
      · simpa [h] using hi
      · exact False.elim (hb (by simp [mono, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h]))
    by_cases h0 : 0 ≤ a 0
    · exact ⟨(⟨_, hc 0 h0⟩,0,0), by simp [cechDelta1]⟩
    by_cases h1 : 0 ≤ a 1
    · exact ⟨(0,-⟨_, hc 1 h1⟩,0), by simp [cechDelta1]⟩
    have h2 : 0 ≤ a 2 := by omega
    exact ⟨(0,0,⟨_, hc 2 h2⟩), by simp [cechDelta1]⟩

theorem negMap_surj : Function.Surjective (negMap (k:=k) (n:=n)) := by
  intro f
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x+y, by rw [map_add,hx,hy]⟩
  | single a c =>
    refine ⟨mono a.1 c a.2.2.2.2, ?_⟩
    ext b
    classical
    rw [negMap_mono, Finsupp.single_apply]
    congr 1
    exact propext (eq_comm.trans Subtype.ext_iff.symm)

noncomputable def negEquiv : H2P2 k n ≃ₗ[k] (NegTriples n →₀ k) :=
  LinearEquiv.ofBijective ((LinearMap.range (cechDelta1 k n)).liftQ negMap (le_of_eq range_eq_ker)) (by
    constructor
    · intro x y h
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        induction y using Submodule.Quotient.induction_on with
        | _ y =>
          apply (Submodule.Quotient.eq _).2
          rw [range_eq_ker, LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact h
    · intro y
      obtain ⟨x,hx⟩ := negMap_surj y
      exact ⟨Submodule.Quotient.mk x,hx⟩)

theorem negEquiv_mk (x : cechC2 k n) : negEquiv (Submodule.Quotient.mk x) = negMap x := rfl

theorem negEquiv_basis (a : NegTriples n) :
    negEquiv (basisH2 k n a) = Finsupp.single a 1 := by
  rw [basisH2, negEquiv_mk]
  ext b
  classical
  change (Finsupp.single a.1 (1:k)) b.1 = _
  rw [Finsupp.single_apply, Finsupp.single_apply]
  congr 1
  exact propext Subtype.ext_iff.symm

end OMA.Aux_mo_299848

namespace OMA.Aux_mo_299848
open OMA.S_mo_299848
variable {k : Type*} [Field k]
variable {n : ℤ}

def expHom : (Fin 3 →₀ ℕ) →+ (Fin 3 → ℤ) where
  toFun a i := a i
  map_zero' := rfl
  map_add' a b := by ext i; simp

theorem exp_inj : Function.Injective expHom := by
  intro a b h
  ext i
  have hi := congrFun h i
  change (a i : ℤ) = (b i : ℤ) at hi
  exact_mod_cast hi

theorem exp_range (a : Fin 3 → ℤ) : a ∈ Set.range expHom ↔ ∀ i, 0 ≤ a i := by
  constructor
  · rintro ⟨b,rfl⟩ i
    exact Int.natCast_nonneg _
  · intro h
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat), ?_⟩
    ext i
    change ((Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat)) i : ℤ) = a i
    simp [Int.toNat_of_nonneg (h i)]

theorem mv_eq : mvToLaurent k = AddMonoidAlgebra.mapDomainRingHom k expHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change (mvToLaurent k) (MvPolynomial.C c) = _
    rw [mvToLaurent, MvPolynomial.eval₂Hom_C]
    change AddMonoidAlgebra.single 0 c = AddMonoidAlgebra.mapDomain expHom (AddMonoidAlgebra.single 0 c)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  · intro i
    rw [mvToLaurent, MvPolynomial.eval₂Hom_X']
    change AddMonoidAlgebra.single (Pi.single i 1) 1 = AddMonoidAlgebra.mapDomain expHom (AddMonoidAlgebra.single (Finsupp.single i 1) 1)
    rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    ext j
    by_cases h : i = j <;> simp [expHom, h, eq_comm]

theorem mv_coeff (f : MvPolynomial (Fin 3) k) (a : Fin 3 → ℤ) :
    (mvToLaurent k f).coeff a =
      if (∀ i, 0 ≤ a i) then f.coeff (Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat)) else 0 := by
  classical
  rw [mv_eq]
  change (Finsupp.mapDomain expHom (AddMonoidAlgebra.coeff f)) a = _
  by_cases h : ∀ i, 0 ≤ a i
  · rw [if_pos h]
    let b : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat)
    have hb : expHom b = a := by
      ext i
      change (b i : ℤ) = a i
      simp [b, Int.toNat_of_nonneg (h i)]
    rw [← hb, Finsupp.mapDomain_apply exp_inj]
    congr 1
  · rw [if_neg h]
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ha => h ((exp_range a).mp ha))

theorem mv_support (f : MvPolynomial (Fin 3) k) (d : ℕ) (hf : f.IsHomogeneous d)
    (a : Fin 3 → ℤ) (ha : (mvToLaurent k f).coeff a ≠ 0) :
    total a = d ∧ ∀ i, 0 ≤ a i := by
  classical
  rw [mv_coeff] at ha
  split at ha
  next h =>
    refine ⟨?_, h⟩
    let b : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (a i).toNat)
    have hh := hf.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr ha)
    change d = b.sum (fun _ x => x) at hh
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hh
    have hb (i : Fin 3) : (b i : ℤ) = a i := by simp [b, Int.toNat_of_nonneg (h i)]
    have hc : (d : ℤ) = (b 0 : ℤ) + (b 1 : ℤ) + (b 2 : ℤ) := by exact_mod_cast hh
    rw [hb,hb,hb] at hc
    exact hc.symm
  next => exact False.elim (ha rfl)

theorem mul_support (x y : Laurent3 k) (a : Fin 3 → ℤ)
    (ha : (x*y).coeff a ≠ 0) :
    ∃ b c, x.coeff b ≠ 0 ∧ y.coeff c ≠ 0 ∧ b+c = a := by
  classical
  rw [AddMonoidAlgebra.coeff_mul] at ha
  by_contra hh
  apply ha
  apply Finset.sum_eq_zero
  intro b hb
  apply Finset.sum_eq_zero
  intro c hc
  change (if b+c=a then x.coeff b*y.coeff c else 0) = 0
  rw [if_neg]
  exact fun he => hh ⟨b,c,Finsupp.mem_support_iff.mp hb,Finsupp.mem_support_iff.mp hc,he⟩

theorem laurentChar (p : ℕ) [CharP k p] : CharP (Laurent3 k) p :=
  charP_of_injective_ringHom (f := (AddMonoidAlgebra.singleZeroRingHom : k →+* Laurent3 k))
    (fun _ _ h => by
      have he := congrArg (fun x : Laurent3 k => x.coeff 0) h
      change (AddMonoidAlgebra.single (0 : Fin 3 → ℤ) _).coeff 0 = (AddMonoidAlgebra.single (0 : Fin 3 → ℤ) _).coeff 0 at he
      simpa [AddMonoidAlgebra.coeff_single] using he) p

end OMA.Aux_mo_299848

namespace OMA.Aux_mo_299848
open OMA.S_mo_299848
variable {k : Type*} [Field k]
variable {p d : ℕ} [CharP k p]

theorem pow_support (hp : p.Prime) (x : Laurent3 k)
    (a : Fin 3 → ℤ) (ha : (x^p).coeff a ≠ 0) :
    ∃ b, x.coeff b ≠ 0 ∧ p • b = a := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let _ := laurentChar (k:=k) p
  have he : x^p = ∑ b ∈ x.coeff.support, AddMonoidAlgebra.single (p • b) (x.coeff b ^ p) := by
    conv_lhs =>
      rw [← AddMonoidAlgebra.sum_coeff_single x]
    change (frobenius (Laurent3 k) p) (∑ b ∈ x.coeff.support, AddMonoidAlgebra.single b (x.coeff b)) = _
    rw [map_sum]
    simp only [frobenius_def, AddMonoidAlgebra.single_pow]
  rw [he, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at ha
  by_contra h
  apply ha
  apply Finset.sum_eq_zero
  intro b hb
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  exact fun he => h ⟨b,Finsupp.mem_support_iff.mp hb,he⟩

theorem twist_support (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d)
    (g : Laurent3 k) (a : Fin 3 → ℤ) (ha : (frobTwistVal k p f g).coeff a ≠ 0) :
    ∃ b c, total b = (d : ℤ)*(p-1 : ℕ) ∧ (∀ i, 0 ≤ b i) ∧ g.coeff c ≠ 0 ∧ b + p • c = a := by
  unfold frobTwistVal at ha
  obtain ⟨b,e,hb,he,hbe⟩ := mul_support _ _ _ ha
  rw [← map_pow] at hb
  obtain ⟨ht,hn⟩ := mv_support _ _ (hf.pow (p-1)) _ hb
  obtain ⟨c,hc,rfl⟩ := pow_support hp _ _ he
  exact ⟨b,c,by exact_mod_cast ht,hn,hc,hbe⟩

theorem twist_mem (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d)
    (g : cechC2 k (-(d:ℤ))) : frobTwistVal k p f g.1 ∈ cechC2 k (-(d:ℤ)) := by
  intro a ha
  obtain ⟨b,c,hb,_,hc,he⟩ := twist_support hp f hf _ _ ha
  have hct : total c = -(d:ℤ) := g.2 _ hc
  have h : (p-1:ℕ) + 1 = p := Nat.sub_add_cancel hp.pos
  have hp' : ((p-1:ℕ):ℤ) = (p:ℤ)-1 := by omega
  rw [← he]
  change (b 0 + (p:ℤ)*c 0) + (b 1 + (p:ℤ)*c 1) + (b 2 + (p:ℤ)*c 2) = _
  change b 0 + b 1 + b 2 = _ at hb
  change c 0 + c 1 + c 2 = _ at hct
  rw [hp'] at hb
  linear_combination hb + (p:ℤ)*hct

noncomputable def twistAdd (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d) :
    cechC2 k (-(d:ℤ)) →+ cechC2 k (-(d:ℤ)) where
  toFun g := ⟨_,twist_mem hp f hf g⟩
  map_zero' := by
    apply Subtype.ext
    change frobTwistVal k p f 0 = 0
    simp [frobTwistVal, hp.ne_zero]
  map_add' x y := by
    let : Fact p.Prime := ⟨hp⟩
    let _ := laurentChar (k:=k) p
    apply Subtype.ext
    change frobTwistVal k p f (x.1+y.1) = frobTwistVal k p f x.1 + frobTwistVal k p f y.1
    simp [frobTwistVal, add_pow_char _ _ p, mul_add]

theorem twist_preserves (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d)
    (g : cechC2 k (-(d:ℤ))) (hg : g ∈ LinearMap.range (cechDelta1 k (-(d:ℤ)))) :
    twistAdd hp f hf g ∈ LinearMap.range (cechDelta1 k (-(d:ℤ))) := by
  rw [range_eq_ker, LinearMap.mem_ker] at hg ⊢
  ext a
  rw [negMap_apply]
  change (frobTwistVal k p f g.1).coeff a.1 = 0
  by_contra ha
  obtain ⟨b,c,hb,hn,hc,he⟩ := twist_support hp f hf _ _ ha
  have hcn (i : Fin 3) (hi : a.1 i < 0) : c i < 0 := by
    have hh := congrFun he i
    change b i + (p:ℤ)*c i = a.1 i at hh
    by_contra h
    have h0 : 0 ≤ (p:ℤ)*c i := mul_nonneg (Int.natCast_nonneg _) (by omega)
    linarith [hn i]
  let t : NegTriples (-(d:ℤ)) := ⟨c,hcn 0 a.2.1,hcn 1 a.2.2.1,hcn 2 a.2.2.2.1,g.2 _ hc⟩
  exact hc (congrArg (fun z : NegTriples (-(d:ℤ)) →₀ k => z t) hg)

noncomputable def phi (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d) :
    H2P2 k (-(d:ℤ)) →+ H2P2 k (-(d:ℤ)) :=
  QuotientAddGroup.lift (LinearMap.range (cechDelta1 k (-(d:ℤ)))).toAddSubgroup
    (((LinearMap.range (cechDelta1 k (-(d:ℤ)))).mkQ).toAddMonoidHom.comp (twistAdd hp f hf))
    (by
      intro g hg
      change Submodule.Quotient.mk (twistAdd hp f hf g) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (twist_preserves hp f hf g hg))

theorem phi_mk (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d)
    (g : cechC2 k (-(d:ℤ))) :
    phi hp f hf (Submodule.Quotient.mk g) = Submodule.Quotient.mk ⟨_,twist_mem hp f hf g⟩ := rfl

theorem phi_smul (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d)
    (c : k) (x : H2P2 k (-(d:ℤ))) : phi hp f hf (c • x) = c^p • phi hp f hf x := by
  induction x using Submodule.Quotient.induction_on with
  | _ g =>
    rw [← Submodule.Quotient.mk_smul, phi_mk, phi_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    change frobTwistVal k p f (c • g.1) = c^p • frobTwistVal k p f g.1
    simp [frobTwistVal, Algebra.smul_def, mul_pow, mul_left_comm]

end OMA.Aux_mo_299848

namespace OMA.Aux_mo_299848
open OMA.S_mo_299848
variable {k : Type*} [Field k]
variable {n : ℤ}

theorem equiv_unique (e : H2P2 k n ≃ₗ[k] (NegTriples n →₀ k))
    (he : ∀ t, e (basisH2 k n t) = Finsupp.single t 1) (x : H2P2 k n) :
    e x = negEquiv x := by
  obtain ⟨y,rfl⟩ := negEquiv.symm.surjective x
  simp only [LinearEquiv.apply_symm_apply]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy,hz]
  | single a c =>
    have ha : negEquiv.symm (Finsupp.single a (1:k)) = basisH2 k n a :=
      negEquiv.symm_apply_eq.mpr (negEquiv_basis a).symm
    have hc : Finsupp.single a c = c • Finsupp.single a (1:k) := by
      ext b
      classical
      simp [Finsupp.single_apply]
    rw [hc,map_smul,map_smul,ha,he]

variable {p d : ℕ} [CharP k p]

theorem phi_entry (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d)
    (a b : NegTriples (-(d:ℤ))) :
    negEquiv (phi hp f hf (basisH2 k (-(d:ℤ)) a)) b = hasseWittEntry k p d f b a := by
  classical
  rw [basisH2,phi_mk,negEquiv_mk,negMap_apply]
  change (frobTwistVal k p f (AddMonoidAlgebra.single a.1 1)).coeff b.1 = _
  unfold frobTwistVal
  rw [AddMonoidAlgebra.single_pow, one_pow, ← map_pow]
  have h : b.1 = (fun i => b.1 i - (p:ℤ)*a.1 i) + p • a.1 := by
    ext i
    change b.1 i = b.1 i - (p:ℤ)*a.1 i + (p:ℤ)*a.1 i
    ring
  conv_lhs => rw [h]
  rw [AddMonoidAlgebra.coeff_mul_single_add, mul_one, mv_coeff]
  unfold hasseWittEntry
  congr 1
  exact propext (by simp)

theorem fold_zero (hp : p.Prime) (L : MvPolynomial (Fin 3) k) (_hL : L.IsHomogeneous 1)
    (Φ : H2P2 k (-(p:ℤ)) →+ H2P2 k (-(p:ℤ)))
    (hmem : ∀ g : cechC2 k (-(p:ℤ)), frobTwistVal k p (L^p) g.1 ∈ cechC2 k (-(p:ℤ)))
    (hΦ : ∀ g : cechC2 k (-(p:ℤ)), Φ (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ⟨_,hmem g⟩)
    (x : H2P2 k (-(p:ℤ))) : Φ x = 0 := by
  classical
  induction x using Submodule.Quotient.induction_on with
  | _ g =>
    rw [hΦ,Submodule.Quotient.mk_eq_zero,range_eq_ker,LinearMap.mem_ker]
    ext a
    rw [negMap_apply]
    change (frobTwistVal k p (L^p) g.1).coeff a.1 = 0
    by_contra ha
    unfold frobTwistVal at ha
    rw [map_pow, ← pow_mul, mul_comm p (p-1), pow_mul, ← mul_pow] at ha
    obtain ⟨b,hb,he⟩ := pow_support hp _ _ ha
    have hneg (i : Fin 3) (hi : a.1 i < 0) : b i ≤ -1 := by
      have hh := congrFun he i
      change (p:ℤ)*b i = a.1 i at hh
      by_contra h
      have h0 : 0 ≤ (p:ℤ)*b i := mul_nonneg (Int.natCast_nonneg _) (by omega)
      omega
    have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
    have hbound (i : Fin 3) (hi : a.1 i < 0) : a.1 i ≤ -(p:ℤ) := by
      have hh := congrFun he i
      change (p:ℤ)*b i = a.1 i at hh
      have h := mul_le_mul_of_nonneg_left (hneg i hi) hp'.le
      linarith
    have ht := a.2.2.2.2
    linarith [hbound 0 a.2.1,hbound 1 a.2.2.1,hbound 2 a.2.2.2.1]

end OMA.Aux_mo_299848

namespace OMA.Aux_mo_299848
open OMA.S_mo_299848

noncomputable def ss : MvPolynomial (Fin 3) (ZMod 3) :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3

noncomputable def ord : MvPolynomial (Fin 3) (ZMod 3) :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

def e0 : NegTriples (-3) := ⟨fun _ => -1, by decide⟩

theorem ss_hom : ss.IsHomogeneous 3 := by
  apply MvPolynomial.IsHomogeneous.add
  · apply MvPolynomial.IsHomogeneous.add
    all_goals exact (MvPolynomial.isHomogeneous_X _ _).pow 3
  · exact (MvPolynomial.isHomogeneous_X _ _).pow 3

theorem ord_hom : ord.IsHomogeneous 3 := by
  apply MvPolynomial.IsHomogeneous.add ss_hom
  exact ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).mul (MvPolynomial.isHomogeneous_X _ _)

theorem e0_unique (a : NegTriples (-3)) : a = e0 := by
  apply Subtype.ext
  ext i
  have h0 := a.2.1
  have h1 := a.2.2.1
  have h2 := a.2.2.2.1
  have ht := a.2.2.2.2
  fin_cases i
  · change a.1 0 = -1; omega
  · change a.1 1 = -1; omega
  · change a.1 2 = -1; omega

theorem mv_X (i : Fin 3) :
    mvToLaurent (ZMod 3) (MvPolynomial.X i) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by
  simp [mvToLaurent]

theorem ss_image :
    mvToLaurent (ZMod 3) ss =
    AddMonoidAlgebra.single (Pi.single (0 : Fin 3) (3 : ℤ)) 1 +
    AddMonoidAlgebra.single (Pi.single (1 : Fin 3) (3 : ℤ)) 1 +
    AddMonoidAlgebra.single (Pi.single (2 : Fin 3) (3 : ℤ)) 1 := by
  simp only [ss,map_add,map_pow,mv_X,AddMonoidAlgebra.single_pow,one_pow]
  congr 2 <;> congr 1 <;> decide

theorem ord_image :
    mvToLaurent (ZMod 3) ord =
    mvToLaurent (ZMod 3) ss + AddMonoidAlgebra.single (fun _ => 1) 1 := by
  change mvToLaurent (ZMod 3) (ss + _) = _
  rw [map_add]
  simp only [map_mul,mv_X,AddMonoidAlgebra.single_mul_single,mul_one]
  congr 2
  decide

theorem ss_coeff :
    ((mvToLaurent (ZMod 3) ss)^2).coeff (fun _ => 2) = 0 := by
  rw [ss_image,pow_two]
  simp only [mul_add,add_mul,AddMonoidAlgebra.single_mul_single,mul_one,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  simp (disch := decide) only [if_neg, add_zero]

theorem ord_coeff :
    ((mvToLaurent (ZMod 3) ord)^2).coeff (fun _ => 2) = 1 := by
  rw [ord_image,ss_image,pow_two]
  simp only [mul_add,add_mul,AddMonoidAlgebra.single_mul_single,mul_one,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  simp (disch := decide) only [if_neg, if_pos, zero_add, add_zero]

theorem cubic_entry (f : MvPolynomial (Fin 3) (ZMod 3)) (hf : f.IsHomogeneous 3) :
    negEquiv (phi (p:=3) (by decide) f hf (basisH2 (ZMod 3) (-3) e0)) e0 =
    ((mvToLaurent (ZMod 3) f)^2).coeff (fun _ => 2) := by
  classical
  rw [basisH2,phi_mk,negEquiv_mk,negMap_apply]
  change (frobTwistVal (ZMod 3) 3 f (AddMonoidAlgebra.single e0.1 1)).coeff e0.1 = _
  unfold frobTwistVal
  rw [AddMonoidAlgebra.single_pow,one_pow]
  have h : e0.1 = (fun _ => 2) + 3 • e0.1 := by decide
  nth_rw 2 [h]
  rw [AddMonoidAlgebra.coeff_mul_single_add,mul_one]

theorem phi_unique {k : Type*} [Field k] {p d : ℕ} [CharP k p]
    (hp : p.Prime) (f : MvPolynomial (Fin 3) k) (hf : f.IsHomogeneous d)
    (Φ : H2P2 k (-(d:ℤ)) →+ H2P2 k (-(d:ℤ)))
    (hmem : ∀ g : cechC2 k (-(d:ℤ)), frobTwistVal k p f g.1 ∈ cechC2 k (-(d:ℤ)))
    (hΦ : ∀ g : cechC2 k (-(d:ℤ)), Φ (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk ⟨_,hmem g⟩)
    (x : H2P2 k (-(d:ℤ))) : Φ x = phi hp f hf x := by
  induction x using Submodule.Quotient.induction_on with
  | _ g => rw [hΦ,phi_mk]

theorem cubic_result :
    basisH2 (ZMod 3) (-3) e0 ≠ 0 ∧
    phi (p:=3) (by decide) ord ord_hom (basisH2 (ZMod 3) (-3) e0) = basisH2 (ZMod 3) (-3) e0 ∧
    phi (p:=3) (by decide) ss ss_hom (basisH2 (ZMod 3) (-3) e0) = 0 := by
  constructor
  · intro h
    have hh := congrArg (fun x => negEquiv x e0) h
    simp [negEquiv_basis] at hh
  constructor
  · apply negEquiv.injective
    ext a
    rw [e0_unique a, cubic_entry,ord_coeff]
    change 1 = negEquiv (basisH2 (ZMod 3) (-3) e0) e0
    simp [negEquiv_basis]
  · apply negEquiv.injective
    ext a
    rw [e0_unique a,cubic_entry,ss_coeff]
    simp

end OMA.Aux_mo_299848

open OMA.S_mo_299848 OMA.Aux_mo_299848 in
theorem OMA.solution : type_of% @OMA.S_mo_299848.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k _ n
    refine ⟨⟨negEquiv,negEquiv_basis⟩,?_⟩
    intro hn
    have : IsEmpty (NegTriples n) := ⟨fun ⟨a,h0,h1,h2,ht⟩ => by omega⟩
    exact negEquiv.injective.subsingleton
  · intro k _ p _ hp d f hf
    refine ⟨?_,⟨phi hp f hf,twist_mem hp f hf,phi_mk hp f hf,phi_smul hp f hf,?_⟩⟩
    · intro g
      unfold frobTwistVal
      rw [mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel hp.pos]
    · intro e he a b
      rw [equiv_unique e he,phi_entry]
  · intro k _ p _ hp L hL
    refine ⟨by simpa using hL.pow p,?_⟩
    exact fold_zero hp L hL
  · change ord.IsHomogeneous 3 ∧ ss.IsHomogeneous 3 ∧ _
    refine ⟨ord_hom,ss_hom,cubic_result.1,?_,?_⟩
    · intro Φ hmem hΦ
      change Φ (basisH2 (ZMod 3) (-3) e0) = basisH2 (ZMod 3) (-3) e0
      rw [phi_unique (p:=3) (d:=3) (by decide) ord ord_hom Φ hmem hΦ]
      exact cubic_result.2.1
    · intro Φ hmem hΦ
      change Φ (basisH2 (ZMod 3) (-3) e0) = 0
      rw [phi_unique (p:=3) (d:=3) (by decide) ss ss_hom Φ hmem hΦ]
      exact cubic_result.2.2
