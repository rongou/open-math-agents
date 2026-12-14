import FormalConjectures.ErdosProblems.«976»
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.IntegralNormalization
/-! Proof of Tenenbaum's lower bound for Erdős Problem 976. -/
namespace Erdos976Proof
noncomputable section
private abbrev V := ℝ
alias mll := mul_le_mul_of_nonneg_left
alias mlr := mul_le_mul_of_nonneg_right
alias ddr := div_le_div_of_nonneg_right
alias dLl := div_le_div_of_nonneg_left
alias cn := Nat.cast_nonneg
alias ppf := Nat.prime_of_mem_primeFactors
alias dpf := Nat.dvd_of_mem_primeFactors
alias dmd := Nat.dvd_of_mem_divisors
alias nPos := Nat.pos_of_ne_zero
alias n1 := Nat.one_le_iff_ne_zero
alias nld := Nat.le_of_dvd
alias nmp := Nat.mem_primeFactors
alias nmd := Nat.mem_divisors
alias npf := Nat.prod_primeFactors_of_squarefree
alias npff := Nat.prod_primeFactors_pow_factorization
alias npl := Nat.pow_le_pow_left
alias npr := Nat.pow_le_pow_right
alias nmdC := Nat.mul_div_cancel'
alias nfl := Nat.floor_le
alias nlf := Nat.le_floor_iff
alias ncp := Nat.cast_pos
alias nc1 := Nat.cast_one
alias ncm := Nat.cast_mul
alias ncpr := Nat.coprime_primes
alias npd := Nat.prime_dvd_prime_iff_eq
alias nom := Nat.one_mem_divisors
alias nCr := Nat.Coprime.prod_right
alias sln := Finset.sum_le_sum_of_subset_of_nonneg
alias sls := Finset.sum_le_sum
alias sc := Finset.sum_congr
alias sN := Finset.sum_nonneg
alias sA := Finset.sum_add_distrib
alias sm := Finset.mul_sum
alias fsF := Finset.filter_subset
alias mf := Finset.mem_filter
alias mI := Finset.mem_Icc
alias mU := Finset.mem_univ
alias miS := Finset.mem_insert_self
alias miO := Finset.mem_insert_of_mem
alias pFm := Finset.prod_filter_mul_prod_filter_not
alias sFa := Finset.sum_filter_add_sum_filter_not
alias pDp := Finset.prod_dvd_prod_of_subset
alias cLc := Finset.card_le_card
alias sFt := Finset.sum_filter
alias sCt := Finset.sum_const
alias pIn := Finset.prod_insert
alias rn := Real.rpow_nonneg
alias rp := Real.rpow_pos_of_pos
alias rle := Real.rpow_le_rpow
alias rlex := Real.rpow_le_rpow_of_exponent_le
alias rnc := Real.rpow_natCast
alias rmul := Real.rpow_mul
alias rpa := Real.rpow_add
alias rp1 := Real.rpow_one
alias rpd := Real.rpow_def_of_pos
alias mn := mul_nonneg
alias dn := div_nonneg
alias pNn := pow_nonneg
alias lnn := Real.log_nonneg
alias lpos := Real.log_pos
alias ll1 := Real.log_le_sub_one_of_pos
alias lll := Real.log_le_log
alias eLe := Real.exp_le_exp
alias pL := pow_le_pow_left₀
alias lml := le_max_left
alias lmr := le_max_right
alias aOn := abs_of_nonneg
alias lTl := lt_of_lt_of_le
alias nSm := nsmul_eq_mul
alias dTr := dvd_trans
alias aLa := add_le_add
alias mLm := mul_le_mul
alias mCm := mul_comm
alias nZd := ne_zero_of_dvd_ne_zero
alias mNZ := mem_nonZeroDivisors_of_ne_zero
alias oDl := one_div_le_one_div_of_le
alias oRl := ENNReal.ofReal_le_ofReal
alias oRm := ENNReal.ofReal_mul
alias aNZ := Ideal.absNorm_eq_zero_iff
alias aN1 := Ideal.absNorm_eq_one_iff
alias aND := Ideal.absNorm_dvd_absNorm_of_le
alias aNP := Ideal.absNorm_pos_of_nonZeroDivisors
alias mSS := Ideal.mem_span_singleton_self
alias sSL := Ideal.span_singleton_le_iff_mem
alias uPn := UniqueFactorizationMonoid.prod_normalizedFactors
alias uDn := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
alias uPr := UniqueFactorizationMonoid.prime_of_normalized_factor
alias mR := Finset.mem_range
alias nML := Nat.mul_le_mul_left
alias nL2 := Nat.lt_two_pow_self
alias pLp := Finset.prod_le_prod
alias mTf := Multiset.mem_toFinset
alias lLt := lt_of_le_of_lt
alias lTr := le_trans
alias nC0 := Nat.cast_zero
alias nPD := Nat.pos_of_mem_divisors
alias aNS := Ideal.absNorm_span_natCast
alias lDi := le_div_iff₀
alias dMr := dvd_mul_of_dvd_right
alias dLr := Finset.disjoint_left
alias nCp := Nat.cast_pow
alias aSa := Finset.abs_sum_le_sum_abs
alias a1e := Real.add_one_le_exp
alias cBj := Finset.card_bij
alias fEz := Nat.factorization_eq_zero_of_not_dvd
alias rNa := Real.norm_eq_abs
alias nCe := Nat.card_coe_set_eq
alias fNe := Finset.not_nonempty_iff_eq_empty
alias aLe := abs_le
alias pCt := Finset.prod_const
alias sFw := Finset.sum_fiberwise_of_maps_to
alias dPm := Finset.dvd_prod_of_mem
alias oDm := one_div_mul_cancel
alias lMs := List.mem_cons_self
alias lMo := List.mem_cons_of_mem
alias oRp := ENNReal.ofReal_pow
alias nMc := Nat.mul_div_cancel_left
alias eOf := Filter.Eventually.of_forall
alias zIc := ZMod.intCast_zmod_eq_zero_iff_dvd
alias nMd := Nat.mul_dvd_mul_left
alias sIt := Finset.sum_Icc_succ_top
alias iCn := Int.cast_natCast
alias pLr := pow_le_pow_right₀
alias mIc := measurableSet_Icc
alias nFn := Nat.floor_natCast
alias dMR := dvd_mul_right
alias sNn := sub_nonneg
alias sPs := sub_pos
alias mSd := Finset.mem_sdiff
alias mMp := Finset.mem_map
section
open scoped BigOperators
open Polynomial Finset Filter Real
lemma rat_clear {q:ℚ} {M:ℕ} (h:q.den ∣ M):((q.num*(M/q.den:ℕ):ℤ):ℚ)=(M:ℚ)*q:=by
 have hM:(M:ℚ)=(M/q.den:ℕ)*q.den:=by exact_mod_cast (Nat.div_mul_cancel h).symm
 rw [Int.cast_mul,iCn,hM,mul_assoc,mCm (q.den:ℚ),Rat.mul_den_eq_num];ring
def z129 (f:ℤ[X]) (d:ℕ):ℕ:=((range d).filter fun r:ℕ=>(d:ℤ) ∣ f.eval (r:ℤ)).card
lemma z121 (f:ℤ[X]):z129 f 1=1:=by simp [z129]
lemma z91 (f:ℤ[X]) {a b m:ℤ} (h:a ≡ b [ZMOD m]):f.eval a ≡ f.eval b [ZMOD m]:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=>simpa using hp.add hq
 | monomial n c=>simpa using Int.ModEq.mul_left c (h.pow n)
lemma z72 (f:ℤ[X]) (d:ℕ) [NeZero d]:z129 f d=((Finset.univ:Finset (ZMod d)).filter fun x=>f.eval₂ (Int.castRingHom (ZMod d)) x=0).card:=by
 classical
 refine cBj (fun r _=>(r:ZMod d)) (fun r hr=>?_) (fun r₁ hr₁ r₂ hr₂ h=>?_) (fun x hx=>?_)
 . simp only [mf,mR,mU,true_and] at hr ⊢
   have h:=Polynomial.eval₂_hom (p:=f) (Int.castRingHom (ZMod d)) (r:ℤ)
   simp only [Int.coe_castRingHom,iCn] at h
   rw [h,zIc];exact hr.2
 . simp only [mf,mR] at hr₁ hr₂
   rw [← ZMod.val_natCast_of_lt hr₁.1,← ZMod.val_natCast_of_lt hr₂.1,h]
 . simp only [mf,mU,true_and] at hx
   refine ⟨x.val,mf.mpr ⟨mR.mpr (ZMod.val_lt x),?_⟩,ZMod.natCast_zmod_val x⟩
   have h:=Polynomial.eval₂_hom (p:=f) (Int.castRingHom (ZMod d)) (x.val:ℤ)
   simp only [Int.coe_castRingHom,iCn,ZMod.natCast_zmod_val] at h
   rw [← zIc,← h];exact hx
lemma z85 (f:ℤ[X]) {a b:ℕ} (hab:a.Coprime b):z129 f (a*b)=z129 f a*z129 f b:=by
 classical
 rcases eq_or_ne a 0 with rfl | ha
 . simp [z129]
 rcases eq_or_ne b 0 with rfl | hb
 . simp [z129]
 have:NeZero a:=⟨ha⟩; have:NeZero b:=⟨hb⟩; have:NeZero (a*b):=⟨mul_ne_zero ha hb⟩
 rw [z72,z72,z72,← card_product]
 let e:=ZMod.chineseRemainder hab
 have hmap:∀ {R:Type} [CommRing R] (φ:ZMod (a*b) →+* R) (x),
   φ (f.eval₂ (Int.castRingHom _) x)=f.eval₂ (Int.castRingHom R) (φ x):=fun φ x=>by
    rw [Polynomial.hom_eval₂,Subsingleton.elim (φ.comp _) (Int.castRingHom _)]
 have hev:∀ x,f.eval₂ (Int.castRingHom (ZMod (a*b))) x=0 ↔
   f.eval₂ (Int.castRingHom (ZMod a)) (e x).1=0 ∧ f.eval₂ (Int.castRingHom (ZMod b)) (e x).2=0:=fun x=>by
    rw [← e.map_eq_zero_iff,Prod.ext_iff]
    exact and_congr (by rw [show (e _).1=((RingHom.fst _ _).comp e.toRingHom) _ from rfl,hmap]; rfl)
      (by rw [show (e _).2=((RingHom.snd _ _).comp e.toRingHom) _ from rfl,hmap]; rfl)
 refine cBj (fun x _=>e x) (fun x hx=>?_) (fun _ _ _ _ h=>e.injective h) (fun y hy=>⟨e.symm y,?_,e.apply_symm_apply y⟩)
 . simp only [mf,mU,true_and,mem_product] at hx ⊢; exact (hev x).mp hx
 . simp only [mem_product,mf,mU,true_and] at hy ⊢; exact (hev _).mpr (by simpa using hy)
lemma z20 {f:ℤ[X]} (hf:Irreducible f) (hd:1<=f.natDegree) {p:ℕ} (hp:p.Prime):f.map (Int.castRingHom (ZMod p)) ≠ 0:=by
 intro h0
 have hdvd:Polynomial.C (p:ℤ) ∣ f:=by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro n
  have hc:(f.map (Int.castRingHom (ZMod p))).coeff n=0:=by rw [h0]; simp
  rwa [Polynomial.coeff_map,Int.coe_castRingHom,zIc] at hc
 have hu:IsUnit (p:ℤ):=isUnit_of_dvd_one ((hf.isPrimitive (by omega)).content_eq_one ▸ Polynomial.dvd_content_iff_C_dvd.mpr hdvd)
 exact hp.ne_one (by have:=Int.isUnit_iff.mp hu; omega)
lemma z40 {f:ℤ[X]} (hf:Irreducible f) (hd:1<=f.natDegree) {p:ℕ} (hp:p.Prime):z129 f p<=f.natDegree:=by
 classical
 have:Fact p.Prime:=⟨hp⟩
 rw [z72]
 let fp:=f.map (Int.castRingHom (ZMod p))
 have hsub:((Finset.univ:Finset (ZMod p)).filter fun x=>f.eval₂ (Int.castRingHom (ZMod p)) x=0) ⊆ fp.roots.toFinset:=fun x hx=>by
  simp only [mf,mU,true_and,mTf,Polynomial.mem_roots (z20 hf hd hp),Polynomial.IsRoot.def,fp,Polynomial.eval_map] at hx ⊢
  exact hx
 exact (((cLc hsub).trans (Multiset.toFinset_card_le _)).trans (Polynomial.card_roots' fp)).trans Polynomial.natDegree_map_le
lemma z114 (f:ℤ[X]) (a b:ℤ):∃ Q:ℤ,f.eval (a+b)=f.eval a+b*f.derivative.eval a+b^2*Q:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=>
   obtain ⟨Qp,hQp⟩:=hp; obtain ⟨Qq,hQq⟩:=hq
   exact ⟨Qp+Qq,by simp only [Polynomial.eval_add,Polynomial.derivative_add]; linarith⟩
 | monomial n c=>
   cases n with
   | zero=>exact ⟨0,by simp⟩
   | succ k=>
     have hpow:∃ R:ℤ,(a+b)^(k+1)=a^(k+1)+(k+1:ℤ)*b*a^k+b^2*R:=by
      induction k with
      | zero=>exact ⟨0,by ring⟩
      | succ m ih=>
        obtain ⟨Rm,hRm⟩:=ih
        exact ⟨(a+b)*Rm+(m+1:ℤ)*a^m,by
          calc (a+b)^(m+2)=(a+b)*(a+b)^(m+1):=by ring
            _=(a+b)*(a^(m+1)+(m+1:ℤ)*b*a^m+b^2*Rm):=by rw [hRm]
            _=a^(m+2)+(m+2:ℤ)*b*a^(m+1)+b^2*((a+b)*Rm+(m+1:ℤ)*a^m):=by ring⟩
     obtain ⟨R,hR⟩:=hpow
     refine ⟨c*R,?_⟩
     simp only [Polynomial.eval_monomial,Polynomial.derivative_monomial]
     push_cast at hR ⊢; rw [hR]; ring
lemma z62 {f:ℤ[X]} (hf:Irreducible f) (hd:1<=f.natDegree):∃ (A B:ℤ[X]) (D:ℕ),0 < D/\A*f+B*f.derivative=Polynomial.C (D:ℤ):=by
 let fQ:ℚ[X]:=f.map (Int.castRingHom ℚ)
 have hfQ_irr:Irreducible fQ:=(Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive (by omega))).mp hf
 have hdegQ:fQ.natDegree=f.natDegree:=Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective f
 have hfQ'_ne:fQ.derivative ≠ 0:=fun h0=>by have:=Polynomial.derivative_eq_zero.mp h0; omega
 have hcop:IsCoprime fQ fQ.derivative:=hfQ_irr.coprime_iff_not_dvd.mpr fun hdvd=>by
  have:=Polynomial.natDegree_le_of_dvd hdvd hfQ'_ne
  have:=Polynomial.natDegree_derivative_lt (p:=fQ) (by omega); omega
 obtain ⟨Aq,Bq,hAB⟩:=hcop
 let den (P:ℚ[X]):ℕ:=P.support.prod fun i=>(P.coeff i).den
 have hden:∀ P:ℚ[X],∀ i,(P.coeff i).den ∣ den P:=fun P i=>by
  by_cases hi:i∈P.support
  . exact dPm _ hi
  . simp only [Polynomial.mem_support_iff,not_not] at hi; simp [hi]
 let D:ℕ:=den Aq*den Bq
 have hD_pos:0 < D:=mul_pos (Finset.prod_pos fun i _=>(Aq.coeff i).pos) (Finset.prod_pos fun i _=>(Bq.coeff i).pos)
 have hclear:∀ (P:ℚ[X]),(∀ i,(P.coeff i).den ∣ D)->∃ Pz:ℤ[X],Pz.map (Int.castRingHom ℚ)=Polynomial.C (D:ℚ)*P:=fun P hM=>
  ⟨∑ i∈P.support,Polynomial.monomial i ((P.coeff i).num*(D/(P.coeff i).den:ℕ)),by
    ext k
    simp only [Polynomial.coeff_map,Polynomial.coeff_C_mul,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.sum_ite_eq',Polynomial.mem_support_iff,Int.coe_castRingHom]
    by_cases hk:P.coeff k=0
    . simp [hk]
    . rw [if_pos hk]; exact rat_clear (hM k)⟩
 obtain ⟨A,hA⟩:=hclear Aq fun i=>dvd_mul_of_dvd_left (hden Aq i) _
 obtain ⟨B,hB⟩:=hclear Bq fun i=>dMr (hden Bq i) _
 refine ⟨A,B,D,hD_pos,Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
 simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Int.coe_castRingHom,iCn,hA,hB]
 rw [← Polynomial.derivative_map]
 change Polynomial.C (D:ℚ)*Aq*fQ+Polynomial.C (D:ℚ)*Bq*fQ.derivative=Polynomial.C (D:ℚ)
 calc Polynomial.C (D:ℚ)*Aq*fQ+Polynomial.C (D:ℚ)*Bq*fQ.derivative
   =Polynomial.C (D:ℚ)*(Aq*fQ+Bq*fQ.derivative):=by ring
  _=Polynomial.C (D:ℚ):=by rw [hAB,mul_one]
lemma z15 {f:ℤ[X]} (hf:Irreducible f) (hd:1<=f.natDegree):∃ C:ℕ,0 < C/\∀ p ν:ℕ,p.Prime->1<=ν->z129 f (p^ν)<=C:=by
 classical
 obtain ⟨A,B,D,hD_pos,hAB⟩:=z62 hf hd
 refine ⟨max f.natDegree (D^3),by positivity,fun p ν hp hν=>?_⟩
 let e:=D.factorization p
 have hpe1_ndvd:¬ p^(e+1) ∣ D:=fun h=>by have:=(hp.pow_dvd_iff_le_factorization hD_pos.ne').mp h; omega
 have hdiv_inj:∀ {r r₀:ℕ},e+1<=ν->((p^ν:ℕ):ℤ) ∣ f.eval (r:ℤ)->((p^ν:ℕ):ℤ) ∣ f.eval (r₀:ℤ)->
   r % p^(e+1)=r₀ % p^(e+1)->(p^(ν - e):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)):=by
  intro r r₀ heν hr hr₀ hmod
  by_cases hreq:r=r₀
  . simp [hreq]
  . have hneZ:(r:ℤ) - (r₀:ℤ) ≠ 0:=by omega
    let dN:=((r:ℤ) - (r₀:ℤ)).natAbs
    have hdN_pos:0 < dN:=Int.natAbs_pos.mpr hneZ
    let m:=dN.factorization p
    have hmd:∀ k,((p^k:ℕ):ℤ) ∣ ((r:ℤ) - (r₀:ℤ)) ↔ k<=m:=fun k=>
      Int.ofNat_dvd_left.trans (hp.pow_dvd_iff_le_factorization hdN_pos.ne')
    have hm_ge:e+1<=m:=(hmd (e+1)).mp (by
      have:(r₀:ℤ) ≡ (r:ℤ) [ZMOD ((p^(e+1):ℕ):ℤ)]:=by rw [Int.ModEq]; exact_mod_cast hmod.symm
      exact Int.modEq_iff_dvd.mp this)
    suffices hle:ν - e<=m by exact_mod_cast (hmd (ν - e)).mpr hle
    by_contra hlt; push Not at hlt
    obtain ⟨Q,hQ⟩:=z114 f (r₀:ℤ) ((r:ℤ) - (r₀:ℤ))
    rw [add_sub_cancel] at hQ
    obtain ⟨u,hu⟩:=(show (p^m:ℤ) ∣ (r:ℤ) - (r₀:ℤ) by exact_mod_cast (hmd m).mpr le_rfl)
    have hpu:¬ (p:ℤ) ∣ u:=fun ⟨w,hw⟩=>(by omega:¬ m+1<=m)
      ((hmd (m+1)).mp (by exact_mod_cast (⟨w,by rw [hu,hw,pow_succ]; ring⟩:(p^(m+1):ℤ) ∣ (r:ℤ) - (r₀:ℤ))))
    have hlin:(p^(m+e+1):ℤ) ∣ ((r:ℤ) - (r₀:ℤ))*f.derivative.eval (r₀:ℤ):=by
     have hpow:(p^(m+e+1):ℤ) ∣ ((p^ν:ℕ):ℤ):=by exact_mod_cast Nat.pow_dvd_pow p (by omega:m+e+1<=ν)
     have hsq:(p^(m+e+1):ℤ) ∣ ((r:ℤ) - (r₀:ℤ))^2:=by
      rw [hu,mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p:ℤ) (by omega:m+e+1<=m*2)) _
     rw [show ((r:ℤ) - (r₀:ℤ))*f.derivative.eval (r₀:ℤ)=(f.eval (r:ℤ) - f.eval (r₀:ℤ)) - ((r:ℤ) - (r₀:ℤ))^2*Q by linarith]
     exact dvd_sub (dvd_sub (dTr hpow hr) (dTr hpow hr₀)) (dvd_mul_of_dvd_left hsq Q)
    have hpe1_u:(p^(e+1):ℤ) ∣ u*f.derivative.eval (r₀:ℤ):=
      (mul_dvd_mul_iff_left (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero))).mp
        (by rw [hu,mul_assoc,show (p^(m+e+1):ℤ)=p^m*p^(e+1) by rw [← pow_add]; ring_nf] at hlin; exact hlin)
    have hderiv:(p^(e+1):ℤ) ∣ f.derivative.eval (r₀:ℤ):=
      (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpu).pow_left).dvd_of_dvd_mul_left hpe1_u
    have hev:=congr_arg (Polynomial.eval (r₀:ℤ)) hAB
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hev
    have hf0:(p^(e+1):ℤ) ∣ f.eval (r₀:ℤ):=dTr (by exact_mod_cast Nat.pow_dvd_pow p heν) hr₀
    exact hpe1_ndvd (by exact_mod_cast (show (p^(e+1):ℤ) ∣ (D:ℤ) by rw [← hev]; exact dvd_add (dMr hf0 _) (dMr hderiv _)))
 by_cases hpD:p ∣ D
 . have hpow_D:p^(2*e+1)<=D^3:=calc
     p^(2*e+1)=(p^e)^2*p:=by ring
     _<=D^2*D:=Nat.mul_le_mul (npl (nld hD_pos (Nat.ordProj_dvd D p)) 2) (nld hD_pos hpD)
     _=D^3:=by ring
   refine (lTr ?_ hpow_D).trans (lmr _ _)
   by_cases heν:e+1<=ν
   . rw [show p^(2*e+1)=((range (p^(e+1))) ×ˢ (range (p^e))).card by rw [card_product,card_range,card_range,← pow_add]; ring_nf]
     refine Finset.card_le_card_of_injOn (fun r=>(r % p^(e+1),r/p^(ν - e))) (fun r hr=>?_) (fun r₁ hr₁ r₂ hr₂ h=>?_)
     . simp only [mem_coe,mf,mR,mem_product] at hr ⊢
       exact ⟨Nat.mod_lt r (pow_pos hp.pos _),(Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [← pow_add,show e+(ν - e)=ν by omega]; exact hr.1)⟩
     . simp only [mem_coe,mf,mR,Prod.mk.injEq] at hr₁ hr₂ h
       have hd:=hdiv_inj heν hr₁.2 hr₂.2 h.1
       have hmod:r₁ % p^(ν - e)=r₂ % p^(ν - e):=by exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
       have h1:=Nat.div_add_mod r₁ (p^(ν - e)); have h2:=Nat.div_add_mod r₂ (p^(ν - e))
       rw [h.2,hmod] at h1; omega
   . exact ((Finset.card_filter_le _ _).trans_eq (card_range _)).trans (npr hp.pos (by omega))
 . have he0:e=0:=fEz hpD
   refine (lTr ?_ (z40 hf hd hp)).trans (lml _ _)
   refine Finset.card_le_card_of_injOn (fun r=>r % p) (fun r hr=>?_) (fun r₁ hr₁ r₂ hr₂ hmod=>?_)
   . simp only [mem_coe,mf,mR] at hr ⊢
     refine ⟨Nat.mod_lt r hp.pos,Int.modEq_zero_iff_dvd.mp ((z91 f (by rw [Int.ModEq,Int.natCast_emod,Int.emod_emod])).trans (Int.modEq_zero_iff_dvd.mpr (dTr (by exact_mod_cast dvd_pow_self p (by omega:ν ≠ 0)) hr.2)))⟩
   . simp only [mem_coe,mf,mR] at hr₁ hr₂
     have hd:=hdiv_inj (by omega) hr₁.2 hr₂.2 (by simpa [he0] using hmod)
     simp only [he0,Nat.sub_zero] at hd
     by_contra hne
     have hle:=nld (Int.natAbs_pos.mpr (by omega:(r₁:ℤ) - (r₂:ℤ) ≠ 0)) (Int.ofNat_dvd_left.mp (by exact_mod_cast hd))
     omega
lemma z60 (f:ℤ[X]) {M:ℕ} (hM:0 < M) (N:ℕ):(N/M)*z129 f M<=((Icc 1 N).filter fun n:ℕ=>(M:ℤ) ∣ f.eval (n:ℤ)).card/\((Icc 1 N).filter fun n:ℕ=>(M:ℤ) ∣ f.eval (n:ℤ)).card<=(N/M+1)*z129 f M:=by
 classical
 let P:ℕ->Prop:=fun n=>(M:ℤ) ∣ f.eval (n:ℤ)
 have hmodP:∀ n,P (n % M) ↔ P n:=fun n=>by
  have hev:=z91 f (show ((n % M:ℕ):ℤ) ≡ (n:ℤ) [ZMOD (M:ℤ)] by rw [Int.ModEq,Int.natCast_emod,Int.emod_emod])
  exact ⟨fun h=>Int.modEq_zero_iff_dvd.mp (hev.symm.trans (Int.modEq_zero_iff_dvd.mpr h)),
    fun h=>Int.modEq_zero_iff_dvd.mp (hev.trans (Int.modEq_zero_iff_dvd.mpr h))⟩
 have hblock:∀ K:ℕ,((Icc 1 (K*M)).filter P).card=K*z129 f M:=fun K=>by
  have hrng:((range (K*M)).filter P).card=K*z129 f M:=by
   rw [show K*z129 f M=((range K) ×ˢ (range M).filter P).card by rw [card_product,card_range]; rfl]
   refine cBj (fun n _=>(n/M,n % M)) (fun n hn=>?_) (fun n₁ _ n₂ _ h=>?_) (fun ⟨q,r⟩ h=>⟨q*M+r,?_,?_⟩)
   . simp only [mf,mR,mem_product] at hn ⊢
     exact ⟨Nat.div_lt_of_lt_mul (by rw [mCm]; exact hn.1),Nat.mod_lt n hM,(hmodP n).mpr hn.2⟩
   . simp only [Prod.mk.injEq] at h
     have h1:=Nat.div_add_mod n₁ M; have h2:=Nat.div_add_mod n₂ M; rw [h.1,h.2] at h1; omega
   . simp only [mem_product,mf,mR] at h ⊢
     exact ⟨by nlinarith,by rw [← hmodP,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h.2.1]; exact h.2.2⟩
   . simp only [mem_product,mf,mR] at h
     exact Prod.ext (by rw [mCm q M,Nat.mul_add_div hM,Nat.div_eq_of_lt h.2.1,add_zero]) (by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h.2.1])
  rw [← hrng]
  rcases eq_or_ne K 0 with rfl | hK
  . simp
  . have hKM:0 < K*M:=mul_pos (nPos hK) hM
    have hP0:P (K*M) ↔ P 0:=by simpa using (hmodP (K*M)).symm
    refine cBj (fun n _=>if n=K*M then 0 else n) (fun n hn=>?_) (fun n₁ hn₁ n₂ hn₂ h=>?_) (fun n hn=>?_)
    . simp only [mf,mI,mR] at hn ⊢; split_ifs with h0
      . exact ⟨hKM,hP0.mp (h0 ▸ hn.2)⟩
      . exact ⟨by omega,hn.2⟩
    . simp only [mf,mI] at hn₁ hn₂; split_ifs at h <;> omega
    . simp only [mf,mR] at hn
      refine ⟨if n=0 then K*M else n,?_,by split_ifs <;> omega⟩
      simp only [mf,mI]; split_ifs with h0
      . exact ⟨⟨hKM,le_rfl⟩,hP0.mpr (h0 ▸ hn.2)⟩
      . exact ⟨⟨by omega,by omega⟩,hn.2⟩
 exact ⟨(hblock (N/M)).symm.trans_le (cLc (Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right (Nat.div_mul_le_self N M)))),
   (cLc (Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right (by have:=Nat.div_add_mod N M; have:=Nat.mod_lt N hM; nlinarith)))).trans_eq (hblock (N/M+1))⟩
end
section
open scoped BigOperators nonZeroDivisors
open Polynomial Finset Filter Real Ideal NumberField
def z117 (K:Type*) [Field K] [NumberField K] (n:ℕ):ℕ:=Nat.card {I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K))=n}
lemma z0 {f:ℤ[X]} (hf:Irreducible f) (hd:2<=f.natDegree):∃ (K:Type) (_:Field K) (_:NumberField K) (D1:ℕ),0 < D1/\Module.finrank ℚ K=f.natDegree/\∀ p:ℕ,p.Prime->¬ p ∣ D1->z117 K p=z129 f p:=by
 classical
 let f₁:ℤ[X]:=f.integralNormalization
 have hf_ne:f ≠ 0:=hf.ne_zero
 have hf₁_monic:f₁.Monic:=Polynomial.monic_integralNormalization hf_ne
 let fQ:ℚ[X]:=f.map (Int.castRingHom ℚ)
 let f₁Q:ℚ[X]:=f₁.map (Int.castRingHom ℚ)
 have hf₁Q_monic:f₁Q.Monic:=hf₁_monic.map _
 have hfQ_irr:Irreducible fQ:=(Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive (by omega))).mp hf
 let a:ℚ:=f.leadingCoeff
 have ha:a ≠ 0:=by dsimp [a]; exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hf_ne
 let:Invertible a:=invertibleOfNonzero ha
 let e_alg:=Polynomial.algEquivCMulXAddC a (0:ℚ)
 have he_eq:e_alg f₁Q=Polynomial.C (a^(f.natDegree - 1))*fQ:=Polynomial.funext fun x=>by
  change (f₁Q.comp (Polynomial.C a*Polynomial.X+Polynomial.C 0)).eval x=(Polynomial.C (a^(f.natDegree - 1))*fQ).eval x
  simp only [map_zero,add_zero,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,f₁Q,fQ,Polynomial.eval_map]
  exact Polynomial.integralNormalization_eval₂_leadingCoeff_mul (p:=f) (by omega) (Int.castRingHom ℚ) x
 have hf₁Q_irr:Irreducible f₁Q:=(MulEquiv.irreducible_iff e_alg.toMulEquiv).mp (by
  change Irreducible (e_alg f₁Q); rw [he_eq]
  exact (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)))).mpr hfQ_irr)
 have hf₁Q_deg:f₁Q.natDegree=f.natDegree:=by
  have h1:(e_alg f₁Q).natDegree=f₁Q.natDegree:=by
   change (f₁Q.comp (Polynomial.C a*Polynomial.X+Polynomial.C 0)).natDegree=f₁Q.natDegree
   rw [map_zero,add_zero,Polynomial.natDegree_comp,Polynomial.natDegree_C_mul_X _ ha,mul_one]
  rw [← h1,he_eq,Polynomial.natDegree_C_mul (pow_ne_zero _ ha),Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective f]
 have:Fact (Irreducible f₁Q):=⟨hf₁Q_irr⟩
 let K:Type:=AdjoinRoot f₁Q
 let pb:PowerBasis ℚ K:=AdjoinRoot.powerBasis hf₁Q_irr.ne_zero
 have:NumberField K:={to_charZero:=inferInstance,to_finiteDimensional:=Module.Finite.of_basis pb.basis}
 let α:K:=AdjoinRoot.root f₁Q
 have hα_int:IsIntegral ℤ α:=⟨f₁,hf₁_monic,by
  rw [show algebraMap ℤ K=(algebraMap ℚ K).comp (Int.castRingHom ℚ) by ext; simp,← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root f₁Q⟩
 let θ:𝓞 K:=⟨α,hα_int⟩
 have hminpoly_Z:minpoly ℤ θ=f₁:=Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by
  have h1:minpoly ℤ θ=minpoly ℤ α:=(minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 K) K) θ).symm
  have h2:minpoly ℚ α=(minpoly ℤ α).map (algebraMap ℤ ℚ):=minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int
  rw [h1]
  exact h2.symm.trans (minpoly.eq_of_irreducible_of_monic hf₁Q_irr (by rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root f₁Q) hf₁Q_monic).symm)
 have hexp_ne:RingOfIntegers.exponent θ ≠ 0:=by
  let bZ:=Module.Free.chooseBasis ℤ (𝓞 K)
  let c:=fun i (j:Fin pb.dim)=>pb.basis.repr ((bZ i:𝓞 K):K) j
  let M:ℕ:=Finset.univ.prod fun i=>Finset.univ.prod fun j:Fin pb.dim=>(c i j).den
  have hM_pos:0 < M:=Finset.prod_pos fun i _=>Finset.prod_pos fun j _=>(c i j).pos
  have hM_mem:∀ x:𝓞 K,x*(M:𝓞 K)∈Algebra.adjoin ℤ ({θ}:Set (𝓞 K)):=fun x=>by
   have hx_eq:x=∑ i,bZ.repr x i • bZ i:=(bZ.sum_repr x).symm
   rw [hx_eq,Finset.sum_mul]
   refine Subalgebra.sum_mem _ fun i _=>?_
   rw [smul_mul_assoc]
   refine Subalgebra.smul_mem _ ?_ _
   have heq:bZ i*(M:𝓞 K)=∑ j:Fin pb.dim,(((c i j).num*(M/(c i j).den:ℕ):ℤ):𝓞 K)*θ^(j:ℕ):=by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have hbi:((bZ i:𝓞 K):K)=∑ j:Fin pb.dim,(c i j) • α^(j:ℕ):=by
     have hgen:pb.gen=α:=AdjoinRoot.powerBasis_gen hf₁Q_irr.ne_zero
     simpa [c,pb.basis_eq_pow,hgen] using (pb.basis.sum_repr ((bZ i:𝓞 K):K)).symm
    rw [map_mul,map_natCast,map_sum]
    change ((bZ i:𝓞 K):K)*(M:K)=_
    rw [hbi,Finset.sum_mul]
    refine sc rfl fun j _=>?_
    rw [map_mul,map_intCast,map_pow,Algebra.smul_def,mul_right_comm]
    congr 1
    have hdvd:(c i j).den ∣ M:=dTr (dPm (fun j':Fin pb.dim=>(c i j').den) (mU j)) (dPm (fun i'=>Finset.univ.prod fun j':Fin pb.dim=>(c i' j').den) (mU i))
    have hq:=congr_arg (algebraMap ℚ K) ((mCm _ _).trans (rat_clear hdvd).symm)
    simpa [map_mul,map_natCast,map_intCast] using hq
   rw [heq]
   exact Subalgebra.sum_mem _ fun j _=>Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton θ)) _)
  rw [RingOfIntegers.exponent]
  exact mt aNZ.mp fun hbot=>hM_pos.ne' (Int.ofNat_eq_zero.mp (by
   have h:(M:ℤ)∈(conductor ℤ θ).under ℤ:=Ideal.mem_comap.mpr (by simpa [mem_conductor_iff,mCm] using hM_mem)
   rwa [hbot,Ideal.mem_bot] at h))
 refine ⟨K,inferInstance,inferInstance,f.leadingCoeff.natAbs*RingOfIntegers.exponent θ,
   mul_pos (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)) (nPos hexp_ne),
   by rw [pb.finrank,AdjoinRoot.powerBasis_dim,hf₁Q_deg],fun p hp hpD₁=>?_⟩
 have hp_lc:¬ p ∣ f.leadingCoeff.natAbs:=fun h=>hpD₁ (dvd_mul_of_dvd_left h _)
 have hp_exp:¬ p ∣ RingOfIntegers.exponent θ:=fun h=>hpD₁ (dMr h _)
 have:Fact p.Prime:=⟨hp⟩
 let eKD:=NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_exp
 have h1:z117 K p=Nat.card {Q:RingOfIntegers.monicFactorsMod θ p // Q.1.natDegree=1}:=by
  let e1:{I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K))=p} ≃ {P:Ideal.primesOver (Ideal.span {(p:ℤ)}) (𝓞 K) // Ideal.inertiaDeg (P:Ideal (𝓞 K)) ℤ=1}:=
   {toFun:=fun ⟨I,hI⟩=>
     have hP:(I:Ideal (𝓞 K)).IsPrime:=Ideal.isPrime_of_irreducible_absNorm (hI ▸ (Nat.irreducible_iff_nat_prime p).mpr hp)
     have hO:(I:Ideal (𝓞 K)).LiesOver (Ideal.span {(p:ℤ)}):=⟨by have h:=Ideal.span_singleton_absNorm (I:=(I:Ideal (𝓞 K))) (hI ▸ hp); rwa [hI] at h⟩
     ⟨⟨I,⟨hP,hO⟩⟩,Nat.pow_right_injective hp.two_le (by simpa [hI] using Ideal.pow_inertiaDeg p (I:Ideal (𝓞 K)))⟩
    invFun:=fun ⟨P,hdg⟩=>
     have hne:(P:Ideal (𝓞 K)) ≠ ⊥:=fun hb=>hp.ne_zero (by
      have hm:(p:ℤ)∈Ideal.span {(p:ℤ)}:=mSS _
      rwa [P.2.2.over,Ideal.under_def,hb,Ideal.mem_comap,Ideal.mem_bot,map_natCast,Nat.cast_eq_zero] at hm)
     ⟨⟨P,mNZ hne⟩,by simpa [hdg] using (Ideal.pow_inertiaDeg p (P:Ideal (𝓞 K))).symm⟩
    left_inv:=fun ⟨_,_⟩=>Subtype.ext (Subtype.ext rfl)
    right_inv:=fun ⟨_,_⟩=>Subtype.ext (Subtype.ext rfl)}
  exact (Nat.card_congr e1).trans (Nat.card_congr (Equiv.subtypeEquiv eKD fun P=>by
   have h:=NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp_exp (eKD P).2
   rw [Equiv.symm_apply_apply] at h; rw [h]))
 rw [h1]
 let f₁p:(ZMod p)[X]:=f₁.map (Int.castRingHom (ZMod p))
 have hf₁p_ne:f₁p ≠ 0:=Polynomial.map_monic_ne_zero hf₁_monic
 have hlin:∀ Q:(ZMod p)[X],Q.Monic->Q.natDegree=1->Q=Polynomial.X - Polynomial.C (-(Q.coeff 0)):=fun Q hM hD=>by
  have h1:=Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_natDegree.trans (by rw [hD]; rfl))
  have hlc:Q.coeff 1=1:=by rw [← hD]; exact hM.leadingCoeff
  rw [hlc,map_one,one_mul] at h1; rw [map_neg,sub_neg_eq_add]; exact h1
 have h2:Nat.card {Q:RingOfIntegers.monicFactorsMod θ p // Q.1.natDegree=1}=((Finset.univ:Finset (ZMod p)).filter fun x=>f₁p.eval x=0).card:=by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
   Finset.sum_coe_sort (RingOfIntegers.monicFactorsMod θ p) (fun Q=>if Q.natDegree=1 then 1 else 0),← Finset.card_filter]
  refine cBj (fun Q _=>-(Q.coeff 0)) (fun Q hQ=>?_) (fun Q₁ hQ₁ Q₂ hQ₂ heq=>?_) (fun x hx=>⟨Polynomial.X - Polynomial.C x,?_,by simp⟩)
  . simp only [mf,mTf,mU,true_and,RingOfIntegers.monicFactorsMod,hminpoly_Z] at hQ ⊢
    have hN:=(Polynomial.mem_normalizedFactors_iff hf₁p_ne).mp hQ.1
    exact Polynomial.dvd_iff_isRoot.mp (hlin Q hN.2.1 hQ.2 ▸ hN.2.2)
  . simp only [mf,mTf,RingOfIntegers.monicFactorsMod,hminpoly_Z] at hQ₁ hQ₂
    rw [hlin Q₁ ((Polynomial.mem_normalizedFactors_iff hf₁p_ne).mp hQ₁.1).2.1 hQ₁.2,
     hlin Q₂ ((Polynomial.mem_normalizedFactors_iff hf₁p_ne).mp hQ₂.1).2.1 hQ₂.2,heq]
  . simp only [mf,mU,true_and,mTf,RingOfIntegers.monicFactorsMod,hminpoly_Z] at hx ⊢
    exact ⟨(Polynomial.mem_normalizedFactors_iff hf₁p_ne).mpr ⟨Polynomial.irreducible_X_sub_C x,Polynomial.monic_X_sub_C x,Polynomial.dvd_iff_isRoot.mpr hx⟩,Polynomial.natDegree_X_sub_C x⟩
 rw [h2,z72]
 let c:ZMod p:=f.leadingCoeff
 have hc:c ≠ 0:=fun h=>hp_lc (Int.ofNat_dvd_left.mp (by rwa [← zIc]))
 have hev:∀ y:ZMod p,f₁p.eval (c*y)=0 ↔ f.eval₂ (Int.castRingHom (ZMod p)) y=0:=fun y=>by
  have hm:=Polynomial.integralNormalization_eval₂_leadingCoeff_mul (p:=f) (by omega) (Int.castRingHom (ZMod p)) y
  change f₁.eval₂ (Int.castRingHom (ZMod p)) (c*y)=c^(f.natDegree - 1)*f.eval₂ (Int.castRingHom (ZMod p)) y at hm
  rw [show f₁p.eval (c*y)=f₁.eval₂ (Int.castRingHom (ZMod p)) (c*y) by simp [f₁p,Polynomial.eval_map],hm,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hc)
 refine cBj (fun x _=>c⁻¹*x) (fun x hx=>?_) (fun _ _ _ _ h=>mul_left_cancel₀ (inv_ne_zero hc) h) (fun y hy=>⟨c*y,?_,by rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]⟩)
 . simp only [mf,mU,true_and] at hx ⊢
   exact (hev (c⁻¹*x)).mp (by rwa [← mul_assoc,mul_inv_cancel₀ hc,one_mul])
 . simp only [mf,mU,true_and] at hy ⊢; exact (hev y).mpr hy
end
section
open scoped BigOperators nonZeroDivisors ENNReal NNReal Real Pointwise Classical
open Finset Filter Real Ideal NumberField MeasureTheory NumberField.InfinitePlace
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
lemma z43 {E:Type*} [NormedAddCommGroup E] [NormedSpace V E] {S:Set E} {x y:E} (hx:x∈S) (hy:y ∉ S):
    ∃ z∈frontier S,‖x - z‖<=‖y - x‖/\‖y - z‖<=‖y - x‖:=by
 let γ:V->E:=fun t=>x+t • (y - x)
 have hγ:Continuous γ:=by fun_prop
 let A:Set V:={t∈Set.Icc (0:V) 1 | γ t∈S}
 have h0A:(0:V)∈A:=⟨⟨le_rfl,zero_le_one⟩,by simpa [γ] using hx⟩
 have hA_bdd:BddAbove A:=⟨1,fun _ ht=>ht.1.2⟩
 let t₀:V:=sSup A
 have ht₀0:0<=t₀:=le_csSup hA_bdd h0A
 have ht₀1:t₀<=1:=csSup_le ⟨0,h0A⟩ fun _ ht=>ht.1.2
 refine ⟨γ t₀,?_,?_⟩
 . rw [frontier_eq_closure_inter_closure]; constructor
   . exact closure_mono (Set.image_subset_iff.mpr fun _ ht=>ht.2)
       (image_closure_subset_closure_image hγ ⟨t₀,csSup_mem_closure ⟨0,h0A⟩ hA_bdd,rfl⟩)
   . rcases eq_or_lt_of_le ht₀1 with h1 | hlt
     . exact subset_closure (by simpa [γ,h1] using hy)
     . have hsub:γ '' Set.Ioc t₀ 1 ⊆ Sᶜ:=Set.image_subset_iff.mpr fun t ht hS=>
         not_lt_of_ge (le_csSup hA_bdd ⟨⟨lTr ht₀0 ht.1.le,ht.2⟩,hS⟩) ht.1
       exact closure_mono hsub (image_closure_subset_closure_image hγ ⟨t₀,by rw [closure_Ioc hlt.ne]; exact ⟨le_rfl,ht₀1⟩,rfl⟩)
 . refine ⟨?_,?_⟩
   . rw [show x - γ t₀=(-t₀) • (y - x) by simp [γ,neg_smul],_root_.norm_smul,rNa,abs_neg,aOn ht₀0]
     exact mul_le_of_le_one_left (norm_nonneg _) ht₀1
   . rw [show y - γ t₀=(1 - t₀) • (y - x) by simp [γ,sub_smul]; abel,_root_.norm_smul,rNa,aOn (sNn.mpr ht₀1)]
     exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
lemma z101 {δ a b:V} (hδ:0 < δ) (ha:δ<=a) (hb:δ<=b):|log a - log b| <= |a - b| / δ:=by
 wlog hab:a<=b generalizing a b
 . rw [abs_sub_comm (log a),abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
 rcases eq_or_lt_of_le hab with rfl | hlt
 . simp
 obtain ⟨c,hc,hmv⟩:=exists_hasDerivAt_eq_slope log (fun x=>x⁻¹) hlt
   (Real.continuousOn_log.mono fun x hx=>(lTl hδ (lTr ha hx.1)).ne')
   (fun x hx=>Real.hasDerivAt_log (lTl hδ (lTr ha hx.1.le)).ne')
 have heq:log b - log a=c⁻¹*(b - a):=by rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv; linarith
 rw [abs_sub_comm,abs_sub_comm a b,heq,aOn (mn (inv_nonneg.mpr (lTr hδ.le (lTr ha hc.1.le))) (sNn.mpr hab)),aOn (sNn.mpr hab),div_eq_inv_mul]
 exact mlr (inv_anti₀ hδ (lTr ha hc.1.le)) (sNn.mpr hab)
lemma z78 (K:Type*) [Field K] [NumberField K] (w:InfinitePlace K) (x y:mixedSpace K):|normAtPlace w x - normAtPlace w y| <= ‖x - y‖:=by
 have h1:|normAtPlace w x - normAtPlace w y| <= normAtPlace w (x - y):=by
  by_cases hw:w.IsReal
  . simp only [normAtPlace_apply_of_isReal hw]; exact abs_norm_sub_norm_le _ _
  . simp only [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.mp hw)]; exact abs_norm_sub_norm_le _ _
 exact h1.trans (by rw [norm_eq_sup'_normAtPlace]; exact Finset.le_sup' (fun w'=>normAtPlace w' (x - y)) (mU w))
lemma z48 (K:Type*) [Field K] [NumberField K] {M:V} (hM:0<=M) (b:InfinitePlace K->V) (hb0:∀ w,0<=b w) (hbM:∀ w,b w<=M):
    volume (normAtAllPlaces ⁻¹' (Set.univ.pi fun w=>Set.Icc 0 (b w)):Set (mixedSpace K))<=
      ENNReal.ofReal (2^nrRealPlaces K*(2*π)^nrComplexPlaces K*M^nrComplexPlaces K*∏ w:InfinitePlace K,b w):=by
 let B:=Set.univ.pi fun w=>Set.Icc (0:V) (b w)
 have hnn:∀ x∈B,∀ w,0<=x w:=fun x hx w=>(hx w (Set.mem_univ _)).1
 have hpre:normAtAllPlaces ⁻¹' (normAtAllPlaces '' (normAtAllPlaces ⁻¹' B:Set (mixedSpace K)))=normAtAllPlaces ⁻¹' B:=by
  rw [normAtAllPlaces_image_preimage_of_nonneg hnn]
 rw [volume_eq_two_pow_mul_two_pi_pow_mul_integral hpre ((MeasurableSet.univ_pi fun _=>mIc).preimage (continuous_normAtAllPlaces K).measurable),
  normAtAllPlaces_image_preimage_of_nonneg hnn]
 have hle:∫⁻ x in B,∏ w:{w:InfinitePlace K // IsComplex w},ENNReal.ofReal (x w.1)<=
   ENNReal.ofReal (M^nrComplexPlaces K)*volume B:=by
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (MeasurableSet.univ_pi fun _=>mIc) fun x hx=>?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun w _=>hnn x hx w.1)]
  exact oRl ((pLp (fun w _=>hnn x hx w.1) fun w _=>(hx w.1 (Set.mem_univ _)).2.trans (hbM w.1)).trans_eq (by simp [nrComplexPlaces]))
 refine (mll hle zero_le).trans ?_
 rw [volume_pi_pi]; simp_rw [Real.volume_Icc,sub_zero]
 rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by simp,← ENNReal.ofReal_prod_of_nonneg (fun w _=>hb0 w),
  ← oRp (by positivity:(0:V)<=2*π),← oRp (by positivity:(0:V)<=2),← oRm (by positivity),← oRm (by positivity),← oRm (by positivity)]
 exact oRl (by ring_nf; rfl)
lemma vol_expBox (K:Type*) [Field K] [NumberField K] (I:InfinitePlace K->Set V) (hI:∀ w,MeasurableSet (I w))
    {A B:V} (hA:0<=A)
    (h0:(∫⁻ t in I w₀,ENNReal.ofReal (exp (t*Module.finrank ℚ K)))<=ENNReal.ofReal A)
    (hr:(∏ w∈Finset.univ.erase w₀,volume (I w))<=ENNReal.ofReal B):
    volume (normAtAllPlaces ⁻¹' (expMapBasis '' Set.univ.pi I):Set (mixedSpace K))<=
      ENNReal.ofReal (2^nrRealPlaces K*π^nrComplexPlaces K*regulator K*(Module.finrank ℚ K:V)*(A*B)):=by
 let s:Set (realSpace K):=Set.univ.pi I
 have hs:MeasurableSet s:=MeasurableSet.univ_pi hI
 have hA_m:MeasurableSet (normAtAllPlaces ⁻¹' (expMapBasis '' s):Set (mixedSpace K)):=
  (MeasurableSet.image_of_continuousOn_injOn hs (continuous_expMapBasis K).continuousOn (injective_expMapBasis K).injOn).preimage
    (continuous_normAtAllPlaces K).measurable
 rw [volume_eq_two_pow_mul_two_pi_pow_mul_integral (by rw [normAtAllPlaces_image_preimage_expMapBasis]) hA_m,
  normAtAllPlaces_image_preimage_expMapBasis,setLIntegral_expMapBasis_image hs (by fun_prop)]
 simp_rw [ENNReal.inv_mul_cancel_right (Finset.prod_ne_zero_iff.mpr fun _ _=>ENNReal.ofReal_ne_zero_iff.mpr (expMapBasis_pos _ _))
   (ENNReal.prod_ne_top fun _ _=>ENNReal.ofReal_ne_top)]
 have hvol_int:(∫⁻ x in s,ENNReal.ofReal (exp (x w₀*Module.finrank ℚ K)))<=ENNReal.ofReal (A*B):=by
  rw [volume_pi,Measure.restrict_pi_pi,lintegral_eq_lmarginal_univ 0,lmarginal_erase' _ (by fun_prop) (mU w₀)]
  simp_rw [Function.update_self,lmarginal,lintegral_const,Measure.pi_univ,Measure.restrict_apply_univ]
  rw [Finset.prod_coe_sort (Finset.univ.erase w₀) (fun w=>volume (I w)),oRm hA]
  exact mLm h0 hr zero_le zero_le
 rw [oRm zero_le_two,mul_pow,ENNReal.ofReal_ofNat,← ENNReal.inv_pow]
 have h2ne:(2:ℝ≥0∞)^nrComplexPlaces K ≠ 0:=pow_ne_zero _ two_ne_zero
 have h2top:(2:ℝ≥0∞)^nrComplexPlaces K ≠ ⊤:=ENNReal.pow_ne_top ENNReal.ofNat_ne_top
 let J:=∫⁻ x in s,ENNReal.ofReal (exp (x w₀*Module.finrank ℚ K))
 have hcancel:2^nrRealPlaces K*(2^nrComplexPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K)*
   ((2^nrComplexPlaces K)⁻¹*ENNReal.ofReal (regulator K)*(Module.finrank ℚ K:ℝ≥0∞)*J)=
   2^nrRealPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K*ENNReal.ofReal (regulator K)*(Module.finrank ℚ K:ℝ≥0∞)*J:=by
  calc 2^nrRealPlaces K*(2^nrComplexPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K)*
      ((2^nrComplexPlaces K)⁻¹*ENNReal.ofReal (regulator K)*(Module.finrank ℚ K:ℝ≥0∞)*J)
      = 2^nrRealPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K*(2^nrComplexPlaces K*(2^nrComplexPlaces K)⁻¹)*ENNReal.ofReal (regulator K)*(Module.finrank ℚ K:ℝ≥0∞)*J := by ring
    _ = 2^nrRealPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K*ENNReal.ofReal (regulator K)*(Module.finrank ℚ K:ℝ≥0∞)*J := by rw [ENNReal.mul_inv_cancel h2ne h2top,mul_one]
 change 2^nrRealPlaces K*(2^nrComplexPlaces K*(ENNReal.ofReal π)^nrComplexPlaces K)*
   ((2^nrComplexPlaces K)⁻¹*ENNReal.ofReal (regulator K)*(Module.finrank ℚ K:ℝ≥0∞)*J)<=_
 rw [hcancel]
 refine (mll hvol_int zero_le).trans ?_
 have hreg:=(regulator_pos K).le
 rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by simp,← oRp (by positivity:(0:V)<=2),← oRp (by positivity:(0:V)<=π),
  ← ENNReal.ofReal_natCast (Module.finrank ℚ K),← oRm (by positivity),← oRm (by positivity),← oRm (by positivity),← oRm (by positivity)]
lemma vol_iUnion_le {E ι:Type*} [MeasurableSpace E] [Fintype ι] {μ:Measure E}
    {S:ι->Set E} {c:V} (h:∀ i,μ (S i)<=ENNReal.ofReal c):μ (⋃ i,S i)<=ENNReal.ofReal ((Fintype.card ι:V)*c):=by
 calc μ (⋃ i,S i) <= ∑' i,μ (S i) := measure_iUnion_le _
   _ = ∑ i,μ (S i) := tsum_fintype _
   _ <= ∑ _i:ι,ENNReal.ofReal c := sls fun i _=>h i
   _ = ENNReal.ofReal ((Fintype.card ι:V)*c) := by rw [sCt,Finset.card_univ,nSm,← ENNReal.ofReal_natCast,← oRm (cn _)]
lemma z2 (K:Type*) [Field K] [NumberField K]:∃ C:V,0 < C/\∀ ε:V,0 < ε->ε<=1->volume (Metric.cthickening ε (frontier (normLeOne K)))<=ENNReal.ofReal (C*sqrt ε):=by
 obtain ⟨M₀,hM₀⟩:=isBounded_iff_forall_norm_le.mp (isBounded_normLeOne K).closure
 let M:V:=max M₀ 1+2
 have hM1:1<=M:=by dsimp [M]; linarith [lmr M₀ 1]
 let L:=(completeBasis K).equivFunL
 let C_L:V:=‖L.toContinuousLinearMap‖+1
 let α:V:=8*C_L
 let d:ℕ:=Module.finrank ℚ K
 have hd_posR:(0:V) < (d:V):=ncp.mpr Module.finrank_pos
 have hreg:=(regulator_pos K).le
 let BigBox:Set (mixedSpace K):=normAtAllPlaces ⁻¹' (Set.univ.pi fun _:InfinitePlace K=>Set.Icc 0 M)
 let K_box:V:=2^nrRealPlaces K*(2*π)^nrComplexPlaces K*M^nrComplexPlaces K
 let C_big:V:=K_box*M^Fintype.card (InfinitePlace K)
 let C_case1:V:=(Fintype.card (InfinitePlace K):V)*(K_box*(2*M^Fintype.card (InfinitePlace K)))
 let K_reg:V:=2^nrRealPlaces K*π^nrComplexPlaces K*regulator K*(d:V)
 let r_card:ℕ:=Fintype.card (InfinitePlace K) - 1
 let C_slab0:V:=K_reg*(2*exp (d:V)*α*3^r_card)
 let C_slab1:V:=(Fintype.card ({w:InfinitePlace K // w ≠ w₀} × Bool):V)*(K_reg*((exp (d:V)/(d:V))*((2*α)*3^r_card)))
 let C_total:V:=max (C_big*max 4 α) (C_case1+C_slab0+C_slab1)+1
 have hCt_pos:0 < C_total:=by
  have:0<=C_big*max 4 α:=by positivity
  linarith [lml (C_big*max 4 α) (C_case1+C_slab0+C_slab1)]
 refine ⟨C_total,hCt_pos,fun ε hε0 hε1=>?_⟩
 let δ:V:=sqrt ε
 have hδ0:0 < δ:=sqrt_pos.mpr hε0
 have hδ1:δ<=1:=Real.sqrt_le_one.mpr hε1
 have hδsq:δ^2=ε:=sq_sqrt hε0.le
 have hex_y:∀ x∈Metric.cthickening ε (frontier (normLeOne K)),∃ y∈frontier (normLeOne K),‖x - y‖ < 2*ε:=fun x hx=>by
  have hne:(frontier (normLeOne K)).Nonempty:=by by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h,Metric.cthickening_empty] at hx; exact hx
  have hinf:Metric.infDist x (frontier (normLeOne K))<=ε:=by
   rw [Metric.infDist,← ENNReal.toReal_ofReal hε0.le]
   exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (Metric.mem_cthickening_iff.mp hx)
  obtain ⟨y,hy,hd⟩:=(Metric.infDist_lt_iff hne).mp (by linarith:Metric.infDist x (frontier (normLeOne K)) < 2*ε)
  exact ⟨y,hy,by rwa [dist_eq_norm] at hd⟩
 have hsub_Big:Metric.cthickening ε (frontier (normLeOne K)) ⊆ BigBox:=fun x hx w _=>by
  obtain ⟨y,hy,hd⟩:=hex_y x hx
  have hxM:‖x‖<=M:=calc ‖x‖ = ‖y+(x - y)‖ := by abel_nf
    _ <= ‖y‖+‖x - y‖ := norm_add_le _ _
    _ <= M := by dsimp [M]; linarith [hM₀ y (frontier_subset_closure hy),lml M₀ 1]
  have hnw:normAtPlace w x<=‖x‖:=by rw [norm_eq_sup'_normAtPlace]; exact Finset.le_sup' (fun w'=>normAtPlace w' x) (mU w)
  exact ⟨normAtPlace_nonneg w x,hnw.trans hxM⟩
 by_cases hregm:4*ε > δ ∨ α*δ > 1
 . have hδge:1<=max 4 α*δ:=by
    rcases hregm with h1 | h2
    . exact lTr (by nlinarith [hδsq]:1<=4*δ) (mlr (lml 4 α) hδ0.le)
    . exact lTr h2.le (mlr (lmr 4 α) hδ0.le)
   have hBig:volume BigBox<=ENNReal.ofReal C_big:=by simpa [BigBox,C_big,K_box] using z48 K (by positivity) (fun _=>M) (fun _=>by positivity) (fun _=>le_rfl)
   refine (measure_mono hsub_Big).trans (hBig.trans (oRl ?_))
   have hCt:C_big*max 4 α<=C_total:=by linarith [lml (C_big*max 4 α) (C_case1+C_slab0+C_slab1)]
   nlinarith [mll hδge (by positivity:0<=C_big),mlr hCt hδ0.le]
 push Not at hregm; obtain ⟨h4ε,hη1⟩:=hregm
 let η:V:=α*δ
 have hη0:0 < η:=by positivity
 let Box1 (w:InfinitePlace K):Set (mixedSpace K):=normAtAllPlaces ⁻¹' (Set.univ.pi fun w'=>Set.Icc 0 (if w'=w then 2*δ else M))
 let Slab0:Set (mixedSpace K):=normAtAllPlaces ⁻¹' (expMapBasis '' (Set.univ.pi fun w=>if w=w₀ then Set.Icc (-η) η else Set.Icc (-η) (1+η)))
 let Slab (p:{w:InfinitePlace K // w ≠ w₀} × Bool):Set (mixedSpace K):=normAtAllPlaces ⁻¹' (expMapBasis '' (Set.univ.pi fun w=>
   if w=w₀ then Set.Iic η else if w=p.1.1 then let c:V:=if p.2 then 1 else 0; Set.Icc (c - η) (c+η) else Set.Icc (-η) (1+η)))
 have hcover:Metric.cthickening ε (frontier (normLeOne K)) ⊆ (⋃ w,Box1 w) ∪ Slab0 ∪ (⋃ p,Slab p):=by
  intro x hx
  by_cases hc1:∃ w,normAtPlace w x<=2*δ
  . obtain ⟨w,hw⟩:=hc1
    refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨w,fun w' _=>?_⟩))
    dsimp only; split_ifs with h
    . subst h; exact ⟨normAtPlace_nonneg _ _,hw⟩
    . exact hsub_Big hx w' (Set.mem_univ _)
  . push Not at hc1
    obtain ⟨y,hy_fr,hdist⟩:=hex_y x hx
    have hy_gt:∀ w,δ < normAtPlace w y:=fun w=>by linarith [(le_abs_self _).trans ((z78 K w x y).trans hdist.le),hc1 w]
    let u:=expMapBasis.symm (normAtAllPlaces x); let v:=expMapBasis.symm (normAtAllPlaces y)
    have hu_eq:expMapBasis u=normAtAllPlaces x:=expMapBasis.right_inv (Set.mem_univ_pi.mpr fun w=>lt_trans (by positivity) (hc1 w))
    have hv_eq:expMapBasis v=normAtAllPlaces y:=expMapBasis.right_inv (Set.mem_univ_pi.mpr fun w=>lt_trans hδ0 (hy_gt w))
    have hv_cl:v∈closure (paramSet K):=by
     have hne0:normAtAllPlaces y ≠ 0:=fun h0=>by have:=lt_trans hδ0 (hy_gt w₀); rw [show normAtPlace w₀ y=normAtAllPlaces y w₀ from rfl,h0] at this; exact lt_irrefl 0 this
     obtain ⟨v',hv',hv'eq⟩:=compactSet_eq_union_aux₁ hne0 (closure_normLeOne_subset K (frontier_subset_closure hy_fr))
     rwa [← injective_expMapBasis K (hv'eq.trans hv_eq.symm)]
    have hv_ni:v ∉ interior (paramSet K):=fun hi=>hy_fr.2 (subset_interior_normLeOne K ⟨v,hi,hv_eq⟩)
    have huv:∀ w,|u w - v w| <= η:=by
     have hexp:‖expMap.symm (normAtAllPlaces x) - expMap.symm (normAtAllPlaces y)‖<=4*δ:=by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro w; simp only [Pi.sub_apply,expMap_symm_apply,normAtAllPlaces_apply,rNa,← mul_sub]; rw [abs_mul,aOn (cn _)]
      have hmlt:(w.mult:V)<=2:=by unfold InfinitePlace.mult; split_ifs <;> norm_num
      have hlog:|log (normAtPlace w x) - log (normAtPlace w y)| <= 2*δ:=
       ((z101 hδ0 (by linarith [hc1 w]) (hy_gt w).le).trans (ddr ((z78 K w x y).trans hdist.le) hδ0.le)).trans
         (by rw [div_le_iff₀ hδ0]; nlinarith [hδsq])
      have habs_nn:0<=|log (normAtPlace w x) - log (normAtPlace w y)|:=abs_nonneg _
      nlinarith
     have hnorm:‖u - v‖<=η:=by
      change ‖L.toContinuousLinearMap (expMap.symm (normAtAllPlaces x)) - L.toContinuousLinearMap (expMap.symm (normAtAllPlaces y))‖<=η
      rw [← map_sub]
      have hCL:‖L.toContinuousLinearMap‖<=C_L:=by dsimp [C_L]; linarith
      exact (L.toContinuousLinearMap.le_opNorm _).trans ((mLm hCL hexp (norm_nonneg _) (by positivity)).trans (by dsimp [η,α]; nlinarith))
     intro w; exact (norm_le_pi_norm (u - v) w).trans hnorm
    rw [closure_paramSet,Set.mem_univ_pi] at hv_cl; rw [interior_paramSet,Set.mem_univ_pi] at hv_ni
    have hv0:v w₀<=0:=by simpa using hv_cl w₀
    have hvw:∀ w,w ≠ w₀->0<=v w/\v w<=1:=fun w hw=>by simpa [hw] using hv_cl w
    have hu0:u w₀<=η:=by linarith [(aLe.mp (huv w₀)).2]
    have huw:∀ w,w ≠ w₀->-η<=u w/\u w<=1+η:=fun w hw=>by have:=aLe.mp (huv w); have:=hvw w hw; constructor <;> linarith
    push Not at hv_ni; obtain ⟨w₁,hw₁⟩:=hv_ni
    by_cases hw:w₁=w₀
    . subst hw; simp only [↓reduceIte,Set.mem_Iio,not_lt] at hw₁
      refine Or.inl (Or.inr ⟨u,fun w _=>?_,hu_eq⟩)
      dsimp only; split_ifs with h
      . subst h; have:=aLe.mp (huv w₀); have:v w₀=0:=le_antisymm hv0 hw₁; constructor <;> linarith
      . exact huw w h
    . simp only [hw,↓reduceIte,Set.mem_Ioo,not_and_or,not_lt] at hw₁
      have hmem:∀ (b:Bool),v w₁=(if b then (1:V) else 0)->x∈⋃ p,Slab p:=fun b hb=>
       Set.mem_iUnion.mpr ⟨(⟨w₁,hw⟩,b),⟨u,fun w _=>by
        dsimp only
        by_cases h1:w=w₀
        . subst h1; simp [hu0]
        . simp only [h1,↓reduceIte]
          by_cases h2:w=w₁
          . subst h2; simp only [↓reduceIte]; have:=aLe.mp (huv w); rw [hb] at this; constructor <;> linarith
          . simp only [h2,↓reduceIte]; exact huw w h1,hu_eq⟩⟩
      rcases hw₁ with h0 | h1
      . exact Or.inr (hmem false (by simp [le_antisymm h0 (hvw w₁ hw).1]))
      . exact Or.inr (hmem true (by simp [le_antisymm (hvw w₁ hw).2 h1]))
 have hvol1:volume (⋃ w,Box1 w)<=ENNReal.ofReal (C_case1*δ):=by
  have hb1:∀ w:InfinitePlace K,volume (Box1 w)<=ENNReal.ofReal (K_box*(2*M^Fintype.card (InfinitePlace K))*δ):=fun w=>by
   have h2δM:2*δ<=M:=by dsimp [M]; linarith [lmr M₀ 1]
   refine (z48 K (by positivity) (fun w'=>if w'=w then 2*δ else M) (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> linarith)).trans (oRl ?_)
   have hpr:(∏ w':InfinitePlace K,if w'=w then 2*δ else M)<=2*M^Fintype.card (InfinitePlace K)*δ:=by
    rw [← Finset.mul_prod_erase Finset.univ _ (mU w),if_pos rfl,prod_congr rfl fun w' hw'=>if_neg (Finset.ne_of_mem_erase hw'),
     pCt,card_erase_of_mem (mU w),Finset.card_univ]
    nlinarith [pLr hM1 (Nat.sub_le (Fintype.card (InfinitePlace K)) 1)]
   nlinarith [mll hpr (by positivity:0<=K_box)]
  exact (vol_iUnion_le hb1).trans (oRl (by dsimp [C_case1]; ring_nf; rfl))
 have hvol0:volume Slab0<=ENNReal.ofReal (C_slab0*δ):=by
  have hA:∫⁻ t in (if w₀=(w₀:InfinitePlace K) then Set.Icc (-η) η else Set.Icc (-η) (1+η)),ENNReal.ofReal (exp (t*(d:V)))<=ENNReal.ofReal (2*exp (d:V)*η):=by
   rw [if_pos rfl]
   calc ∫⁻ t in Set.Icc (-η) η,ENNReal.ofReal (exp (t*(d:V)))
       <= ∫⁻ _ in Set.Icc (-η) η,ENNReal.ofReal (exp (d:V)) := setLIntegral_mono' mIc fun t ht=>oRl (eLe.mpr (by nlinarith [ht.2]))
     _ = ENNReal.ofReal (2*exp (d:V)*η) := by rw [setLIntegral_const,Real.volume_Icc,← oRm (Real.exp_nonneg _)]; congr 1; ring
  have hB:(∏ w∈Finset.univ.erase (w₀:InfinitePlace K),volume (if w=w₀ then Set.Icc (-η) η else Set.Icc (-η) (1+η)))<=ENNReal.ofReal (3^r_card):=by
   rw [prod_congr rfl fun w hw=>by rw [if_neg (Finset.ne_of_mem_erase hw),Real.volume_Icc],
    pCt,card_erase_of_mem (mU (w₀:InfinitePlace K)),Finset.card_univ,← oRp (by linarith:(0:V)<=1+η - -η)]
   exact oRl (pL (by linarith) (by linarith) _)
  exact (vol_expBox K _ (fun _=>by split_ifs <;> exact mIc) (by positivity) hA hB).trans (oRl (by dsimp [C_slab0,K_reg,η,r_card,d]; ring_nf; rfl))
 have hvolS:volume (⋃ p,Slab p)<=ENNReal.ofReal (C_slab1*δ):=by
  have hbS:∀ p:{w:InfinitePlace K // w ≠ w₀} × Bool,volume (Slab p)<=ENNReal.ofReal (K_reg*((exp (d:V)/(d:V))*((2*η)*3^r_card))):=fun ⟨⟨w₁,hw₁⟩,b⟩=>by
   let I:InfinitePlace K->Set V:=fun w=>if w=w₀ then Set.Iic η else if w=w₁ then let c:V:=if b then 1 else 0; Set.Icc (c - η) (c+η) else Set.Icc (-η) (1+η)
   have hA:∫⁻ t in I w₀,ENNReal.ofReal (exp (t*(d:V)))<=ENNReal.ofReal (exp (d:V)/(d:V)):=by
    dsimp only [I]; rw [if_pos rfl]
    simp_rw [mCm _ (d:V)]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hd_posR η) (eOf fun _=>Real.exp_nonneg _),integral_exp_mul_Iic hd_posR η]
    exact oRl (ddr (eLe.mpr (by nlinarith)) hd_posR.le)
   have hB:(∏ w∈Finset.univ.erase (w₀:InfinitePlace K),volume (I w))<=ENNReal.ofReal ((2*η)*3^r_card):=by
    rw [← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hw₁,mU _⟩)]
    dsimp only [I]; rw [if_neg hw₁,if_pos rfl,Real.volume_Icc,show (if b then (1:V) else 0)+η - ((if b then 1 else 0) - η)=2*η by ring,
     show ENNReal.ofReal ((2*η)*3^r_card)=ENNReal.ofReal (2*η)*ENNReal.ofReal (3^r_card) from oRm (by positivity)]
    refine mll ?_ zero_le
    rw [prod_congr rfl fun w hw=>by rw [if_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)),if_neg (Finset.ne_of_mem_erase hw),Real.volume_Icc],
     pCt,← oRp (by linarith:(0:V)<=1+η - -η)]
    have hcl:((Finset.univ.erase (w₀:InfinitePlace K)).erase w₁).card<=r_card:=by
     simpa [r_card,card_erase_of_mem (mU (w₀:InfinitePlace K))] using cLc (Finset.erase_subset w₁ (Finset.univ.erase (w₀:InfinitePlace K)))
    exact oRl ((pL (by linarith) (by linarith) _).trans (pLr (by norm_num) hcl))
   exact (vol_expBox K I (fun _=>by dsimp only [I]; split_ifs <;> first | exact measurableSet_Iic | exact mIc) (by positivity) hA hB).trans (oRl (by dsimp [K_reg,d]; ring_nf; rfl))
  exact (vol_iUnion_le hbS).trans (oRl (by dsimp [C_slab1,K_reg,η,r_card,d]; ring_nf; rfl))
 refine ((measure_mono hcover).trans ((measure_union_le _ _).trans (aLa (measure_union_le _ _) le_rfl))).trans ?_
 refine (aLa (aLa hvol1 hvol0) hvolS).trans ?_
 rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
 exact oRl (by nlinarith [lmr (C_big*max 4 α) (C_case1+C_slab0+C_slab1)])
lemma z65 {E:Type*} [NormedAddCommGroup E] [NormedSpace V E] {r R:V} (hr:0 < r) (hR:0<=R) (A:Set E):
    Metric.cthickening R (r • A) ⊆ r • Metric.cthickening (R/r) A:=fun z hz=>by
 rcases A.eq_empty_or_nonempty with rfl | hA
 . simp [Metric.cthickening_empty] at hz
 rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
 rw [Metric.mem_cthickening_iff] at hz ⊢
 have hinf:Metric.infDist z (r • A)<=R:=by rw [Metric.infDist,← ENNReal.toReal_ofReal hR]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
 have hinv:Metric.infDist (r⁻¹ • z) A<=R/r:=le_of_forall_pos_lt_add fun δ hδ=>by
  obtain ⟨_,⟨y,hy,rfl⟩,hd⟩:=(Metric.infDist_lt_iff hA.smul_set).mp (by nlinarith:Metric.infDist z (r • A) < R+r*δ)
  refine lLt (Metric.infDist_le_dist_of_mem hy) ?_
  rw [dist_eq_norm] at hd ⊢
  rw [show r⁻¹ • z - y=r⁻¹ • (z - r • y) by rw [smul_sub,inv_smul_smul₀ hr.ne'],_root_.norm_smul,rNa,aOn (inv_nonneg.mpr hr.le)]
  exact (mul_lt_mul_of_pos_left hd (inv_pos.mpr hr)).trans_eq (by field_simp [hr.ne'])
 rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hA)]
 exact oRl (by simpa [Metric.infDist] using hinv)
lemma z18 (K:Type*) [Field K] [NumberField K] (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):
    ∃ C_err:V,0 < C_err/\∀ t:V,1<=t->
      |(Nat.card ({x:mixedSpace K | x∈fundamentalCone K/\mixedEmbedding.norm x<=t} ∩ (mixedEmbedding.idealLattice K I:Set (mixedSpace K)):Set (mixedSpace K)):V) -
        (volume.real (normLeOne K)/ZLattice.covolume (mixedEmbedding.idealLattice K I) volume)*t| <= C_err*t^(1 - 1/(2*(Module.finrank ℚ K:V))):=by
 obtain ⟨C₀,hC₀_pos,hC₀⟩:=z2 K
 let d:ℕ:=Module.finrank ℚ K
 have hd_posR:(0:V) < (d:V):=ncp.mpr Module.finrank_pos
 have hexp_nn:0<=1 - 1/(2*(d:V)):=by
  have:(1:V)<=(d:V):=by exact_mod_cast (Module.finrank_pos:0 < d)
  have:1/(2*(d:V))<=1/2:=by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith
 let L:=mixedEmbedding.idealLattice K I; let b:=fractionalIdealLatticeBasis K I
 have hspan:Submodule.span ℤ (Set.range b)=L:=span_idealLatticeBasis K I
 let F:=ZSpan.fundamentalDomain b
 have hcov_pos:0 < ZLattice.covolume L volume:=ZLattice.covolume_pos L volume
 have hvolF_eq:volume F=ENNReal.ofReal (ZLattice.covolume L volume):=by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (fundamentalDomain_idealLattice K I),measureReal_def,
   ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne]
 let R:V:=(∑ i,‖b i‖)+1
 have hR_pos:0 < R:=by have:0<=∑ i,‖b i‖:=sN fun _ _=>norm_nonneg _; linarith
 have hF_norm:∀ y∈F,‖y‖<=R:=fun y hy=>by have:=ZSpan.norm_fract_le b y; rw [ZSpan.fract_eq_self.mpr hy] at this; linarith
 let S (t:V):Set (mixedSpace K):={x | x∈fundamentalCone K/\mixedEmbedding.norm x<=t}
 have hr_pow:∀ t:V,0 < t->(t^((1:V)/(d:V)))^d=t:=fun t ht=>by rw [← rnc,← rmul ht.le,oDm hd_posR.ne',rp1]
 have hS_eq:∀ t:V,0 < t->S t=(t^((1:V)/(d:V))) • normLeOne K:=fun t ht=>by
  let r:=t^((1:V)/(d:V)); have hr:0 < r:=rp ht _
  ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [S,normLeOne,Set.mem_inter_iff,Set.mem_ofPred_eq,fundamentalCone.smul_mem_iff_mem (inv_ne_zero hr.ne'),
   mixedEmbedding.norm_smul,abs_of_pos (inv_pos.mpr hr),inv_pow]
  exact and_congr_right fun _=>by change _ ↔ (r^d)⁻¹*mixedEmbedding.norm x<=1; rw [hr_pow t ht,inv_mul_le_iff₀ ht,mul_one]
 have hfin:∀ t:V,0 < t->(S t ∩ (L:Set (mixedSpace K))).Finite:=fun t ht=>by
  rw [← hspan,hS_eq t ht]
  obtain ⟨M,hM⟩:=isBounded_iff_forall_norm_le.mp (isBounded_normLeOne K)
  refine ZSpan.setFinite_inter b (isBounded_iff_forall_norm_le.mpr ⟨(t^((1:V)/(d:V)))*max M 0,?_⟩)
  rintro _ ⟨y,hy,rfl⟩; rw [_root_.norm_smul,rNa,abs_of_pos (rp ht _)]; exact mll ((hM y hy).trans (lml _ _)) (rp ht _).le
 let C_big:V:=C₀*Real.sqrt R/ZLattice.covolume L volume
 let C_small:V:=(Nat.card (S (R^d) ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V)+(volume.real (normLeOne K)/ZLattice.covolume L volume)*(R^d)+1
 have hCsm_pos:0 < C_small:=by
  have:0<=volume.real (normLeOne K)/ZLattice.covolume L volume*R^d:=mn (dn ENNReal.toReal_nonneg hcov_pos.le) (pNn hR_pos.le d)
  dsimp [C_small]; positivity
 refine ⟨max C_small C_big,lTl hCsm_pos (lml _ _),fun t ht1=>?_⟩
 by_cases ht_big:R^d<=t
 . have ht_pos:0 < t:=lTl (pow_pos hR_pos d) ht_big
   let r:=t^((1:V)/(d:V)); have hr:0 < r:=rp ht_pos _
   have hRr:R<=r:=by
    have h1:=(rle (pNn hR_pos.le d) ht_big (by positivity:0<=(1:V)/(d:V)))
    rwa [← rnc,← rmul hR_pos.le,mul_one_div_cancel hd_posR.ne',rp1] at h1
   let A:=(hfin t ht_pos).toFinset
   have hA_card:(A.card:V)=(Nat.card (S t ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V):=by rw [nCe,Set.ncard_eq_toFinset_card _ (hfin t ht_pos)]
   let U:=⋃ x∈A,x +ᵥ F; let T:=Metric.cthickening R (frontier (S t))
   have hvol_St:volume (S t)=ENNReal.ofReal (volume.real (normLeOne K)*t):=by
    rw [hS_eq t ht_pos,Measure.addHaar_smul_of_nonneg volume hr.le,mixedEmbedding.finrank]
    change ENNReal.ofReal (r^d)*volume (normLeOne K)=_
    rw [hr_pow t ht_pos,← ENNReal.ofReal_toReal (isBounded_normLeOne K).measure_lt_top.ne,← oRm ht_pos.le,mCm]; rfl
   have hdisj:Set.PairwiseDisjoint (A:Set (mixedSpace K)) (fun x=>x +ᵥ F):=fun x₁ hx₁ x₂ hx₂ hne=>
    Set.disjoint_left.mpr fun z hz₁ hz₂=>by
     obtain ⟨y₁,hy₁,rfl⟩:=Set.mem_vadd_set.mp hz₁; obtain ⟨y₂,hy₂,heq⟩:=Set.mem_vadd_set.mp hz₂
     have h1:(⟨-x₁,neg_mem (hspan ▸ ((hfin t ht_pos).mem_toFinset.mp hx₁).2)⟩:Submodule.span ℤ (Set.range b)) +ᵥ (x₁ +ᵥ y₁)∈F:=by
      change (-x₁)+(x₁+y₁)∈F; simpa using hy₁
     have h2:(⟨-x₂,neg_mem (hspan ▸ ((hfin t ht_pos).mem_toFinset.mp hx₂).2)⟩:Submodule.span ℤ (Set.range b)) +ᵥ (x₁ +ᵥ y₁)∈F:=by
      change (-x₂)+(x₁+y₁)∈F; rw [vadd_eq_add,vadd_eq_add] at heq; rw [← heq]; simpa using hy₂
     exact hne (neg_injective (congrArg Subtype.val ((ZSpan.exist_unique_vadd_mem_fundamentalDomain b _).unique h1 h2)))
   have hvol_U:volume U=ENNReal.ofReal ((A.card:V)*ZLattice.covolume L volume):=by
    rw [MeasureTheory.measure_biUnion_finset hdisj fun x _=>(ZSpan.fundamentalDomain_measurableSet b).const_vadd x,
     sc rfl fun x _=>measure_vadd volume x F,sCt,nSm,hvolF_eq,← ENNReal.ofReal_natCast,← oRm (cn _)]
   have hvol_T:volume T<=ENNReal.ofReal (C₀*Real.sqrt R*t^(1 - 1/(2*(d:V)))):=by
    have hfr:frontier (S t)=r • frontier (normLeOne K):=by rw [hS_eq t ht_pos]; exact (Homeomorph.smulOfNeZero r hr.ne').image_frontier (normLeOne K) |>.symm
    have hTm:volume T<=volume (r • Metric.cthickening (R/r) (frontier (normLeOne K))):=measure_mono (by dsimp [T]; rw [hfr]; exact z65 hr hR_pos.le _)
    have hTr:volume (r • Metric.cthickening (R/r) (frontier (normLeOne K)))=ENNReal.ofReal t*volume (Metric.cthickening (R/r) (frontier (normLeOne K))):=by
     rw [Measure.addHaar_smul_of_nonneg volume hr.le,mixedEmbedding.finrank]
     exact congrArg (· * _) (congrArg ENNReal.ofReal (hr_pow t ht_pos))
    refine (hTm.trans_eq hTr).trans ((mll (hC₀ (R/r) (div_pos hR_pos hr) ((div_le_one hr).mpr hRr)) zero_le).trans_eq ?_)
    rw [← oRm ht_pos.le]; congr 1; rw [Real.sqrt_div hR_pos.le,Real.sqrt_eq_rpow r]
    have hsr:r^((1:V)/2)=t^(1/(2*(d:V))):=by dsimp [r]; rw [← rmul ht_pos.le]; congr 1; ring
    rw [hsr,← show t/t^(1/(2*(d:V)))=t^(1 - 1/(2*(d:V))) by rw [Real.rpow_sub ht_pos,rp1]]; ring
   have hSt_sub:S t ⊆ U ∪ T:=fun z hz=>by
    by_cases hzU:z∈U
    . exact Or.inl hzU
    . right; let x:=(ZSpan.floor b z:mixedSpace K); let y:=ZSpan.fract b z
      have hyF:y∈F:=ZSpan.fract_mem_fundamentalDomain b z
      have hxS:x ∉ S t:=fun h=>hzU (Set.mem_biUnion ((hfin t ht_pos).mem_toFinset.mpr ⟨h,hspan ▸ (ZSpan.floor b z).2⟩) ⟨y,hyF,by dsimp [x,y,ZSpan.fract]; simp⟩)
      obtain ⟨p,hp,hzp,_⟩:=z43 hz hxS
      exact Metric.mem_cthickening_of_dist_le z p R _ hp (by rw [dist_eq_norm]; exact hzp.trans (by rw [show x - z=-y by dsimp [x,y,ZSpan.fract]; abel,norm_neg]; exact hF_norm y hyF))
   have hU_sub:U ⊆ S t ∪ T:=fun z hz=>by
    by_cases hzS:z∈S t
    . exact Or.inl hzS
    . right; obtain ⟨x,hxA,hz'⟩:=Set.mem_iUnion₂.mp hz; obtain ⟨y,hyF,rfl⟩:=Set.mem_vadd_set.mp hz'
      obtain ⟨p,hp,_,hzp⟩:=z43 ((hfin t ht_pos).mem_toFinset.mp hxA).1 hzS
      exact Metric.mem_cthickening_of_dist_le (x +ᵥ y) p R _ hp (by rw [dist_eq_norm]; exact hzp.trans (by simpa [vadd_eq_add] using hF_norm y hyF))
   have hT_nn:0<=C₀*Real.sqrt R*t^(1 - 1/(2*(d:V))):=by positivity
   have hU_nn:0<=(A.card:V)*ZLattice.covolume L volume:=by positivity
   have hS_nn:0<=volume.real (normLeOne K)*t:=mn ENNReal.toReal_nonneg ht_pos.le
   have h1R:volume.real (normLeOne K)*t<=(A.card:V)*ZLattice.covolume L volume+C₀*Real.sqrt R*t^(1 - 1/(2*(d:V))):=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hU_nn hT_nn)).mp (by rw [ENNReal.ofReal_add hU_nn hT_nn,← hvol_St,← hvol_U]; exact ((measure_mono hSt_sub).trans (measure_union_le U T)).trans (aLa le_rfl hvol_T))
   have h2R:(A.card:V)*ZLattice.covolume L volume<=volume.real (normLeOne K)*t+C₀*Real.sqrt R*t^(1 - 1/(2*(d:V))):=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hS_nn hT_nn)).mp (by rw [ENNReal.ofReal_add hS_nn hT_nn,← hvol_St,← hvol_U]; exact ((measure_mono hU_sub).trans (measure_union_le (S t) T)).trans (aLa le_rfl hvol_T))
   have habs:|(A.card:V)*ZLattice.covolume L volume - volume.real (normLeOne K)*t| <= C₀*Real.sqrt R*t^(1 - 1/(2*(d:V))):=aLe.mpr ⟨by linarith,by linarith⟩
   rw [← hA_card,show (A.card:V) - (volume.real (normLeOne K)/ZLattice.covolume L volume)*t=((A.card:V)*ZLattice.covolume L volume - volume.real (normLeOne K)*t)/ZLattice.covolume L volume by field_simp [hcov_pos.ne'],
    abs_div,abs_of_pos hcov_pos]
   exact ((ddr habs hcov_pos.le).trans_eq (by dsimp [C_big]; ring)).trans (mlr (lmr _ _) (rn ht_pos.le _))
 . push Not at ht_big
   have hsub:S t ∩ (L:Set (mixedSpace K)) ⊆ S (R^d) ∩ (L:Set (mixedSpace K)):=fun x ⟨⟨hx1,hx2⟩,hxL⟩=>⟨⟨hx1,hx2.trans ht_big.le⟩,hxL⟩
   have hcard_le:(Nat.card (S t ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V)<=(Nat.card (S (R^d) ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V):=by
    exact_mod_cast Nat.card_mono (hfin (R^d) (pow_pos hR_pos d)) hsub
   have hvn:0<=volume.real (normLeOne K)/ZLattice.covolume L volume:=dn ENNReal.toReal_nonneg hcov_pos.le
   have habs:|(Nat.card (S t ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V) - (volume.real (normLeOne K)/ZLattice.covolume L volume)*t| <= C_small:=by
    simp only [C_small,nCe] at hcard_le ⊢
    have h1:=mll ht_big.le hvn
    have h2:(0:V)<=((S t ∩ (L:Set (mixedSpace K))).ncard:V):=cn _
    have h3:(0:V)<=((S (R^d) ∩ (L:Set (mixedSpace K))).ncard:V):=cn _
    exact aLe.mpr ⟨by linarith,by linarith [mn hvn (by linarith:0<=t),mn hvn (pNn hR_pos.le d)]⟩
   exact (habs.trans (lml _ _)).trans (by simpa using mll (Real.one_le_rpow ht1 hexp_nn) (lTr hCsm_pos.le (lml C_small C_big)))
lemma z3 (K:Type*) [Field K] [NumberField K] {C:ClassGroup (𝓞 K)} {J:(Ideal (𝓞 K))⁰} (hJ:ClassGroup.mk0 J=C⁻¹) (s:V):
    Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=s/\ClassGroup.mk0 I=C}=
    Nat.card {I:(Ideal (𝓞 K))⁰ // (J:Ideal (𝓞 K)) ∣ I/\Submodule.IsPrincipal (I:Ideal (𝓞 K))/\(Ideal.absNorm (I:Ideal (𝓞 K)):V)<=s*(Ideal.absNorm (J:Ideal (𝓞 K)):V)}:=by
 have hdvd:∀ I:(Ideal (𝓞 K))⁰,(J:Ideal (𝓞 K)) ∣ (I:Ideal (𝓞 K)) ↔ J ∣ I:=fun I=>
  ⟨fun ⟨M,hM⟩=>⟨⟨M,mNZ (show M ≠ ⊥ from fun h=>(nonZeroDivisors.ne_zero I.2) (by rw [hM,h,Ideal.mul_bot]; rfl))⟩,Subtype.ext hM⟩,fun ⟨M,hM⟩=>⟨M.1,congrArg Subtype.val hM⟩⟩
 simp_rw [hdvd]
 refine Nat.card_congr (((Equiv.dvd J).subtypeEquiv fun I=>?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun I:(Ideal (𝓞 K))⁰=>J ∣ I) _))
 rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
 simp_rw [Equiv.dvd_apply,Submonoid.coe_mul,← Submonoid.mul_def,_root_.map_mul,hJ,inv_mul_eq_one,ncm,mCm s,eq_comm,and_comm,and_congr_left_iff]
 exact fun _=>(mul_le_mul_iff_of_pos_left (ncp.mpr (aNP J))).symm
def z115 (K:Type*) [Field K] [NumberField K] (n:ℕ):ℕ:=Nat.card {I:Ideal (𝓞 K) // Ideal.absNorm I=n}
lemma z4 (K:Type*) [Field K] [NumberField K] {X:V} (hX0:0<=X):
    (∑ n∈Finset.Icc 1 ⌊X⌋₊,(z115 K n:V))=∑ C:ClassGroup (𝓞 K),(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V):=by
 have hfin:Set.Finite {I:(Ideal (𝓞 K))⁰ | (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X}:=
  Set.finite_coe_iff.mp (by simp_rw [← nlf hX0]; exact Ideal.finite_setOfPred_absNorm_le₀ ⌊X⌋₊)
 let S:=hfin.toFinset
 have hS:∀ I:(Ideal (𝓞 K))⁰,I∈S ↔ (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X:=fun _=>by simp [S]
 have h1:(S.card:V)=∑ C:ClassGroup (𝓞 K),(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V):=by
  rw [Finset.card_eq_sum_card_fiberwise (f:=ClassGroup.mk0) (t:=Finset.univ) fun _ _=>mU _,Nat.cast_sum]
  refine sc rfl fun C _=>congrArg Nat.cast ?_
  change (S.filter fun I=>ClassGroup.mk0 I=C).card=Nat.card ↑({I:(Ideal (𝓞 K))⁰ | (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:Set _)
  rw [nCe,show ({I:(Ideal (𝓞 K))⁰ | (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:Set _)=↑(S.filter fun I=>ClassGroup.mk0 I=C) by ext; simp [hS],Set.ncard_coe_finset]
 rw [← h1]; symm
 rw [Finset.card_eq_sum_card_fiberwise (f:=fun I:(Ideal (𝓞 K))⁰=>Ideal.absNorm I.1) (t:=Finset.Icc 1 ⌊X⌋₊)
   (fun I hI=>mI.mpr ⟨aNP I,(nlf hX0).mpr ((hS I).mp hI)⟩),Nat.cast_sum]
 refine sc rfl fun n hn=>congrArg Nat.cast ?_
 have hfn:Set.Finite {I:Ideal (𝓞 K) | Ideal.absNorm I=n}:=Set.finite_coe_iff.mp (Ideal.finite_setOfPred_absNorm_eq n)
 change _=Nat.card ↑({I:Ideal (𝓞 K) | Ideal.absNorm I=n}:Set _)
 rw [nCe,Set.ncard_eq_toFinset_card _ hfn]
 exact cBj (fun I _=>I.1) (fun _ h=>hfn.mem_toFinset.mpr (mf.mp h).2) (fun _ _ _ _ h=>Subtype.ext h) fun I hI=>by
  have hIn:Ideal.absNorm I=n:=hfn.mem_toFinset.mp hI
  exact ⟨⟨I,mNZ (show I ≠ ⊥ from fun h=>by rw [h,Ideal.absNorm_bot] at hIn; have:=(mI.mp hn).1; omega)⟩,mf.mpr ⟨(hS _).mpr (hIn ▸ (nlf hX0).mp (mI.mp hn).2),hIn⟩,rfl⟩
theorem z21 (K:Type*) [Field K] [NumberField K]:
    ∃ κ C_K:V,0 < κ/\0 < C_K/\∀ X:V,1<=X->|(∑ n∈Finset.Icc 1 ⌊X⌋₊,(z115 K n:V)) - κ*X| <= C_K*X^(1 - 1/(2*(Module.finrank ℚ K:V))):=by
 let d:ℕ:=Module.finrank ℚ K
 have hvol1:0 < volume.real (normLeOne K):=by
  rw [measureReal_def]
  refine ENNReal.toReal_pos ?_ (isBounded_normLeOne K).measure_lt_top.ne
  rw [volume_normLeOne]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (by simp [NNReal.pi_ne_zero]))) (ENNReal.ofReal_pos.mpr (regulator_pos K)).ne'
 have htors:(0:V) < (torsionOrder K:V):=ncp.mpr (nPos (torsionOrder_ne_zero K))
 have hper:∀ C:ClassGroup (𝓞 K),∃ κ_C C_C:V,0 < κ_C/\0 < C_C/\∀ X:V,1<=X->
   |(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V) - κ_C*X| <= C_C*X^(1 - 1/(2*(d:V))):=fun C=>by
  obtain ⟨J,hJ⟩:=ClassGroup.mk0_surjective C⁻¹
  have hNJ:(0:V) < (Ideal.absNorm (J:Ideal (𝓞 K)):V):=ncp.mpr (aNP J)
  let L:=mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)
  have hcov:=ZLattice.covolume_pos L volume
  obtain ⟨C_err,hCe,hB⟩:=z18 K (FractionalIdeal.mk0 K J)
  let κ_C:=(volume.real (normLeOne K)/ZLattice.covolume L volume)*(Ideal.absNorm (J:Ideal (𝓞 K)):V)/(torsionOrder K:V)
  let C_C:=(C_err*(Ideal.absNorm (J:Ideal (𝓞 K)):V)^(1 - 1/(2*(d:V))))/(torsionOrder K:V)
  refine ⟨κ_C,C_C,by positivity,by positivity,fun X hX1=>?_⟩
  have hNJ1:(1:V)<=(Ideal.absNorm (J:Ideal (𝓞 K)):V):=by exact_mod_cast aNP J
  have hceq:(Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V)*(torsionOrder K:V)=
    (Nat.card ({x:mixedSpace K | x∈fundamentalCone K/\mixedEmbedding.norm x<=X*(Ideal.absNorm (J:Ideal (𝓞 K)):V)} ∩ (L:Set (mixedSpace K)):Set (mixedSpace K)):V):=by
   rw [z3 K hJ X,← ncm,fundamentalCone.card_isPrincipal_dvd_norm_le K J (X*(Ideal.absNorm (J:Ideal (𝓞 K)):V))]
   exact congrArg Nat.cast (Nat.card_congr (Equiv.ofBijective (fun a=>⟨a.1.1,⟨⟨a.1.2.1,a.2⟩,a.1.2.2⟩⟩)
     ⟨fun _ _ h=>Subtype.ext (Subtype.ext (Subtype.mk.inj h)),fun ⟨x,⟨⟨h1,h2⟩,hL⟩⟩=>⟨⟨⟨x,⟨h1,hL⟩⟩,h2⟩,rfl⟩⟩))
  have hbd:=hB (X*(Ideal.absNorm (J:Ideal (𝓞 K)):V)) (by nlinarith)
  rw [← hceq] at hbd
  rw [show (Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V) - κ_C*X=
    ((Nat.card {I:(Ideal (𝓞 K))⁰ // (Ideal.absNorm (I:Ideal (𝓞 K)):V)<=X/\ClassGroup.mk0 I=C}:V)*(torsionOrder K:V) -
     (volume.real (normLeOne K)/ZLattice.covolume L volume)*(X*(Ideal.absNorm (J:Ideal (𝓞 K)):V)))/(torsionOrder K:V) by dsimp [κ_C]; field_simp [htors.ne'],
   abs_div,abs_of_pos htors]
  exact (ddr hbd htors.le).trans_eq (by rw [Real.mul_rpow (by linarith) hNJ.le]; dsimp [C_C]; ring)
 choose κ_fn C_fn hκ hC hbd using hper
 refine ⟨∑ C,κ_fn C,∑ C,C_fn C,Finset.sum_pos (fun C _=>hκ C) ⟨1,mU _⟩,Finset.sum_pos (fun C _=>hC C) ⟨1,mU _⟩,fun X hX1=>?_⟩
 rw [z4 K (by linarith),Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
 exact (aSa _ _).trans (sls fun C _=>hbd C X hX1)
end
section
open scoped BigOperators Classical
open Finset Real NumberField
open _root_.ArithmeticFunction hiding log
lemma sum_Icc_sub (u:ℕ->V) {a b:ℕ} (h:a<=b+1):(∑ n∈Icc a b,(u n - u (n+1)))=u a - u (b+1):=by
 induction b with
 | zero=>
   by_cases ha:a=0
   . subst ha; simp
   . rw [Icc_eq_empty (by omega)]; simp [show a=1 by omega]
 | succ k ih=>
   by_cases hk:a<=k+1
   . rw [sIt (by omega),ih hk]; ring
   . rw [Icc_eq_empty (by omega)]; simp [show a=k+2 by omega]
lemma rpow_mvt_unit {a α:V} (ha:0 < a):∃ c∈Set.Ioo a (a+1),(a+1)^α - a^α=α*c^(α - 1):=by
 obtain ⟨c,hc,hmv⟩:=exists_hasDerivAt_eq_slope (fun t:V=>t^α) (fun t=>α*t^(α - 1)) (by linarith:a < a+1)
   (fun t ht=>(Real.continuousAt_rpow_const t α (Or.inl (lTl ha ht.1).ne')).continuousWithinAt)
   (fun t ht=>Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha ht.1).ne'))
 exact ⟨c,hc,by rw [show a+1 - a=1 by ring,div_one] at hmv; exact hmv.symm⟩
lemma z109 (f g:ℕ->V) (N:ℕ) (hN:1<=N):(∑ n∈Icc 1 N,f n*g n)=(∑ m∈Icc 1 N,f m)*g N+∑ n∈Icc 1 (N - 1),(∑ m∈Icc 1 n,f m)*(g n - g (n+1)):=by
 induction N with
 | zero=>omega
 | succ k ih=>
   by_cases hk:k=0
   . subst hk; simp
   . rw [sIt (by omega:1<=k+1),ih (by omega),show k+1 - 1=k by omega,sIt (by omega:1<=k+1)]
     have h2:(∑ n∈Icc 1 k,(∑ m∈Icc 1 n,f m)*(g n - g (n+1)))=(∑ n∈Icc 1 (k - 1),(∑ m∈Icc 1 n,f m)*(g n - g (n+1)))+(∑ m∈Icc 1 k,f m)*(g k - g (k+1)):=by
      conv_lhs=>rw [show k=k - 1+1 by omega,sIt (by omega:1<=k - 1+1)]
      rw [show k - 1+1=k by omega]
     rw [h2]; ring
lemma z106 (N:ℕ):(∑ n∈Icc 2 N,(1:V)/((n:V)^2))<=1:=by
 by_cases hN:N < 2
 . rw [Icc_eq_empty (by omega),sum_empty]; norm_num
 . have h1:(∑ n∈Icc 2 N,(1:V)/(n:V)^2)<=∑ n∈Icc 1 (N - 1),((1:V)/(n:V) - 1/((n+1:ℕ):V)):=by
    rw [show Icc 2 N=(Icc 1 (N - 1)).image (· + 1) by ext k; simp only [mem_image,mI]; exact ⟨fun h=>⟨k - 1,by omega,by omega⟩,fun ⟨m,h,he⟩=>by omega⟩,
     sum_image fun _ _ _ _ h=>by omega]
    refine sls fun n hn=>?_
    have hp:(0:V) < (n:V):=by exact_mod_cast (by have:=(mI.mp hn).1; omega:0 < n)
    rw [div_sub_div _ _ hp.ne' (by positivity),one_mul,mul_one,show ((n+1:ℕ):V) - (n:V)=1 by push_cast; ring]
    exact oDl (by positivity) (by push_cast; nlinarith)
   refine h1.trans ?_
   rw [sum_Icc_sub (fun n=>(1:V)/(n:V)) (by omega)]
   simp only [nc1,div_one]; linarith [show (0:V)<=1/((N - 1+1:ℕ):V) by positivity]
lemma z73 (N:ℕ):(∑ n∈Icc 2 N,(1:V)/(n:V)^((3:V)/2))<=2:=by
 by_cases hN:N < 2
 . rw [Icc_eq_empty (by omega),sum_empty]; norm_num
 . have h1:(∑ n∈Icc 2 N,(1:V)/(n:V)^((3:V)/2))<=∑ n∈Icc 1 (N - 1),((2:V)/sqrt (n:V) - 2/sqrt ((n+1:ℕ):V)):=by
    rw [show Icc 2 N=(Icc 1 (N - 1)).image (· + 1) by ext k; simp only [mem_image,mI]; exact ⟨fun h=>⟨k - 1,by omega,by omega⟩,fun ⟨m,h,he⟩=>by omega⟩,
     sum_image fun _ _ _ _ h=>by omega]
    refine sls fun n hn=>?_
    have hn1:1<=n:=(mI.mp hn).1
    have hp:(0:V) < (n:V):=by exact_mod_cast (by omega:0 < n)
    have hq:(0:V) < ((n+1:ℕ):V):=by positivity
    have hsq1:0 < sqrt (n:V):=sqrt_pos.mpr hp; have hsq2:0 < sqrt ((n+1:ℕ):V):=sqrt_pos.mpr hq
    have hle:sqrt (n:V)<=sqrt ((n+1:ℕ):V):=sqrt_le_sqrt (by push_cast; linarith)
    have hd:(sqrt ((n+1:ℕ):V) - sqrt (n:V))*(sqrt ((n+1:ℕ):V)+sqrt (n:V))=1:=by
     have:=sq_sqrt hq.le; have:=sq_sqrt hp.le; push_cast at *; nlinarith
    have hrp:((n+1:ℕ):V)^((3:V)/2)=((n+1:ℕ):V)*sqrt ((n+1:ℕ):V):=by rw [show (3:V)/2=1+1/2 by norm_num,rpa hq,rp1,sqrt_eq_rpow]
    rw [hrp,div_sub_div _ _ hsq1.ne' hsq2.ne',div_le_div_iff₀ (by positivity) (by positivity)]
    have:=mul_self_sqrt hq.le; nlinarith [mlr hle hsq2.le]
   refine h1.trans ?_
   rw [sum_Icc_sub (fun n=>(2:V)/sqrt (n:V)) (by omega)]
   simp only [nc1,sqrt_one,div_one]; linarith [show (0:V)<=2/sqrt ((N - 1+1:ℕ):V) by positivity]
lemma z82 (N:ℕ):(∑ n∈Icc 2 N,log (n:V)/((n:V)^2))<=4:=by
 have hle:∀ n∈Icc 2 N,log (n:V)/((n:V)^2)<=2*(1/(n:V)^((3:V)/2)):=fun n hn=>by
  have hp:(0:V) < (n:V):=by exact_mod_cast (by have:=(mI.mp hn).1; omega:0 < n)
  have hlog:log (n:V)<=2*(n:V)^((1:V)/2):=by linarith [log_le_rpow_div hp.le (by norm_num:(0:V) < 1/2)]
  rw [mul_one_div,div_le_div_iff₀ (pow_pos hp 2) (rp hp _)]
  exact (mlr hlog (rp hp _).le).trans_eq (by rw [mul_assoc,← rpa hp]; norm_num)
 exact (sls hle).trans ((sm _ _ _).symm.trans_le (by linarith [z73 N]))
lemma z64 {δ:V} (hδ0:0 < δ) (hδ1:δ<=1) {N:ℕ} (hN:1<=N):(∑ n∈Icc 1 N,(n:V)^(δ - 1))<=(1+1/δ)*(N:V)^δ:=by
 rw [show Icc 1 N=insert 1 (Icc 2 N) by ext m; simp only [mI,mem_insert]; omega,sum_insert (by simp),nc1,Real.one_rpow]
 have h2:(∑ n∈Icc 2 N,(n:V)^(δ - 1))<=((N:V)^δ - 1)/δ:=by
  by_cases hN2:N < 2
  . rw [Icc_eq_empty (by omega),sum_empty,show N=1 by omega,nc1,Real.one_rpow,sub_self,zero_div]
  . have h1:(∑ n∈Icc 2 N,(n:V)^(δ - 1))<=∑ n∈Icc 1 (N - 1),((((n+1:ℕ):V)^δ - (n:V)^δ)/δ):=by
     rw [show Icc 2 N=(Icc 1 (N - 1)).image (· + 1) by ext k; simp only [mem_image,mI]; exact ⟨fun h=>⟨k - 1,by omega,by omega⟩,fun ⟨m,h,he⟩=>by omega⟩,
      sum_image fun _ _ _ _ h=>by omega]
     refine sls fun n hn=>?_
     have hp:(0:V) < (n:V):=by exact_mod_cast (by have:=(mI.mp hn).1; omega:0 < n)
     obtain ⟨c,hc,hmv⟩:=rpow_mvt_unit (α:=δ) hp
     have hc0:0 < c:=lt_trans hp hc.1
     have hmn:((n+1:ℕ):V)^(δ - 1)<=c^(δ - 1):=by
      rw [show δ - 1=-(1 - δ) by ring,rpow_neg (by positivity),rpow_neg hc0.le]
      exact inv_anti₀ (rp hc0 _) (rle hc0.le (by push_cast; exact hc.2.le) (by linarith))
     rw [lDi hδ0]; push_cast at hmn hmv ⊢; nlinarith
    refine h1.trans_eq ?_
    have hsub:=sum_Icc_sub (fun n=>-((n:V)^δ/δ)) (a:=1) (b:=N - 1) (by omega)
    have hcon:(∑ n∈Icc 1 (N - 1),((((n+1:ℕ):V)^δ - (n:V)^δ)/δ))=∑ n∈Icc 1 (N - 1),(-((n:V)^δ/δ) - -(((n+1:ℕ):V)^δ/δ)):=
     sc rfl fun _ _=>by ring
    rw [hcon,hsub,nc1,Real.one_rpow,show N - 1+1=N by omega]; ring
 have hN1:(1:V)<=(N:V)^δ:=one_le_rpow (by exact_mod_cast hN) hδ0.le
 have hd:((N:V)^δ - 1)/δ<=(1/δ)*(N:V)^δ:=by rw [one_div,inv_mul_eq_div]; exact ddr (by linarith) hδ0.le
 linarith
lemma z22 {δ:V} (hδ0:0 < δ) (hδ1:δ<=1/2) {N:ℕ} (hN:1<=N):(∑ n∈Icc 1 N,Λ n/(n:V)^(1 - δ))<=((log 4+4)*(2+1/δ))*(N:V)^δ:=by
 rw [sc rfl fun n _=>show Λ n/(n:V)^(1 - δ)=Λ n*(n:V)^(-(1 - δ)) by rw [rpow_neg (cn _),div_eq_mul_inv],z109 _ _ N hN]
 have hpsi:∀ k:ℕ,(∑ m∈Icc 1 k,Λ m)<=(log 4+4)*(k:V):=fun k=>by
  have:∑ m∈Icc 1 k,Λ m=Chebyshev.psi (k:V):=by unfold Chebyshev.psi; rw [nFn]; exact sc (by ext m; simp only [mI,mem_Ioc]; omega) fun _ _=>rfl
  rw [this]; exact Chebyshev.psi_le_const_mul_self (cn k)
 have hC0:0 < log 4+4:=by linarith [lpos (by norm_num:(1:V) < 4)]
 have hN0:(0:V) < (N:V):=by exact_mod_cast (by omega:0 < N)
 have ht1:(∑ m∈Icc 1 N,Λ m)*(N:V)^(-(1 - δ))<=(log 4+4)*(N:V)^δ:=
  (mlr (hpsi N) (rn hN0.le _)).trans_eq (by rw [mul_assoc,mCm (N:V),← Real.rpow_add_one hN0.ne']; congr 2; ring)
 have ht2:(∑ n∈Icc 1 (N - 1),(∑ m∈Icc 1 n,Λ m)*((n:V)^(-(1 - δ)) - ((n+1:ℕ):V)^(-(1 - δ))))<=(log 4+4)*((1+1/δ)*(N:V)^δ):=by
  have hstep:∑ n∈Icc 1 (N - 1),(∑ m∈Icc 1 n,Λ m)*((n:V)^(-(1 - δ)) - ((n+1:ℕ):V)^(-(1 - δ)))<=∑ n∈Icc 1 (N - 1),(log 4+4)*(n:V)^(δ - 1):=
   sls fun n hn=>by
    have hp:(0:V) < (n:V):=by exact_mod_cast (by have:=(mI.mp hn).1; omega:0 < n)
    obtain ⟨c,hc,hmv⟩:=rpow_mvt_unit (α:=-(1 - δ)) hp
    have hc0:0 < c:=lt_trans hp hc.1
    have hd_eq:(n:V)^(-(1 - δ)) - ((n+1:ℕ):V)^(-(1 - δ))=(1 - δ)*c^(δ - 2):=by push_cast at hmv ⊢; rw [show -(1 - δ) - 1=δ - 2 by ring] at hmv; linarith
    have hc_le:c^(δ - 2)<=(n:V)^(δ - 2):=by
     rw [show δ - 2=-(2 - δ) by ring,rpow_neg hc0.le,rpow_neg hp.le]
     exact inv_anti₀ (rp hp _) (rle hp.le hc.1.le (by linarith))
    have hmul:=mLm (hpsi n) (mll hc_le (by linarith:(0:V)<=1 - δ)) (mn (by linarith) (rn hc0.le _)) (mn hC0.le hp.le)
    rw [hd_eq]
    refine hmul.trans ?_
    have hpw:(n:V)*(n:V)^(δ - 2)=(n:V)^(δ - 1):=by rw [mCm,← Real.rpow_add_one hp.ne']; congr 1; ring
    rw [show (log 4+4)*(n:V)*((1 - δ)*(n:V)^(δ - 2))=(1 - δ)*((log 4+4)*(n:V)^(δ - 1)) by rw [← hpw]; ring]
    exact mul_le_of_le_one_left (mn hC0.le (rn hp.le _)) (by linarith)
  exact (hstep.trans (sln (Icc_subset_Icc_right (Nat.sub_le N 1)) fun _ _ _=>mn hC0.le (rn (cn _) _))).trans
   ((sm _ _ _).symm.trans_le (mll (z64 hδ0 (by linarith) hN) hC0.le))
 linarith
private lemma z70 (K:Type*) [Field K] [NumberField K] (p:ℕ):Ideal.absNorm (Ideal.span {(p:𝓞 K)})=p^Module.finrank ℚ K:=by
 rw [Ideal.absNorm_span_singleton,Algebra.norm_eq_matrix_det (Module.Free.chooseBasis ℤ (𝓞 K))]
 have hm:Algebra.leftMulMatrix (Module.Free.chooseBasis ℤ (𝓞 K)) (p:𝓞 K)=(p:ℤ) • (1:Matrix _ _ ℤ):=by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,Matrix.smul_apply,Matrix.one_apply,show (p:𝓞 K)*(Module.Free.chooseBasis ℤ (𝓞 K)) j=(p:ℤ) • _ by rw [zsmul_eq_mul,iCn],
   map_zsmul,Finsupp.coe_smul,Pi.smul_apply,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases h:i=j <;> simp [h,Ne.symm]
 rw [hm,Matrix.det_smul,Matrix.det_one,mul_one,← Module.finrank_eq_card_chooseBasisIndex,RingOfIntegers.rank K]; simp
private lemma z69 {a k:ℕ} (ha:2<=a) (hk:2<=k):¬ (a^k).Prime:=fun hpr=>by
 rcases hpr.eq_one_or_self_of_dvd a (dvd_pow_self a (by omega)) with h1 | hs
 . omega
 . have:a^1 < a^k:=Nat.pow_lt_pow_right (by omega) (by omega); simp at this; omega
private lemma z97 {α β:Type*} [DecidableEq β] {s:Finset α} {t:α->Finset β} {f:β->V} (hf:∀ x,0<=f x):(∑ x∈s.biUnion t,f x)<=∑ i∈s,∑ x∈t i,f x:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>rw [Finset.biUnion_insert,sum_insert ha]; linarith [Finset.sum_union_inter (s₁:=t a) (s₂:=s.biUnion t) (f:=f),sN (s:=t a ∩ s.biUnion t) fun x _=>hf x]
def z51 (K:Type*) [Field K] [NumberField K] (N:ℕ):Finset (Ideal (𝓞 K)):=(Set.finite_coe_iff.mp (Ideal.finite_setOfPred_absNorm_le₀ N)).toFinset.map ⟨Subtype.val,Subtype.val_injective⟩
lemma z31 (K:Type*) [Field K] [NumberField K] (N:ℕ) (I:Ideal (𝓞 K)):I∈z51 K N ↔ I ≠ ⊥/\Ideal.absNorm I<=N:=by
 simp only [z51,mMp,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Function.Embedding.coeFn_mk]
 exact ⟨fun ⟨⟨_,hJ⟩,hle,h⟩=>h ▸ ⟨nonZeroDivisors.ne_zero hJ,hle⟩,fun ⟨hI,hle⟩=>⟨⟨I,mNZ hI⟩,hle,rfl⟩⟩
lemma z32 (K:Type*) [Field K] [NumberField K] {P:Ideal (𝓞 K)} (hP_prime:P.IsPrime) (hP_ne:P ≠ ⊥):
    ∃ p:ℕ,p.Prime/\∃ f:ℕ,1<=f/\f<=Module.finrank ℚ K/\Ideal.absNorm P=p^f/\Ideal.span {(p:𝓞 K)}<=P:=by
 have hN0:Ideal.absNorm P ≠ 0:=fun h=>hP_ne (aNZ.mp h)
 have hN1:Ideal.absNorm P ≠ 1:=fun h=>hP_prime.ne_top (aN1.mp h)
 have hex:∀ n:ℕ,2<=n->(n:𝓞 K)∈P->∃ p:ℕ,p.Prime/\(p:𝓞 K)∈P:=fun n=>Nat.strong_induction_on n fun n ih hn hmem=>by
  let q:=n.minFac
  have hq:q.Prime:=Nat.minFac_prime (by omega)
  have hqd:q ∣ n:=Nat.minFac_dvd n
  rw [← nmdC hqd,Nat.cast_mul] at hmem
  rcases hP_prime.mem_or_mem hmem with h1 | h2
  . exact ⟨q,hq,h1⟩
  . by_cases hlt:n/q < 2
    . have:n/q=1:=by have:=Nat.div_pos (nld (by omega) hqd) hq.pos; omega
      rw [this,Nat.cast_one] at h2; exact (hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h2 isUnit_one)).elim
    . exact ih (n/q) (Nat.div_lt_self (by omega) hq.one_lt) (by omega) h2
 obtain ⟨p,hp,hpP⟩:=hex (Ideal.absNorm P) (by omega) (Ideal.absNorm_mem P)
 have hsp:Ideal.span {(p:𝓞 K)}<=P:=(sSL P).mpr hpP
 obtain ⟨f,hf_le,hf_eq⟩:=(Nat.dvd_prime_pow hp).mp ((z70 K p) ▸ aND hsp)
 exact ⟨p,hp,f,by by_contra h0; rw [show f=0 by omega,pow_zero] at hf_eq; exact hN1 hf_eq,hf_le,hf_eq,hsp⟩
lemma z39 (K:Type*) [Field K] [NumberField K] {p:ℕ} (hp:p.Prime) (S:Finset (Ideal (𝓞 K)))
    (hS:∀ P∈S,P.IsPrime/\P ≠ ⊥/\Ideal.span {(p:𝓞 K)}<=P):S.card<=Module.finrank ℚ K:=by
 have hcop:(S:Set (Ideal (𝓞 K))).Pairwise IsCoprime:=fun P₁ h₁ P₂ h₂ hne=>
  Ideal.isCoprime_iff_sup_eq.mpr (by_contra fun ht=>hne (((hS P₁ h₁).1.isMaximal (hS P₁ h₁).2.1).eq_of_le ht le_sup_left |>.trans
    (((hS P₂ h₂).1.isMaximal (hS P₂ h₂).2.1).eq_of_le ht le_sup_right).symm))
 have hdvd:∏ P∈S,Ideal.absNorm P ∣ p^Module.finrank ℚ K:=by
  rw [← map_prod,← z70 K p]; exact aND (by rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop]; exact le_iInf₂ fun P hP=>(hS P hP).2.2)
 have hpow:p^S.card<=∏ P∈S,Ideal.absNorm P:=(by simp:p^S.card=∏ _P∈S,p).trans_le (Finset.prod_le_prod' fun P hP=>by
  obtain ⟨q,hq,f,hf1,_,hf_eq,_⟩:=z32 K (hS P hP).1 (hS P hP).2.1
  have hqp:p=q:=((npd hq hp).mp (hq.dvd_of_dvd_pow (dTr (dvd_pow_self q (by omega)) (hf_eq ▸ (z70 K p ▸ aND (hS P hP).2.2))))).symm
  rw [hf_eq,← hqp]; exact Nat.le_self_pow (by omega) p)
 exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (hpow.trans (nld (pow_pos hp.pos _) hdvd))
lemma log_succ_sub_le {n:ℕ} (hn:1<=n) : log ((n+1:ℕ):V) - log (n:V)<=1/(n:V):=by
 have hnp:(0:V)<(n:V):=by exact_mod_cast (by omega : 0 < n)
 rw [← log_div (by positivity) hnp.ne']
 linarith [ll1 (div_pos (by positivity:(0:V)<((n+1:ℕ):V)) hnp), show ((n+1:ℕ):V)/(n:V) - 1=1/(n:V) by push_cast;field_simp [hnp.ne'];ring]
lemma card_absNorm_eq (K:Type*) [Field K] [NumberField K] {N n:ℕ} (hn1:1<=n) (hnN:n<=N) :
    ((z51 K N).filter (fun I=>Ideal.absNorm I=n)).card=z115 K n:=by
 dsimp [z115]
 have hfin:Set.Finite {I:Ideal (𝓞 K) | Ideal.absNorm I=n}:=Set.finite_coe_iff.mp (Ideal.finite_setOfPred_absNorm_eq n)
 change _=Nat.card ↑({I:Ideal (𝓞 K) | Ideal.absNorm I=n}:Set _)
 rw [nCe,Set.ncard_eq_toFinset_card _ hfin]
 exact cBj (fun I _=>I) (fun I hI=>hfin.mem_toFinset.mpr (mf.mp hI).2) (fun _ _ _ _ h=>h) fun I hI=>by
  have hIn:Ideal.absNorm I=n:=hfin.mem_toFinset.mp hI
  exact ⟨I,mf.mpr ⟨(z31 K N I).mpr ⟨fun h=>by rw [h,Ideal.absNorm_bot] at hIn;omega,hIn ▸ hnN⟩,hIn⟩,rfl⟩
lemma z50 (K:Type*) [Field K] [NumberField K] (N:ℕ) :
    let S_N:Finset (Ideal (𝓞 K)):=z51 K N
    let P_N:Finset (Ideal (𝓞 K)):=S_N.filter Ideal.IsPrime
    (∑ n∈Icc 1 N,(z115 K n:V)*log (n:V))=∑ P∈P_N,∑ k∈(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N),log (Ideal.absNorm P:V)*(∑ m∈Icc 1 (N/(Ideal.absNorm P)^k),(z115 K m:V)):=by
 intro S_N P_N
 have hPN:∀ P:Ideal (𝓞 K),P∈P_N ↔ P ≠ ⊥/\Ideal.absNorm P<=N/\P.IsPrime:=fun P=>by simp only [P_N,S_N,mf,z31];tauto
 have hLHS:(∑ n∈Icc 1 N,(z115 K n:V)*log (n:V))=∑ I∈S_N,log (Ideal.absNorm I:V):=by
  rw [← sFw (s:=S_N) (t:=Icc 1 N) (g:=Ideal.absNorm) (f:=fun I=>log (Ideal.absNorm I:V))
   fun I hI=>mI.mpr ⟨nPos fun h0=>((z31 K N I).mp hI).1 (aNZ.mp h0),((z31 K N I).mp hI).2⟩]
  refine sc rfl fun n hn=>by rw [sc rfl fun I hI=>by rw [(mf.mp hI).2],sCt,nSm,card_absNorm_eq K (mI.mp hn).1 (mI.mp hn).2]
 rw [hLHS]
 have hlog_I:∀ I∈S_N,log (Ideal.absNorm I:V)=∑ P∈P_N,∑ k∈(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N),if P^k ∣ I then log (Ideal.absNorm P:V) else 0:=fun I hI=>by
  obtain ⟨hIne,hIle⟩:=(z31 K N I).mp hI
  let F:=UniqueFactorizationMonoid.normalizedFactors I
  have hFp:F.prod=I:=by
   obtain ⟨u,hu⟩:=uPn hIne
   have hu1:(u:Ideal (𝓞 K))=1:=by rw [Ideal.one_eq_top];exact Ideal.isUnit_iff.mp u.isUnit
   rw [← hu,hu1,mul_one]
  have hlog_ms:log (Ideal.absNorm I:V)=(F.map (fun P=>log (Ideal.absNorm P:V))).sum:=by
   rw [← hFp,map_multiset_prod]
   have haux:∀ s:Multiset (Ideal (𝓞 K)),(∀ P∈s,(Ideal.absNorm P:V) ≠ 0)->log ((s.map Ideal.absNorm).prod:V)=(s.map (fun P=>log (Ideal.absNorm P:V))).sum:=fun s=>by
    induction s using Multiset.induction_on with
    | empty=>intro;simp
    | cons P s ih=>intro hp;simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,ncm]
                   have hs0:((s.map Ideal.absNorm).prod:V) ≠ 0:=by
                    rw [Nat.cast_multiset_prod]
                    exact Multiset.prod_ne_zero fun h0=>by obtain ⟨y,hy,hy0⟩:=Multiset.mem_map.mp h0;obtain ⟨Q,hQ,rfl⟩:=Multiset.mem_map.mp hy;exact hp Q (by simp [hQ]) hy0
                   rw [log_mul (hp P (by simp)) hs0,ih fun Q hQ=>hp Q (by simp [hQ])]
   exact haux F fun P hP=>Nat.cast_ne_zero.mpr fun h0=>(uPr P hP).ne_zero (aNZ.mp h0)
  have hmc:∀ s:Multiset (Ideal (𝓞 K)),(s.map (fun P=>log (Ideal.absNorm P:V))).sum=∑ P∈s.toFinset,(s.count P:V)*log (Ideal.absNorm P:V):=fun s=>by
   induction s using Multiset.induction_on with
   | empty=>simp
   | cons Q s ih=>
     rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.toFinset_cons]
     by_cases hQ:Q∈s.toFinset
     · rw [insert_eq_of_mem hQ,← add_sum_erase s.toFinset (fun P=>((Q ::ₘ s).count P:V)*log (Ideal.absNorm P:V)) hQ,
        ← add_sum_erase s.toFinset (fun P=>(s.count P:V)*log (Ideal.absNorm P:V)) hQ,
        Multiset.count_cons_self,Nat.cast_add,nc1,sc rfl fun P hP=>show ((Q ::ₘ s).count P:V)*log (Ideal.absNorm P:V)=(s.count P:V)*log (Ideal.absNorm P:V) by rw [Multiset.count_cons_of_ne (ne_of_mem_erase hP)]]; ring
     · rw [sum_insert hQ,Multiset.count_cons_self,Multiset.count_eq_zero.mpr (by simpa [mTf] using hQ),Nat.cast_add,nC0,zero_add,nc1,one_mul]
       congr 1; exact sc rfl fun P hP=>by rw [Multiset.count_cons_of_ne fun (h:P=Q)=>hQ (h ▸ hP)]
  have hFsub:F.toFinset ⊆ P_N:=fun P hP=>by
   have hPp:=uPr P (mTf.mp hP)
   exact (hPN P).mpr ⟨hPp.ne_zero,(nld (nPos fun h0=>hIne (aNZ.mp h0)) (map_dvd Ideal.absNorm (hFp ▸ Multiset.dvd_prod (mTf.mp hP)))).trans hIle,Ideal.isPrime_of_prime hPp⟩
  rw [hlog_ms,hmc F,sum_subset hFsub fun P _ hPn=>by rw [Multiset.count_eq_zero.mpr (mt mTf.mpr hPn),nC0,zero_mul]]
  refine sc rfl fun P hP=>?_
  obtain ⟨hPne,_,hPpr⟩:=(hPN P).mp hP; have hPp:=Ideal.prime_of_isPrime hPne hPpr
  have hPn2:2<=Ideal.absNorm P:=by have h0:Ideal.absNorm P ≠ 0:=fun h=>hPne (aNZ.mp h); have h1:Ideal.absNorm P ≠ 1:=fun h=>hPpr.ne_top (aN1.mp h); omega
  have hdvd:∀ k:ℕ,P^k ∣ I ↔ k<=F.count P:=fun k=>by
   have hPn:normalize P=P:=by
    obtain ⟨u,hu⟩:=normalize_associated P
    have hu1:(u:Ideal (𝓞 K))=1:=by rw [Ideal.one_eq_top];exact Ideal.isUnit_iff.mp u.isUnit
    exact (show normalize P=normalize P*(u:Ideal (𝓞 K)) by rw [hu1,mul_one]).trans hu
   refine ⟨fun ⟨J,hJ⟩=>?_,fun hle=>?_⟩
   · have hJne:J ≠ ⊥:=fun h=>hIne (by rw [hJ,h,Ideal.mul_bot])
     have hFe:F=Multiset.replicate k P+UniqueFactorizationMonoid.normalizedFactors J:=by
      dsimp [F]; rw [hJ,UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero k hPne) hJne,
       UniqueFactorizationMonoid.normalizedFactors_pow,UniqueFactorizationMonoid.normalizedFactors_irreducible hPp.irreducible,hPn,Multiset.nsmul_singleton]
     rw [hFe,Multiset.count_add,Multiset.count_replicate_self]; omega
   · have hsub:Multiset.replicate k P<=F:=Multiset.le_iff_count.mpr fun Q=>by
      by_cases h:Q=P
      · subst h; rwa [Multiset.count_replicate_self]
      · rw [Multiset.count_replicate,if_neg (Ne.symm h)]; exact Nat.zero_le _
     have:=Multiset.prod_dvd_prod_of_le hsub; rwa [Multiset.prod_replicate,hFp] at this
  rw [← sFt,sCt,nSm]; congr 1; congr 1
  have hf:((Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N)).filter (fun k=>P^k ∣ I)=Icc 1 (F.count P):=by
   ext k; simp only [mf,mI,hdvd]; refine ⟨fun ⟨⟨⟨h1,_⟩,_⟩,h2⟩=>⟨h1,h2⟩,fun ⟨h1,h2⟩=>?_⟩
   have hnl:(Ideal.absNorm P)^k<=N:=by rw [← map_pow];exact (nld (nPos fun h0=>hIne (aNZ.mp h0)) (map_dvd Ideal.absNorm ((hdvd k).mpr h2))).trans hIle
   exact ⟨⟨⟨h1,((nL2 (n:=k)).le.trans (npl hPn2 k)).trans hnl⟩,hnl⟩,h2⟩
  rw [hf,Nat.card_Icc]; omega
 rw [sc rfl hlog_I,sum_comm]
 refine sc rfl fun P hP=>by
  rw [sum_comm]; refine sc rfl fun k _=>?_
  rw [← sFt,sCt,nSm,mCm]; congr 1
  have hPne:=((hPN P).mp hP).1; have hPkne:P^k ≠ ⊥:=pow_ne_zero k hPne
  let M:=N/(Ideal.absNorm P)^k
  have hcb:(S_N.filter (fun I=>P^k ∣ I)).card=(z51 K M).card:=
   (cBj (fun J _=>P^k*J) (fun J hJ=>by
     obtain ⟨hJne,hJle⟩:=(z31 K M J).mp hJ
     exact mf.mpr ⟨(z31 K N _).mpr ⟨mul_ne_zero hPkne hJne,by rw [map_mul,map_pow];exact (nML _ hJle).trans (Nat.mul_div_le N _)⟩,dMR _ _⟩)
    (fun _ _ _ _ h=>mul_left_cancel₀ hPkne h) fun I hI=>by
     rw [mf,z31] at hI; obtain ⟨⟨hIne,hIle⟩,⟨J,hIJ⟩⟩:=hI
     exact ⟨J,(z31 K M J).mpr ⟨fun h=>hIne (by rw [hIJ,h,Ideal.mul_bot]),by
      rw [Nat.le_div_iff_mul_le (by rw [← map_pow];exact nPos fun h0=>hPkne (aNZ.mp h0)),mCm,← map_pow,← map_mul,← hIJ];exact hIle⟩,hIJ.symm⟩).symm
  rw [hcb,card_eq_sum_card_fiberwise (t:=Icc 1 M) (f:=Ideal.absNorm) fun J hJ=>mI.mpr ⟨nPos fun h0=>((z31 K M J).mp hJ).1 (aNZ.mp h0),((z31 K M J).mp hJ).2⟩,Nat.cast_sum]
  exact sc rfl fun m hm=>congrArg Nat.cast (card_absNorm_eq K (mI.mp hm).1 (mI.mp hm).2)
set_option maxHeartbeats 400000 in
theorem z63 (K:Type*) [Field K] [NumberField K] (hI:∃ κ C_K:V,0 < κ/\0 < C_K/\∀ X:V,1<=X ->
    |(∑ n∈Icc 1 ⌊X⌋₊,(z115 K n:V)) - κ*X| <= C_K*X^(1 - 1/(2*(Module.finrank ℚ K:V)))) :
    ∃ C1:V,0 < C1/\∀ x:V,1<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log x| <= C1:=by
 obtain ⟨κ,C_K,hκp,hCKp,hIK⟩:=hI
 let d:ℕ:=Module.finrank ℚ K; have hdp:0<d:=Module.finrank_pos
 let δ:V:=1/(2*(d:V)); have hδp:0<δ:=by dsimp [δ];positivity
 have hδle:δ<=1/2:=by dsimp [δ];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith [show (1:V)<=(d:V) by exact_mod_cast hdp]
 have hIKn:∀ M:ℕ,1<=M->|(∑ n∈Icc 1 M,(z115 K n:V)) - κ*(M:V)| <= C_K*(M:V)^(1 - δ):=fun M hM=>by have:=hIK (M:V) (by exact_mod_cast hM);rwa [nFn] at this
 let C_A:V:=κ+C_K*(2+1/δ)+C_K
 have hLHS:∀ N:ℕ,1<=N->|(∑ n∈Icc 1 N,(z115 K n:V)*log (n:V)) - κ*(N:V)*log (N:V)| <= C_A*(N:V):=fun N hN=>by
  have hNp:(0:V)<(N:V):=by exact_mod_cast (by omega : 0 < N)
  rw [z109 (fun n=>(z115 K n:V)) (fun n=>log (n:V)) N hN]
  let I:ℕ->V:=fun k=>∑ m∈Icc 1 k,(z115 K m:V)
  have h1:|I N*log (N:V) - κ*(N:V)*log (N:V)| <= (C_K/δ)*(N:V):=by
   rw [show I N*log (N:V) - κ*(N:V)*log (N:V)=(I N - κ*(N:V))*log (N:V) by ring,abs_mul,aOn (lnn (by exact_mod_cast hN))]
   exact (mLm (hIKn N hN) (log_le_rpow_div hNp.le hδp) (lnn (by exact_mod_cast hN)) (by positivity)).trans_eq
    (by rw [show C_K*(N:V)^(1 - δ)*((N:V)^δ/δ)=(C_K/δ)*((N:V)^(1 - δ)*(N:V)^δ) by ring,← rpa hNp,sub_add_cancel,rp1])
  have h2:|∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))| <= (κ+C_K)*(N:V):=by
   have htm:∀ n∈Icc 1 (N - 1),|I n*(log (n:V) - log ((n+1:ℕ):V))| <= κ+C_K:=fun n hn=>by
    have hn1:=(mI.mp hn).1; have hnp:(0:V)<(n:V):=by exact_mod_cast (by omega : 0 < n)
    have hIn:I n<=(κ+C_K)*(n:V):=by nlinarith [(aLe.mp (hIKn n hn1)).2, (rlex (by exact_mod_cast hn1:(1:V)<=(n:V)) (by linarith:1 - δ<=1)).trans_eq (rp1 (n:V))]
    have hld:|log (n:V) - log ((n+1:ℕ):V)| <= 1/(n:V):=by
     rw [abs_of_nonpos (sub_nonpos.mpr (lll hnp (by exact_mod_cast (by omega : n <= n + 1)))),neg_sub]; exact log_succ_sub_le hn1
    rw [abs_mul,aOn (sN fun _ _=>cn _)]; exact (mLm hIn hld (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hnp.ne'])
   have h3:|∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))|<=((N - 1:ℕ):V)*(κ+C_K):=
    ((aSa _ _).trans (sls htm)).trans_eq (by rw [sCt,Nat.card_Icc,nSm];simp)
   nlinarith [show ((N - 1:ℕ):V)<=(N:V) by exact_mod_cast Nat.sub_le N 1]
  have htri:=abs_add_le (I N*log (N:V) - κ*(N:V)*log (N:V)) (∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V)))
  rw [show I N*log (N:V) - κ*(N:V)*log (N:V)+(∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V)))=I N*log (N:V)+(∑ n∈Icc 1 (N - 1),I n*(log (n:V) - log ((n+1:ℕ):V))) - κ*(N:V)*log (N:V) by ring] at htri
  dsimp [C_A]; nlinarith [show (C_K/δ)*(N:V)=C_K*(1/δ)*(N:V) by ring, show (0:V)<=C_K*(N:V) by positivity]
 let C_E:V:=C_K*((d:V)^2*((log 4+4)*(2+1/δ))); let C_H:V:=κ*((d:V)^2*8)
 have hnat:∀ N:ℕ,1<=N->|(∑ p∈(Icc 1 N).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log (N:V)| <= (C_A+C_E+C_H)/κ:=fun N hN=>by
  have hNp:(0:V)<(N:V):=by exact_mod_cast (by omega : 0 < N)
  let P_N:=(z51 K N).filter Ideal.IsPrime
  have hPN:∀ P:Ideal (𝓞 K),P∈P_N ↔ P ≠ ⊥/\Ideal.absNorm P<=N/\P.IsPrime:=fun P=>by simp only [P_N,mf,z31];tauto
  have hPn2:∀ P∈P_N,2<=Ideal.absNorm P:=fun P hP=>by
   obtain ⟨h1,_,h2⟩:=(hPN P).mp hP; have ha:Ideal.absNorm P ≠ 0:=fun h=>h1 (aNZ.mp h); have hb:Ideal.absNorm P ≠ 1:=fun h=>h2.ne_top (aN1.mp h); omega
  let Q_N:Finset (Ideal (𝓞 K) × ℕ):=(P_N.sigma fun P=>(Icc 1 N).filter (fun k=>(Ideal.absNorm P)^k<=N)).map ⟨fun x=>(x.1,x.2),fun ⟨_,_⟩ ⟨_,_⟩ h=>by simp at h;rcases h with ⟨rfl,rfl⟩;rfl⟩
  have hQN:∀ x:Ideal (𝓞 K) × ℕ,x∈Q_N ↔ x.1∈P_N/\1<=x.2/\x.2<=N/\(Ideal.absNorm x.1)^x.2<=N:=fun ⟨P,k⟩=>by
   simp only [Q_N,mMp,mem_sigma,mf,mI]; exact ⟨fun ⟨⟨_,_⟩,⟨h1,⟨h2,h3⟩,h4⟩,h⟩=>by rcases Prod.mk.inj h with ⟨rfl,rfl⟩;exact ⟨h1,h2,h3,h4⟩,fun ⟨h1,h2,h3,h4⟩=>⟨⟨P,k⟩,⟨h1,⟨h2,h3⟩,h4⟩,rfl⟩⟩
  have hEQ:(∑ n∈Icc 1 N,(z115 K n:V)*log (n:V))=∑ x∈Q_N,log (Ideal.absNorm x.1:V)*(∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)):=by
   rw [z50 K N]; dsimp only [Q_N]; rw [sum_map,sum_sigma]; rfl
  have hfib:∀ n∈Icc 1 N,(∑ x∈Q_N.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V))<=(d:V)^2*Λ n:=fun n _=>by
   let Fn:=Q_N.filter (fun x=>(Ideal.absNorm x.1)^x.2=n)
   by_cases hE:Fn=∅; · change ∑ x∈Fn,_<=_;rw [hE,sum_empty];exact mn (sq_nonneg _) vonMangoldt_nonneg
   obtain ⟨x₀,hx₀⟩:=nonempty_iff_ne_empty.mpr hE; rw [mf,hQN] at hx₀
   obtain ⟨h0ne,_,h0pr⟩:=(hPN x₀.1).mp hx₀.1.1; obtain ⟨p,hp,f₀,hf₀1,_,hf₀e,_⟩:=z32 K h0pr h0ne
   have hne:n=p^(f₀*x₀.2):=by rw [← hx₀.2,hf₀e,← pow_mul]
   have hΛ:Λ n=log (p:V):=by rw [hne,vonMangoldt_apply_pow (by have:=hx₀.1.2.1;nlinarith : f₀*x₀.2 ≠ 0),vonMangoldt_apply_prime hp]
   rw [hΛ]
   have hx_info:∀ x∈Fn,∃ f,f<=d/\Ideal.absNorm x.1=p^f/\Ideal.span {(p:𝓞 K)}<=x.1:=fun x hx=>by
    rw [mf,hQN] at hx; obtain ⟨hPne,_,hPpr⟩:=(hPN x.1).mp hx.1.1; obtain ⟨q,hq,f,hf1,hfd,hfe,hqle⟩:=z32 K hPpr hPne
    have hqp:q=p:=(npd hq hp).mp (hq.dvd_of_dvd_pow (show q ∣ p^(f₀*x₀.2) by rw [← hne,← hx.2,hfe,← pow_mul];exact dvd_pow_self q (by have:=hx.1.2.1;nlinarith)))
    exact ⟨f,hfd,hqp ▸ hfe,hqp ▸ hqle⟩
   have hinj:Set.InjOn Prod.fst (Fn:Set (Ideal (𝓞 K) × ℕ)):=fun x₁ h₁ x₂ h₂ h=>by
    rw [mem_coe,mf,hQN] at h₁ h₂
    exact Prod.ext h (Nat.pow_right_injective (by have:=hPn2 x₁.1 h₁.1.1;omega) (show Ideal.absNorm x₁.1^x₁.2=Ideal.absNorm x₁.1^x₂.2 by rw [h₁.2,← h₂.2,← h]))
   have hcard:Fn.card<=d:=by
    rw [← card_image_of_injOn hinj]
    exact z39 K hp (Fn.image Prod.fst) fun P hP=>by
     obtain ⟨x,hx,rfl⟩:=mem_image.mp hP; obtain ⟨_,_,_,hle⟩:=hx_info x hx
     obtain ⟨h1,_,h2⟩:=(hPN x.1).mp ((hQN x).mp (mf.mp hx).1).1; exact ⟨h2,h1,hle⟩
   have h1:(∑ x∈Fn,log (Ideal.absNorm x.1:V))<=(Fn.card:V)*((d:V)*log (p:V)):=
    (sls fun x hx=>by obtain ⟨f,hfd,hfe,_⟩:=hx_info x hx;rw [hfe,nCp,log_pow];exact mlr (show (f:V)<=(d:V) by exact_mod_cast hfd) (lnn (by exact_mod_cast hp.one_le : (1:V)<=(p:V)))).trans_eq (by rw [sCt,nSm])
   exact (h1.trans (mlr (show (Fn.card:V)<=(d:V) by exact_mod_cast hcard) (mn (cn _) (lnn (by exact_mod_cast hp.one_le : (1:V)<=(p:V)))))).trans_eq (by ring)
  have hErr:|∑ x∈Q_N,log (Ideal.absNorm x.1:V)*((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2)))| <= C_E*(N:V):=by
   have h1':(∑ x∈Q_N,|log (Ideal.absNorm x.1:V)*((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2)))|) <=
       ∑ x∈Q_N,log (Ideal.absNorm x.1:V)*(C_K*((N:V)/((Ideal.absNorm x.1:V)^x.2))^(1 - δ)):=sls fun x hx=>by
    have hxm:=(hQN x).mp hx; have hPp:1<=Ideal.absNorm x.1:=by have:=hPn2 x.1 hxm.1;omega
    have hPkp:(0:V)<((Ideal.absNorm x.1:V)^x.2):=pow_pos (by exact_mod_cast hPp) x.2
    have hX1:1<=(N:V)/((Ideal.absNorm x.1:V)^x.2):=(one_le_div hPkp).mpr (by exact_mod_cast hxm.2.2.2)
    have hfl:⌊(N:V)/((Ideal.absNorm x.1:V)^x.2)⌋₊=N/(Ideal.absNorm x.1)^x.2:=by rw [← nCp];exact Nat.floor_div_eq_div N _
    have hi:=hIK _ hX1; rw [hfl] at hi
    rw [abs_mul,aOn (lnn (by exact_mod_cast hPp))]; exact mll hi (lnn (by exact_mod_cast hPp))
   have h1:=h1'.trans_eq (show _ = C_K*(N:V)^(1 - δ)*∑ x∈Q_N,log (Ideal.absNorm x.1:V)/(((Ideal.absNorm x.1)^x.2:ℕ):V)^(1 - δ) by
    rw [sm];exact sc rfl fun x _=>by rw [← nCp,div_rpow hNp.le (cn _)];ring)
   have h2:(∑ x∈Q_N,log (Ideal.absNorm x.1:V)/(((Ideal.absNorm x.1)^x.2:ℕ):V)^(1 - δ))<=(d:V)^2*∑ n∈Icc 1 N,Λ n/(n:V)^(1 - δ):=by
    rw [← sFw (s:=Q_N) (t:=Icc 1 N) (g:=fun x=>(Ideal.absNorm x.1)^x.2) (f:=fun x=>log (Ideal.absNorm x.1:V)/(((Ideal.absNorm x.1)^x.2:ℕ):V)^(1 - δ))
     fun x hx=>mI.mpr ⟨pow_pos (by have:=hPn2 x.1 ((hQN x).mp hx).1;omega : 0 < Ideal.absNorm x.1) _,((hQN x).mp hx).2.2.2⟩,sm]
    refine sls fun n hn=>?_
    rw [sc rfl fun x hx=>by rw [(mf.mp hx).2],← Finset.sum_div,← mul_div_assoc]; exact ddr (hfib n hn) (rn (cn _) _)
   exact (((aSa _ _).trans h1).trans (mll (h2.trans (mll (z22 hδp hδle hN) (sq_nonneg _))) (by positivity))).trans_eq
    (by rw [show C_K*(N:V)^(1 - δ)*((d:V)^2*(((log 4+4)*(2+1/δ))*(N:V)^δ))=C_E*((N:V)^(1 - δ)*(N:V)^δ) by dsimp [C_E];ring,← rpa hNp,sub_add_cancel,rp1])
  let Qp:=Q_N.filter (fun x=>((Ideal.absNorm x.1)^x.2).Prime)
  let Qh:=Q_N.filter (fun x=>¬ ((Ideal.absNorm x.1)^x.2).Prime)
  have hQp_eq:(∑ x∈Qp,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))=∑ p∈(Icc 1 N).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V):=by
   rw [← sFw (s:=Qp) (t:=(Icc 1 N).filter Nat.Prime) (g:=fun x=>(Ideal.absNorm x.1)^x.2) fun x hx=>mf.mpr ⟨mI.mpr ⟨(mf.mp hx).2.one_le,((hQN x).mp (mf.mp hx).1).2.2.2⟩,(mf.mp hx).2⟩]
   refine sc rfl fun p hp=>?_
   rw [mf,mI] at hp
   have hx1:∀ x∈Qp.filter (fun x=>(Ideal.absNorm x.1)^x.2=p),x.2=1/\Ideal.absNorm x.1=p:=fun x hx=>by
    rw [mf,mf,hQN] at hx
    have hk1:x.2=1:=by by_contra hne;exact z69 (hPn2 x.1 hx.1.1.1) (by have:=hx.1.1.2.1;omega) (hx.2 ▸ hp.2)
    have h2:=hx.2; rw [hk1,pow_one] at h2; exact ⟨hk1,h2⟩
   rw [sc rfl fun x hx=>by rw [(hx1 x hx).1,pow_one,(hx1 x hx).2],sCt,nSm,mul_div_assoc']; congr 2; congr 1
   rw [← card_absNorm_eq K hp.1.1 hp.1.2]
   exact cBj (fun x _=>x.1)
    (fun x hx=>mf.mpr ⟨(z31 K N x.1).mpr ⟨((hPN x.1).mp ((hQN x).mp (mf.mp (mf.mp hx).1).1).1).1,(hx1 x hx).2 ▸ hp.1.2⟩,(hx1 x hx).2⟩)
    (fun x₁ h₁ x₂ h₂ h=>Prod.ext h ((hx1 x₁ h₁).1.trans (hx1 x₂ h₂).1.symm))
    (fun I hI=>by
     obtain ⟨hI1,hIp⟩:=mf.mp hI; obtain ⟨hIne,_⟩:=(z31 K N I).mp hI1
     refine ⟨(I,1),mf.mpr ⟨mf.mpr ⟨(hQN (I,1)).mpr ⟨(hPN I).mpr ⟨hIne,hIp ▸ hp.1.2,Ideal.isPrime_of_irreducible_absNorm (by rw [hIp];exact (Nat.irreducible_iff_nat_prime p).mpr hp.2)⟩,le_rfl,hN,by rw [pow_one,hIp];exact hp.1.2⟩,by rw [pow_one,hIp];exact hp.2⟩,by rw [pow_one,hIp]⟩,rfl⟩)
  have hQh_le:(∑ x∈Qh,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))<=(d:V)^2*8:=by
   rw [← sFw (s:=Qh) (t:=(Icc 1 N).filter (fun n=>¬ n.Prime)) (g:=fun x=>(Ideal.absNorm x.1)^x.2) (f:=fun x=>log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))
    fun x hx=>mf.mpr ⟨mI.mpr ⟨pow_pos (by have:=hPn2 x.1 ((hQN x).mp (mf.mp hx).1).1;omega : 0 < Ideal.absNorm x.1) _,((hQN x).mp (mf.mp hx).1).2.2.2⟩,(mf.mp hx).2⟩]
   have htn:∀ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),(∑ x∈Qh.filter (fun x=>(Ideal.absNorm x.1)^x.2=n),log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2))<=(d:V)^2*(if ∃ p m:ℕ,p.Prime/\2<=m/\n=p^m then Λ n/(n:V) else 0):=fun n hn=>by
    rw [mf] at hn; by_cases hpow:∃ p m:ℕ,p.Prime/\2<=m/\n=p^m
    · rw [if_pos hpow,← mul_div_assoc,sc rfl fun x hx=>by rw [← nCp,(mf.mp hx).2],← Finset.sum_div]
      exact ddr ((sln (filter_subset_filter _ (fsF _ _)) fun x hx _=>lnn (by exact_mod_cast (by have:=hPn2 x.1 ((hQN x).mp (mf.mp hx).1).1;omega : 1 <= Ideal.absNorm x.1))).trans (hfib n hn.1)) (cn _)
    · rw [if_neg hpow,mul_zero]; refine le_of_eq (sum_eq_zero fun x hx=>False.elim ?_)
      rw [mf,mf,hQN] at hx; obtain ⟨hPne,_,hPpr⟩:=(hPN x.1).mp hx.1.1.1; obtain ⟨p,hp,f,hf1,_,hfe,_⟩:=z32 K hPpr hPne
      have hne:n=p^(f*x.2):=by rw [← hx.2,hfe,← pow_mul]
      have hm2:2<=f*x.2:=by
       by_contra hlt
       have h1:f*x.2=1:=by have:=hx.1.1.2.1;nlinarith
       rw [h1,pow_one] at hne; exact hn.2 (hne ▸ hp)
      exact hpow ⟨p,f*x.2,hp,hm2,hne⟩
   have hpp:(∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),if ∃ p m:ℕ,p.Prime/\2<=m/\n=p^m then Λ n/(n:V) else 0)<=8:=by
    rw [← sFt]
    have hsub:((Icc 1 N).filter (fun n=>¬ n.Prime)).filter (fun n=>∃ p m:ℕ,p.Prime/\2<=m/\n=p^m) ⊆ ((Icc 2 N).filter Nat.Prime).biUnion fun p=>(Icc 2 N).image (p^·):=fun n hn=>by
     rw [mf,mf,mI] at hn; obtain ⟨p,m,hp,hm2,rfl⟩:=hn.2
     exact mem_biUnion.mpr ⟨p,mf.mpr ⟨mI.mpr ⟨hp.two_le,(Nat.le_self_pow (by omega) p).trans hn.1.1.2⟩,hp⟩,mem_image.mpr ⟨m,mI.mpr ⟨hm2,((nL2 (n:=m)).le.trans (npl hp.two_le m)).trans hn.1.1.2⟩,rfl⟩⟩
    have h1:(∑ n∈((Icc 1 N).filter (fun n=>¬ n.Prime)).filter (fun n=>∃ p m:ℕ,p.Prime/\2<=m/\n=p^m),Λ n/(n:V))<=∑ p∈(Icc 2 N).filter Nat.Prime,2*log (p:V)/(p:V)^2:=
     ((sln hsub fun _ _ _=>dn vonMangoldt_nonneg (cn _)).trans (z97 fun _=>dn vonMangoldt_nonneg (cn _))).trans (sls fun p hp=>by
     have hpr:=(mf.mp hp).2; have hp2:(2:V)<=(p:V):=by exact_mod_cast hpr.two_le
     rw [sum_image fun m₁ _ m₂ _ h=>Nat.pow_right_injective hpr.one_lt h,
      sc rfl fun m hm=>show Λ (p^m)/((p^m:ℕ):V)=log (p:V)*((p:V)⁻¹^m) by rw [vonMangoldt_apply_pow (by have:=(mI.mp hm).1;omega),vonMangoldt_apply_prime hpr,nCp,div_eq_mul_inv,inv_pow],← sm]
     have hgm:(∑ m∈Icc 2 N,(p:V)⁻¹^m)<=2/(p:V)^2:=by
      have hle:(∑ m∈Icc 2 N,(p:V)⁻¹^m)<=(p:V)⁻¹^2*∑ j∈range (N+1),(1/2:V)^j:=by
       have hinj:Set.InjOn (·-2) ((Icc 2 N):Set ℕ):=fun a ha b hb h=>by rw [mem_coe,mI] at ha hb;dsimp at h;omega
       rw [sm,show (∑ m∈Icc 2 N,(p:V)⁻¹^m)=∑ j∈(Icc 2 N).image (·-2),(p:V)⁻¹^(j+2) by
        rw [sum_image hinj];exact sc rfl fun m hm=>by rw [show m - 2+2=m by have:=(mI.mp hm).1;omega]]
       refine (sls fun j _=>by rw [pow_add,mCm];exact mll (pL (by positivity) (by rw [one_div];exact inv_anti₀ (by norm_num) hp2) j) (by positivity)).trans
        (sln (fun j hj=>by obtain ⟨m,hm,rfl⟩:=mem_image.mp hj;rw [mI] at hm;exact mR.mpr (by omega)) fun _ _ _=>by positivity)
      have hgs:(∑ j∈range (N+1),(1/2:V)^j)<=2:=by rw [geom_sum_eq (by norm_num:(1/2:V) ≠ 1),div_le_iff_of_neg (by norm_num)];linarith [show (0:V)<=(1/2:V)^(N+1) by positivity]
      exact (hle.trans (mll hgs (by positivity))).trans_eq (by rw [inv_pow];ring)
     exact (mll hgm (lnn (by linarith))).trans_eq (by ring))
    have h2:(∑ p∈(Icc 2 N).filter Nat.Prime,2*log (p:V)/(p:V)^2)<=2*∑ n∈Icc 2 N,log (n:V)/(n:V)^2:=
     (sln (fsF _ _) fun n hn _=>dn (mn (by norm_num) (lnn (by exact_mod_cast (by have:=(mI.mp hn).1;omega : 1 <= n)))) (sq_nonneg _)).trans_eq (by rw [sm];exact sc rfl fun _ _=>by ring)
    exact (h1.trans h2).trans ((mll (z82 N) (by norm_num)).trans_eq (by norm_num))
   exact ((sls htn).trans_eq (sm _ _ _).symm).trans (mll hpp (sq_nonneg _))
  have hQh_nn:0<=∑ x∈Qh,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2):=
   sN fun x hx=>dn (lnn (by exact_mod_cast (by have:=hPn2 x.1 ((hQN x).mp (mf.mp hx).1).1;omega : 1 <= Ideal.absNorm x.1))) (pNn (cn _) _)
  have hcomb:(κ*(N:V))*((∑ p∈(Icc 1 N).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log (N:V))=((∑ n∈Icc 1 N,(z115 K n:V)*log (n:V)) - κ*(N:V)*log (N:V)) - (∑ x∈Q_N,log (Ideal.absNorm x.1:V)*((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2)))) - (κ*(N:V))*(∑ x∈Qh,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)):=by
   rw [show (∑ x∈Q_N,log (Ideal.absNorm x.1:V)*((∑ m∈Icc 1 (N/(Ideal.absNorm x.1)^x.2),(z115 K m:V)) - κ*((N:V)/((Ideal.absNorm x.1:V)^x.2))))=(∑ n∈Icc 1 N,(z115 K n:V)*log (n:V)) - (κ*(N:V))*(∑ x∈Q_N,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)) by rw [hEQ,sm,← sum_sub_distrib];exact sc rfl fun _ _=>by ring,
    ← sFa Q_N (fun x=>((Ideal.absNorm x.1)^x.2).Prime),hQp_eq]; ring
  have habs:|(κ*(N:V))*((∑ p∈(Icc 1 N).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) - log (N:V))| <= (C_A+C_E+C_H)*(N:V):=by
   rw [hcomb]; have h1:=hLHS N hN
   have h3:|(κ*(N:V))*∑ x∈Qh,log (Ideal.absNorm x.1:V)/((Ideal.absNorm x.1:V)^x.2)| <= C_H*(N:V):=by
    rw [abs_mul,aOn (by positivity),aOn hQh_nn]; dsimp [C_H]; nlinarith [mll hQh_le (mn hκp.le hNp.le)]
   exact (abs_sub _ _).trans ((aLa (abs_sub _ _) le_rfl).trans (by linarith))
  rw [abs_mul,abs_of_pos (mul_pos hκp hNp)] at habs; rw [lDi hκp,mCm]
  have hd:=ddr habs hNp.le; rwa [mul_assoc,mCm (N:V),← mul_assoc,mul_div_cancel_right₀ _ hNp.ne',mul_div_cancel_right₀ _ hNp.ne'] at hd
 let C1:V:=(C_A+C_E+C_H)/κ+1
 refine ⟨C1,by dsimp [C1,C_A,C_E,C_H];have:0<log 4:=lpos (by norm_num);positivity,fun x hx1=>?_⟩
 have hfl1:1<=⌊x⌋₊:=(nlf (by linarith)).mpr (by simpa using hx1)
 have hflp:(0:V)<(⌊x⌋₊:V):=by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
 have hld:|log (⌊x⌋₊:V) - log x| <= 1:=by
  rw [abs_of_nonpos (sub_nonpos.mpr (lll hflp (nfl (by linarith)))),neg_sub,← log_div (by linarith) hflp.ne']
  have h1:=ll1 (div_pos (by linarith:0 < x) hflp)
  have h2:x/(⌊x⌋₊:V) - 1<=1/(⌊x⌋₊:V):=by rw [div_sub_one hflp.ne'];exact ddr (by linarith [Nat.lt_floor_add_one x]) hflp.le
  have h3:1/(⌊x⌋₊:V)<=1:=(div_le_one hflp).mpr (by exact_mod_cast hfl1)
  linarith
 have htri:=abs_sub_le (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(z115 K p:V)*log (p:V)/(p:V)) (log (⌊x⌋₊:V)) (log x)
 dsimp [C1]; linarith [hnat ⌊x⌋₊ hfl1]
lemma z104 {a ρ:ℕ->ℕ} {D1:ℕ} (hD1:1<=D1) (heq:∀ p:ℕ,p.Prime->¬ p ∣ D1->a p=ρ p) (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(a p:V)*log (p:V)/(p:V)) - log x| <= C1) :
  ∃ C₁':V,0 < C₁'/\∀ x:V,1<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C₁':=by
 obtain ⟨C1,hC₁_pos,hC1⟩:=hM1
 let B:V:=∑ p∈D1.primeFactors,|(ρ p:V) - (a p:V)| * log (p:V)/(p:V)
 have hB_nn:0<=B:=sN fun p hp =>
  dn (mn (abs_nonneg _) (lnn (by exact_mod_cast (ppf hp).one_le)))
   (cn _)
 refine ⟨C1+B,by linarith,?_⟩
 intro x hx1
 have hdiff:|(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(a p:V)*log (p:V)/(p:V))| <= B:=by
  rw [<-sum_sub_distrib]
  calc
   |∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ((ρ p:V)*log (p:V)/(p:V) - (a p:V)*log (p:V)/(p:V))|
    <= ∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,
      |(ρ p:V) - (a p:V)| * log (p:V)/(p:V):=by
     refine (aSa _ _).trans (sls fun p hp=>?_)
     have hp_pr:p.Prime:=(mf.mp hp).2
     rw [show (ρ p:V)*log (p:V)/(p:V) - (a p:V)*log (p:V)/(p:V)=((ρ p:V) - (a p:V))*(log (p:V)/(p:V)) by ring,abs_mul,aOn (dn (lnn (by exact_mod_cast hp_pr.one_le)) (cn _)),mul_div_assoc]
   _=∑ p∈((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p=>p ∣ D1),
      |(ρ p:V) - (a p:V)| * log (p:V)/(p:V):=by
     symm
     refine sum_subset (fsF _ _) fun p hp hnot=>?_
     have hp_pr:p.Prime:=(mf.mp hp).2
     have hndvd:¬ p ∣ D1:=fun hd=>hnot (mf.mpr ⟨hp,hd⟩)
     rw [heq p hp_pr hndvd,sub_self,abs_zero,zero_mul,zero_div]
   _<=B:=by
     refine sln ?_ fun p hp _ =>
      dn (mn (abs_nonneg _) (lnn (by exact_mod_cast (ppf hp).one_le)))
       (cn _)
     intro p hp
     rw [mf,mf] at hp
     exact nmp.mpr ⟨hp.1.2,hp.2,by omega⟩
 have htri:=abs_sub_le
  (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V))
  (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(a p:V)*log (p:V)/(p:V))
  (log x)
 linarith [hC1 x hx1]
theorem z86 {ρ:ℕ->ℕ} (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1) :
    ∃ C₂:V,0 < C₂/\∀ x:V,2<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂:=by
 obtain ⟨C1,hC1p,hC1⟩:=hM1; have hl2p:0<log 2:=lpos (by norm_num)
 let C_nat:V:=1+|log (log 2)| + 2*C1/log 2+1/(2*log 2)
 have hnat:∀ N:ℕ,2<=N->|(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log (N:V))| <= C_nat:=fun N hN=>by
  let f:ℕ->V:=fun n=>if n.Prime then (ρ n:V)*log (n:V)/(n:V) else 0
  let S:ℕ->V:=fun k=>∑ m∈Icc 1 k,f m
  let E:ℕ->V:=fun n=>S n - log (n:V)
  have hE:∀ k:ℕ,1<=k->|E k| <= C1:=fun k hk=>by
   have h:=hC1 (k:V) (by exact_mod_cast hk); rwa [nFn,show (∑ p∈(Icc 1 k).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V))=S k from sFt _ _] at h
  have hS1:S 1=0:=by simp [S,f,Nat.not_prime_one]
  let g:ℕ->V:=fun n=>if n<=1 then 0 else 1/log (n:V)
  have hlhs:(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V))=∑ n∈Icc 1 N,f n*g n:=by
   rw [sFt]; refine sc rfl fun n _=>by
    dsimp [f,g]; split_ifs with hp h1
    · exfalso;have:=hp.two_le;omega
    · field_simp [(lpos (by exact_mod_cast hp.one_lt : (1:V)<(n:V))).ne']
    · simp
    · simp
  rw [hlhs,z109 f g N (by omega),show g N=1/log (N:V) from if_neg (by omega)]
  have hdrop:(∑ n∈Icc 1 (N - 1),S n*(g n - g (n+1)))=∑ n∈Icc 2 (N - 1),S n*(1/log (n:V) - 1/log ((n+1:ℕ):V)):=by
   by_cases h2:N=2
   · subst h2;simp [hS1]
   rw [show Icc 1 (N - 1)=insert 1 (Icc 2 (N - 1)) by ext m;simp only [mI,mem_insert];omega,sum_insert (by simp),hS1,zero_mul,zero_add]
   exact sc rfl fun n hn=>by have:=(mI.mp hn).1;simp only [g,if_neg (by omega : ¬ n<=1),if_neg (by omega : ¬ n+1<=1)]
  rw [hdrop,show S N*(1/log (N:V))+(∑ n∈Icc 2 (N - 1),S n*(1/log (n:V) - 1/log ((n+1:ℕ):V)))=1+E N/log (N:V)+(∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)))+(∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))) by
   rw [show S N*(1/log (N:V))=1+E N/log (N:V) by dsimp [E];field_simp [(lpos (by exact_mod_cast (by omega : 1 < N) : (1:V)<(N:V))).ne'];ring,
    show (∑ n∈Icc 2 (N - 1),S n*(1/log (n:V) - 1/log ((n+1:ℕ):V)))=(∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)))+(∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))) by rw [← sA];exact sc rfl fun _ _=>by dsimp [E];ring]; ring]
  have hEs:|∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))| <= C1/log 2:=by
   have h1:|∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))|<=∑ n∈Icc 2 (N - 1),C1*(1/log (n:V) - 1/log ((n+1:ℕ):V)):=(aSa _ _).trans (sls fun n hn=>by
    have hn2:=(mI.mp hn).1; have hnn:0<=1/log (n:V) - 1/log ((n+1:ℕ):V):=sNn.mpr (oDl (lpos (by exact_mod_cast (by omega : 1 < n))) (lll (by positivity) (by exact_mod_cast (by omega : n <= n + 1))))
    rw [abs_mul,aOn hnn]; exact mlr (hE n (by omega)) hnn)
   rw [← sm,sum_Icc_sub (fun n=>1/log (n:V)) (by omega)] at h1
   have h0:0<=1/log ((N - 1+1:ℕ):V):=dn zero_le_one (lnn (by exact_mod_cast (by omega : 1 <= N - 1 + 1)))
   nlinarith [show C1*(1/log 2)=C1/log 2 by ring, show (2:ℕ)=(2:V) by norm_num]
  have hmd:|(∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V))) - (log (log (N:V)) - log (log 2))| <= 1/(2*log 2):=by
   have htl:log (log (N:V)) - log (log 2)=∑ n∈Icc 2 (N - 1),(log (log ((n+1:ℕ):V)) - log (log (n:V))):=by
    have h:=sum_Icc_sub (fun n=>-log (log (n:V))) (a:=2) (b:=N - 1) (by omega)
    simp only [sub_neg_eq_add,show N - 1+1=N by omega,Nat.cast_ofNat] at h
    exact (by linarith : log (log (N:V)) - log (log 2)=-log (log 2) + log (log (N:V))).trans (h.symm.trans (sc rfl fun _ _=>by ring))
   rw [htl,← sum_sub_distrib]
   have htm:∀ n∈Icc 2 (N - 1),|log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)) - (log (log ((n+1:ℕ):V)) - log (log (n:V)))| <= 1/((n:V)*log (n:V)) - 1/(((n+1:ℕ):V)*log ((n+1:ℕ):V)):=fun n hn=>by
    have hn2:=(mI.mp hn).1; have hnp:(0:V)<(n:V):=by exact_mod_cast (by omega : 0 < n)
    have hn1p:(0:V)<((n+1:ℕ):V):=by exact_mod_cast (by omega : 0 < n + 1)
    have hlnp:0<log (n:V):=lpos (by exact_mod_cast (by omega : 1 < n))
    have hln1p:0<log ((n+1:ℕ):V):=lpos (by exact_mod_cast (by omega : 1 < n + 1))
    have hhi:=log_succ_sub_le (by omega : 1 <= n)
    have hlo:1/((n+1:ℕ):V)<=log ((n+1:ℕ):V) - log (n:V):=by
     have:=ll1 (div_pos hnp hn1p); rw [log_div hnp.ne' hn1p.ne'] at this
     linarith [show (n:V)/((n+1:ℕ):V) - 1=-(1/((n+1:ℕ):V)) by push_cast;field_simp [hn1p.ne'];ring]
    have hAe:log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V))=(log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V):=by field_simp [hlnp.ne',hln1p.ne']
    have hAlo:1/(((n+1:ℕ):V)*log ((n+1:ℕ):V))<=(log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V):=
     (by ring : 1/(((n+1:ℕ):V)*log ((n+1:ℕ):V))=(1/((n+1:ℕ):V))/log ((n+1:ℕ):V)) ▸ ddr hlo hln1p.le
    have hAhi:(log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V)<=1/((n:V)*log (n:V)):=
     ((ddr hhi hln1p.le).trans (dLl (by positivity) hlnp (lll hnp (by exact_mod_cast (by omega : n <= n + 1))))).trans_eq (by ring)
    have hBhi:log (log ((n+1:ℕ):V)) - log (log (n:V))<=1/((n:V)*log (n:V)):=by
     rw [← log_div hln1p.ne' hlnp.ne']
     have h3:=(ddr hhi hlnp.le).trans_eq (by ring:(1/(n:V))/log (n:V)=1/((n:V)*log (n:V)))
     linarith [ll1 (div_pos hln1p hlnp),show log ((n+1:ℕ):V)/log (n:V) - 1=(log ((n+1:ℕ):V) - log (n:V))/log (n:V) by field_simp [hlnp.ne']]
    have hBlo:1/(((n+1:ℕ):V)*log ((n+1:ℕ):V))<=log (log ((n+1:ℕ):V)) - log (log (n:V)):=by
     have:=ll1 (div_pos hlnp hln1p); rw [log_div hlnp.ne' hln1p.ne'] at this
     linarith [show log (n:V)/log ((n+1:ℕ):V) - 1=-((log ((n+1:ℕ):V) - log (n:V))/log ((n+1:ℕ):V)) by field_simp [hln1p.ne'];ring]
    rw [hAe,aLe]; constructor <;> linarith
   have h1:=((aSa _ _).trans (sls htm)).trans_eq (sum_Icc_sub (fun n=>1/((n:V)*log (n:V))) (by omega))
   have h0:0<=1/(((N - 1+1:ℕ):V)*log ((N - 1+1:ℕ):V)):=dn zero_le_one (mn (cn _) (lnn (by exact_mod_cast (by omega : 1 <= N - 1 + 1))))
   simp only [Nat.cast_ofNat] at h1; linarith
  have hEN:|E N/log (N:V)| <= C1/log 2:=by
   have hln:=lll (by norm_num) (by exact_mod_cast hN:(2:V)<=(N:V))
   rw [abs_div,abs_of_pos (lTl hl2p hln)]; exact (ddr (hE N (by omega)) (lTl hl2p hln).le).trans (dLl hC1p.le hl2p hln)
  rw [show 1+E N/log (N:V)+(∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V)))+(∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))) - log (log (N:V))=(1 - log (log 2))+E N/log (N:V)+((∑ n∈Icc 2 (N - 1),log (n:V)*(1/log (n:V) - 1/log ((n+1:ℕ):V))) - (log (log (N:V)) - log (log 2)))+(∑ n∈Icc 2 (N - 1),E n*(1/log (n:V) - 1/log ((n+1:ℕ):V))) by ring]
  have h12:|1 - log (log 2)| <= 1+|log (log 2)|:=by simpa using abs_sub (1:V) (log (log 2))
  exact (abs_add_le _ _).trans ((aLa ((abs_add_le _ _).trans (aLa (abs_add_le _ _) le_rfl)) le_rfl).trans (by dsimp [C_nat];linarith [show 2*C1/log 2=C1/log 2+C1/log 2 by ring]))
 refine ⟨C_nat+1/log 2,by dsimp [C_nat];positivity,fun x hx2=>?_⟩
 have hfl2:2<=⌊x⌋₊:=(nlf (by linarith)).mpr hx2; have hflp:(0:V)<(⌊x⌋₊:V):=by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
 have hlfl:log 2<=log (⌊x⌋₊:V):=lll (by norm_num) (by exact_mod_cast hfl2)
 have hlx:log (⌊x⌋₊:V)<=log x:=lll hflp (nfl (by linarith))
 have hll:|log (log (⌊x⌋₊:V)) - log (log x)| <= 1/log 2:=by
  rw [abs_of_nonpos (sub_nonpos.mpr (lll (lTl hl2p hlfl) hlx)),neg_sub,← log_div (lTl (lTl hl2p hlfl) hlx).ne' (lTl hl2p hlfl).ne']
  have hstep:log x - log (⌊x⌋₊:V)<=1:=by
   rw [← log_div (by linarith) hflp.ne']
   have h2:x/(⌊x⌋₊:V) - 1<=1/(⌊x⌋₊:V):=by rw [div_sub_one hflp.ne'];exact ddr (by linarith [Nat.lt_floor_add_one x]) hflp.le
   linarith [ll1 (div_pos (by linarith:0 < x) hflp),(div_le_one hflp).mpr (by exact_mod_cast (by omega : 1 <= ⌊x⌋₊) : (1:V)<=(⌊x⌋₊:V))]
  linarith [ll1 (div_pos (lTl (lTl hl2p hlfl) hlx) (lTl hl2p hlfl)),
   show log x/log (⌊x⌋₊:V) - 1=(log x - log (⌊x⌋₊:V))/log (⌊x⌋₊:V) by field_simp [(lTl hl2p hlfl).ne'],
   (ddr hstep (lTl hl2p hlfl).le).trans (oDl hl2p hlfl)]
 linarith [abs_sub_le (∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) (log (log (⌊x⌋₊:V))) (log (log x)),hnat ⌊x⌋₊ hfl2]
lemma z95 {ρ:ℕ->ℕ} {g:ℕ} (hρ_le:∀ p:ℕ,p.Prime->ρ p<=g) (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x ->
   |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂) :
  ∃ c₁:V,0 < c₁/\∀ z:V,(max (g+2) 3:V)<=z->c₁*log z<=∏ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(1 - (ρ p:V)/(p:V))⁻¹:=by
 obtain ⟨C₂,hC₂_pos,hC₂⟩:=hM2
 let S_small:V:=∑ p∈(Icc 1 g).filter Nat.Prime,(ρ p:V)/(p:V)
 refine ⟨exp (-(C₂+S_small)),exp_pos _,?_⟩
 intro z hz
 have hz2:2<=z:=lTr (by norm_num:(2:V)<=(3:V)) (lTr (lmr _ _) hz)
 have hlogz_pos:0 < log z:=lpos (by linarith)
 have hpos_term:∀ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,0 < (1 - (ρ p:V)/(p:V))⁻¹:=by
  intro p hp
  rw [mf,mI] at hp
  rw [inv_pos,sPs,div_lt_one (by exact_mod_cast hp.2.pos)]
  exact_mod_cast lLt (hρ_le p hp.2) (by omega:g < p)
 rw [<-log_le_log_iff (mul_pos (exp_pos _) hlogz_pos) (Finset.prod_pos hpos_term),log_mul (exp_pos _).ne' hlogz_pos.ne',log_exp,log_prod fun p hp=>(hpos_term p hp).ne']
 have hlog_ge:∀ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)<=log ((1 - (ρ p:V)/(p:V))⁻¹):=by
  intro p hp
  rw [log_inv]
  have h1:0 < 1 - (ρ p:V)/(p:V):=inv_pos.mp (hpos_term p hp)
  linarith [ll1 h1]
 have hsplit_sum:(∑ p∈(Icc 1 ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V))=S_small+∑ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V):=by
  have hg_le:g<=⌊z⌋₊:=by
   have h1:(g+2:V)<=z:=lTr (lml _ _) hz
   exact (nlf (by linarith)).mpr (by linarith)
  have hunion:(Icc 1 ⌊z⌋₊).filter Nat.Prime=(Icc 1 g).filter Nat.Prime ∪ (Icc (g+1) ⌊z⌋₊).filter Nat.Prime:=by
   ext p;simp only [mem_union,mf,mI]
   constructor
   .
    rintro ⟨⟨h1,h2⟩,hpr⟩
    by_cases hp:p<=g
    . exact Or.inl ⟨⟨h1,hp⟩,hpr⟩
    . exact Or.inr ⟨⟨by omega,h2⟩,hpr⟩
   .
    rintro (⟨⟨h1,h2⟩,hpr⟩ | ⟨⟨h1,h2⟩,hpr⟩)
    . exact ⟨⟨h1,h2.trans hg_le⟩,hpr⟩
    . exact ⟨⟨by omega,h2⟩,hpr⟩
  have hdisj:Disjoint ((Icc 1 g).filter Nat.Prime) ((Icc (g+1) ⌊z⌋₊).filter Nat.Prime):=by
   rw [dLr];intro p h1 h2
   simp only [mf,mI] at h1 h2;omega
  rw [hunion,sum_union hdisj]
 have hM2z:=(aLe.mp (hC₂ z hz2)).1
 calc
  -(C₂+S_small)+log (log z)
   <= ∑ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V):=by linarith
  _<=∑ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,log ((1 - (ρ p:V)/(p:V))⁻¹):=sls hlog_ge
lemma z16 {ρ:ℕ->ℕ} {g:ℕ} (hρ_le:∀ p:ℕ,p.Prime->ρ p<=g)
    (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂) :
    ∃ C:V,0 < C/\∀ x:V,16<=x->∀ a:ℕ,1<=a->(a:V)<=x->(∏ p∈a.primeFactors.filter (fun p=>g < p),(1 - (ρ p:V)/(p:V))⁻¹)<=C*log (log x):=by
 obtain ⟨C₂,hC2p,hC2⟩:=hM2
 let B_sm:V:=∑ p∈(Icc (g+1) (2*g)).filter Nat.Prime,log ((1 - (ρ p:V)/(p:V))⁻¹)
 let K_e:V:=B_sm+C₂+2*(g:V)^2+2*(g:V)+4*(g:V)^2
 refine ⟨exp K_e,exp_pos _,fun x hx16 a ha1 hax=>?_⟩
 have hlx2:2<=log x:=(Real.le_log_iff_exp_le (by linarith)).mpr (lTr (by have:=exp_one_lt_d9;rw [show exp 2=exp 1*exp 1 by rw [← exp_add];norm_num];nlinarith [exp_pos 1]) hx16)
 have hllp:0<log (log x):=lpos (by linarith)
 let S:=a.primeFactors.filter (fun p=>g < p)
 have hpos:∀ p∈S,0<(1 - (ρ p:V)/(p:V))⁻¹:=fun p hp=>by
  rw [mf] at hp; rw [inv_pos,sPs,div_lt_one (by exact_mod_cast (ppf hp.1).pos)]; exact_mod_cast lLt (hρ_le p (ppf hp.1)) hp.2
 rw [← log_le_log_iff (prod_pos hpos) (mul_pos (exp_pos _) hllp),log_mul (exp_pos _).ne' hllp.ne',log_exp,log_prod fun p hp=>(hpos p hp).ne']
 let S₁:=S.filter (·<=2*g); let S₂:=S.filter (fun p=>2*g < p/\(p:V)<=log x); let S₃:=S.filter (fun p=>2*g < p/\log x < (p:V))
 have hSeq:(∑ p∈S,log ((1 - (ρ p:V)/(p:V))⁻¹))=(∑ p∈S₁,log ((1 - (ρ p:V)/(p:V))⁻¹))+(∑ p∈S₂,log ((1 - (ρ p:V)/(p:V))⁻¹))+(∑ p∈S₃,log ((1 - (ρ p:V)/(p:V))⁻¹)):=by
  rw [add_assoc,← sFa S (·<=2*g)]; congr 1; rw [← sFa (S.filter (fun p=>¬ p<=2*g)) (fun p=>(p:V)<=log x)]
  congr 1 <;> exact sc (by ext p;simp only [S₂,S₃,mf];push Not;tauto) fun _ _=>rfl
 have hlinv:∀ p∈S,2*g < p->log ((1 - (ρ p:V)/(p:V))⁻¹)<=(ρ p:V)/(p:V)+2*((g:V)^2/(p:V)^2):=fun p hp h2g=>by
  have hpr:=ppf (mf.mp hp).1; let u:V:=(ρ p:V)/(p:V)
  have hu12:u<=1/2:=by dsimp [u];rw [div_le_div_iff₀ (by exact_mod_cast hpr.pos) (by norm_num)];linarith [show (ρ p:V)<=(g:V) by exact_mod_cast hρ_le p hpr, show (2*g:V)<=(p:V) by exact_mod_cast h2g.le]
  have hsq:u^2/(1 - u)<=2*u^2:=by rw [div_le_iff₀ (by linarith:0 < 1 - u)];nlinarith [sq_nonneg u]
  have hug:u^2<=(g:V)^2/(p:V)^2:=by dsimp [u];rw [div_pow];exact ddr (pL (cn _) (by exact_mod_cast hρ_le p hpr) 2) (sq_nonneg _)
  linarith [ll1 (inv_pos.mpr (by linarith:0 < 1 - u)),show (1 - u)⁻¹ - 1=u+u^2/(1 - u) by field_simp [(by linarith:1 - u ≠ 0)];ring]
 have hB1:(∑ p∈S₁,log ((1 - (ρ p:V)/(p:V))⁻¹))<=B_sm:=sln (fun p hp=>by simp only [S₁,S,mf] at hp;exact mf.mpr ⟨mI.mpr ⟨hp.1.2,hp.2⟩,ppf hp.1.1⟩) fun p hp _=>by
  rw [mf,mI] at hp
  have h1:0<1 - (ρ p:V)/(p:V):=sPs.mpr ((div_lt_one (by exact_mod_cast hp.2.pos)).mpr (by exact_mod_cast lLt (hρ_le p hp.2) (by omega)))
  exact lnn ((one_le_inv₀ h1).mpr (by linarith [show (0:V)<=(ρ p:V)/(p:V) by positivity]))
 have hB2:(∑ p∈S₂,log ((1 - (ρ p:V)/(p:V))⁻¹))<=log (log (log x))+C₂+2*(g:V)^2:=by
  have h1:(∑ p∈S₂,log ((1 - (ρ p:V)/(p:V))⁻¹))<=(∑ p∈S₂,(ρ p:V)/(p:V))+2*(g:V)^2*(∑ p∈S₂,1/(p:V)^2):=by
   rw [sm,← sA]; exact sls fun p hp=>by linarith [hlinv p (mf.mp hp).1 (mf.mp hp).2.1, show 2*(g:V)^2*(1/(p:V)^2)=2*((g:V)^2/(p:V)^2) by ring]
  have hsub:S₂ ⊆ (Icc 1 ⌊log x⌋₊).filter Nat.Prime:=fun p hp=>by simp only [S₂,S,mf] at hp;exact mf.mpr ⟨mI.mpr ⟨(ppf hp.1.1).one_le,(nlf (by linarith)).mpr hp.2.2⟩,ppf hp.1.1⟩
  have hsr:(∑ p∈S₂,(ρ p:V)/(p:V))<=log (log (log x))+C₂:=by linarith [sln (f:=fun p=>(ρ p:V)/(p:V)) hsub fun _ _ _=>dn (cn _) (cn _),(aLe.mp (hC2 (log x) hlx2)).2]
  have hsq:(∑ p∈S₂,(1:V)/(p:V)^2)<=1:=(sln (fun p hp=>by have h:=hsub hp;rw [mf,mI] at h;exact mI.mpr ⟨h.2.two_le,h.1.2⟩) fun _ _ _=>by positivity).trans (z106 _)
  nlinarith [sq_nonneg (g:V)]
 have hB3:(∑ p∈S₃,log ((1 - (ρ p:V)/(p:V))⁻¹))<=2*(g:V)+4*(g:V)^2:=by
  have hpl:(log x)^S₃.card<=(a:V):=
   ((by simp:(log x)^S₃.card=∏ _∈S₃,log x).trans_le (pLp (fun _ _=>by linarith) fun p hp=>(mf.mp hp).2.2.le)).trans <|
    by rw [← Nat.cast_prod]; exact_mod_cast nld (by omega) ((pDp S₃ a.primeFactors id fun p hp=>(mf.mp (mf.mp hp).1).1).trans (Nat.prod_primeFactors_dvd a))
  have hc:(S₃.card:V)*log (log x)<=log x:=by have:=lll (pow_pos (by linarith) _) (hpl.trans hax);rwa [log_pow] at this
  have hll12:(1:V)/2<=log (log x):=(Real.le_log_iff_exp_le (by linarith)).mpr (lTr (by
   have:=exp_one_lt_d9
   have hsq:exp (1/2)*exp (1/2)=exp 1:=by rw [← exp_add];norm_num
   nlinarith [exp_pos (1/2)]) hlx2)
  have hS3:(S₃.card:V)<=2*log x:=(((lDi hllp).mpr hc).trans (dLl (by linarith) (by norm_num) hll12)).trans_eq (by ring)
  have ht:∀ p∈S₃,log ((1 - (ρ p:V)/(p:V))⁻¹)<=(g:V)/log x+2*((g:V)^2/(log x)^2):=fun p hp=>by
   have hpr:=ppf (mf.mp (mf.mp hp).1).1; have hgt:=(mf.mp hp).2.2
   linarith [hlinv p (mf.mp hp).1 (mf.mp hp).2.1,
    (ddr (show (ρ p:V)<=(g:V) by exact_mod_cast hρ_le p hpr) (by positivity)).trans (dLl (cn _) (by linarith) hgt.le),
    dLl (sq_nonneg (g:V)) (pow_pos (by linarith) 2) (pL (by linarith) hgt.le 2)]
  have h1:(∑ p∈S₃,log ((1 - (ρ p:V)/(p:V))⁻¹))<=2*(g:V)+4*(g:V)^2/log x:=
   (((sls ht).trans_eq (by rw [sCt,nSm])).trans (mlr hS3 (by positivity))).trans_eq (by field_simp [(by linarith:log x ≠ 0)];ring)
  linarith [div_le_self (by positivity:(0:V)<=4*(g:V)^2) (by linarith:1<=log x)]
 rw [hSeq]; dsimp [K_e]; linarith
lemma z49 {ρ:ℕ->ℕ} (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1) :
    ∃ C3:V,0 < C3/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^σ)<=1/(σ - 1)+C3:=by
 obtain ⟨C1,hC1p,hC1⟩:=hM1
 refine ⟨C1+1,by linarith,fun N σ hσ1 hσ2=>?_⟩
 by_cases hN0:N=0
 · subst hN0;simp;positivity
 have hN1:1<=N:=n1.mpr hN0
 let f:ℕ->V:=fun n=>if n.Prime then (ρ n:V)*log (n:V)/(n:V) else 0
 let S:ℕ->V:=fun k=>∑ m∈Icc 1 k,f m
 have hS:∀ k:ℕ,1<=k->S k<=log (k:V)+C1:=fun k hk=>by
  have h:=hC1 (k:V) (by exact_mod_cast hk); rw [nFn] at h
  linarith [(aLe.mp h).2, show S k=∑ p∈(Icc 1 k).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V) from (sFt _ _).symm]
 have hlhs:(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^σ)=∑ n∈Icc 1 N,f n*(n:V)^(-(σ - 1)):=by
  rw [sFt]; refine sc rfl fun n _=>by
   dsimp [f]; split_ifs with hp
   · have hpp:(0:V)<(n:V):=by exact_mod_cast hp.pos
     have hpw:(n:V)^σ=(n:V)*(n:V)^(σ - 1):=by calc (n:V)^σ=(n:V)^(1+(σ - 1)):=by congr 1;ring
       _ = _:=by rw [rpa hpp,rp1]
     rw [hpw,rpow_neg hpp.le]; field_simp [hpp.ne',(rp hpp (σ - 1)).ne']
   · simp
 rw [hlhs,z109 f (fun n=>(n:V)^(-(σ - 1))) N hN1]
 have hdn:∀ n:ℕ,1<=n->0<=(n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1)):=fun n hn=>by
  have hnp:(0:V)<(n:V):=by exact_mod_cast (by omega : 0 < n)
  rw [sNn,rpow_neg hnp.le,rpow_neg (cn _)]
  exact inv_anti₀ (rp hnp _) (rle hnp.le (by exact_mod_cast (by omega : n <= n + 1)) (by linarith))
 have hsub:S N*(N:V)^(-(σ - 1))+(∑ n∈Icc 1 (N - 1),S n*((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))))<=(log (N:V)+C1)*(N:V)^(-(σ - 1))+∑ n∈Icc 1 (N - 1),(log (n:V)+C1)*((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))):=
  aLa (mlr (hS N hN1) (rn (cn _) _)) (sls fun n hn=>mlr (hS n (mI.mp hn).1) (hdn n (mI.mp hn).1))
 have hid:∀ M:ℕ,1<=M->(log (M:V)+C1)*(M:V)^(-(σ - 1))+(∑ n∈Icc 1 (M - 1),(log (n:V)+C1)*((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))))=C1+∑ n∈Icc 1 (M - 1),(log ((n+1:ℕ):V) - log (n:V))*((n+1:ℕ):V)^(-(σ - 1)):=fun M hM=>by
  induction M with
  | zero=>omega
  | succ k ih=>
    by_cases hk:k=0; · subst hk;simp
    have hk1:1<=k:=n1.mpr hk
    have hsp:Icc 1 k=insert k (Icc 1 (k - 1)):=by ext m;simp only [mI,mem_insert];omega
    rw [show k+1 - 1=k by omega,hsp,sum_insert (by simp;omega),sum_insert (by simp;omega)]; linarith [ih hk1]
 have hst:∀ n∈Icc 1 (N - 1),(log ((n+1:ℕ):V) - log (n:V))*((n+1:ℕ):V)^(-(σ - 1))<=((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1)))/(σ - 1)+(1/(n:V) - 1/((n+1:ℕ):V)):=fun n hn=>by
  have hn1:=(mI.mp hn).1; have hnp:(0:V)<(n:V):=by exact_mod_cast (by omega : 0 < n)
  have hn1p:(0:V)<((n+1:ℕ):V):=by exact_mod_cast (by omega : 0 < n + 1)
  have hmv:((n+1:ℕ):V)^(-σ)<=((n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1)))/(σ - 1):=by
   obtain ⟨c,hc,hmv⟩:=exists_hasDerivAt_eq_slope (fun t:V=>t^(-(σ - 1))) (fun t=>(-(σ - 1))*t^(-(σ - 1) - 1)) (show (n:V)<((n+1:ℕ):V) by exact_mod_cast (by omega : n < n + 1))
    (fun t ht=>(Real.continuousAt_rpow_const t _ (Or.inl (lTl hnp ht.1).ne')).continuousWithinAt)
    (fun t ht=>Real.hasDerivAt_rpow_const (Or.inl (lt_trans hnp ht.1).ne'))
   rw [show ((n+1:ℕ):V) - (n:V)=1 by push_cast;ring,div_one,show -(σ - 1) - 1=-σ by ring] at hmv
   rw [show (n:V)^(-(σ - 1)) - ((n+1:ℕ):V)^(-(σ - 1))=(σ - 1)*c^(-σ) by linarith,mul_div_cancel_left₀ _ (by linarith:σ - 1 ≠ 0),
    rpow_neg hn1p.le,rpow_neg (lt_trans hnp hc.1).le]
   exact inv_anti₀ (rp (lt_trans hnp hc.1) _) (rle (lt_trans hnp hc.1).le hc.2.le (by linarith))
  have h1:(1/(n:V))*((n+1:ℕ):V)^(-(σ - 1))=((n+1:ℕ):V)^(-σ)+(1/(n:V) - 1/((n+1:ℕ):V))*((n+1:ℕ):V)^(-(σ - 1)):=by
   conv_lhs=>rw [show 1/(n:V)=1/((n+1:ℕ):V)+(1/(n:V) - 1/((n+1:ℕ):V)) by ring]
   rw [add_mul,show (1/((n+1:ℕ):V))*((n+1:ℕ):V)^(-(σ - 1))=((n+1:ℕ):V)^(-σ) by rw [one_div,← Real.rpow_neg_one,← rpa hn1p];congr 1;ring]
  have hp1:((n+1:ℕ):V)^(-(σ - 1))<=1:=by rw [rpow_neg hn1p.le];exact inv_le_one_of_one_le₀ (one_le_rpow (by exact_mod_cast (by omega : 1 <= n + 1)) (by linarith))
  exact ((mlr (log_succ_sub_le hn1) (rn hn1p.le _)).trans_eq h1).trans (aLa hmv (mul_le_of_le_one_right (sNn.mpr (oDl hnp (by exact_mod_cast (by omega : n <= n + 1)))) hp1))
 have hls:(∑ n∈Icc 1 (N - 1),(log ((n+1:ℕ):V) - log (n:V))*((n+1:ℕ):V)^(-(σ - 1)))<=1/(σ - 1)+1:=by
  have h1:=((sls hst).trans_eq (by rw [sA,← Finset.sum_div,sum_Icc_sub (fun n=>(n:V)^(-(σ - 1))) (by omega),sum_Icc_sub (fun n=>1/(n:V)) (by omega),show N - 1+1=N by omega]))
  simp only [nc1,Real.one_rpow,div_one] at h1
  linarith [ddr (by linarith [rn (cn N) (-(σ - 1))]:1 - (N:V)^(-(σ - 1))<=1) (by linarith:0<=σ - 1), show (0:V)<=1/(N:V) by positivity]
 linarith [hid N hN1]
lemma z47 {ρ:ℕ->ℕ} {g:ℕ} (hρ_le:∀ p:ℕ,p.Prime->ρ p<=g)
    (h211:∃ C3:V,0 < C3/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^σ)<=1/(σ - 1)+C3)
    {c:V} (hc:0 < c) :
    ∃ C4:V,0 < C4/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∏ p∈(Icc 1 N).filter Nat.Prime,(1+c*(ρ p:V)/(p:V)^σ))<=C4*(σ - 1)^(-c):=by
 obtain ⟨C3,_,hC3⟩:=h211
 refine ⟨exp (c*((g:V)+C3)),exp_pos _,fun N σ hσ1 hσ2=>?_⟩
 have hσp:0<σ - 1:=sPs.mpr hσ1
 have hsum:(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V)^σ)<=-log (σ - 1)+(g:V)+C3:=by
  let F:V->V:=fun s=>∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)/(p:V)^s
  let F':V->V:=fun s=>-(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^s)
  have hdF:∀ s∈Set.uIcc σ 2,HasDerivAt F (F' s) s:=fun s _=>by
   dsimp [F,F']; rw [← sum_neg_distrib]; refine HasDerivAt.fun_sum fun p hp=>?_
   have hpp:(0:V)<(p:V):=by exact_mod_cast (mf.mp hp).2.pos
   rw [show (fun t:V=>(ρ p:V)/(p:V)^t)=fun t=>(ρ p:V)*exp ((-t)*log (p:V)) by ext t;rw [rpd hpp,div_eq_mul_inv,← exp_neg];congr 2;ring]
   refine (((by simpa using (hasDerivAt_neg s).mul_const (log (p:V)):HasDerivAt (fun t:V=>(-t)*log (p:V)) (-log (p:V)) s).exp).const_mul (ρ p:V)).congr_deriv ?_
   rw [show exp ((-s)*log (p:V))=((p:V)^s)⁻¹ by rw [rpd hpp,← exp_neg];congr 1;ring]; ring
  have hcF:ContinuousOn F' (Set.uIcc σ 2):=ContinuousOn.neg (continuousOn_finsetSum _ fun p hp=>by
   have hpp:(0:V)<(p:V):=by exact_mod_cast (mf.mp hp).2.pos
   exact continuousOn_const.div (continuousOn_const.rpow continuousOn_id fun _ _=>Or.inl hpp.ne') fun _ _=>(rp hpp _).ne')
  have hdG:∀ s∈Set.uIcc σ 2,HasDerivAt (fun t:V=>log (t - 1)+C3*t) (1/(s - 1)+C3) s:=fun s hs=>by
   rw [Set.uIcc_of_le hσ2] at hs
   exact (show HasDerivAt (fun t:V=>log (t - 1)) (1/(s - 1)) s by simpa using ((hasDerivAt_id s).sub_const 1).log (by linarith [hs.1]:s - 1 ≠ 0)).add (show HasDerivAt (fun t:V=>C3*t) C3 s by simpa using (hasDerivAt_id s).const_mul C3)
  have hcG:ContinuousOn (fun s:V=>1/(s - 1)+C3) (Set.uIcc σ 2):=(continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun s hs=>by rw [Set.uIcc_of_le hσ2] at hs;dsimp;linarith [hs.1]).add continuousOn_const
  have hi:(∫ s in σ..2,(-F' s))<=∫ s in σ..2,(1/(s - 1)+C3):=intervalIntegral.integral_mono_on hσ2 hcF.neg.intervalIntegrable hcG.intervalIntegrable fun s hs=>by dsimp [F'];rw [neg_neg];exact hC3 N s (lTl hσ1 hs.1) hs.2
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hcF.intervalIntegrable,
   intervalIntegral.integral_eq_sub_of_hasDerivAt hdG hcG.intervalIntegrable,show log ((2:V) - 1)=0 by norm_num] at hi
  have hF2:F 2<=(g:V):=
   ((sls fun p hp=>by rw [Real.rpow_two,mul_one_div];exact ddr (by exact_mod_cast hρ_le p (mf.mp hp).2) (sq_nonneg _)).trans
    ((sln (t:=Icc 2 N) (fun p hp=>mI.mpr ⟨(mf.mp hp).2.two_le,(mI.mp (mf.mp hp).1).2⟩) fun _ _ _=>by positivity).trans_eq (sm _ _ _).symm)).trans
    ((mll (z106 N) (cn _)).trans_eq (mul_one _))
  change F σ<=_; nlinarith
 have hpp:∀ p∈(Icc 1 N).filter Nat.Prime,0<1+c*(ρ p:V)/(p:V)^σ:=fun _ _=>by positivity
 rw [← log_le_log_iff (prod_pos hpp) (mul_pos (exp_pos _) (rp hσp _)),log_mul (exp_pos _).ne' (rp hσp _).ne',log_exp,log_rpow hσp,log_prod fun p hp=>(hpp p hp).ne']
 exact (((sls fun p hp=>by linarith [ll1 (hpp p hp),show c*(ρ p:V)/(p:V)^σ=c*((ρ p:V)/(p:V)^σ) by ring]).trans_eq (sm _ _ _).symm).trans
  (mll hsum hc.le)).trans_eq (by ring)
lemma z46 {f:ℕ->V} (hf1:f 1=1) (hf_mult:∀ a b:ℕ,Nat.Coprime a b->f (a*b)=f a*f b) (hf_nn:∀ n:ℕ,0<=f n) (Pset:Finset ℕ) (hP:∀ p∈Pset,p.Prime) (K:ℕ->Finset ℕ) (S:Finset ℕ) (hS1:∀ n∈S,1<=n) (hSpf:∀ n∈S,∀ p∈n.primeFactors,p∈Pset) (hSexp:∀ n∈S,∀ p∈Pset,n.factorization p∈K p):(∑ n∈S,f n)<=∏ p∈Pset,∑ k∈K p,f (p^k):=by
 induction Pset using Finset.induction_on generalizing S with
 | empty =>
  rw [prod_empty]
  have hsub:S ⊆ {1}:=by
   intro n hn
   rw [mem_singleton]
   have hpf:n.primeFactors=∅:=eq_empty_iff_forall_notMem.mpr fun p hp=>notMem_empty p (hSpf n hn p hp)
   have hprod:=npff (by have:=hS1 n hn;omega:n ≠ 0)
   rw [hpf,prod_empty] at hprod
   exact hprod
  exact (sln hsub fun _ _ _=>hf_nn _).trans_eq (by simp [hf1])
 | insert q T hq ih =>
  have hq_pr:q.Prime:=hP q (miS _ _)
  have hT_pr:∀ p∈T,p.Prime:=fun p hp=>hP p (miO hp)
  rw [pIn hq,sum_mul]
  rw [<-sFw (g:=fun n=>n.factorization q) (t:=K q) (fun n hn=>hSexp n hn q (miS _ _))]
  refine sls fun k _=>?_
  let Fk:=S.filter (fun n=>n.factorization q=k)
  let Sk:=Fk.image (fun n=>n/q^k)
  have hsplit:∀ n∈Fk,q^k*(n/q^k)=n/\Nat.Coprime (q^k) (n/q^k)/\¬ q ∣ n/q^k:=by
   intro n hn
   rw [mf] at hn
   have hn0:n ≠ 0:=by have:=hS1 n hn.1;omega
   have hdvd:q^k ∣ n:=hn.2 ▸ Nat.ordProj_dvd n q
   have hmul:q^k*(n/q^k)=n:=nmdC hdvd
   have hndvd:¬ q ∣ n/q^k:=by
    intro hqd
    have hqk1:q^(k+1) ∣ n:=by
     rw [pow_succ,<-hmul];exact nMd (q^k) hqd
    have hle:=(hq_pr.pow_dvd_iff_le_factorization hn0).mp hqk1
    omega
   exact ⟨hmul,(hq_pr.coprime_iff_not_dvd.mpr hndvd).pow_left k,hndvd⟩
  have hinj:Set.InjOn (fun n=>n/q^k) (Fk:Set ℕ):=by
   intro a ha b hb h
   dsimp only at h
   rw [<-(hsplit a ha).1,<-(hsplit b hb).1,h]
  have hFk_eq:(∑ n∈Fk,f n)=f (q^k)*∑ m∈Sk,f m:=by
   rw [sm]
   calc
    ∑ n∈Fk,f n
     = ∑ n∈Fk,f (q^k)*f (n/q^k):=by
      refine sc rfl fun n hn=>?_
      obtain ⟨hmul,hcop,_⟩:=hsplit n hn
      conv_lhs=>rw [<-hmul]
      exact hf_mult _ _ hcop
    _=∑ m∈Sk,f (q^k)*f m:=(sum_image (f:=fun m=>f (q^k)*f m) hinj).symm
  rw [hFk_eq]
  refine mll ?_ (hf_nn _)
  refine ih hT_pr Sk ?_ ?_ ?_
  .
   intro m hm
   obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
   have hn0:n ≠ 0:=by have:=hS1 n (mf.mp hn).1;omega
   have hmul:=(hsplit n hn).1
   exact n1.mpr (fun h0=>by rw [h0,mul_zero] at hmul;exact hn0 hmul.symm)
  .
   intro m hm p hp
   obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
   have hpr:=ppf hp
   have hpm:p ∣ n/q^k:=dpf hp
   have hpn:p ∣ n:=by rw [<-(hsplit n hn).1];exact dMr hpm (q^k)
   have hn0:n ≠ 0:=by have:=hS1 n (mf.mp hn).1;omega
   have hp_ins:=hSpf n (mf.mp hn).1 p (nmp.mpr ⟨hpr,hpn,hn0⟩)
   rcases mem_insert.mp hp_ins with rfl | hpT
   . exact ((hsplit n hn).2.2 hpm).elim
   . exact hpT
  .
   intro m hm p hpT
   obtain ⟨n,hn,rfl⟩:=mem_image.mp hm
   have hne:q ≠ p:=fun h=>hq (h ▸ hpT)
   have hn0:n ≠ 0:=by have:=hS1 n (mf.mp hn).1;omega
   have hqk0:q^k ≠ 0:=pow_ne_zero k hq_pr.ne_zero
   have hm0:n/q^k ≠ 0:=fun h0=>by
    have hmul:=(hsplit n hn).1;rw [h0,mul_zero] at hmul;exact hn0 hmul.symm
   have hfac:(n/q^k).factorization p=n.factorization p:=by
    have h1:=congrArg (fun x=>x.factorization p) (hsplit n hn).1
    rw [Nat.factorization_mul hqk0 hm0,Finsupp.add_apply,Nat.Prime.factorization_pow hq_pr,Finsupp.single_eq_of_ne hne.symm,zero_add] at h1
    exact h1
   rw [hfac]
   exact hSexp n (mf.mp hn).1 p (miO hpT)
lemma exp_sub_one_le_two_mul {u : V} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : exp u - 1 ≤ 2 * u := by
 have hc := convexOn_exp.2 (Set.mem_univ (0 : V)) (Set.mem_univ (1 : V)) (by linarith : 0 ≤ 1 - u) hu0 (by ring)
 simp only [smul_eq_mul, mul_zero, zero_add, mul_one, exp_zero] at hc
 nlinarith [exp_one_lt_d9]
lemma prod_primes_sqf_pf {P_set : Finset ℕ} (hP : ∀ p ∈ P_set, p.Prime) :
  Squarefree (∏ p ∈ P_set, p) ∧ (∏ p ∈ P_set, p).primeFactors = P_set := by
 have hsq : Squarefree (∏ p ∈ P_set, p) := by
  induction P_set using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
   rw [pIn hq, Nat.squarefree_mul_iff]
   exact ⟨nCr fun p hp => (ncpr (hP q (miS _ _)) (hP p (miO hp))).mpr (fun h => hq (h ▸ hp)),
    (hP q (miS _ _)).squarefree, ih fun p hp => hP p (miO hp)⟩
 have hpf : (∏ p ∈ P_set, p).primeFactors = P_set := by
  ext p; rw [nmp]; constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
    rwa [(npd hp (hP q hq)).mp hpq]
  · intro hp; exact ⟨hP p hp, dPm _ hp, hsq.ne_zero⟩
 exact ⟨hsq, hpf⟩
lemma mult_prod_primes {g : ℕ → V} (hg1 : g 1 = 1)
  (hgm : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b)
  {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : g (∏ p ∈ T, p) = ∏ p ∈ T, g p := by
 induction T using Finset.induction_on with
 | empty => simp [hg1]
 | insert a T ha ih =>
  have hcop : Nat.Coprime a (∏ b ∈ T, b) := nCr fun b hb =>
   (ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr (fun h => ha (h ▸ hb))
  rw [pIn ha, pIn ha, hgm _ _ hcop, ih fun b hb => hT b (miO hb)]
lemma sum_divisors_sqf {P : ℕ} (hP : Squarefree P) {g : ℕ → V}
  (hg1 : g 1 = 1) (hgm : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b) :
  ∑ l ∈ P.divisors, g l = ∏ p ∈ P.primeFactors, (1 + g p) := by
 rw [Finset.prod_one_add]
 refine sum_bij (fun l _ => l.primeFactors) ?_ ?_ ?_ ?_
 · intro l hl; rw [mem_powerset]; intro p hp
   exact nmp.mpr ⟨ppf hp, dTr (dpf hp) (dmd hl), hP.ne_zero⟩
 · intro l₁ hl₁ l₂ hl₂ h
   rw [← npf (hP.squarefree_of_dvd (dmd hl₁)), ← npf (hP.squarefree_of_dvd (dmd hl₂)), h]
 · intro T hT; rw [mem_powerset] at hT
   have hTpr : ∀ p ∈ T, p.Prime := fun p hp => ppf (hT hp)
   have hdvd : (∏ p ∈ T, p) ∣ P := by rw [← npf hP]; exact pDp T P.primeFactors id hT
   exact ⟨∏ p ∈ T, p, nmd.mpr ⟨hdvd, hP.ne_zero⟩, (prod_primes_sqf_pf hTpr).2⟩
 · intro l hl
   conv_lhs => rw [← npf (hP.squarefree_of_dvd (dmd hl))]
   exact mult_prod_primes hg1 hgm fun p hp => ppf hp
lemma sum_rho_div_ge_log {ρ : ℕ → ℕ} {g : ℕ} {C1 C2 : V}
  (hρ1 : ρ 1 = 1) (hρm : ∀ a b, Nat.Coprime a b → ρ (a * b) = ρ a * ρ b)
  (hρp : ∀ p, p.Prime → ρ p ≤ g) (hC1p : 0 < C1)
  (hC1 : ∀ x : V, 1 ≤ x → |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (ρ p : V) * log p / p) - log x| ≤ C1)
  (hC2 : ∀ x : V, 2 ≤ x → |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (ρ p : V) / p) - log (log x)| ≤ C2)
  {Y : ℕ} (hY : exp (6 * (C1 + 2)) ≤ (Y : V)) :
  (exp (-(C2 + (g : V) ^ 2)) / 12) * log (Y : V) ≤ ∑ n ∈ Icc 1 Y, (ρ n : V) / (n : V) := by
 have hY_pos : (0 : V) < (Y : V) := lTl (exp_pos _) hY
 let y : V := (Y : V) ^ ((1 : V) / 6)
 have hy_pos : 0 < y := rp hY_pos _
 have hlogy : log y = log (Y : V) / 6 := by rw [log_rpow hY_pos]; ring
 have hlogy_ge : C1 + 2 ≤ log y := by
  have : 6 * (C1 + 2) ≤ log (Y : V) := by rw [← log_exp (6 * (C1 + 2))]; exact lll (exp_pos _) hY
  linarith
 have hlogy_pos : 0 < log y := by linarith
 have hy_ge2 : 2 ≤ y := by
  have hlog2 : log (2 : V) < 1 := (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_one_gt_d9])
  exact (log_le_log_iff (by norm_num) hy_pos).mp (by linarith)
 let Ps := (Icc 1 ⌊y⌋₊).filter Nat.Prime
 let P := ∏ p ∈ Ps, p
 have hPprop := prod_primes_sqf_pf (P_set := Ps) fun p hp => (mf.mp hp).2
 let f : ℕ → V := fun n => (ρ n : V) / (n : V)
 have hf1 : f 1 = 1 := by simp [f, hρ1]
 have hfm : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b := fun a b h => by
  simp only [f, hρm a b h, ncm]; ring
 have hPsum : ∑ l ∈ P.divisors, f l = ∏ p ∈ Ps, (1 + (ρ p : V) / (p : V)) := by
  rw [sum_divisors_sqf hPprop.1 hf1 hfm, hPprop.2]
 let Prod := ∏ p ∈ Ps, (1 + (ρ p : V) / (p : V))
 have hProd_pos : 0 < Prod := prod_pos fun p _ => by positivity
 have hProd_lo : exp (-(C2 + (g : V) ^ 2)) * log y ≤ Prod := by
  rw [← log_le_log_iff (mul_pos (exp_pos _) hlogy_pos) hProd_pos,
   log_mul (exp_pos _).ne' hlogy_pos.ne', log_exp, log_prod fun p _ => by positivity]
  have hterm : ∀ p ∈ Ps, (ρ p : V) / (p : V) - (g : V) ^ 2 / (p : V) ^ 2 ≤ log (1 + (ρ p : V) / (p : V)) := by
   intro p hp; set u : V := (ρ p : V) / (p : V)
   have hu0 : 0 ≤ u := by positivity
   have h1 : u / (1 + u) ≤ log (1 + u) := by
    have := ll1 (inv_pos.mpr (by linarith : 0 < 1 + u)); rw [log_inv] at this
    have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
    linarith
   have h2 : u - u ^ 2 ≤ u / (1 + u) := by rw [lDi (by linarith : 0 < 1 + u)]; nlinarith [sq_nonneg u]
   have h3 : u ^ 2 ≤ (g : V) ^ 2 / (p : V) ^ 2 := by
    rw [div_pow]; exact ddr (pL (cn _) (by exact_mod_cast hρp p (mf.mp hp).2) 2) (sq_nonneg _)
   linarith
  have hsum_sq : ∑ p ∈ Ps, (1 : V) / (p : V) ^ 2 ≤ 1 :=
   (sln (fun p hp => by rw [mf, mI] at hp; exact mI.mpr ⟨hp.2.two_le, hp.1.2⟩)
    fun _ _ _ => by positivity).trans (z106 ⌊y⌋₊)
  have hM2y := (aLe.mp (hC2 y hy_ge2)).1
  calc -(C2 + (g : V) ^ 2) + log (log y)
      ≤ (∑ p ∈ Ps, (ρ p : V) / (p : V)) - (g : V) ^ 2 * ∑ p ∈ Ps, (1 : V) / (p : V) ^ 2 := by nlinarith [sq_nonneg (g : V)]
    _ = ∑ p ∈ Ps, ((ρ p : V) / (p : V) - (g : V) ^ 2 / (p : V) ^ 2) := by
        rw [sm, ← sum_sub_distrib]; exact sc rfl fun _ _ => by ring
    _ ≤ ∑ p ∈ Ps, log (1 + (ρ p : V) / (p : V)) := sls hterm
 let α : V := 1 / log y
 have hα_pos : 0 < α := one_div_pos.mpr hlogy_pos
 have htail : ∑ l ∈ P.divisors.filter (fun l => ¬ l ≤ Y), f l ≤ (1 / 2) * Prod := by
  have h1 : ∑ l ∈ P.divisors.filter (fun l => ¬ l ≤ Y), f l ≤
    (Y : V) ^ (-α) * ∑ l ∈ P.divisors, f l * (l : V) ^ α := by
   rw [sm]
   refine (sls fun l hl => ?_).trans (sln (fsF _ _) fun l _ _ =>
    mn (rn hY_pos.le _) (mn (dn (cn _) (cn _)) (rn (cn _) _)))
   have hgt : (Y : V) < (l : V) := by exact_mod_cast not_le.mp (mf.mp hl).2
   have hpow : 1 ≤ (Y : V) ^ (-α) * (l : V) ^ α := by
    rw [rpow_neg hY_pos.le, inv_mul_eq_div, one_le_div (rp hY_pos _)]; exact rle hY_pos.le hgt.le hα_pos.le
   linarith [mll hpow (dn (cn (ρ l)) (cn l))]
  have h2 : ∑ l ∈ P.divisors, f l * (l : V) ^ α = ∏ p ∈ Ps, (1 + (ρ p : V) / (p : V) * (p : V) ^ α) := by
   rw [sum_divisors_sqf hPprop.1 (by simp [hf1]) (fun a b h => by
    rw [hfm a b h, ncm, mul_rpow (cn _) (cn _)]; ring), hPprop.2]
  have h3 : ∏ p ∈ Ps, (1 + (ρ p : V) / (p : V) * (p : V) ^ α) ≤ Prod * exp 4 := by
   have hrat : ∏ p ∈ Ps, (1 + (ρ p : V) / (p : V) * (p : V) ^ α) ≤
     ∏ p ∈ Ps, ((1 + (ρ p : V) / (p : V)) * exp (2 * α * ((ρ p : V) * log (p : V) / (p : V)))) := by
    refine pLp (fun _ _ => by positivity) fun p hp => ?_
    have hpr := (mf.mp hp).2
    have hp_pos : (0 : V) < (p : V) := by exact_mod_cast hpr.pos
    have hp_le : (p : V) ≤ y := (by exact_mod_cast (mI.mp (mf.mp hp).1).2 : (p : V) ≤ (⌊y⌋₊ : V)).trans (nfl hy_pos.le)
    have hu1 : α * log (p : V) ≤ 1 := by
     dsimp [α]; rw [one_div_mul_eq_div, div_le_one hlogy_pos]; exact lll hp_pos hp_le
    have hpα : (p : V) ^ α - 1 ≤ 2 * (α * log (p : V)) := by
     rw [rpd hp_pos, mCm (log (p : V)) α]
     exact exp_sub_one_le_two_mul (mn hα_pos.le (lnn (by exact_mod_cast hpr.one_le))) hu1
    set r : V := (ρ p : V) / (p : V)
    have hr0 : 0 ≤ r := dn (cn _) (cn _)
    set w : V := 2 * α * ((ρ p : V) * log (p : V) / (p : V))
    have hw0 : 0 ≤ w := mn (mn (by norm_num) hα_pos.le) (dn (mn (cn _) (lnn (by exact_mod_cast hpr.one_le))) (cn _))
    have hA : r * ((p : V) ^ α - 1) ≤ w := (mll hpα hr0).trans_eq (by dsimp [r, w]; ring)
    have hstep : 1 + r * (p : V) ^ α ≤ (1 + r) * (1 + w) := by linarith [mn hr0 hw0]
    exact hstep.trans (mll (by linarith [a1e w]) (by linarith))
   rw [prod_mul_distrib, ← Real.exp_sum] at hrat
   refine hrat.trans (mll (eLe.mpr ?_) hProd_pos.le)
   rw [← sm]
   have hM1y := (aLe.mp (hC1 y (by linarith))).2
   have hαM : α * (log y + C1) ≤ 2 := by dsimp [α]; rw [one_div_mul_eq_div, div_le_iff₀ hlogy_pos]; linarith
   linarith [mll (show ∑ p ∈ Ps, (ρ p : V) * log (p : V) / (p : V) ≤ log y + C1 by linarith) (mn (by norm_num : (0 : V) ≤ 2) hα_pos.le)]
  have hYα : (Y : V) ^ (-α) = exp (-6) := by
   rw [rpd hY_pos]; congr 1; dsimp [α]; rw [hlogy]; field_simp [(by linarith : log (Y : V) ≠ 0)]
  have he2 : exp (-6) * exp 4 ≤ 1 / 2 := by
   rw [← exp_add, show (-6 : V) + 4 = -2 by norm_num, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
   linarith [a1e (2 : V)]
  calc ∑ l ∈ P.divisors.filter (fun l => ¬ l ≤ Y), f l
      ≤ exp (-6) * (Prod * exp 4) := by rw [← hYα]; exact h1.trans (mll (h2 ▸ h3) (rn hY_pos.le _))
    _ = (exp (-6) * exp 4) * Prod := by ring
    _ ≤ (1 / 2) * Prod := mlr he2 hProd_pos.le
 have hsplit := sFa P.divisors (fun l => l ≤ Y) f
 have hsub : P.divisors.filter (fun l => l ≤ Y) ⊆ Icc 1 Y := fun l hl => by
  rw [mf, nmd] at hl; exact mI.mpr ⟨nPos (nZd hl.1.2 hl.1.1), hl.2⟩
 have hmain : (1 / 2) * Prod ≤ ∑ n ∈ Icc 1 Y, f n :=
  (by linarith [hPsum] : (1 / 2) * Prod ≤ ∑ l ∈ P.divisors.filter (fun l => l ≤ Y), f l).trans
   (sln hsub fun _ _ _ => dn (cn _) (cn _))
 calc (exp (-(C2 + (g : V) ^ 2)) / 12) * log (Y : V)
     = (1 / 2) * (exp (-(C2 + (g : V) ^ 2)) * log y) := by rw [hlogy]; ring
   _ ≤ (1 / 2) * Prod := mll hProd_lo (by norm_num)
   _ ≤ ∑ n ∈ Icc 1 Y, (ρ n : V) / (n : V) := hmain
set_option maxHeartbeats 400000 in
theorem z30 {ρ : ℕ → ℕ} {g : ℕ}
  (hρ1 : ρ 1 = 1) (hρm : ∀ a b, Nat.Coprime a b → ρ (a * b) = ρ a * ρ b)
  (hρp : ∀ p, p.Prime → ρ p ≤ g)
  (hM1 : ∃ C1 : V, 0 < C1 ∧ ∀ x : V, 1 ≤ x →
    |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (ρ p : V) * log p / p) - log x| ≤ C1)
  (hM2 : ∃ C2 : V, 0 < C2 ∧ ∀ x : V, 2 ≤ x →
    |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (ρ p : V) / p) - log (log x)| ≤ C2) :
  ∃ (S0 : ℕ) (c0 X0 : V), 1 ≤ S0 ∧ 0 < c0 ∧ 1 ≤ X0 ∧
    ∀ x : V, X0 ≤ x → ∃ s ∈ Icc 1 S0,
      c0 * x ≤ ∑ m ∈ Ioc ⌊x / (2 * (s : V))⌋₊ ⌊x / (s : V)⌋₊, (ρ m : V) := by
 obtain ⟨C1, hC1p, hC1⟩ := hM1
 obtain ⟨C2, hC2p, hC2⟩ := hM2
 have hlog2 : (0 : V) < log 2 := lpos (by norm_num)
 let L : ℕ := ⌈(2 * C1 + 2) / log 2⌉₊ + 1
 have hL1 : 1 ≤ L := by omega
 let K : ℕ := 2 ^ L
 have hK1 : 1 ≤ K := Nat.one_le_pow L 2 (by norm_num)
 have hK_pos : (0 : V) < (K : V) := by exact_mod_cast (by omega : 0 < K)
 have hlogK : 2 * C1 + 2 ≤ log (K : V) := by
  have h1 : (2 * C1 + 2) / log 2 ≤ (L : V) := (Nat.le_ceil _).trans (by dsimp [L]; push_cast; linarith)
  dsimp [K]; rw [nCp, Nat.cast_ofNat, log_pow]; exact (div_le_iff₀ hlog2).mp h1
 let c1 : V := exp (-(C2 + (g : V) ^ 2)) / 12
 have hc1_pos : 0 < c1 := by positivity
 let Y0 : V := exp (6 * (C1 + 2))
 let X0 : V := max (16 * (K : V) ^ 2) ((K : V) * (Y0 + 2) ^ 2)
 have hX0_ge1 : 1 ≤ X0 := lTr (by nlinarith [show (1 : V) ≤ (K : V) by exact_mod_cast hK1]) (lml _ _)
 let c0 : V := c1 / (2 * (L : V) * (K : V))
 refine ⟨K, c0, X0, hK1, by positivity, hX0_ge1, fun x hx => ?_⟩
 have hx16 : 16 * (K : V) ^ 2 ≤ x := (lml _ _).trans hx
 have hxKY : (K : V) * (Y0 + 2) ^ 2 ≤ x := (lmr _ _).trans hx
 have hx_pos : 0 < x := lTl (by positivity) hx16
 have hx_gt1 : 1 < x := by
  have : (1 : V) ≤ (K : V) := by exact_mod_cast hK1
  nlinarith
 have hlogx_pos : 0 < log x := lpos hx_gt1
 let Y : ℕ := ⌊Real.sqrt (x / (K : V))⌋₊
 have hsq_ge : Y0 + 2 ≤ Real.sqrt (x / (K : V)) := by
  rw [Real.le_sqrt (by positivity) (by positivity), lDi hK_pos]; linarith
 have hY_ge_Y0 : Y0 ≤ (Y : V) := by linarith [Nat.lt_floor_add_one (Real.sqrt (x / (K : V)))]
 have hY_pos : (0 : V) < (Y : V) := lTl (exp_pos _) hY_ge_Y0
 have hY_sq : (Y : V) ^ 2 ≤ x / (K : V) :=
  (pL (cn _) (nfl (Real.sqrt_nonneg _)) 2).trans_eq (Real.sq_sqrt (by positivity))
 have hlogY_ge : log x / 4 ≤ log (Y : V) := by
  have h1 : Real.sqrt (x / (K : V)) / 2 ≤ (Y : V) := by
   have : (1 : V) ≤ Y0 := one_le_exp (by linarith); linarith [Nat.lt_floor_add_one (Real.sqrt (x / (K : V)))]
  have h2 : x ^ ((1 : V) / 4) ≤ (Y : V) := by
   have h4 : 4 * (K : V) ≤ Real.sqrt x := by rw [Real.le_sqrt (by positivity) hx_pos.le]; linarith
   have hpow : (x ^ ((1 : V) / 4)) ^ 2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← rnc, ← rmul hx_pos.le]; norm_num
   have hle_sq : (x ^ ((1 : V) / 4)) ^ 2 ≤ (Real.sqrt (x / (K : V)) / 2) ^ 2 := by
    rw [hpow, div_pow, Real.sq_sqrt (by positivity), lDi (by norm_num : (0 : V) < 2 ^ 2), lDi hK_pos]
    nlinarith [Real.sqrt_nonneg x, Real.mul_self_sqrt hx_pos.le]
   exact (le_of_sq_le_sq hle_sq (by positivity)).trans h1
  have := lll (rp hx_pos _) h2; rw [log_rpow hx_pos] at this; linarith
 have hsum_Y := sum_rho_div_ge_log hρ1 hρm hρp hC1p hC1 hC2 hY_ge_Y0
 have hsum_big : c1 / 2 ≤ ∑ m ∈ Ioc ⌊x / (K : V)⌋₊ ⌊x⌋₊, (ρ m : V) / (m : V) := by
  let Q := fun n : ℕ => (Ioc ⌊x / ((K : V) * (n : V))⌋₊ ⌊x / (n : V)⌋₊).filter Nat.Prime
  let S_pair := (Icc 1 Y).sigma Q
  have hmaps : ∀ a ∈ S_pair, a.1 * a.2 ∈ Ioc ⌊x / (K : V)⌋₊ ⌊x⌋₊ := by
   intro ⟨n, p⟩ ha; rw [mem_sigma, mI, mf, mem_Ioc] at ha; dsimp only at ha
   have hn_pos : (0 : V) < (n : V) := by exact_mod_cast (by omega : 0 < n)
   have hp_gt : x / ((K : V) * (n : V)) < (p : V) := by
    by_contra hle; push Not at hle; exact absurd ((nlf (by positivity)).mpr hle) (by omega)
   have hp_le : (p : V) ≤ x / (n : V) := (by exact_mod_cast ha.2.1.2 : (p : V) ≤ (⌊x / (n : V)⌋₊ : V)).trans (nfl (by positivity))
   rw [mem_Ioc]; constructor
   · by_contra hle; push Not at hle
     have h1 : ((n * p : ℕ) : V) ≤ x / (K : V) := (by exact_mod_cast hle : ((n * p : ℕ) : V) ≤ (⌊x / (K : V)⌋₊ : V)).trans (nfl (by positivity))
     have h2 : x / (K : V) < (n : V) * (p : V) := by
      have := mul_lt_mul_of_pos_left hp_gt hn_pos
      rwa [show (n : V) * (x / ((K : V) * (n : V))) = x / (K : V) by field_simp [hn_pos.ne']] at this
     push_cast at h1; linarith
   · refine (nlf hx_pos.le).mpr ?_; push_cast
     have := mll hp_le hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hn_lt_p : ∀ a ∈ S_pair, a.1 < a.2 := by
   intro ⟨n, p⟩ ha; rw [mem_sigma, mI, mf, mem_Ioc] at ha; dsimp only at ha
   have hn_pos : (0 : V) < (n : V) := by exact_mod_cast (by omega : 0 < n)
   have hp_gt : x / ((K : V) * (n : V)) < (p : V) := by
    by_contra hle; push Not at hle; exact absurd ((nlf (by positivity)).mpr hle) (by omega)
   have hn_le : (n : V) ≤ x / ((K : V) * (n : V)) := by
    rw [lDi (by positivity)]
    have h1 : (n : V) ^ 2 ≤ (Y : V) ^ 2 := pL (cn _) (by exact_mod_cast ha.1.2) 2
    have h2 : (K : V) * (Y : V) ^ 2 ≤ x := (le_div_iff₀' hK_pos).mp hY_sq
    nlinarith
   exact_mod_cast lLt hn_le hp_gt
  have hinj : Set.InjOn (fun a : (n : ℕ) × ℕ => a.1 * a.2) (S_pair : Set _) := by
   intro ⟨n1, p1⟩ h1 ⟨n2, p2⟩ h2 heq; dsimp only at heq
   have hp1 := (mf.mp (mem_sigma.mp h1).2).2
   have hp2 := (mf.mp (mem_sigma.mp h2).2).2
   have hlt1 : n1 < p1 := hn_lt_p ⟨n1, p1⟩ h1
   have hlt2 : n2 < p2 := hn_lt_p ⟨n2, p2⟩ h2
   have hp_eq : p1 = p2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd1 : p2 ∣ n1 := (hp2.dvd_mul.mp ⟨n2, by linarith⟩).resolve_right fun h => hlt.ne' ((npd hp2 hp1).mp h)
      have h1pos : 1 ≤ n1 := (mI.mp (mem_sigma.mp h1).1).1
      exact absurd (nld (by omega) hd1) (by omega)
    · have hd2 : p1 ∣ n2 := (hp1.dvd_mul.mp ⟨n1, by linarith⟩).resolve_right fun h => hgt.ne' ((npd hp1 hp2).mp h)
      have h2pos : 1 ≤ n2 := (mI.mp (mem_sigma.mp h2).1).1
      exact absurd (nld (by omega) hd2) (by omega)
   subst hp_eq
   have hn_eq : n1 = n2 := Nat.eq_of_mul_eq_mul_right hp1.pos heq
   subst hn_eq; rfl
  have hinner : ∀ n ∈ Icc 1 Y, 2 / log x ≤ ∑ p ∈ Q n, (ρ p : V) / (p : V) := by
   intro n hn
   have hn1 : 1 ≤ n := (mI.mp hn).1; have hnY : n ≤ Y := (mI.mp hn).2
   have hn_pos : (0 : V) < (n : V) := by exact_mod_cast (by omega : 0 < n)
   have hxKn_ge1 : 1 ≤ x / ((K : V) * (n : V)) := by
    rw [one_le_div (by positivity)]
    have h1 : (n : V) ≤ (Y : V) := by exact_mod_cast hnY
    have h2 : (K : V) * (Y : V) ^ 2 ≤ x := (le_div_iff₀' hK_pos).mp hY_sq
    have hY1 : (1 : V) ≤ (Y : V) := lTr (one_le_exp (by linarith)) hY_ge_Y0
    have h1sq : (n : V) ≤ (Y : V) ^ 2 := by nlinarith
    nlinarith
   have hxn_ge1 : 1 ≤ x / (n : V) := lTr hxKn_ge1
    (dLl hx_pos.le hn_pos (by nlinarith [show (1 : V) ≤ (K : V) by exact_mod_cast hK1]))
   have hsplit : ∑ p ∈ (Icc 1 ⌊x / (n : V)⌋₊).filter Nat.Prime, (ρ p : V) * log p / p =
     (∑ p ∈ (Icc 1 ⌊x / ((K : V) * (n : V))⌋₊).filter Nat.Prime, (ρ p : V) * log p / p) +
     ∑ p ∈ Q n, (ρ p : V) * log p / p := by
    have hle : ⌊x / ((K : V) * (n : V))⌋₊ ≤ ⌊x / (n : V)⌋₊ := Nat.floor_mono
     (dLl hx_pos.le hn_pos (by nlinarith [show (1 : V) ≤ (K : V) by exact_mod_cast hK1]))
    rw [← sum_union]
    · refine sc ?_ fun _ _ => rfl; ext p; simp only [Q, mem_union, mf, mI, mem_Ioc]; constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases h : p ≤ ⌊x / ((K : V) * (n : V))⌋₊
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hle⟩, hp⟩
        · exact ⟨⟨hp.one_le, h2⟩, hp⟩
    · rw [dLr]; intro p h1 h2; simp only [Q, mf, mI, mem_Ioc] at h1 h2; omega
   have hlog_diff : log (x / (n : V)) - log (x / ((K : V) * (n : V))) = log (K : V) := by
    rw [log_div hx_pos.ne' hn_pos.ne', log_div hx_pos.ne' (by positivity), log_mul hK_pos.ne' hn_pos.ne']; ring
   have hsum_log : 2 ≤ ∑ p ∈ Q n, (ρ p : V) * log p / p := by
    have hA := (aLe.mp (hC1 (x / (n : V)) hxn_ge1)).1
    have hB := (aLe.mp (hC1 (x / ((K : V) * (n : V))) hxKn_ge1)).2
    linarith
   rw [div_le_iff₀ hlogx_pos, sum_mul]
   refine hsum_log.trans (sls fun p hp => ?_)
   have hp_le : (p : V) ≤ x := ((by exact_mod_cast (mem_Ioc.mp (mf.mp hp).1).2 : (p : V) ≤ (⌊x / (n : V)⌋₊ : V)).trans
    (nfl (by positivity))).trans (div_le_self hx_pos.le (by exact_mod_cast hn1))
   have hlp : log (p : V) ≤ log x := lll (by exact_mod_cast (mf.mp hp).2.pos) hp_le
   rw [div_mul_eq_mul_div]; exact ddr (mll hlp (cn _)) (cn _)
  have hbij : ∑ a ∈ S_pair, (ρ (a.1 * a.2) : V) / ((a.1 * a.2 : ℕ) : V) ≤
    ∑ m ∈ Ioc ⌊x / (K : V)⌋₊ ⌊x⌋₊, (ρ m : V) / (m : V) := by
   rw [← sum_image (f := fun m => (ρ m : V) / (m : V)) hinj]
   exact sln (fun m hm => by obtain ⟨a, ha, rfl⟩ := mem_image.mp hm; exact hmaps a ha) fun _ _ _ => by positivity
  have hS_eq : ∑ a ∈ S_pair, (ρ (a.1 * a.2) : V) / ((a.1 * a.2 : ℕ) : V) =
    ∑ n ∈ Icc 1 Y, ((ρ n : V) / (n : V)) * ∑ p ∈ Q n, (ρ p : V) / (p : V) := by
   rw [sum_sigma]; refine sc rfl fun n hn => ?_; rw [sm]; refine sc rfl fun p hp => ?_
   have hpr := (mf.mp hp).2
   have hlt : n < p := hn_lt_p ⟨n, p⟩ (mem_sigma.mpr ⟨hn, hp⟩)
   have hcop : Nat.Coprime n p := (hpr.coprime_iff_not_dvd.mpr fun h =>
    absurd (nld (by have := (mI.mp hn).1; omega) h) (by omega)).symm
   rw [hρm n p hcop, ncm, ncm]; ring
  calc c1 / 2 = (2 / log x) * (c1 * (log x / 4)) := by field_simp [hlogx_pos.ne']; ring
    _ ≤ (2 / log x) * (c1 * log (Y : V)) := mll (mll hlogY_ge hc1_pos.le) (by positivity)
    _ ≤ (2 / log x) * ∑ n ∈ Icc 1 Y, (ρ n : V) / (n : V) := mll hsum_Y (by positivity)
    _ = ∑ n ∈ Icc 1 Y, ((ρ n : V) / (n : V)) * (2 / log x) := by rw [sm]; exact sc rfl fun _ _ => mCm _ _
    _ ≤ ∑ n ∈ Icc 1 Y, ((ρ n : V) / (n : V)) * ∑ p ∈ Q n, (ρ p : V) / (p : V) :=
        sls fun n hn => mll (hinner n hn) (by positivity)
    _ ≤ ∑ m ∈ Ioc ⌊x / (K : V)⌋₊ ⌊x⌋₊, (ρ m : V) / (m : V) := hS_eq ▸ hbij
 have hpart : ∑ m ∈ Ioc ⌊x / (K : V)⌋₊ ⌊x⌋₊, (ρ m : V) / (m : V) =
   ∑ j ∈ range L, ∑ m ∈ Ioc ⌊x / (2 * ((2 ^ j : ℕ) : V))⌋₊ ⌊x / ((2 ^ j : ℕ) : V)⌋₊, (ρ m : V) / (m : V) := by
  have haux : ∀ k : ℕ, ∑ m ∈ Ioc ⌊x / ((2 ^ k : ℕ) : V)⌋₊ ⌊x⌋₊, (ρ m : V) / (m : V) =
    ∑ j ∈ range k, ∑ m ∈ Ioc ⌊x / (2 * ((2 ^ j : ℕ) : V))⌋₊ ⌊x / ((2 ^ j : ℕ) : V)⌋₊, (ρ m : V) / (m : V) := by
   intro k; induction k with
   | zero => simp
   | succ k ih =>
    rw [sum_range_succ, ← ih, add_comm]
    have hle1 : ⌊x / (2 * ((2 ^ k : ℕ) : V))⌋₊ ≤ ⌊x / ((2 ^ k : ℕ) : V)⌋₊ :=
     Nat.floor_mono (dLl hx_pos.le (by positivity) (by linarith [show (0 : V) < ((2 ^ k : ℕ) : V) by positivity]))
    have hle2 : ⌊x / ((2 ^ k : ℕ) : V)⌋₊ ≤ ⌊x⌋₊ :=
     Nat.floor_mono (div_le_self hx_pos.le (by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)))
    have heq : (2 : V) * ((2 ^ k : ℕ) : V) = ((2 ^ (k + 1) : ℕ) : V) := by rw [_root_.pow_succ']; push_cast; ring
    rw [← sum_union]
    · refine sc ?_ fun _ _ => rfl; ext m; rw [heq] at hle1 ⊢; simp only [mem_union, mem_Ioc, show (1 + k : ℕ) = k + 1 by omega]; omega
    · rw [dLr]; intro m h1 h2; simp only [mem_Ioc] at h1 h2; omega
  exact haux L
 have hex : ∃ j ∈ range L, c1 / (2 * (L : V)) ≤
   ∑ m ∈ Ioc ⌊x / (2 * ((2 ^ j : ℕ) : V))⌋₊ ⌊x / ((2 ^ j : ℕ) : V)⌋₊, (ρ m : V) / (m : V) := by
  by_contra hno; push Not at hno
  have hlt := sum_lt_sum_of_nonempty ⟨0, mR.mpr (by omega)⟩ hno
  rw [sCt, card_range, nSm] at hlt
  have : (L : V) * (c1 / (2 * (L : V))) = c1 / 2 := by field_simp [show (L : V) ≠ 0 by positivity]
  linarith [hpart, hsum_big]
 obtain ⟨j, hj, hsum_j⟩ := hex
 have hjL : j < L := mR.mp hj
 refine ⟨2 ^ j, mI.mpr ⟨Nat.one_le_pow j 2 (by norm_num), npr (by norm_num) hjL.le⟩, ?_⟩
 have h2j1 : 2 * ((2 ^ j : ℕ) : V) ≤ (K : V) := by
  have hle : 2 * 2 ^ j ≤ K := by rw [← pow_succ']; exact npr (by norm_num) (by omega)
  exact_mod_cast hle
 calc c0 * x = (x / (K : V)) * (c1 / (2 * (L : V))) := by dsimp [c0]; ring
   _ ≤ (x / (K : V)) * ∑ m ∈ Ioc ⌊x / (2 * ((2 ^ j : ℕ) : V))⌋₊ ⌊x / ((2 ^ j : ℕ) : V)⌋₊, (ρ m : V) / (m : V) := mll hsum_j (by positivity)
   _ = ∑ m ∈ Ioc ⌊x / (2 * ((2 ^ j : ℕ) : V))⌋₊ ⌊x / ((2 ^ j : ℕ) : V)⌋₊, (x / (K : V)) * ((ρ m : V) / (m : V)) := sm _ _ _
   _ ≤ ∑ m ∈ Ioc ⌊x / (2 * ((2 ^ j : ℕ) : V))⌋₊ ⌊x / ((2 ^ j : ℕ) : V)⌋₊, (ρ m : V) := by
       refine sls fun m hm => ?_
       have hm_gt : x / (2 * ((2 ^ j : ℕ) : V)) < (m : V) := by
        by_contra hle; push Not at hle; exact absurd ((nlf (by positivity)).mpr hle) (by have := (mem_Ioc.mp hm).1; omega)
       have hmK : x / (K : V) ≤ (m : V) := (dLl hx_pos.le (by positivity) h2j1).trans hm_gt.le
       have hm_pos : (0 : V) < (m : V) := lTl (by positivity) hmK
       exact (mlr hmK (by positivity)).trans_eq (mul_div_cancel₀ _ hm_pos.ne')
end
section
open scoped BigOperators
open Finset Filter Real
lemma z79 {x r:V} (hx0:0<=x) (hx1:x<=1) (hr0:0 < r) (hr1:r<=1):x<=x^r:=by
 rcases eq_or_lt_of_le hx0 with rfl | hxpos
 . rw [zero_rpow hr0.ne']
 . simpa only [rp1] using Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hr1
lemma z88 {a b r:V} (ha:0<=a) (hb:0<=b) (hr0:0 < r) (hr1:r<=1):(a+b)^r<=a^r+b^r:=by
 rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
 . simp [show a=0 by linarith,show b=0 by linarith,zero_rpow hr0.ne']
 . have h1:=z79 (dn ha hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le) hr0 hr1
   have h2:=z79 (dn hb hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le) hr0 hr1
   have hm:=mlr (by linarith [show a/(a+b)+b/(a+b)=1 by rw [← add_div,div_self hpos.ne']]:1<=(a/(a+b))^r+(b/(a+b))^r) (rp hpos r).le
   rwa [one_mul,add_mul,div_rpow ha hpos.le,div_rpow hb hpos.le,div_mul_cancel₀ _ (rp hpos r).ne',div_mul_cancel₀ _ (rp hpos r).ne'] at hm
lemma z75 {ι:Type*} (S:Finset ι) {a w:ι->V} (ha:∀ i∈S,0<=a i) (hw:∀ i∈S,0<=w i) {α:V} (hα0:0 < α) (hα1:α < 1):
    (∑ i∈S,(a i)^α*w i)<=(∑ i∈S,a i*w i)^α*(∑ i∈S,w i)^(1 - α):=by
 let p:V:=1/α; let q:V:=1/(1 - α)
 have hpq:p.HolderConjugate q:=holderConjugate_iff.mpr ⟨(one_lt_div hα0).mpr hα1,by dsimp [p,q]; rw [inv_div,inv_div,div_one,div_one]; ring⟩
 have hrew:∀ i∈S,(a i)^α*w i=(a i*w i)^α*(w i)^(1 - α):=fun i hi=>by
  rw [mul_rpow (ha i hi) (hw i hi),mul_assoc]; congr 1
  rcases eq_or_lt_of_le (hw i hi) with h0 | hp
  . rw [← h0,zero_rpow hα0.ne',zero_mul]
  . rw [← rpa hp,add_sub_cancel,rp1]
 refine (sc rfl hrew).trans_le ((Real.inner_le_Lp_mul_Lq S _ _ hpq).trans_eq ?_)
 rw [show 1/p=α by dsimp [p]; rw [one_div_one_div],show 1/q=1 - α by dsimp [q]; rw [one_div_one_div]]
 congr 1
 . congr 1; exact sc rfl fun i hi=>by rw [aOn (rn (mn (ha i hi) (hw i hi)) _),← rmul (mn (ha i hi) (hw i hi)),mul_one_div_cancel hα0.ne',rp1]
 . congr 1; exact sc rfl fun i hi=>by rw [aOn (rn (hw i hi) _),← rmul (hw i hi),mul_one_div_cancel (sPs.mpr hα1).ne',rp1]
lemma z7 (N:ℕ) {g:ℕ->V} (hg:∀ p,0<=g p):(∑ m∈(Icc 1 N).filter Squarefree,∏ p∈m.primeFactors,g p)<=∏ p∈(Icc 1 N).filter Nat.Prime,(1+g p):=by
 classical
 rw [Finset.prod_one_add]
 have hinj:Set.InjOn Nat.primeFactors ((Icc 1 N).filter Squarefree:Set ℕ):=fun m₁ h₁ m₂ h₂ h=>by
  rw [← npf (mf.mp h₁).2,← npf (mf.mp h₂).2,h]
 rw [← sum_image (f:=fun S=>∏ p∈S,g p) hinj]
 refine sln (fun S hS=>?_) fun _ _ _=>prod_nonneg fun _ _=>hg _
 obtain ⟨m,hm,rfl⟩:=mem_image.mp hS; simp only [mf,mI] at hm
 exact Finset.mem_powerset.mpr fun p hp=>mf.mpr ⟨mI.mpr ⟨(ppf hp).one_le,(nld (by omega) (dpf hp)).trans hm.1.2⟩,ppf hp⟩
lemma z41 {m:ℕ} (hm:Squarefree m):m.divisors.card=2^m.primeFactors.card:=by
 have h := sum_divisors_sqf hm (g := fun _ => (1 : V)) rfl (fun _ _ _ => by ring)
 simp only [sCt, nSm, mul_one, prod_const] at h
 norm_num at h
 exact_mod_cast h
lemma z53 {L L':V->V} {a α C_init C4:V} {q:ℕ} (hq:3<=q) (_ha_pos:0 < a) (hCinit:1<=C_init) (hC4:0<=C4)
    (hγ_gt:a < ((q - 1:ℕ):V)*(α - 1)) (hL_ge1:∀ σ∈Set.Ioc (1:V) 2,1<=L σ) (hL2:L 2<=C_init)
    (hderiv:∀ σ∈Set.Ioc (1:V) 2,HasDerivAt L (L' σ) σ)
    (hineq:∀ σ∈Set.Ioc (1:V) 2,-L' σ<=(a/(σ - 1))*L σ+C4*(σ - 1)^(-α)*(L σ)^(((q - 2:ℕ):V)/((q - 1:ℕ):V))) :
    ∀ σ∈Set.Ioc (1:V) 2,L σ<=(C_init^((1:V)/((q - 1:ℕ):V))+C4/(((q - 1:ℕ):V)*(α - 1) - a))^(q - 1)*(σ - 1)^(-(((q - 1:ℕ):V)*(α - 1))):=by
 let q1:V:=((q - 1:ℕ):V)
 have hq1p:0<q1:=by dsimp [q1];exact_mod_cast (by omega : 0 < q - 1)
 let γ:V:=q1*(α - 1); have hγa:0<γ - a:=sPs.mpr hγ_gt
 let δ:V:=(γ - a)/q1; have hδp:0<δ:=div_pos hγa hq1p
 let A:V:=C4/(γ - a); have hAnn:0<=A:=dn hC4 hγa.le
 let Y:V->V:=fun σ=>((σ - 1)^a*L σ)^(1/q1)
 let Z:V->V:=fun σ=>Y σ - A*(σ - 1)^(-δ)
 have hZd:∀ σ∈Set.Ioc (1:V) 2,∃ z',HasDerivAt Z z' σ/\0<=z':=fun σ hσ=>by
  have hσ1:0<σ - 1:=sPs.mpr hσ.1; have hLp:0<L σ:=lTl zero_lt_one (hL_ge1 σ hσ)
  have hd_sub:HasDerivAt (fun s=>s - 1) 1 σ:=(hasDerivAt_id σ).sub_const 1
  have hd_p:HasDerivAt (fun s=>(s - 1)^a*L s) (a*(σ - 1)^(a - 1)*L σ+(σ - 1)^a*L' σ) σ:=
   (show HasDerivAt (fun s=>(s - 1)^a) (a*(σ - 1)^(a - 1)) σ by simpa using hd_sub.rpow_const (p:=a) (Or.inl hσ1.ne')).mul (hderiv σ hσ)
  have hd_Y:HasDerivAt Y ((1/q1)*((σ - 1)^a*L σ)^(1/q1 - 1)*(a*(σ - 1)^(a - 1)*L σ+(σ - 1)^a*L' σ)) σ:=by
   simpa [Y,mCm,mul_left_comm,mul_assoc] using hd_p.rpow_const (p:=1/q1) (Or.inl (mul_pos (rp hσ1 a) hLp).ne')
  have hd_t:HasDerivAt (fun s=>A*(s - 1)^(-δ)) (A*((-δ)*(σ - 1)^(-δ - 1))) σ:=by
   simpa using (hd_sub.rpow_const (p:=-δ) (Or.inl hσ1.ne')).const_mul A
  refine ⟨_,hd_Y.sub hd_t,?_⟩
  rw [show a*(σ - 1)^(a - 1)*L σ+(σ - 1)^a*L' σ=(σ - 1)^a*((a/(σ - 1))*L σ+L' σ) by rw [rpow_sub hσ1,rp1];ring]
  have hlow:=mll (by linarith [hineq σ hσ]:-C4*(σ - 1)^(-α)*(L σ)^(((q - 2:ℕ):V)/q1)<=(a/(σ - 1))*L σ+L' σ)
   (show 0<=(1/q1)*((σ - 1)^a*L σ)^(1/q1 - 1)*(σ - 1)^a by positivity)
  have hcan:(1/q1)*((σ - 1)^a*L σ)^(1/q1 - 1)*(σ - 1)^a*(-C4*(σ - 1)^(-α)*(L σ)^(((q - 2:ℕ):V)/q1))=A*((-δ)*(σ - 1)^(-δ - 1)):=by
   rw [mul_rpow (rp hσ1 a).le hLp.le,← rmul hσ1.le]
   have hLc:(L σ)^(1/q1 - 1)*(L σ)^(((q - 2:ℕ):V)/q1)=1:=by
    rw [← rpa hLp,show 1/q1 - 1+((q - 2:ℕ):V)/q1=0 by
     have:((q - 2:ℕ):V)+1=q1:=by dsimp [q1];exact_mod_cast (by omega : q - 2 + 1 = q - 1)
     field_simp [hq1p.ne'];linarith,rpow_zero]
   have hσc:(σ - 1)^(a*(1/q1 - 1))*(σ - 1)^a*(σ - 1)^(-α)=(σ - 1)^(-δ - 1):=by
    rw [← rpa hσ1,← rpa hσ1];congr 1;dsimp [δ,γ];field_simp [hq1p.ne'];ring
   have hcc:(1/q1)*(-C4)=A*(-δ):=by dsimp [A,δ];field_simp [hq1p.ne',hγa.ne']
   calc _ = ((1/q1)*(-C4))*((σ - 1)^(a*(1/q1 - 1))*(σ - 1)^a*(σ - 1)^(-α))*((L σ)^(1/q1 - 1)*(L σ)^(((q - 2:ℕ):V)/q1)):=by ring
    _ = _:=by rw [hcc,hσc,hLc];ring
  linarith
 have hZm:MonotoneOn Z (Set.Ioc (1:V) 2):=monotoneOn_of_deriv_nonneg (convex_Ioc 1 2)
  (fun σ hσ=>(hZd σ hσ).choose_spec.1.continuousAt.continuousWithinAt)
  (fun σ hσ=>(hZd σ (interior_subset hσ)).choose_spec.1.differentiableAt.differentiableWithinAt)
  (fun σ hσ=>by obtain ⟨z',hz',hz'n⟩:=hZd σ (interior_subset hσ);rwa [hz'.deriv])
 intro σ hσ
 have hσ1:0<σ - 1:=sPs.mpr hσ.1; have hZle:=hZm hσ ⟨by norm_num,le_rfl⟩ hσ.2
 have hZ2:Z 2<=C_init^(1/q1):=by
  have hY2:Y 2=(L 2)^(1/q1):=by dsimp [Y];norm_num
  have hA2:A*(2 - 1:V)^(-δ)=A:=by rw [show (2 - 1:V)=1 by norm_num,Real.one_rpow,mul_one]
  dsimp [Z];rw [hY2,hA2];linarith [rle (lTr zero_le_one (hL_ge1 2 ⟨by norm_num,le_rfl⟩)) hL2 (by positivity:(0:V)<=1/q1)]
 have hge1:1<=(σ - 1)^(-δ):=by rw [rpow_neg hσ1.le,one_le_inv₀ (rp hσ1 δ)];exact Real.rpow_le_one hσ1.le (by linarith [hσ.2]) hδp.le
 have hYle:Y σ<=(C_init^(1/q1)+A)*(σ - 1)^(-δ):=by dsimp [Z] at hZle;nlinarith [rn (by linarith:(0:V)<=C_init) (1/q1)]
 have hpow:=pL (rn (mn (rn hσ1.le _) (lTr zero_le_one (hL_ge1 σ hσ))) _) hYle (q - 1)
 rw [show (Y σ)^(q - 1)=(σ - 1)^a*L σ by dsimp [Y];rw [← rnc,← rmul (mn (rn hσ1.le _) (lTr zero_le_one (hL_ge1 σ hσ)))];change ((σ - 1)^a*L σ)^(1/q1*q1)=_;rw [oDm hq1p.ne',rp1],
  mul_pow,show ((σ - 1)^(-δ))^(q - 1)=(σ - 1)^(a - γ) by rw [← rnc,← rmul hσ1.le];congr 1;change -δ*q1=a - γ;dsimp [δ];field_simp [hq1p.ne'];ring] at hpow
 have hdiv:=mlr hpow (rp hσ1 (-a)).le
 rw [show (σ - 1)^a*L σ*(σ - 1)^(-a)=L σ by rw [mul_right_comm,← rpa hσ1,add_neg_cancel,rpow_zero,one_mul],
  mul_assoc,show (σ - 1)^(a - γ)*(σ - 1)^(-a)=(σ - 1)^(-γ) by rw [← rpa hσ1];congr 1;ring] at hdiv
 exact hdiv
end
section
open scoped BigOperators
open Finset Filter Real MeasureTheory
def z122 (n:ℕ) (u:V):ℕ:=(n.divisors.filter fun d:ℕ=>exp u < (d:V)/\(d:V)<=exp (u+1)).card
def z126 (n:ℕ):ℕ:=n.divisors.sup fun d:ℕ=>z122 n (log (d:V) - 1)
def z124 (q n:ℕ):V:=∫ u:V,((z122 n u:V)^q)
def z127 (q m p:ℕ):V:=∑ j∈Ico 1 q,(Nat.choose q j:V)*∫ u:V,((z122 m u:V)^j)*((z122 m (u - log (p:V)):V)^(q - j))
lemma z26 (n:ℕ) (u:V):(z122 n u:V)=∑ d∈n.divisors,(Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) u:=by
 classical
 unfold z122; rw [Finset.card_filter,Nat.cast_sum]
 refine sc rfl fun d hd=>?_
 have hd0:(0:V) < (d:V):=ncp.mpr (nPD hd)
 have hiff:(exp u < (d:V)/\(d:V)<=exp (u+1)) ↔ (log (d:V) - 1<=u/\u < log (d:V)):=by
  rw [← Real.lt_log_iff_exp_lt hd0,← Real.log_le_iff_le_exp hd0]; constructor <;> intro ⟨h1,h2⟩ <;> constructor <;> linarith
 simp only [Set.indicator_apply,Set.mem_Ico,← hiff]; split_ifs <;> simp
lemma z54 {n:ℕ} (hn:1<=n) {u:V} (hu:u < -1\/log (n:V)<=u):z122 n u=0:=by
 rw [z122,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
 intro d hd ⟨h1,h2⟩
 have hd1:1<=d:=nPD hd; have hd0:(0:V) < (d:V):=ncp.mpr hd1
 have hlo:0<=log (d:V):=lnn (by exact_mod_cast hd1)
 have hhi:log (d:V)<=log (n:V):=lll hd0 (by exact_mod_cast nld (by omega) (dmd hd))
 have h1':=(Real.lt_log_iff_exp_lt hd0).mpr h1; have h2':=(Real.log_le_iff_le_exp hd0).mpr h2
 rcases hu with _ | _ <;> linarith
lemma z27 (n:ℕ) (u:V):z122 n u<=n.divisors.card:=Finset.card_filter_le _ _
lemma z35 (n:ℕ) (u:V):z122 n u<=z126 n:=by
 classical
 let S:=n.divisors.filter fun d:ℕ=>exp u < (d:V)/\(d:V)<=exp (u+1)
 change S.card<=z126 n
 by_cases hne:S.Nonempty
 . let dm:=S.max' hne; have hdm:=Finset.max'_mem S hne
   have hdp:(0:V) < (dm:V):=ncp.mpr (nPD (mf.mp hdm).1)
   refine (cLc (show S ⊆ n.divisors.filter _ from fun d hd=>mf.mpr ⟨(mf.mp hd).1,
     lLt (eLe.mpr (by linarith [(Real.log_le_iff_le_exp hdp).mpr (mf.mp hdm).2.2])) (mf.mp hd).2.1,
     by rw [sub_add_cancel,exp_log hdp]; exact_mod_cast Finset.le_max' S d hd⟩)).trans
     (Finset.le_sup (f:=fun d:ℕ=>z122 n (log (d:V) - 1)) (mf.mp hdm).1)
 . simp [fNe.mp hne]
lemma z10 {n:ℕ} (hn:1<=n):∃ u₀:V,z122 n u₀=z126 n:=by
 obtain ⟨d₀,_,hd₀⟩:=Finset.exists_mem_eq_sup n.divisors ⟨1,nom.mpr (by omega)⟩ (fun d:ℕ=>z122 n (log (d:V) - 1))
 exact ⟨log (d₀:V) - 1,hd₀.symm⟩
lemma z33 (n:ℕ):z126 n<=n.divisors.card:=Finset.sup_le fun _ _=>z27 n _
lemma z103 {a b:ℕ} (ha:1<=a) (hb:1<=b):z126 (a*b)<=z126 a*b.divisors.card:=by
 classical
 obtain ⟨u₀,hu₀⟩:=z10 (n1.mpr (mul_ne_zero (by omega) (by omega)):1<=a*b)
 rw [← hu₀]; unfold z122
 have hsub:((a*b).divisors.filter fun d:ℕ=>exp u₀ < (d:V)/\(d:V)<=exp (u₀+1)) ⊆ b.divisors.biUnion fun d₂=>
   (a.divisors.filter fun d₁:ℕ=>exp (u₀ - log (d₂:V)) < (d₁:V)/\(d₁:V)<=exp (u₀ - log (d₂:V)+1)).image (·*d₂):=fun d hd=>by
  simp only [mf,nmd] at hd
  let d₁:=Nat.gcd d a; let d₂:=d/d₁
  have hd₁d:d₁ ∣ d:=Nat.gcd_dvd_left d a; have hd₁a:d₁ ∣ a:=Nat.gcd_dvd_right d a
  have heq:d₁*d₂=d:=nmdC hd₁d; have hd₁0:0 < d₁:=Nat.gcd_pos_of_pos_right d (by omega)
  have hd₂b:d₂ ∣ b:=(Nat.coprime_div_gcd_div_gcd hd₁0).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hd₁0).mp (by
   have h1:d₁*d₂ ∣ (a/d₁*d₁)*b:=by rw [heq,Nat.div_mul_cancel hd₁a]; exact hd.1.1
   convert h1 using 1; ring))
  have hd₂0:(0:V) < (d₂:V):=ncp.mpr (Nat.pos_of_dvd_of_pos hd₂b (by omega))
  have hcast:(d₁:V)*(d₂:V)=(d:V):=by exact_mod_cast heq
  refine Finset.mem_biUnion.mpr ⟨d₂,nmd.mpr ⟨hd₂b,by omega⟩,mem_image.mpr ⟨d₁,mf.mpr ⟨nmd.mpr ⟨hd₁a,by omega⟩,?_,?_⟩,heq⟩⟩
  . rw [Real.exp_sub,exp_log hd₂0,div_lt_iff₀ hd₂0]; linarith [hd.2.1]
  . rw [show u₀ - log (d₂:V)+1=(u₀+1) - log (d₂:V) by ring,Real.exp_sub,exp_log hd₂0,lDi hd₂0]; linarith [hd.2.2]
 exact (((cLc hsub).trans Finset.card_biUnion_le).trans (sls fun _ _=>Finset.card_image_le)).trans
   ((sls fun _ _=>z35 a _).trans_eq (by simp [mCm]))
lemma z66 {p m:ℕ} (hp:p.Prime) (hpm:¬ p ∣ m) (u:V):z122 (p*m) u=z122 m u+z122 m (u - log (p:V)):=by
 classical
 rcases eq_or_ne m 0 with rfl | hm
 . simp [z122]
 unfold z122
 have hdiv:(p*m).divisors=m.divisors ∪ m.divisors.image (p*·):=by
  ext d; simp only [nmd,mem_union,mem_image,mul_ne_zero_iff]; constructor
  . rintro ⟨hd,_,hm0⟩; by_cases hpd:p ∣ d
    . obtain ⟨k,rfl⟩:=hpd; exact Or.inr ⟨k,⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd,hm0⟩,rfl⟩
    . exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd,hm0⟩
  . rintro (⟨hd,hm0⟩ | ⟨k,⟨hd,hm0⟩,rfl⟩)
    . exact ⟨dMr hd p,hp.ne_zero,hm0⟩
    . exact ⟨nMd p hd,hp.ne_zero,hm0⟩
 have hdisj:Disjoint m.divisors (m.divisors.image (p*·)):=dLr.mpr fun d h₁ h₂=>by
  obtain ⟨k,_,rfl⟩:=mem_image.mp h₂; exact hpm (dTr (dMR p k) (dmd h₁))
 rw [hdiv,Finset.filter_union,Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
 congr 1
 have hp0:(0:V) < (p:V):=ncp.mpr hp.pos
 have hiff:∀ k:ℕ,(exp u < ((p*k:ℕ):V)/\((p*k:ℕ):V)<=exp (u+1)) ↔ (exp (u - log (p:V)) < (k:V)/\(k:V)<=exp (u - log (p:V)+1)):=fun k=>by
  rw [show u - log (p:V)+1=(u+1) - log (p:V) by ring,Real.exp_sub,Real.exp_sub,exp_log hp0,div_lt_iff₀ hp0,lDi hp0,ncm,mCm (p:V)]
 refine cBj (fun d _=>d/p) (fun d hd=>?_) (fun d₁ h₁ d₂ h₂ h=>?_) (fun k hk=>⟨p*k,?_,nMc k hp.pos⟩)
 . simp only [mf,mem_image] at hd ⊢; obtain ⟨⟨k,hk,rfl⟩,h⟩:=hd; rw [nMc k hp.pos]; exact ⟨hk,(hiff k).mp h⟩
 . simp only [mf,mem_image] at h₁ h₂; obtain ⟨k₁,_,rfl⟩:=h₁.1; obtain ⟨k₂,_,rfl⟩:=h₂.1; rw [nMc k₁ hp.pos,nMc k₂ hp.pos] at h; rw [h]
 . simp only [mf] at hk ⊢; exact ⟨mem_image.mpr ⟨k,hk.1,rfl⟩,(hiff k).mpr hk.2⟩
lemma z59 (n:ℕ):Measurable (fun u:V=>(z122 n u:V)):=by
 rw [show (fun u:V=>(z122 n u:V))=fun u=>∑ d∈n.divisors,(Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) u from funext (z26 n)]
 exact Finset.measurable_sum _ fun _ _=>measurable_const.indicator measurableSet_Ico
lemma z38 {n:ℕ} (hn:1<=n) {k:ℕ} (hk:1<=k):Integrable (fun u:V=>(z122 n u:V)^k):=by
 have hdom:Integrable ((Set.Icc (-1:V) (log (n:V))).indicator (fun _=>((n.divisors.card:V)^k))):=
  (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator mIc
 refine hdom.mono' ((z59 n).pow_const k).aestronglyMeasurable (eOf fun u=>?_)
 rw [Real.norm_of_nonneg (pNn (cn _) _)]
 by_cases hu:u∈Set.Icc (-1:V) (log (n:V))
 . rw [Set.indicator_of_mem hu]; exact pL (cn _) (by exact_mod_cast z27 n u) k
 . rw [Set.indicator_of_notMem hu,z54 hn (by simp only [Set.mem_Icc,not_and_or,not_le] at hu; rcases hu with h | h; exact Or.inl h; exact Or.inr h.le),nC0,zero_pow (by omega)]
lemma z13 {m:ℕ} (hm:1<=m) (c:V) {j k:ℕ} (hj:1<=j) (_hk:1<=k):Integrable (fun u:V=>(z122 m u:V)^j*(z122 m (u - c):V)^k):=
 ((z38 hm hj).const_mul ((m.divisors.card:V)^k)).mono'
   (((z59 m).pow_const j).mul (((z59 m).comp (measurable_id.sub_const c)).pow_const k)).aestronglyMeasurable
   (eOf fun u=>by rw [Real.norm_of_nonneg (mn (pNn (cn _) _) (pNn (cn _) _)),mCm]; exact mlr (pL (cn _) (by exact_mod_cast z27 m _) k) (pNn (cn _) _))
lemma z74 {n:ℕ} (_hn:1<=n):(∫ u:V,(z122 n u:V))=(n.divisors.card:V):=by
 rw [show (fun u:V=>(z122 n u:V))=fun u=>∑ d∈n.divisors,(Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) u from funext (z26 n),
  MeasureTheory.integral_finsetSum _ fun _ _=>(integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico]
 exact (sc rfl fun d _=>by rw [MeasureTheory.integral_indicator measurableSet_Ico,setIntegral_const,Measure.real_def,Real.volume_Ico,sub_sub_cancel,ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,mul_one]).trans (by simp)
lemma z110 {q:ℕ} (hq:1<=q):z124 q 1=1:=by
 unfold z124
 have heq:(fun u:V=>(z122 1 u:V)^q)=(Set.Ico (-1:V) 0).indicator (fun _=>(1:V)):=funext fun u=>by
  rw [z26]; simp only [Nat.divisors_one,Finset.sum_singleton,nc1,log_one,zero_sub]
  by_cases hu:u∈Set.Ico (-1:V) 0 <;> simp [hu,zero_pow (by omega:q ≠ 0)]
 rw [heq,MeasureTheory.integral_indicator measurableSet_Ico,setIntegral_const,Measure.real_def,Real.volume_Ico,sub_neg_eq_add,zero_add,ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,mul_one]
lemma z93 (q n:ℕ):0<=z124 q n:=MeasureTheory.integral_nonneg fun _=>pNn (cn _) _
lemma z68 {n q:ℕ} (hn:1<=n) (hq:1<=q):z124 q n<=(n.divisors.card:V)^q:=by
 unfold z124
 have h1:Integrable (fun u:V=>(z122 n u:V)):=by simpa only [pow_one] using z38 hn le_rfl
 refine (MeasureTheory.integral_mono (z38 hn hq) (h1.const_mul ((n.divisors.card:V)^(q - 1))) fun u=>?_).trans_eq ?_
 . rw [show (z122 n u:V)^q=(z122 n u:V)^(q - 1)*(z122 n u:V) by rw [← pow_succ,Nat.sub_add_cancel hq]]
   exact mlr (pL (cn _) (Nat.cast_le.mpr (z27 n u)) _) (cn _)
 . rw [MeasureTheory.integral_const_mul,z74 hn,← pow_succ,Nat.sub_add_cancel hq]
lemma z23 {n q:ℕ} (hn:1<=n) (hq:1<=q):((z126 n:V)^q)<=(2:V)^(q+1)*z124 q n:=by
 classical
 obtain ⟨u₀,hu₀⟩:=z10 hn
 let S:=n.divisors.filter fun d:ℕ=>exp u₀ < (d:V)/\(d:V)<=exp (u₀+1)
 let S₁:=S.filter fun d:ℕ=>(d:V)<=exp (u₀+1/2); let S₂:=S.filter fun d:ℕ=>¬ (d:V)<=exp (u₀+1/2)
 have hpart:S₁.card+S₂.card=z126 n:=by
  rw [← hu₀,← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2=>h2 h1)]
  exact congrArg Finset.card (Finset.filter_union_filter_not_eq (fun d:ℕ=>(d:V)<=exp (u₀+1/2)) S)
 have hhalf:∃ a:V,∀ u∈Set.Icc a (a+1/2),((z126 n:V)/2)<=(z122 n u:V):=by
  by_cases h1:(z126 n:V)/2<=(S₁.card:V)
  . exact ⟨u₀ - 1/2,fun u hu=>h1.trans (by exact_mod_cast cLc (show S₁ ⊆ n.divisors.filter _ from fun d hd=>by
     simp only [S₁,S,mf] at hd ⊢; exact ⟨hd.1.1,lLt (eLe.mpr (by linarith [hu.2])) hd.1.2.1,hd.2.trans (eLe.mpr (by linarith [hu.1]))⟩))⟩
  . have h2:(z126 n:V)/2<=(S₂.card:V):=by
     have:(S₁.card:V)+(S₂.card:V)=(z126 n:V):=by exact_mod_cast hpart
     linarith
    exact ⟨u₀,fun u hu=>h2.trans (by exact_mod_cast cLc (show S₂ ⊆ n.divisors.filter _ from fun d hd=>by
     simp only [S₂,S,mf,not_le] at hd ⊢; exact ⟨hd.1.1,lLt (eLe.mpr (by linarith [hu.2])) hd.2,hd.1.2.2.trans (eLe.mpr (by linarith [hu.1]))⟩))⟩
 obtain ⟨a,ha⟩:=hhalf
 have hlow:(1/2:V)*((z126 n:V)/2)^q<=z124 q n:=by
  have hind:Integrable ((Set.Icc a (a+1/2)).indicator (fun _=>((z126 n:V)/2)^q)):=
   (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator mIc
  rw [show (1/2:V)*((z126 n:V)/2)^q=∫ u:V,(Set.Icc a (a+1/2)).indicator (fun _=>((z126 n:V)/2)^q) u by
   rw [MeasureTheory.integral_indicator mIc,setIntegral_const,Measure.real_def,Real.volume_Icc,add_sub_cancel_left,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]]
  exact MeasureTheory.integral_mono hind (z38 hn hq) fun u=>by
   by_cases hu:u∈Set.Icc a (a+1/2)
   . rw [Set.indicator_of_mem hu]; exact pL (by positivity) (ha u hu) q
   . rw [Set.indicator_of_notMem hu]; exact pNn (cn _) _
 exact (by rw [div_pow,pow_succ]; field_simp:((z126 n:V)^q)=(2:V)^(q+1)*((1/2:V)*((z126 n:V)/2)^q)).trans_le (mll hlow (by positivity))
lemma z77 {q m p:ℕ} (hq:2<=q) (hm:1<=m) (hp:p.Prime) (hpm:¬ p ∣ m):z124 q (p*m)=2*z124 q m+z127 q m p:=by
 unfold z124 z127
 have hsp:∀ u:V,((z122 (p*m) u:V)^q)=(z122 m u:V)^q+(z122 m (u - log (p:V)):V)^q+∑ j∈Ico 1 q,(Nat.choose q j:V)*((z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)):=fun u=>by
  rw [z66 hp hpm u,Nat.cast_add,add_pow,sum_range_succ,Nat.choose_self,Nat.sub_self,pow_zero,mul_one,nc1,mul_one,
   show range q=insert 0 (Ico 1 q) by ext k; simp only [mR,mem_insert,mem_Ico]; omega,
   sum_insert (by simp),Nat.choose_zero_right,Nat.sub_zero,pow_zero,one_mul,nc1,mul_one,
   sc rfl fun j _=>(by ring:(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)*(Nat.choose q j:V)=(Nat.choose q j:V)*((z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)))]; ring
 simp_rw [hsp]
 have hi1:Integrable (fun u:V=>(z122 m u:V)^q):=z38 hm (by omega:1<=q)
 have hi2:Integrable (fun u:V=>(z122 m (u - log (p:V)):V)^q):=hi1.comp_sub_right (log (p:V))
 have hi12:Integrable (fun u:V=>(z122 m u:V)^q+(z122 m (u - log (p:V)):V)^q):=hi1.add hi2
 have hi3:∀ j∈Ico 1 q,Integrable (fun u:V=>(Nat.choose q j:V)*((z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))):=fun j hj=>
  (z13 hm (log (p:V)) (mem_Ico.mp hj).1 (by have:=(mem_Ico.mp hj).2; omega)).const_mul _
 have hi3':Integrable (fun u:V=>∑ j∈Ico 1 q,(Nat.choose q j:V)*((z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))):=MeasureTheory.integrable_finsetSum _ hi3
 rw [MeasureTheory.integral_add hi12 hi3',MeasureTheory.integral_add hi1 hi2,
  MeasureTheory.integral_sub_right_eq_self (fun u:V=>(z122 m u:V)^q) (log (p:V)),MeasureTheory.integral_finsetSum _ hi3]
 simp_rw [MeasureTheory.integral_const_mul]; ring
lemma z100 (q m p:ℕ):0<=z127 q m p:=sN fun _ _=>mn (cn _) (MeasureTheory.integral_nonneg fun _=>mn (pNn (cn _) _) (pNn (cn _) _))
lemma z5 {f:V->V} (hf:Integrable f) (B:ℕ) (hsupp:∀ u:V,u < -(B:V)\/((B:V)+1)<=u->f u=0):(∫ u:V,f u)=∫ θ in (0:V)..1,∑ s∈Icc (-(B:ℤ)) (B:ℤ),f ((s:V)+θ):=by
 have h1:(∫ u:V,f u)=∫ u in Set.Ico (-(B:V)) ((B:V)+1),f u:=
  (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu=>hsupp u (by simp only [Set.mem_Ico,not_and_or,not_le,not_lt] at hu; exact hu)).symm
 let a:ℕ->V:=fun k=>-(B:V)+(k:V)
 rw [h1,MeasureTheory.integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith:-(B:V)<=(B:V)+1),
  show -(B:V)=a 0 by simp [a],show (B:V)+1=a (2*B+1) by simp [a]; ring,
  ← intervalIntegral.sum_integral_adjacent_intervals fun k _=>hf.intervalIntegrable]
 have hsh:∀ k:ℕ,(∫ u in a k..a (k+1),f u)=∫ θ in (0:V)..1,f (a k+θ):=fun k=>by
  have:=intervalIntegral.integral_comp_add_left f (a k) (a:=(0:V)) (b:=1)
  rw [add_zero,show a k+1=a (k+1) by simp [a]; ring] at this; exact this.symm
 simp_rw [hsh]
 rw [← intervalIntegral.integral_finsetSum fun k _=>(hf.comp_add_left (a k)).intervalIntegrable (a:=(0:V)) (b:=1)]
 refine intervalIntegral.integral_congr fun θ _=>sum_bij (fun k _=>(k:ℤ) - (B:ℤ)) (fun k hk=>by simp only [mR,mI] at hk ⊢; omega)
   (fun _ _ _ _ h=>by omega) (fun s hs=>⟨(s+(B:ℤ)).toNat,mR.mpr (by have:=mI.mp hs; omega),by have:=mI.mp hs; omega⟩)
   fun k _=>by congr 1; simp only [a]; push_cast; ring
lemma z56 {m:ℕ} {u x:V} {r:ℤ} (hr1:(r:V)<=x) (hr2:x < (r:V)+1):z122 m (u - x)<=z122 m (u - (r:V) - 1)+z122 m (u - (r:V)):=by
 classical
 unfold z122
 refine (cLc (fun d hd=>?_)).trans (card_union_le _ _)
 simp only [mem_union,mf] at hd ⊢
 rcases le_or_gt (d:V) (exp (u - (r:V))) with h | h
 . exact Or.inl ⟨hd.1,lLt (eLe.mpr (by linarith)) hd.2.1,by simpa using h⟩
 . exact Or.inr ⟨hd.1,h,hd.2.2.trans (eLe.mpr (by linarith))⟩
lemma z34 {m B:ℕ} (hm:1<=m) (hB:log (m:V)+2<=(B:V)) (θ:V) (hθ0:0<=θ) (hθ1:θ<=1):(∑ s∈Icc (-(B:ℤ)) (B:ℤ),(z122 m ((s:V)+θ):V))=(m.divisors.card:V):=by
 simp_rw [z26]; rw [sum_comm]
 have h1:(∑ d∈m.divisors,∑ s∈Icc (-(B:ℤ)) (B:ℤ),(Set.Ico (log (d:V) - 1) (log (d:V))).indicator (fun _=>(1:V)) ((s:V)+θ))=∑ _d∈m.divisors,(1:V):=sc rfl fun d hd=>by
  have hd1:1<=d:=nPD hd; have hlog0:0<=log (d:V):=lnn (by exact_mod_cast hd1)
  have hlogm:log (d:V)<=log (m:V):=lll (ncp.mpr hd1) (by exact_mod_cast nld (by omega) (dmd hd))
  let s₀:ℤ:=⌈log (d:V) - θ⌉ - 1
  have hlo:log (d:V) - 1<=(s₀:V)+θ:=by have:=Int.le_ceil (log (d:V) - θ); simp only [s₀,Int.cast_sub,Int.cast_one]; linarith
  have hhi:(s₀:V)+θ < log (d:V):=by have:=Int.ceil_lt_add_one (log (d:V) - θ); simp only [s₀,Int.cast_sub,Int.cast_one]; linarith
  rw [Finset.sum_eq_single s₀]
  . rw [Set.indicator_of_mem (show (s₀:V)+θ∈Set.Ico (log (d:V) - 1) (log (d:V)) from ⟨hlo,hhi⟩)]
  . intro s _ hne; rw [Set.indicator_of_notMem]; rintro ⟨h1,h2⟩
    have:|s - s₀| < 1:=by exact_mod_cast (abs_lt.mpr ⟨by linarith,by linarith⟩:|(s:V) - (s₀:V)| < 1)
    rw [abs_lt] at this; omega
  . intro hn; exact (hn (mI.mpr ⟨by exact_mod_cast (by linarith:-(B:V)<=(s₀:V)),by exact_mod_cast (by linarith:(s₀:V)<=(B:V))⟩)).elim
 exact h1.trans (by simp)
lemma z61 {ι:Type*} (S:Finset ι) {a:ι->V} (ha:∀ i∈S,0<=a i) {q j:ℕ} (hq:3<=q) (hj1:1<=j) (hjq:j<=q - 1):
    (∑ i∈S,a i^j)<=(∑ i∈S,a i)^(((q - j:ℕ):V)/((q - 1:ℕ):V))*(∑ i∈S,a i^q)^(((j - 1:ℕ):V)/((q - 1:ℕ):V)):=by
 by_cases hj_eq1:j=1
 . subst hj_eq1; simp [div_self (by exact_mod_cast (by omega:q - 1 ≠ 0):((q - 1:ℕ):V) ≠ 0)]
 . have hq1p:(0:V) < ((q - 1:ℕ):V):=by exact_mod_cast (by omega:0 < q - 1)
   let α:V:=((j - 1:ℕ):V)/((q - 1:ℕ):V)
   have hα0:0 < α:=div_pos (by exact_mod_cast (by omega:0 < j - 1)) hq1p
   have hα1:α < 1:=(div_lt_one hq1p).mpr (by exact_mod_cast (by omega:j - 1 < q - 1))
   have h1α:1 - α=((q - j:ℕ):V)/((q - 1:ℕ):V):=by
    dsimp [α]; rw [one_sub_div hq1p.ne']; congr 1
    rw [Nat.cast_sub (by omega),Nat.cast_sub hj1,Nat.cast_sub (by omega),nc1]; ring
   have hres:=z75 S (a:=fun i=>a i^(q - 1)) (w:=a) (fun i hi=>pNn (ha i hi) _) ha hα0 hα1
   have hlhs:(∑ i∈S,a i^j)=∑ i∈S,(a i^(q - 1))^α*a i:=sc rfl fun i hi=>by
    rcases eq_or_lt_of_le (ha i hi) with h0 | hp
    . rw [← h0,zero_pow (by omega),zero_pow (by omega),zero_rpow hα0.ne',zero_mul]
    . rw [← rnc (a i) (q - 1),← rmul hp.le,← Real.rpow_add_one hp.ne',← rnc (a i) j]; congr 1
      dsimp [α]; rw [mul_div_cancel₀ _ hq1p.ne',Nat.cast_sub hj1,nc1]; ring
   have hrhs:(∑ i∈S,a i^(q - 1)*a i)=∑ i∈S,a i^q:=sc rfl fun i _=>by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
   rw [← hlhs,hrhs,h1α,mCm] at hres; exact hres
lemma z36 (r N:ℕ):(∑ p∈((Icc 1 N).filter fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1)),log (p:V)/(p:V))<=exp 1*log 4:=by
 let S:=(Icc 1 N).filter fun p:ℕ=>p.Prime/\exp (r:V)<=(p:V)/\(p:V) < exp ((r:V)+1)
 have he0:0 < exp (r:V):=exp_pos _
 have h1:(∑ p∈S,log (p:V)/(p:V))<=(∑ p∈S,log (p:V))/exp (r:V):=
  (sls fun p hp=>dLl (lnn (by exact_mod_cast (mf.mp hp).2.1.one_le)) he0 (mf.mp hp).2.2.1).trans_eq (Finset.sum_div _ _ _).symm
 have h2:(∑ p∈S,log (p:V))<=log 4*exp ((r:V)+1):=
  (sln (show S ⊆ (Ioc 0 ⌊exp ((r:V)+1)⌋₊).filter Nat.Prime from fun p hp=>by
    simp only [S,mf,mI,mem_Ioc] at hp ⊢; exact ⟨⟨hp.2.1.pos,Nat.le_floor hp.2.2.2.le⟩,hp.2.1⟩)
    fun p _ _=>Real.log_natCast_nonneg p).trans (Chebyshev.theta_le_log4_mul_x (Real.exp_nonneg _))
 exact (h1.trans (ddr h2 he0.le)).trans_eq (by rw [exp_add]; field_simp [he0.ne'])
lemma z67 {q m j:ℕ} (hq:3<=q) (hm:1<=m) (hj1:1<=j) (hjq:j < q) (N:ℕ) :
    (∑ p∈(Icc 1 N).filter Nat.Prime,(log (p:V)/(p:V))*∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)) <=
    (2*exp 1*log 4)*(2:V)^(q - j)*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=by
 classical
 let Pset:=(Icc 1 N).filter Nat.Prime
 let B:ℕ:=Nat.ceil (log (m:V))+2
 have hB:log (m:V)+2<=(B:V):=by dsimp [B];push_cast;linarith [Nat.le_ceil (log (m:V))]
 have hB2:(2:V)<=(B:V):=by linarith [lnn (show (1:V)<=(m:V) by exact_mod_cast hm)]
 let I_s:Finset ℤ:=Icc (-(B:ℤ)) (B:ℤ); let I_r:Finset ℤ:=Icc (-(2*B:ℤ)) (2*B:ℤ)
 have hqj:1<=q - j:=by omega
 let R:ℕ:=max (Nat.ceil (log ((N+2:ℕ):V))+2) (2*B+2)
 let F (r:ℤ):V:=∫ u:V,(z122 m u:V)^j*(z122 m (u - (r:V)):V)^(q - j)
 have hFnn:∀ r:ℤ,0<=F r:=fun _=>integral_nonneg fun _=>mn (pNn (cn _) _) (pNn (cn _) _)
 have hstep1:∀ p∈Pset,(∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))<=(2:V)^(q - j)*(F ((Nat.floor (log (p:V)):ℤ)+1)+F (Nat.floor (log (p:V)):ℤ)):=fun p hp=>by
  have hlnn:0<=log (p:V):=lnn (by exact_mod_cast (mf.mp hp).2.one_le)
  let r:ℕ:=Nat.floor (log (p:V))
  have hr1:((r:ℤ):V)<=log (p:V):=by exact_mod_cast nfl hlnn
  have hr2:log (p:V)<((r:ℤ):V)+1:=by exact_mod_cast Nat.lt_floor_add_one (log (p:V))
  have h1:=z13 hm ((r:V)+1) hj1 hqj; have h2:=z13 hm (r:V) hj1 hqj
  dsimp [F]; rw [show (((r:ℤ)+1:ℤ):V)=(r:V)+1 by push_cast;rfl,show ((r:ℤ):V)=(r:V) by simp]
  rw [← integral_add h1 h2,← integral_const_mul]
  refine integral_mono (z13 hm (log (p:V)) hj1 hqj) ((h1.add h2).const_mul _) fun u=>?_
  have hdel:(z122 m (u - log (p:V)):V)<=(z122 m (u - ((r:V)+1)):V)+(z122 m (u - (r:V)):V):=by
   rw [show u - ((r:V)+1)=u - (r:V) - 1 by ring]; exact_mod_cast z56 (m:=m) (u:=u) hr1 hr2
  have hab:∀ x y:V,0<=x->0<=y->(x+y)^(q - j)<=(2:V)^(q - j)*(x^(q - j)+y^(q - j)):=fun x y hx hy=>
   ((pL (by positivity) (by linarith [lml x y,lmr x y]:x+y<=2*max x y) _).trans_eq (mul_pow _ _ _)).trans <|
    mll (by rcases le_total x y with h|h; rw [max_eq_right h]; linarith [pNn hx (q - j)]; rw [max_eq_left h]; linarith [pNn hy (q - j)]) (by positivity)
  have hmul:=mll ((pL (cn _) hdel (q - j)).trans (hab _ _ (cn _) (cn _))) (pNn (cn (z122 m u)) j)
  linarith
 have hsum_step:(∑ p∈Pset,(log (p:V)/(p:V))*∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))<=(2:V)^(q - j)*(exp 1*log 4)*∑ r∈range R,(F ((r:ℤ)+1)+F (r:ℤ)):=by
  let blk (r:ℕ):=(Icc 1 N).filter fun (p:ℕ)=>p.Prime/\exp (r:V)<=(p:V)/\(p:V)<exp ((r:V)+1)
  have hpart:Pset=(range R).biUnion blk:=by
   ext p; simp only [Pset,blk,mf,mI,mem_biUnion,mR]; refine ⟨fun ⟨hI,hp⟩=>?_,fun ⟨_,_,hI,hp,_,_⟩=>⟨hI,hp⟩⟩
   have hlnn:0<=log (p:V):=lnn (by exact_mod_cast hp.one_le)
   refine ⟨Nat.floor (log (p:V)),?_,hI,hp,(Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)).mp (nfl hlnn),(log_lt_iff_lt_exp (by exact_mod_cast hp.pos)).mp (Nat.lt_floor_add_one _)⟩
   have h1:((Nat.floor (log (p:V)):ℕ):V)<=log ((N+2:ℕ):V):=(nfl hlnn).trans (lll (by exact_mod_cast hp.pos) (by exact_mod_cast (by omega : p <= N + 2)))
   have h2:(Nat.ceil (log ((N+2:ℕ):V)):V)+2<=(R:V):=by exact_mod_cast lml _ _
   exact_mod_cast (by linarith [Nat.le_ceil (log ((N+2:ℕ):V))] : ((Nat.floor (log (p:V)):ℕ):V) < (R:V))
  have hdisj:Set.PairwiseDisjoint (range R:Set ℕ) blk:=fun r₁ _ r₂ _ hne=>dLr.mpr fun p h1 h2=>by
   simp only [blk,mf] at h1 h2
   rcases lt_or_gt_of_ne hne with h|h
   · linarith [eLe.mpr (by exact_mod_cast h:(r₁:V)+1<=(r₂:V)),h1.2.2.2,h2.2.2.1]
   · linarith [eLe.mpr (by exact_mod_cast h:(r₂:V)+1<=(r₁:V)),h2.2.2.2,h1.2.2.1]
  rw [hpart,sum_biUnion hdisj,sm]; refine sls fun r _=>?_
  have hblk:∀ p∈blk r,(log (p:V)/(p:V))*∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j)<=(log (p:V)/(p:V))*((2:V)^(q - j)*(F ((r:ℤ)+1)+F (r:ℤ))):=fun p hp=>by
   have hm':=mf.mp hp; have hlnn:0<=log (p:V):=lnn (by exact_mod_cast hm'.2.1.one_le)
   have hfl:Nat.floor (log (p:V))=r:=(Nat.floor_eq_iff hlnn).mpr ⟨(Real.le_log_iff_exp_le (by exact_mod_cast hm'.2.1.pos)).mpr hm'.2.2.1,(log_lt_iff_lt_exp (by exact_mod_cast hm'.2.1.pos)).mpr hm'.2.2.2⟩
   exact mll (hfl ▸ hstep1 p (mf.mpr ⟨hm'.1,hm'.2.1⟩)) (dn hlnn (cn _))
  exact (((sls hblk).trans_eq (sum_mul _ _ _).symm).trans (mlr (z36 r N) (mn (by positivity) (add_nonneg (hFnn _) (hFnn _))))).trans_eq (by ring)
 have hF0:∀ r:ℤ,r ∉ I_r->F r=0:=fun r hr=>integral_eq_zero_of_ae <| eOf fun u=>by
  change (z122 m u:V)^j*(z122 m (u - (r:V)):V)^(q - j)=0
  by_cases hu:u < -1\/log (m:V)<=u
  · rw [z54 hm hu,nC0,zero_pow (by omega),zero_mul]
  · push Not at hu; simp only [I_r,mI,not_and_or,not_le] at hr
    have hout:u - (r:V) < -1\/log (m:V)<=u - (r:V):=hr.elim
     (fun h=>Or.inr (by linarith [show (r:V)<=-(2*(B:V)) - 1 by exact_mod_cast (by omega : r <= -(2*(B:ℤ)) - 1)]))
     (fun h=>Or.inl (by linarith [show 2*(B:V)+1<=(r:V) by exact_mod_cast (by omega : 2*(B:ℤ)+1 <= r)]))
    rw [z54 hm hout,nC0,zero_pow (by omega),mul_zero]
 have hshift:∀ c:ℤ,∑ r∈range R,F ((r:ℤ)+c)<=∑ r∈I_r,F r:=fun c=>by
  rw [← sum_image (f:=F) (g:=fun k:ℕ=>(k:ℤ)+c) fun a _ b _ h=>by dsimp at h;omega]
  exact (sln subset_union_left fun r _ _=>hFnn r).trans_eq (sum_subset subset_union_right fun r _ hr=>hF0 r hr).symm
 have hsumF:(∑ r∈range R,(F ((r:ℤ)+1)+F (r:ℤ)))<=2*∑ r∈I_r,F r:=by
  rw [sA]; linarith [hshift 1, show ∑ r∈range R,F (r:ℤ)=∑ r∈range R,F ((r:ℤ)+0) by simp, hshift 0]
 have houtB:∀ u:V,u < -(B:V)\/((B:V)+1)<=u->u < -1\/log (m:V)<=u:=fun u hu=>hu.elim (fun h=>Or.inl (by linarith)) (fun h=>Or.inr (by linarith))
 have hFsp:∀ r∈I_r,F r=∫ θ in (0:V)..1,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j):=fun r _=>
  (z5 (z13 hm (r:V) hj1 hqj) B fun u hu=>by rw [z54 hm (houtB u hu),nC0,zero_pow (by omega),zero_mul]).trans
   (intervalIntegral.integral_congr fun θ _=>sc rfl fun s _=>by congr 2;push_cast;ring)
 have hti:∀ r s:ℤ,IntervalIntegrable (fun θ:V=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j)) volume 0 1:=fun r s=>by
  have heq:(fun θ:V=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))=fun θ=>(z122 m ((s:V)+θ):V)^j*(z122 m ((s:V)+θ - (r:V)):V)^(q - j):=by ext θ;congr 2;push_cast;ring
  rw [heq]; exact ((z13 hm (r:V) hj1 hqj).comp_add_left (s:V)).intervalIntegrable (a:=(0:V)) (b:=1)
 have hsum_ii:∀ {ι:Type} (S:Finset ι) (g:ι->V->V),(∀ i∈S,IntervalIntegrable (g i) volume 0 1)->IntervalIntegrable (fun θ=>∑ i∈S,g i θ) volume 0 1:=fun S g hg=>by
  rw [show (fun θ=>∑ i∈S,g i θ)=∑ i∈S,g i by ext θ;simp [Finset.sum_apply]]; exact IntervalIntegrable.sum S hg
 have hsumIr:(∑ r∈I_r,F r)=∫ θ in (0:V)..1,∑ r∈I_r,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j):=by
  rw [sc rfl hFsp,← intervalIntegral.integral_finsetSum (fun r _=>hsum_ii I_s (fun s θ=>(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j)) fun s _=>hti r s)]
 let G:V->V:=fun θ=>∑ s∈I_s,(z122 m ((s:V)+θ):V)^q
 have hGint:IntervalIntegrable G volume 0 1:=hsum_ii I_s _ fun s _=>((z38 hm (by omega:1<=q)).comp_add_left (s:V)).intervalIntegrable (a:=(0:V)) (b:=1)
 have hGeq:(∫ θ in (0:V)..1,G θ)=z124 q m:=by
  dsimp [z124]; exact (z5 (z38 hm (by omega)) B fun u hu=>by rw [z54 hm (houtB u hu),nC0,zero_pow (by omega)]).symm
 let α:V:=((q - 2:ℕ):V)/((q - 1:ℕ):V)
 have hαp:0<α:=div_pos (by exact_mod_cast (by omega : 0 < q - 2)) (by exact_mod_cast (by omega : 0 < q - 1))
 have hα1:α<1:=by dsimp [α];rw [div_lt_one (by exact_mod_cast (by omega : 0 < q - 1))];exact_mod_cast (by omega : q - 2 < q - 1)
 have hpt:∀ θ∈Set.uIcc (0:V) 1,(∑ r∈I_r,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))<=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(G θ)^α:=fun θ hθ=>by
  rw [Set.uIcc_of_le zero_le_one] at hθ
  have hfac:(∑ r∈I_r,∑ s∈I_s,(z122 m ((s:V)+θ):V)^j*(z122 m (((s - r:ℤ):V)+θ):V)^(q - j))<=(∑ s∈I_s,(z122 m ((s:V)+θ):V)^j)*(∑ k∈I_s,(z122 m ((k:V)+θ):V)^(q - j)):=by
   rw [sum_comm,sum_mul]; refine sls fun s _=>by
    rw [← sm]; refine mll ?_ (pNn (cn _) _)
    rw [← sum_image (f:=fun k:ℤ=>(z122 m ((k:V)+θ):V)^(q - j)) (g:=fun r=>s - r) fun r₁ _ r₂ _ h=>by dsimp at h;omega]
    refine (sln subset_union_left fun _ _ _=>pNn (cn _) _).trans_eq (sum_subset subset_union_right fun k _ hk=>?_).symm
    simp only [I_s,mI,not_and_or,not_le] at hk
    have hout:(k:V)+θ < -1\/log (m:V)<=(k:V)+θ:=hk.elim
     (fun h=>Or.inl (by linarith [show (k:V)<=-(B:V) - 1 by exact_mod_cast (by omega : k <= -(B:ℤ) - 1),hθ.2]))
     (fun h=>Or.inr (by linarith [show (B:V)+1<=(k:V) by exact_mod_cast (by omega : (B:ℤ)+1 <= k),hθ.1]))
    rw [z54 hm hout,nC0,zero_pow (by omega)]
  have hH1:=z61 I_s (a:=fun s=>(z122 m ((s:V)+θ):V)) (fun _ _=>cn _) hq hj1 (by omega)
  have hH2:=z61 I_s (a:=fun s=>(z122 m ((s:V)+θ):V)) (fun _ _=>cn _) hq hqj (by omega)
  rw [z34 hm hB θ hθ.1 hθ.2] at hH1 hH2
  have htp:(0:V)<(m.divisors.card:V):=ncp.mpr (card_pos.mpr ⟨1,nom.mpr (by omega)⟩)
  have hGnn:0<=G θ:=sN fun _ _=>pNn (cn _) _
  refine (hfac.trans (mLm hH1 hH2 (sN fun _ _=>pNn (cn _) _) (mn (rn (cn _) _) (rn hGnn _)))).trans_eq ?_
  rw [mul_mul_mul_comm,← rpa htp,show (((q - j:ℕ):V)/((q - 1:ℕ):V))+(((q - (q - j):ℕ):V)/((q - 1:ℕ):V))=(q:V)/((q - 1:ℕ):V) by rw [← add_div];congr 1;exact_mod_cast (by omega : (q - j)+(q - (q - j)) = q)]
  congr 1
  change (G θ)^(((j - 1:ℕ):V)/((q - 1:ℕ):V))*(G θ)^(((q - j - 1:ℕ):V)/((q - 1:ℕ):V))=(G θ)^α
  rcases eq_or_lt_of_le hGnn with hG0|hGp
  · rw [← hG0,zero_rpow hαp.ne']
    by_cases hj1':j=1
    · subst hj1'
      have hne2:((q - 1 - 1:ℕ):V)/((q - 1:ℕ):V) ≠ 0:=div_ne_zero (by exact_mod_cast (by omega : q - 1 - 1 ≠ 0)) (by exact_mod_cast (by omega : q - 1 ≠ 0))
      rw [zero_rpow hne2,mul_zero]
    · rw [zero_rpow (div_ne_zero (by exact_mod_cast (by omega : j - 1 ≠ 0)) (by exact_mod_cast (by omega : q - 1 ≠ 0))),zero_mul]
  · rw [← rpa hGp]; congr 1; dsimp [α]; rw [← add_div]; congr 1; exact_mod_cast (by omega : (j - 1)+(q - j - 1) = q - 2)
 have hGai:IntervalIntegrable (fun θ=>(G θ)^α) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_const (C:=((I_s.card:V)*(m.divisors.card:V)^q)^α) (hs:=by simp [Real.volume_Ioc])).mono'
   ((Finset.measurable_sum I_s fun s _=>((z59 m).comp (measurable_const.add measurable_id)).pow_const q).pow_const α).aestronglyMeasurable
   (eOf fun θ=>by
    have hGnn:0<=G θ:=sN fun _ _=>pNn (cn _) _
    rw [Real.norm_of_nonneg (rn hGnn _)]
    exact rle hGnn ((sls fun _ _=>pL (cn _) (show (z122 m _:V)<=(m.divisors.card:V) by exact_mod_cast z27 m _) q).trans_eq (by simp)) hαp.le)
 have hjens:(∫ θ in (0:V)..1,(G θ)^α)<=(z124 q m)^α:=by
  rcases eq_or_lt_of_le (z93 q m) with hM0|hMp
  · have hGae:∀ᵐ θ ∂volume.restrict (Set.Ioc (0:V) 1),G θ=0:=(integral_eq_zero_iff_of_nonneg_ae (eOf fun _=>sN fun _ _=>pNn (cn _) _) ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hGint)).mp (by rw [← intervalIntegral.integral_of_le zero_le_one,hGeq,← hM0])
    rw [← hM0,zero_rpow hαp.ne',intervalIntegral.integral_of_le zero_le_one,
     integral_congr_ae (by filter_upwards [hGae] with θ hθ;rw [hθ,zero_rpow hαp.ne']),integral_zero]
  · let M:=z124 q m
    have hy:∀ θ:V,(G θ)^α<=M^α*(α*(G θ/M)+(1 - α)):=fun θ=>by
     have hGnn:0<=G θ:=sN fun _ _=>pNn (cn _) _
     have hpq:(1/α).HolderConjugate (1/(1 - α)):=holderConjugate_iff.mpr ⟨(one_lt_div hαp).mpr hα1,by rw [inv_div,inv_div,div_one,div_one];ring⟩
     have h2:=Real.young_inequality_of_nonneg (rn (dn hGnn hMp.le) α) zero_le_one hpq
     rw [mul_one,← rmul (dn hGnn hMp.le),mul_one_div_cancel hαp.ne',rp1,Real.one_rpow,div_div_eq_mul_div,div_one,div_div_eq_mul_div,div_one] at h2
     have hmul:=mll (by linarith:(G θ/M)^α<=α*(G θ/M)+(1 - α)) (rn hMp.le α)
     rwa [div_rpow hGnn hMp.le,mul_div_cancel₀ _ (rp hMp α).ne'] at hmul
    refine (intervalIntegral.integral_mono_on zero_le_one hGai ((((hGint.div_const M).const_mul α).add intervalIntegrable_const).const_mul _) fun θ _=>hy θ).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((hGint.div_const M).const_mul α) intervalIntegrable_const,
     intervalIntegral.integral_const_mul,intervalIntegral.integral_div,intervalIntegral.integral_const,smul_eq_mul,hGeq,div_self hMp.ne']
    ring
 have hIr:(∑ r∈I_r,F r)<=(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^α:=by
  rw [hsumIr]
  exact ((intervalIntegral.integral_mono_on zero_le_one (hsum_ii I_r _ fun r _=>hsum_ii I_s _ fun s _=>hti r s) (hGai.const_mul _) fun θ hθ=>hpt θ (by rwa [Set.uIcc_of_le zero_le_one])).trans_eq (intervalIntegral.integral_const_mul _ _)).trans (mll hjens (rn (cn _) _))
 have hlog4:0<log 4:=lpos (by norm_num)
 exact ((hsum_step.trans (mll hsumF (by positivity))).trans (mll (mll hIr zero_le_two) (by positivity))).trans_eq (by ring)
lemma z99 {q m:ℕ} (hq:3<=q) (hm:1<=m) (N:ℕ) :
    (∑ p∈(Icc 1 N).filter Nat.Prime,z127 q m p*(log (p:V)/(p:V))) <=
    (2*exp 1*log 4)*(3:V)^q*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=by
 classical
 unfold z127; simp_rw [sum_mul]; rw [sum_comm]
 have hbin:(∑ j∈Ico 1 q,(Nat.choose q j:V)*(2:V)^(q - j))<=(3:V)^q:=by
  rw [show (3:V)^q=∑ j∈range (q+1),(1:V)^j*(2:V)^(q - j)*(Nat.choose q j:V) by rw [← add_pow];norm_num]
  exact (sc rfl fun _ _=>by ring).trans_le (sln (fun j hj=>mR.mpr (by have:=mem_Ico.mp hj;omega)) fun _ _ _=>by positivity)
 have h1:(∑ j∈Ico 1 q,∑ p∈(Icc 1 N).filter Nat.Prime,(Nat.choose q j:V)*(∫ u:V,(z122 m u:V)^j*(z122 m (u - log (p:V)):V)^(q - j))*(log (p:V)/(p:V))) <=
     (2*exp 1*log 4)*(∑ j∈Ico 1 q,(Nat.choose q j:V)*(2:V)^(q - j))*(m.divisors.card:V)^((q:V)/((q - 1:ℕ):V))*(z124 q m)^(((q - 2:ℕ):V)/((q - 1:ℕ):V)):=
  ((sc rfl fun j _=>by rw [sm];exact sc rfl fun _ _=>by ring).trans_le
   (sls fun j hj=>mll (z67 hq hm (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 N) (cn _))).trans_eq
   (by rw [sm,sum_mul,sum_mul];exact sc rfl fun _ _=>by ring)
 have hlog4:0<log 4:=lpos (by norm_num)
 exact h1.trans (mlr (mlr (mll hbin (by positivity)) (rn (cn _) _)) (rn (z93 q m) _))
end
section
open scoped BigOperators Classical
open Finset Real
lemma z1 (k:ℕ):((k+1:ℕ):V)^2<=9*(3/2:V)^k:=by
 induction k with
 | zero=>norm_num
 | succ m ih =>
  by_cases hm:m < 4
  . interval_cases m <;> norm_num
  .
   have hm4:(4:V)<=(m:V):=by exact_mod_cast (by omega:4<=m)
   have hstep:(((m+1+1:ℕ):V)^2)<=(3/2:V)*(((m+1:ℕ):V)^2):=by
    push_cast;nlinarith
   calc
    (((m+1+1:ℕ):V)^2)
     <= (3/2:V)*(((m+1:ℕ):V)^2):=hstep
    _<=(3/2:V)*(9*(3/2:V)^m):=mll ih (by norm_num)
    _=9*(3/2:V)^(m+1):=by rw [pow_succ];ring
lemma z25:(2:V)^((1:V)/20) < (2:V)^((3:V)/2) - 29/20:=by
 have h1:(2:V)^((1:V)/20) < (104:V)/100:=by
  have hpow:(2:V) < ((104:V)/100)^20:=by norm_num
  have hr:=Real.rpow_lt_rpow (by norm_num) hpow (show (0:V) < 1/20 by norm_num)
  rw [<-rnc,<-rmul (by norm_num)] at hr
  norm_num at hr
  linarith
 have h2:(282:V)/100 < (2:V)^((3:V)/2):=by
  have hsq:((282:V)/100)^2 < 8:=by norm_num
  have h8:(8:V)=((2:V)^((3:V)/2))^2:=by
   rw [<-rnc,<-rmul (by norm_num)]
   norm_num
  rw [h8] at hsq
  nlinarith [rp (by norm_num:(0:V) < 2) ((3:V)/2)]
 linarith
lemma z11 {ρ:ℕ->ℕ} {C_pow:ℕ} (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b)
    (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) (N:ℕ) :
    (∑ s∈(Icc 1 N).filter (fun s=>∀ p:ℕ,p.Prime->p ∣ s->p^2 ∣ s),((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V))<=exp (144*(C_pow:V)):=by
 let Pset:=(Icc 1 N).filter Nat.Prime
 let Kset:ℕ->Finset ℕ:=fun _=>insert 0 ((range (N+1)).filter (2<=·))
 have hpg:(∑ s∈(Icc 1 N).filter (fun s=>∀ p:ℕ,p.Prime->p ∣ s->p^2 ∣ s),((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V))<=∏ p∈Pset,∑ k∈Kset p,(((p^k).divisors.card:V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V):=
  z46 (by simp [hρ1]) (fun a b hc=>by
    rw [Nat.Coprime.divisors_mul hc,card_map,card_attach,card_product,hρ_mult a b hc,ncm,ncm,ncm,mul_rpow (cn _) (cn _),← mul_div_mul_comm];congr 1;ring)
   (fun _=>dn (mn (rn (cn _) _) (cn _)) (cn _)) Pset (fun p hp=>(mf.mp hp).2) Kset _ (fun s hs=>(mI.mp (mf.mp hs).1).1)
   (fun s hs p hp=>mf.mpr ⟨mI.mpr ⟨(ppf hp).one_le,(nld (by have:=(mI.mp (mf.mp hs).1).1;omega) (dpf hp)).trans (mI.mp (mf.mp hs).1).2⟩,ppf hp⟩)
   fun s hs p hp=>by
    rw [mf,mI] at hs; have hpr:=(mf.mp hp).2; dsimp [Kset]
    by_cases hdv:p ∣ s
    · apply miO; have h1:=nld (by omega) (Nat.ordProj_dvd s p); have h2:=(nL2 (n:=s.factorization p)).le.trans (npl hpr.two_le _)
      exact mf.mpr ⟨mR.mpr (by omega),(hpr.pow_dvd_iff_le_factorization (by omega)).mp (hs.2 p hpr hdv)⟩
    · rw [fEz hdv]; exact miS _ _
 have hfac:∀ p∈Pset,(∑ k∈Kset p,(((p^k).divisors.card:V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V))<=exp (144*(C_pow:V)/(p:V)^2):=fun p hp=>by
  have hpr:=(mf.mp hp).2; have hpp:(0:V)<(p:V):=by exact_mod_cast hpr.pos
  dsimp [Kset]; rw [sum_insert (by simp),show (((p^0).divisors.card:V)^((3:V)/2))*(ρ (p^0):V)/((p^0:ℕ):V)=1 by simp [hρ1]]
  refine lTr (aLa le_rfl ?_) (show 1+144*(C_pow:V)/(p:V)^2<=exp _ by linarith [a1e (144*(C_pow:V)/(p:V)^2)])
  have htm:∀ k∈(range (N+1)).filter (2<=·),(((p^k).divisors.card:V)^((3:V)/2))*(ρ (p^k):V)/((p^k:ℕ):V)<=(36*(C_pow:V)/(p:V)^2)*((3/4:V)^k):=fun k hk=>by
   have hk2:2<=k:=(mf.mp hk).2; rw [Nat.divisors_prime_pow hpr,card_map,card_range]
   have h1:(((k+1:ℕ):V)^((3:V)/2))<=9*(3/2:V)^k:=
    (show (((k+1:ℕ):V)^((3:V)/2))<=((k+1:ℕ):V)^2 by rw [← rnc ((k+1:ℕ):V) 2];exact rlex (by exact_mod_cast (by omega : 1 <= k + 1)) (by norm_num)).trans (z1 k)
   have hden:(p:V)^2*(2:V)^(k - 2)<=((p^k:ℕ):V):=by
    conv_rhs=>rw [nCp,show k=2+(k - 2) by omega,pow_add]
    exact mll (pL (by norm_num) (by exact_mod_cast hpr.two_le) _) (sq_nonneg _)
   have hfr:(3/2:V)^k/(2:V)^(k - 2)=4*(3/4:V)^k:=by
    rw [show (3/4:V)^k=(3/2:V)^k/(2:V)^k by rw [← div_pow];norm_num,show (2:V)^k=4*(2:V)^(k - 2) by (conv_lhs=>rw [show k=2+(k - 2) by omega,pow_add]);norm_num]
    field_simp [pow_ne_zero (k - 2) (by norm_num:(2:V) ≠ 0)]
   exact (div_le_div₀ (by positivity) (mLm h1 (show (ρ (p^k):V)<=(C_pow:V) by exact_mod_cast hρ_pp p k hpr) (cn _) (by positivity)) (by positivity) hden).trans_eq
    (by rw [show 9*(3/2:V)^k*(C_pow:V)/((p:V)^2*(2:V)^(k - 2))=(9*(C_pow:V)/(p:V)^2)*((3/2:V)^k/(2:V)^(k - 2)) by ring,hfr];ring)
  have hgs:(∑ k∈range (N+1),(3/4:V)^k)<=4:=by rw [geom_sum_eq (by norm_num:(3/4:V) ≠ 1),div_le_iff_of_neg (by norm_num)];linarith [show (0:V)<=(3/4:V)^(N+1) by positivity]
  exact (((sls htm).trans (sln (fsF _ _) fun _ _ _=>by positivity)).trans_eq (sm _ _ _).symm).trans ((mll hgs (by positivity)).trans_eq (by ring))
 refine (hpg.trans (pLp (fun _ _=>sN fun _ _=>by positivity) hfac)).trans <| (Real.exp_sum _ _).symm.trans_le (eLe.mpr ?_)
 exact (((sln (t:=Icc 2 N) (fun p hp=>mI.mpr ⟨(mf.mp hp).2.two_le,(mI.mp (mf.mp hp).1).2⟩) fun _ _ _=>by positivity).trans_eq
  (by rw [sm];exact sc rfl fun _ _=>by ring)).trans (mll (z106 N) (by positivity))).trans_eq (mul_one _)
set_option maxHeartbeats 600000 in
theorem z90 {ρ:ℕ->ℕ} {g C_pow:ℕ} (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b)
    (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow)
    (h211:∃ C3:V,0 < C3/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∑ p∈(Icc 1 N).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)^σ)<=1/(σ - 1)+C3)
    (h212:∃ C4:V,0 < C4/\∀ (N:ℕ) (σ:V),1 < σ->σ<=2->(∏ p∈(Icc 1 N).filter Nat.Prime,(1+(2:V)^((3:V)/2)*(ρ p:V)/(p:V)^σ))<=C4*(σ - 1)^(-((2:V)^((3:V)/2)))) :
    ∃ C:V,0 < C/\∀ x:V,exp 1<=x->(∑ n∈Icc 1 ⌊x⌋₊,((z126 n:V)^((3:V)/2))*(ρ n:V)/(n:V))<=C*(log x)^((2:V)^((3:V)/2) - 29/20):=by
 obtain ⟨C3,hC3p,hC3⟩:=h211; obtain ⟨C4,hC4p,hC4⟩:=h212
 let M30:=z124 30; let E30:=z127 30
 let C_HT:V:=(2*exp 1*log 4)*(3:V)^(30:ℕ)
 have hCHT_pos:0<C_HT:=by dsimp [C_HT];have:0<log 4:=lpos (by norm_num);positivity
 have hCHT:∀ (m N:ℕ),1<=m->(∑ p∈((Icc 1 N).filter Nat.Prime).filter (fun p=>¬ p ∣ m),(log (p:V)/(p:V))*E30 m p)<=C_HT*(m.divisors.card:V)^((30:V)/29)*(M30 m)^((28:V)/29):=fun m N hm=>
  ((sc rfl fun _ _=>mCm _ _).trans_le (sln (fsF _ _) fun p hp _=>mn (z100 30 m p) (dn (lnn (by exact_mod_cast (mf.mp hp).2.one_le)) (cn _)))).trans
   ((z99 (q:=30) (by omega) hm N).trans_eq (by dsimp [C_HT,M30]))
 let a:V:=(2:V)^((1:V)/20); have ha_pos:0<a:=by dsimp [a];positivity
 let α:V:=19/20+(2:V)^((3:V)/2)/29; let γ:V:=(2:V)^((3:V)/2) - 29/20
 have hγ_eq:((30 - 1:ℕ):V)*(α - 1)=γ:=by dsimp [α,γ];norm_num;ring
 have hγ_gt:a<((30 - 1:ℕ):V)*(α - 1):=hγ_eq.symm ▸ z25
 let B:V:=a*C3; have hBp:0<B:=mul_pos ha_pos hC3p
 let C_init:V:=max 1 (exp B*C4); have hCi1:1<=C_init:=lml _ _
 let c_ode:V:=((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*C4^((1:V)/29)
 let C_ode:V:=exp B*c_ode
 let K_dir:V:=(C_init^((1:V)/((30 - 1:ℕ):V))+C_ode/(((30 - 1:ℕ):V)*(α - 1) - a))^(30 - 1)
 have hKdp:0<K_dir:=pow_pos (add_pos_of_pos_of_nonneg (rp (by linarith) _) (dn (by dsimp [C_ode,c_ode];positivity) (sPs.mpr hγ_gt).le)) _
 have hρ_sqf:∀ m:ℕ,Squarefree m->(ρ m:V)=∏ p∈m.primeFactors,(ρ p:V):=fun m hsq=>by
  conv_lhs=>rw [← npf hsq]
  exact mult_prod_primes (g:=fun n=>(ρ n:V)) (by simp [hρ1]) (fun a b hc=>by rw [hρ_mult a b hc,ncm]) fun _ hp=>ppf hp
 have htau_le:∀ (N:ℕ) (σ:V),1<σ->σ<=2->(∑ m∈(Icc 1 N).filter Squarefree,((m.divisors.card:V)^((3:V)/2))*(ρ m:V)/(m:V)^σ)<=C4*(σ - 1)^(-((2:V)^((3:V)/2))):=fun N σ hσ1 hσ2=>by
  refine (sc rfl fun m hm=>?_).trans_le ((z7 N fun p=>by positivity).trans (hC4 N σ hσ1 hσ2))
  have hsq:=(mf.mp hm).2
  rw [z41 hsq,hρ_sqf m hsq,nCp,Nat.cast_ofNat,← rnc (2:V) m.primeFactors.card,← rmul (by norm_num),mCm (m.primeFactors.card:V),rmul (by norm_num),rnc,← pCt,prod_div_distrib,prod_mul_distrib]
  congr 1; (conv_lhs=>rw [← npf hsq]); rw [Nat.cast_prod,finsetProd_rpow _ _ (fun _ _=>cn _)]
 have hDir:∀ (N:ℕ),1<=N->∀ σ∈Set.Ioc (1:V) 2,(∑ m∈(Icc 1 N).filter Squarefree,(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ)<=K_dir*(σ - 1)^(-γ):=fun N hN=>by
  let S:=(Icc 1 N).filter Squarefree; let Pset:=(Icc 1 N).filter Nat.Prime
  let L:V->V:=fun σ=>∑ m∈S,(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ
  let L':V->V:=fun σ=>-(∑ m∈S,(M30 m)^((1:V)/20)*(ρ m:V)*log (m:V)/(m:V)^σ)
  let Lt:V->V:=fun σ=>exp (B*(σ - 1))*L σ
  let Lt':V->V:=fun σ=>B*exp (B*(σ - 1))*L σ+exp (B*(σ - 1))*L' σ
  have hL1:∀ σ∈Set.Ioc (1:V) 2,1<=L σ:=fun σ _=>
   (show (M30 1)^((1:V)/20)*(ρ 1:V)/((1:ℕ):V)^σ=1 by simp [M30,z110,hρ1]).symm.trans_le
    (single_le_sum (f:=fun m=>(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ) (fun _ _=>dn (mn (rn (z93 30 _) _) (cn _)) (rn (cn _) _)) (mf.mpr ⟨mI.mpr ⟨le_rfl,hN⟩,squarefree_one⟩))
  have hLt1:∀ σ∈Set.Ioc (1:V) 2,1<=Lt σ:=fun σ hσ=>by dsimp [Lt];nlinarith [one_le_exp (mn hBp.le (sPs.mpr hσ.1).le),hL1 σ hσ]
  have hLt2:Lt 2<=C_init:=by
   have hL2:L 2<=C4:=
    (sls fun m hm=>ddr (mlr ((rle (z93 30 m) (z68 (mI.mp (mf.mp hm).1).1 (by omega)) (by positivity)).trans_eq (by rw [← rnc,← rmul (cn _)];norm_num)) (cn _)) (rn (cn _) _)).trans
     ((htau_le N 2 (by norm_num) le_rfl).trans_eq (by norm_num))
   dsimp [Lt]; rw [show (2:V) - 1=1 by norm_num,mul_one]; exact (mll hL2 (exp_pos B).le).trans (lmr _ _)
  have hLd:∀ σ∈Set.Ioc (1:V) 2,HasDerivAt L (L' σ) σ:=fun σ _=>by
   dsimp [L,L']; rw [← sum_neg_distrib]; refine HasDerivAt.fun_sum fun m hm=>?_
   have hmp:(0:V)<(m:V):=by exact_mod_cast (by have:=(mI.mp (mf.mp hm).1).1;omega : 0 < m)
   rw [show (fun t:V=>(M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^t)=fun t=>((M30 m)^((1:V)/20)*(ρ m:V))*exp ((-t)*log (m:V)) by ext t;rw [div_eq_mul_inv,← rpow_neg hmp.le,rpd hmp,mCm (log (m:V))]]
   refine (((by simpa using (hasDerivAt_neg σ).mul_const (log (m:V)):HasDerivAt (fun t:V=>(-t)*log (m:V)) (-log (m:V)) σ).exp).const_mul _).congr_deriv ?_
   rw [mCm (-σ),← rpd hmp,rpow_neg hmp.le]; ring
  have hLtd:∀ σ∈Set.Ioc (1:V) 2,HasDerivAt Lt (Lt' σ) σ:=fun σ hσ=>
   (show HasDerivAt (fun t:V=>exp (B*(t - 1))) (B*exp (B*(σ - 1))) σ by simpa [mCm] using (((hasDerivAt_id σ).sub_const 1).const_mul B).exp).mul (hLd σ hσ)
  have hLti:∀ σ∈Set.Ioc (1:V) 2,-Lt' σ<=(a/(σ - 1))*Lt σ+C_ode*(σ - 1)^(-α)*(Lt σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)):=fun σ hσ=>by
   have hσ1:0<σ - 1:=sPs.mpr hσ.1; have hσ2:σ - 1<=1:=by linarith [hσ.2]
   let w:ℕ->V:=fun p=>(ρ p:V)*log (p:V)/(p:V)^σ
   have hwnn:∀ p∈Pset,0<=w p:=fun p hp=>dn (mn (cn _) (lnn (by exact_mod_cast (mf.mp hp).2.one_le))) (rn (cn _) _)
   have hnegL':-L' σ<=∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),w p*(M30 (p*k))^((1:V)/20):=by
    dsimp [L']; rw [neg_neg]
    have hexp:∀ m∈S,(M30 m)^((1:V)/20)*(ρ m:V)*log (m:V)/(m:V)^σ=∑ p∈Pset,if p ∣ m then (M30 m)^((1:V)/20)*(ρ m:V)*log (p:V)/(m:V)^σ else 0:=fun m hm=>by
     have hm1:=(mI.mp (mf.mp hm).1).1; have hmN:=(mI.mp (mf.mp hm).1).2
     have hlm:log (m:V)=∑ p∈m.primeFactors,log (p:V):=by
      conv_lhs=>rw [← npf (mf.mp hm).2]
      rw [Nat.cast_prod,log_prod fun _ hp=>Nat.cast_ne_zero.mpr (ppf hp).ne_zero]
     rw [hlm,sm,Finset.sum_div,← sFt]; refine sc ?_ fun _ _=>rfl
     ext p; simp only [Pset,mf,mI,nmp]
     exact ⟨fun ⟨hp,hd,_⟩=>⟨⟨⟨hp.one_le,(nld (by omega) hd).trans hmN⟩,hp⟩,hd⟩,fun ⟨⟨_,hp⟩,hd⟩=>⟨hp,hd,by omega⟩⟩
    rw [sc rfl hexp,sum_comm]
    refine (sls fun p hp=>?_).trans_eq (by rw [sum_comm];exact sc rfl fun _ _=>by rw [← sFt,← sm])
    have hpr:=(mf.mp hp).2; rw [← sFt,← sFt]
    have hinj:Set.InjOn (·/p) ((S.filter (p∣·)):Set ℕ):=fun m₁ h₁ m₂ h₂ h=>by rw [← nmdC (mf.mp h₁).2,← nmdC (mf.mp h₂).2];exact congrArg (p*·) h
    have hsub:(S.filter (p∣·)).image (·/p) ⊆ S.filter (fun k=>¬ p ∣ k):=fun k hk=>by
     obtain ⟨m,hm,rfl⟩:=mem_image.mp hk; simp only [S,mf,mI] at hm ⊢
     exact ⟨⟨⟨Nat.div_pos (nld (by omega) hm.2) hpr.pos,(Nat.div_le_self m p).trans hm.1.1.2⟩,hm.1.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hm.2)⟩,
      fun hd=>hpr.ne_one (Nat.isUnit_iff.mp (hm.1.2 p (by rw [← nmdC hm.2];exact nMd p hd)))⟩
    have ht:∀ m∈S.filter (p∣·),(M30 m)^((1:V)/20)*(ρ m:V)*log (p:V)/(m:V)^σ=((ρ (m/p):V)/((m/p:ℕ):V)^σ)*(w p*(M30 (p*(m/p)))^((1:V)/20)):=fun m hm=>by
     simp only [S,mf,mI] at hm; have heq:=nmdC hm.2
     have hcop:=hpr.coprime_iff_not_dvd.mpr fun hd=>hpr.ne_one (Nat.isUnit_iff.mp (hm.1.2 p (by rw [← heq];exact nMd p hd)))
     have hρe:ρ m=ρ p*ρ (m/p):=by conv_lhs=>rw [← heq];exact hρ_mult p (m/p) hcop
     have hpe:(m:V)^σ=(p:V)^σ*((m/p:ℕ):V)^σ:=by conv_lhs=>rw [← heq];rw [ncm,mul_rpow (cn _) (cn _)]
     rw [congrArg M30 heq.symm,hρe,hpe]; dsimp [w]; push_cast; ring
    exact ((sc rfl ht).trans (sum_image (f:=fun k=>((ρ k:V)/(k:V)^σ)*(w p*(M30 (p*k))^((1:V)/20))) hinj).symm).trans_le
     (sln hsub fun _ _ _=>mn (by positivity) (mn (hwnn p hp) (rn (z93 30 _) _)))
   have hPsum:∀ k,∑ p∈Pset.filter (fun p=>¬ p ∣ k),w p<=1/(σ - 1)+C3:=fun k=>(sln (fsF _ _) fun p hp _=>hwnn p hp).trans (hC3 N σ hσ.1 hσ.2)
   have hsplit:(∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),w p*(M30 (p*k))^((1:V)/20))<=(a/(σ - 1)+B)*L σ+∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*w p:=by
    have hin:∀ k∈S,(∑ p∈Pset.filter (fun p=>¬ p ∣ k),w p*(M30 (p*k))^((1:V)/20))<=(a/(σ - 1)+B)*(M30 k)^((1:V)/20)+∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*w p:=fun k hk=>by
     have h1:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),w p*(M30 (p*k))^((1:V)/20))<=∑ p∈Pset.filter (fun p=>¬ p ∣ k),(w p*(a*(M30 k)^((1:V)/20))+(E30 k p)^((1:V)/20)*w p):=sls fun p hp=>by
      have hMp:(M30 (p*k))^((1:V)/20)<=a*(M30 k)^((1:V)/20)+(E30 k p)^((1:V)/20):=by
       dsimp [M30,E30]; rw [z77 (by omega) (mI.mp (mf.mp hk).1).1 (mf.mp (mf.mp hp).1).2 (mf.mp hp).2]
       have hr:=z88 (r:=(1:V)/20) (mn zero_le_two (z93 30 k)) (z100 30 k p) (by norm_num) (by norm_num)
       rwa [mul_rpow zero_le_two (z93 30 k)] at hr
      nlinarith [mll hMp (hwnn p (mf.mp hp).1)]
     rw [sA,← sum_mul] at h1
     have h2:=mlr (hPsum k) (mn ha_pos.le (rn (z93 30 k) ((1:V)/20)))
     have h3:(1/(σ - 1)+C3)*(a*(M30 k)^((1:V)/20))=(a/(σ - 1)+B)*(M30 k)^((1:V)/20):=by dsimp [B];ring
     linarith
    refine (sls fun k hk=>mll (hin k hk) (by positivity)).trans_eq ?_
    simp_rw [mul_add,sA]; congr 1; dsimp [L]; rw [sm]; exact sc rfl fun _ _=>by ring
   have hT2:(∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*w p)<=c_ode*(σ - 1)^(-α)*(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)):=by
    have hIH:∀ k∈S,(∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*w p)<=(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20))*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29)):=fun k hk=>by
     have hH:=z75 (Pset.filter (fun p=>¬ p ∣ k)) (fun p _=>z100 30 k p) (fun p hp=>hwnn p (mf.mp hp).1) (show (0:V)<1/20 by norm_num) (show (1:V)/20<1 by norm_num)
     have hsw:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),w p)<=(1+C3)/(σ - 1):=by rw [add_div];linarith [hPsum k,le_div_self hC3p.le hσ1 hσ2]
     have hsE1:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),E30 k p*w p)<=(g:V)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),(log (p:V)/(p:V))*E30 k p:=
      (sls fun p hp=>by
        have hpr:=(mf.mp (mf.mp hp).1).2; have hp1:(1:V)<=(p:V):=by exact_mod_cast hpr.one_le
        have hdv:w p<=(g:V)*(log (p:V)/(p:V)):=by
         dsimp [w]; rw [← mul_div_assoc]
         exact div_le_div₀ (by positivity) (mlr (by exact_mod_cast hρ_prime p hpr) (lnn hp1)) (by exact_mod_cast hpr.pos) ((rp1 (p:V)).symm.trans_le (rlex hp1 hσ.1.le))
        linarith [mll hdv (z100 30 k p)]).trans_eq (sm _ _ _).symm
     have hsE:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),E30 k p*w p)<=((g:V)*C_HT)*(k.divisors.card:V)^((30:V)/29)*(M30 k)^((28:V)/29):=
      (hsE1.trans (mll (hCHT k N (mI.mp (mf.mp hk).1).1) (cn _))).trans_eq (by ring)
     have hp1:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),E30 k p*w p)^((1:V)/20)<=((g:V)*C_HT)^((1:V)/20)*(k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29):=by
      refine (rle (sN fun p hp=>mn (z100 30 k p) (hwnn p (mf.mp hp).1)) hsE (by norm_num)).trans_eq ?_
      rw [mul_rpow (by positivity) (rn (z93 30 k) _),mul_rpow (by positivity) (rn (cn _) _),← rmul (cn _),← rmul (z93 30 k),← rmul (z93 30 k)]
      congr 1
      · congr 1; congr 1; norm_num
      · congr 1; ring
     have hp2:(∑ p∈Pset.filter (fun p=>¬ p ∣ k),w p)^(1 - (1:V)/20)<=(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20):=
      (rle (sN fun p hp=>hwnn p (mf.mp hp).1) hsw (by norm_num)).trans_eq
       (by rw [show (1:V) - 1/20=19/20 by norm_num,div_rpow (by positivity) hσ1.le,div_eq_mul_inv,← rpow_neg hσ1.le];congr 2;ring)
     exact (hH.trans (mLm hp1 hp2 (rn (sN fun p hp=>hwnn p (mf.mp hp).1) _) (mn (mn (rn (mn (cn _) hCHT_pos.le) _) (rn (cn _) _)) (rn (rn (z93 30 k) _) _)))).trans_eq (by ring)
    have hout:(∑ k∈S,((ρ k:V)/(k:V)^σ)*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29)))<=(L σ)^((28:V)/29)*(∑ k∈S,((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ)^((1:V)/29):=by
     let ak:ℕ->V:=fun k=>(M30 k)^((1:V)/20)/(k.divisors.card:V)^((3:V)/2)
     let wk:ℕ->V:=fun k=>((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ
     have hH:=z75 S (a:=ak) (w:=wk) (fun _ _=>dn (rn (z93 30 _) _) (rn (cn _) _)) (fun _ _=>by dsimp [wk];positivity) (show (0:V)<28/29 by norm_num) (show (28:V)/29<1 by norm_num)
     have hl:∀ k∈S,((ρ k:V)/(k:V)^σ)*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29))=(ak k)^((28:V)/29)*wk k:=fun k hk=>by
      have htp:(0:V)<(k.divisors.card:V):=ncp.mpr (card_pos.mpr ⟨1,nom.mpr (by have:=(mI.mp (mf.mp hk).1).1;omega)⟩)
      dsimp [ak,wk,M30]; rw [div_rpow (rn (z93 30 k) _) (rn (cn _) _),← rmul htp.le]
      have hsp:(k.divisors.card:V)^((3:V)/2)=(k.divisors.card:V)^((3:V)/2*((28:V)/29))*(k.divisors.card:V)^((3:V)/(2*29)):=by rw [← rpa htp];congr 1;ring
      rw [hsp]; field_simp [(rp htp _).ne']
     have hr:∀ k∈S,ak k*wk k=(M30 k)^((1:V)/20)*(ρ k:V)/(k:V)^σ:=fun k hk=>by
      have htp:(0:V)<(k.divisors.card:V):=ncp.mpr (card_pos.mpr ⟨1,nom.mpr (by have:=(mI.mp (mf.mp hk).1).1;omega)⟩)
      dsimp [ak,wk]; field_simp [(rp htp _).ne']
     rw [sc rfl hl]; exact hH.trans_eq (by rw [sc rfl hr,show (1:V) - 28/29=1/29 by norm_num])
    have htp:(∑ k∈S,((k.divisors.card:V)^((3:V)/2))*(ρ k:V)/(k:V)^σ)^((1:V)/29)<=C4^((1:V)/29)*(σ - 1)^(-((2:V)^((3:V)/2))/29):=
     (rle (sN fun _ _=>by positivity) (htau_le N σ hσ.1 hσ.2) (by norm_num)).trans_eq (by rw [mul_rpow hC4p.le (rn hσ1.le _),← rmul hσ1.le];congr 2;ring)
    have hA:(∑ k∈S,((ρ k:V)/(k:V)^σ)*∑ p∈Pset.filter (fun p=>¬ p ∣ k),(E30 k p)^((1:V)/20)*w p)<=(((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20))*∑ k∈S,((ρ k:V)/(k:V)^σ)*((k.divisors.card:V)^((3:V)/(2*29))*((M30 k)^((1:V)/20))^((28:V)/29)):=
     (sls fun k hk=>mll (hIH k hk) (by positivity)).trans_eq (by rw [sm];exact sc rfl fun _ _=>by ring)
    refine (hA.trans (mll (hout.trans (mll htp (rn (by linarith [hL1 σ hσ]) _))) (by positivity))).trans_eq ?_
    rw [show (((g:V)*C_HT)^((1:V)/20)*(1+C3)^((19:V)/20)*(σ - 1)^(-(19:V)/20))*((L σ)^((28:V)/29)*(C4^((1:V)/29)*(σ - 1)^(-((2:V)^((3:V)/2))/29)))=c_ode*((σ - 1)^(-(19:V)/20)*(σ - 1)^(-((2:V)^((3:V)/2))/29))*(L σ)^((28:V)/29) by dsimp [c_ode];ring,
     ← rpa hσ1,show -(19:V)/20+-((2:V)^((3:V)/2))/29=-α by dsimp [α];ring,show ((30 - 2:ℕ):V)/((30 - 1:ℕ):V)=(28:V)/29 by norm_num]
   have hm:=mll (by linarith [hnegL'.trans hsplit]:-L' σ - B*L σ<=(a/(σ - 1))*L σ+c_ode*(σ - 1)^(-α)*(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V))) (exp_pos (B*(σ - 1))).le
   rw [show exp (B*(σ - 1))*(-L' σ - B*L σ)=-Lt' σ by dsimp [Lt'];ring,mul_add,show exp (B*(σ - 1))*(a/(σ - 1)*L σ)=a/(σ - 1)*Lt σ by dsimp [Lt];ring] at hm
   refine hm.trans (aLa le_rfl ?_)
   have hLle:(L σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V))<=(Lt σ)^(((30 - 2:ℕ):V)/((30 - 1:ℕ):V)):=
    rle (by linarith [hL1 σ hσ]) (by dsimp [Lt];nlinarith [one_le_exp (mn hBp.le hσ1.le),hL1 σ hσ]) (by norm_num)
   have hc_nn:0<=c_ode*(σ - 1)^(-α):=mn (by dsimp [c_ode];positivity) (rn hσ1.le _)
   exact (mLm (eLe.mpr (by nlinarith)) (mll hLle hc_nn) (mn hc_nn (rn (by linarith [hL1 σ hσ]) _)) (exp_pos B).le).trans_eq (by dsimp [C_ode];ring)
  intro σ hσ
  have hode:=z53 (L:=Lt) (L':=Lt') (a:=a) (α:=α) (C_init:=C_init) (C4:=C_ode) (q:=30) (by norm_num) ha_pos hCi1 (by dsimp [C_ode,c_ode];positivity) hγ_gt hLt1 hLt2 hLtd hLti σ hσ
  exact (show L σ<=Lt σ by dsimp [Lt];nlinarith [one_le_exp (mn hBp.le (sPs.mpr hσ.1).le),hL1 σ hσ]).trans (by dsimp [K_dir];rw [← hγ_eq];exact hode)
 let C_sqf:V:=exp 1*(2:V)^((31:V)/20)*K_dir; let C_tot:V:=exp (144*(C_pow:V))*C_sqf
 refine ⟨C_tot,by dsimp [C_tot,C_sqf];positivity,fun x hx=>?_⟩
 have hxp:0<x:=lTl (exp_pos 1) hx
 have hlx1:1<=log x:=by rw [← log_exp 1];exact lll (exp_pos 1) hx
 have hlxp:0<log x:=lTl zero_lt_one hlx1
 have hfl1:1<=⌊x⌋₊:=(nlf hxp.le).mpr (by simpa using lTr (by linarith [a1e (1:V)]) hx)
 have hsqf:(∑ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,((z126 m:V)^((3:V)/2))*(ρ m:V)/(m:V))<=C_sqf*(log x)^γ:=by
  let σ:V:=1+1/log x
  have hσm:σ∈Set.Ioc (1:V) 2:=⟨by dsimp [σ];linarith [one_div_pos.mpr hlxp],by dsimp [σ];linarith [(div_le_one hlxp).mpr hlx1]⟩
  have ht:∀ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,((z126 m:V)^((3:V)/2))*(ρ m:V)/(m:V)<=(exp 1*(2:V)^((31:V)/20))*((M30 m)^((1:V)/20)*(ρ m:V)/(m:V)^σ):=fun m hm=>by
   rw [mf,mI] at hm; have hmp:(0:V)<(m:V):=by exact_mod_cast (by omega : 0 < m)
   have hΔ:(z126 m:V)^((3:V)/2)<=(2:V)^((31:V)/20)*(M30 m)^((1:V)/20):=by
    have h1:=rle (pNn (cn _) 30) (z23 hm.1.1 (by omega:1<=30)) (show (0:V)<=1/20 by norm_num)
    rw [← rnc (z126 m:V) 30,← rmul (cn _),mul_rpow (pNn zero_le_two 31) (z93 30 m),← rnc (2:V) 31,← rmul zero_le_two] at h1; norm_num at h1; exact h1
   have hmpow:(m:V)^σ<=exp 1*(m:V):=by
    dsimp [σ]; rw [rpa hmp,rp1,mCm]; refine mlr ?_ hmp.le
    rw [rpd hmp]; exact eLe.mpr (by rw [mul_one_div,div_le_one hlxp];exact lll hmp ((by exact_mod_cast hm.1.2:(m:V)<=(⌊x⌋₊:V)).trans (nfl hxp.le)))
   have hdv:(1:V)/(m:V)<=exp 1/(m:V)^σ:=by rw [div_le_div_iff₀ hmp (rp hmp _),one_mul];linarith
   exact ((by ring:((z126 m:V)^((3:V)/2))*(ρ m:V)/(m:V)=((z126 m:V)^((3:V)/2))*(ρ m:V)*(1/(m:V))) ▸
    mLm (mlr hΔ (cn _)) hdv (by positivity) (mn (mn (by positivity) (rn (z93 30 m) _)) (cn _))).trans_eq (by ring)
  exact (((sls ht).trans_eq (sm _ _ _).symm).trans (mll (hDir ⌊x⌋₊ hfl1 σ hσm) (by positivity))).trans_eq
   (by rw [show σ - 1=(log x)⁻¹ by dsimp [σ];ring,rpow_neg (inv_nonneg.mpr hlxp.le),Real.inv_rpow hlxp.le,inv_inv];dsimp [C_sqf];ring)
 let IsSqf:ℕ->Prop:=fun s=>∀ p:ℕ,p.Prime->p ∣ s->p^2 ∣ s
 let sqfP:ℕ->ℕ:=fun n=>∏ p∈n.primeFactors.filter (2<=n.factorization ·),p^(n.factorization p)
 let sfP:ℕ->ℕ:=fun n=>∏ p∈n.primeFactors.filter (fun p=>¬ 2<=n.factorization p),p^(n.factorization p)
 have hfact:∀ n∈Icc 1 ⌊x⌋₊,n=sfP n*sqfP n/\Nat.Coprime (sfP n) (sqfP n)/\sfP n∈(Icc 1 ⌊x⌋₊).filter Squarefree/\sqfP n∈(Icc 1 ⌊x⌋₊).filter IsSqf:=fun n hn=>by
  rw [mI] at hn
  have hmul:sfP n*sqfP n=n:=by dsimp [sfP,sqfP];rw [mCm,pFm];exact (npff (by omega)).symm
  have hcop:Nat.Coprime (sfP n) (sqfP n):=Nat.Coprime.prod_left fun p hp=>nCr fun q hq=>((ncpr (ppf (mf.mp hp).1) (ppf (mf.mp hq).1)).mpr fun h=>(mf.mp hp).2 (h ▸ (mf.mp hq).2)).pow _ _
  have hm1:1<=sfP n:=n1.mpr fun h=>by rw [h,zero_mul] at hmul;omega
  have hs1:1<=sqfP n:=n1.mpr fun h=>by rw [h,mul_zero] at hmul;omega
  have hmsq:Squarefree (sfP n):=by
   rw [show sfP n=∏ p∈n.primeFactors.filter (fun p=>¬ 2<=n.factorization p),p from prod_congr rfl fun p hp=>by
    have h1:=(ppf (mf.mp hp).1).dvd_iff_one_le_factorization (by omega) |>.mp (dpf (mf.mp hp).1)
    have h2:=(mf.mp hp).2; rw [show n.factorization p=1 by omega,pow_one]]
   exact (prod_primes_sqf_pf fun p hp=>ppf (mf.mp hp).1).1
  have hssqf:IsSqf (sqfP n):=fun p hp hd=>by
   obtain ⟨q,hq,hpd⟩:=hp.prime.exists_mem_finset_dvd hd
   have hqp:p=q:=(npd hp (ppf (mf.mp hq).1)).mp (hp.dvd_of_dvd_pow hpd)
   subst hqp; exact dTr (pow_dvd_pow p (mf.mp hq).2) (dPm (fun q=>q^n.factorization q) hq)
  exact ⟨hmul.symm,hcop,mf.mpr ⟨mI.mpr ⟨hm1,((Nat.le_mul_of_pos_right _ (by omega : 0 < sqfP n)).trans_eq hmul).trans hn.2⟩,hmsq⟩,
   mf.mpr ⟨mI.mpr ⟨hs1,((Nat.le_mul_of_pos_left _ (by omega : 0 < sfP n)).trans_eq hmul).trans hn.2⟩,hssqf⟩⟩
 let ψ:ℕ->ℕ×ℕ:=fun n=>(sqfP n,sfP n)
 have hprod:(∑ n∈Icc 1 ⌊x⌋₊,((z126 n:V)^((3:V)/2))*(ρ n:V)/(n:V))<=(∑ s∈(Icc 1 ⌊x⌋₊).filter IsSqf,((s.divisors.card:V)^((3:V)/2))*(ρ s:V)/(s:V))*(∑ m∈(Icc 1 ⌊x⌋₊).filter Squarefree,((z126 m:V)^((3:V)/2))*(ρ m:V)/(m:V)):=by
  rw [sum_mul_sum,← sum_product']
  have hle:(∑ n∈Icc 1 ⌊x⌋₊,((z126 n:V)^((3:V)/2))*(ρ n:V)/(n:V))<=∑ n∈Icc 1 ⌊x⌋₊,((((sqfP n).divisors.card:V)^((3:V)/2))*(ρ (sqfP n):V)/(sqfP n:V))*(((z126 (sfP n):V)^((3:V)/2))*(ρ (sfP n):V)/(sfP n:V)):=sls fun n hn=>by
   obtain ⟨hmul,hcop,hm,hs⟩:=hfact n hn
   have hΔ:(z126 n:V)^((3:V)/2)<=(z126 (sfP n):V)^((3:V)/2)*((sqfP n).divisors.card:V)^((3:V)/2):=by
    have hΔn:z126 n<=z126 (sfP n)*(sqfP n).divisors.card:=by (conv_lhs=>rw [hmul]); exact z103 (mI.mp (mf.mp hm).1).1 (mI.mp (mf.mp hs).1).1
    rw [← mul_rpow (cn _) (cn _),← ncm]; exact rle (cn _) (by exact_mod_cast hΔn) (by norm_num)
   have hρe:(ρ n:V)=(ρ (sfP n):V)*(ρ (sqfP n):V):=by conv_lhs=>rw [hmul];rw [hρ_mult _ _ hcop,ncm]
   rw [hρe,show (n:V)=(sfP n:V)*(sqfP n:V) by exact_mod_cast hmul]
   exact (ddr (mlr hΔ (mn (cn _) (cn _))) (mn (cn _) (cn _))).trans_eq (by rw [← mul_div_mul_comm,mCm (sqfP n:V)];congr 1;ring)
  have hinj:Set.InjOn ψ (Icc 1 ⌊x⌋₊:Set ℕ):=fun n₁ h₁ n₂ h₂ h=>by
   have ha:sqfP n₁=sqfP n₂:=congrArg Prod.fst h; have hb:sfP n₁=sfP n₂:=congrArg Prod.snd h
   rw [(hfact n₁ h₁).1,(hfact n₂ h₂).1,ha,hb]
  refine (hle.trans_eq (sum_image (f:=fun z:ℕ×ℕ=>(((z.1.divisors.card:V)^((3:V)/2))*(ρ z.1:V)/(z.1:V))*(((z126 z.2:V)^((3:V)/2))*(ρ z.2:V)/(z.2:V))) hinj).symm).trans ?_
  exact sln (image_subset_iff.mpr fun n hn=>mem_product.mpr ⟨(hfact n hn).2.2.2,(hfact n hn).2.2.1⟩) fun _ _ _=>mn (dn (mn (rn (cn _) _) (cn _)) (cn _)) (dn (mn (rn (cn _) _) (cn _)) (cn _))
 exact (hprod.trans (mLm (z11 hρ1 hρ_mult hρ_pp ⌊x⌋₊) hsqf (sN fun _ _=>by positivity) (exp_pos _).le)).trans_eq (by dsimp [C_tot];ring)
end
section
open scoped BigOperators Classical ArithmeticFunction.Moebius
open Finset Real
open _root_.Nat hiding log sqrt log_pos log_pow sqrt_pos sqrt_le_sqrt le_sqrt
open _root_.ArithmeticFunction hiding log
lemma card_divisors_prod_prime_pow (f : ℕ → ℕ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
  (∏ p ∈ T, p ^ f p).divisors.card = ∏ p ∈ T, (f p + 1) := by
 induction T using Finset.induction_on with
 | empty => simp
 | insert a T ha ih =>
  have hcop : Nat.Coprime (a ^ f a) (∏ b ∈ T, b ^ f b) := nCr fun b hb =>
   ((ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr (fun h => ha (h ▸ hb))).pow _ _
  rw [pIn ha, pIn ha, Nat.Coprime.divisors_mul hcop, card_map, card_attach, card_product,
   Nat.divisors_prime_pow (hT a (miS _ _)), card_map, card_range, ih fun b hb => hT b (miO hb)]
lemma z9 {m : ℕ} (hm : m ≠ 0) : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
 have h1 := npff hm; conv_lhs => rw [h1]
 exact card_divisors_prod_prime_pow m.factorization fun p hp => ppf hp
theorem z94 {m k s : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (_hs : 1 ≤ s) :
  (m.divisors.card) ^ s ≤ k ^ (2 * k * s) *
    ∑ d ∈ m.divisors.filter (fun d => d ^ k ≤ m), (d.divisors.card) ^ (4 * k * s) := by
 have hm0 : m ≠ 0 := by omega
 let D := m.divisors.filter (fun d => d ^ k ≤ m)
 have h1D : 1 ∈ D := mf.mpr ⟨nom.mpr hm0, by simpa using hm⟩
 let T := D.sup (fun d => d.divisors.card)
 have hT_ge1 : 1 ≤ T := lTr (by simp) (le_sup (f := fun d => d.divisors.card) h1D)
 have hle_T : ∀ d, d ∣ m → d ^ k ≤ m → d.divisors.card ≤ T := fun d hd hdk =>
  le_sup (f := fun d => d.divisors.card) (mf.mpr ⟨nmd.mpr ⟨hd, hm0⟩, hdk⟩)
 have hsub_prod : ∀ U ⊆ m.primeFactors,
   (∏ p ∈ U, p ^ m.factorization p) ∣ m ∧
   (∏ p ∈ U, p ^ m.factorization p).divisors.card = ∏ p ∈ U, (m.factorization p + 1) := by
  intro U hU
  refine ⟨?_, card_divisors_prod_prime_pow m.factorization fun p hp => ppf (hU hp)⟩
  have h1 := npff hm0; conv_rhs => rw [h1]
  exact pDp U m.primeFactors _ hU
 suffices h1 : m.divisors.card ≤ k ^ (2 * k) * T ^ (4 * k) by
  obtain ⟨d0, hd0, hTd0⟩ := exists_mem_eq_sup D ⟨1, h1D⟩ (fun d => d.divisors.card)
  calc m.divisors.card ^ s ≤ (k ^ (2 * k) * T ^ (4 * k)) ^ s := npl h1 s
    _ = k ^ (2 * k * s) * T ^ (4 * k * s) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ = k ^ (2 * k * s) * (d0.divisors.card) ^ (4 * k * s) := by dsimp [T]; rw [hTd0]
    _ ≤ k ^ (2 * k * s) * ∑ d ∈ D, (d.divisors.card) ^ (4 * k * s) :=
        nML _ (single_le_sum (f := fun d => d.divisors.card ^ (4 * k * s)) (fun _ _ => Nat.zero_le _) hd0)
 let S1 := m.primeFactors.filter (fun p => m < (p ^ m.factorization p) ^ (2 * k))
 let S2 := m.primeFactors.filter (fun p => ¬ m < (p ^ m.factorization p) ^ (2 * k))
 have hS1_card : S1.card ≤ 2 * k := by
  by_cases hm1 : m = 1
  · subst hm1; simp [S1]
  have hgt : m ^ S1.card ≤ m ^ (2 * k) := by
   calc m ^ S1.card = ∏ _p ∈ S1, m := by simp
     _ ≤ ∏ p ∈ S1, (p ^ m.factorization p) ^ (2 * k) := prod_le_prod' fun p hp => (mf.mp hp).2.le
     _ = (∏ p ∈ S1, p ^ m.factorization p) ^ (2 * k) := prod_pow _ _ _
     _ ≤ m ^ (2 * k) := npl (nld (by omega) (hsub_prod S1 (fsF _ _)).1) _
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp hgt
 have hS1_prod : ∏ p ∈ S1, (m.factorization p + 1) ≤ k ^ (2 * k) * T ^ (2 * k) := by
  calc ∏ p ∈ S1, (m.factorization p + 1) ≤ ∏ _p ∈ S1, (k * T) := by
        refine prod_le_prod' fun p hp => ?_
        have hpm := (mf.mp hp).1; have hpr := ppf hpm
        let e := m.factorization p; let q := e / k
        have hq_dvd : p ^ q ∣ m := (Nat.pow_dvd_pow p (Nat.div_le_self e k)).trans
         ((hpr.pow_dvd_iff_le_factorization hm0).mpr le_rfl)
        have hqk_le : (p ^ q) ^ k ≤ m := by
         rw [← pow_mul]; exact (npr hpr.pos (Nat.div_mul_le_self e k)).trans
          (nld (by omega) ((hpr.pow_dvd_iff_le_factorization hm0).mpr le_rfl))
        have hqT : q + 1 ≤ T := by
         have hc := hle_T (p ^ q) hq_dvd hqk_le
         rwa [Nat.divisors_prime_pow hpr, card_map, card_range] at hc
        have he : e + 1 ≤ k * (q + 1) := by have := Nat.lt_div_mul_add (a := e) (by omega : 0 < k); dsimp [q]; nlinarith
        exact he.trans (nML k hqT)
    _ = (k * T) ^ S1.card := by simp
    _ ≤ (k * T) ^ (2 * k) := npr (Nat.mul_pos hk hT_ge1) hS1_card
    _ = k ^ (2 * k) * T ^ (2 * k) := mul_pow _ _ _
 have hS2_step : ∀ (r : ℕ) (U : Finset ℕ), U ⊆ S2 →
   (∏ p ∈ U, p ^ m.factorization p) ^ (2 * k) ≤ m ^ r →
   ∏ p ∈ U, (m.factorization p + 1) ≤ T ^ r := by
  intro r; induction r with
  | zero =>
   intro U hU hle
   have hU0 : U = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro p hp
    have hpr := ppf (fsF _ _ (hU hp))
    have hpos : 1 ≤ m.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hm0 (dpf (fsF _ _ (hU hp)))
    have h2 : 2 ≤ ∏ q ∈ U, q ^ m.factorization q :=
     lTr (lTr hpr.two_le (Nat.le_self_pow (by omega) p))
      (nld (prod_pos fun q hq => pow_pos (ppf (fsF _ _ (hU hq))).pos _) (dPm _ hp))
    have : 2 ^ (2 * k) ≤ 1 := lTr (npl h2 _) (by simpa using hle)
    have : 2 ≤ 2 ^ (2 * k) := Nat.le_self_pow (by omega) 2
    omega
   simp [hU0]
  | succ r ih =>
   intro U hU hle
   by_cases hsmall : (∏ p ∈ U, p ^ m.factorization p) ^ k ≤ m
   · obtain ⟨hdvd, hcard⟩ := hsub_prod U (hU.trans (fsF _ _))
     rw [← hcard]; exact (hle_T _ hdvd hsmall).trans (Nat.le_self_pow (by omega) T)
   · push Not at hsmall
     let Good := U.powerset.filter (fun V => (∏ p ∈ V, p ^ m.factorization p) ^ k ≤ m)
     have hGne : Good.Nonempty := ⟨∅, mf.mpr ⟨empty_mem_powerset U, by simpa using hm⟩⟩
     obtain ⟨V, hV, hVmax⟩ := exists_max_image Good Finset.card hGne
     have hVU : V ⊆ U := mem_powerset.mp (mf.mp hV).1
     have hVle : (∏ p ∈ V, p ^ m.factorization p) ^ k ≤ m := (mf.mp hV).2
     have hVneU : V ≠ U := fun h => by rw [h] at hVle; omega
     obtain ⟨q, hqU, hqV⟩ : ∃ q ∈ U, q ∉ V := by
      by_contra h; push Not at h; exact hVneU (Subset.antisymm hVU h)
     have hVq_gt : m < (∏ p ∈ insert q V, p ^ m.factorization p) ^ k := by
      by_contra hle'; push Not at hle'
      have hcard := hVmax (insert q V) (mf.mpr ⟨mem_powerset.mpr (insert_subset hqU hVU), hle'⟩)
      rw [card_insert_of_notMem hqV] at hcard; omega
     have hq_le : (q ^ m.factorization q) ^ (2 * k) ≤ m := not_lt.mp (mf.mp (hU hqU)).2
     have hV_gt_m : m < (∏ p ∈ V, p ^ m.factorization p) ^ (2 * k) := by
      have hsq : m ^ 2 < ((∏ p ∈ V, p ^ m.factorization p) ^ (2 * k)) * (q ^ m.factorization q) ^ (2 * k) := by
       rw [pIn hqV, mul_pow] at hVq_gt
       have h2 := Nat.pow_lt_pow_left hVq_gt (by norm_num : 2 ≠ 0)
       rw [mul_pow, ← pow_mul (q ^ _), ← pow_mul (∏ p ∈ V, _), mCm k 2, mCm] at h2; exact h2
      by_contra hVle2; push Not at hVle2
      have := Nat.mul_le_mul hVle2 hq_le; have := sq m; omega
     have hrest_le : (∏ p ∈ U \ V, p ^ m.factorization p) ^ (2 * k) ≤ m ^ r := by
      have hsplit : ∏ p ∈ U, p ^ m.factorization p =
        (∏ p ∈ V, p ^ m.factorization p) * ∏ p ∈ U \ V, p ^ m.factorization p := by
       rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hVU]
      rw [hsplit, mul_pow] at hle
      have hmul : m * (∏ p ∈ U \ V, p ^ m.factorization p) ^ (2 * k) ≤ m * m ^ r :=
       (Nat.mul_le_mul_right _ hV_gt_m.le).trans (hle.trans_eq (pow_succ' m r))
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
     have hUV_prod : ∏ p ∈ U, (m.factorization p + 1) =
       (∏ p ∈ V, (m.factorization p + 1)) * ∏ p ∈ U \ V, (m.factorization p + 1) := by
      rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hVU]
     rw [hUV_prod, pow_succ']
     obtain ⟨hdvd, hcard⟩ := hsub_prod V ((hVU.trans hU).trans (fsF _ _))
     exact Nat.mul_le_mul (hcard ▸ hle_T _ hdvd hVle) (ih (U \ V) (sdiff_subset.trans hU) hrest_le)
 have hS2_prod : ∏ p ∈ S2, (m.factorization p + 1) ≤ T ^ (2 * k) :=
  hS2_step (2 * k) S2 Subset.rfl (npl (nld (by omega) (hsub_prod S2 (fsF _ _)).1) _)
 rw [z9 hm0, ← pFm m.primeFactors (fun p => m < (p ^ m.factorization p) ^ (2 * k))]
 calc (∏ p ∈ S1, (m.factorization p + 1)) * (∏ p ∈ S2, (m.factorization p + 1))
     ≤ (k ^ (2 * k) * T ^ (2 * k)) * T ^ (2 * k) := Nat.mul_le_mul hS1_prod hS2_prod
   _ = k ^ (2 * k) * T ^ (4 * k) := by rw [mul_assoc, ← pow_add, show 2 * k + 2 * k = 4 * k by ring]
lemma z8 (M:ℕ):∃ C_M:V,0 < C_M/\∀ k:ℕ,((k+1:ℕ):V)^M<=C_M*(3/2:V)^k:=by
 by_cases hM0:M=0
 · exact ⟨1,zero_lt_one,fun k=>by subst hM0;simp;exact one_le_pow₀ (by norm_num)⟩
 let α:V:=log (3/2)
 have hα:0<α:=lpos (by norm_num)
 have hM:(0:V)<(M:V):=by exact_mod_cast (by omega : 0 < M)
 refine ⟨(3/2:V)*((M:V)/α)^M,by positivity,fun k=>?_⟩
 have hp:=pL (by positivity) (by linarith [a1e (α*((k+1:ℕ):V)/(M:V))]:α*((k+1:ℕ):V)/(M:V)<=exp (α*((k+1:ℕ):V)/(M:V))) M
 rw [← exp_nat_mul,show (M:V)*(α*((k+1:ℕ):V)/(M:V))=log (3/2)+log (3/2)*(k:V) by dsimp [α];push_cast;field_simp [hM.ne'];ring,
  exp_add,exp_log (by norm_num),← rpd (by norm_num:(0:V)<3/2),rnc,div_pow,mul_pow] at hp
 have hm:=mll hp (show 0<=((M:V)/α)^M by positivity)
 rw [show ((M:V)/α)^M*(α^M*((k+1:ℕ):V)^M/(M:V)^M)=((k+1:ℕ):V)^M by rw [div_pow];field_simp [hα.ne',hM.ne']] at hm
 linarith

lemma z29 {ρ:ℕ->ℕ} {C_pow M:ℕ} (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b)
    (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) (hinv_rpow32:∀ N:ℕ,(∑ n∈Icc 2 N,(1:V)/(n:V)^((3:V)/2))<=2) :
    ∃ C_tail:V,0 < C_tail/\∀ (Pset:Finset ℕ),(∀ p∈Pset,p.Prime)->∀ {N:ℕ},(∀ p∈Pset,p<=N)->∀ {α:V},0<=α->α<=1/4->
      ∀ (S:Finset ℕ),S ⊆ Icc 1 N->(∀ d∈S,∀ p∈d.primeFactors,p∈Pset)->
        (∑ d∈S,((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α))<=C_tail*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)):=by
 obtain ⟨C_M,hCMp,hCM⟩:=z8 M
 have hrat:(3/2:V)/(2:V)^((3:V)/4)<=9/10:=by
  rw [div_le_iff₀ (rp (by norm_num) _)]
  have h:=rle (by positivity) (by norm_num:((5:V)/3)^4<=8) (by norm_num:(0:V)<=1/4)
  rw [← rnc,← rmul (by positivity),show (8:V)^((1:V)/4)=(2:V)^((3:V)/4) by rw [show (8:V)=(2:V)^(3:ℕ) by norm_num,← rnc,← rmul (by norm_num)];norm_num] at h
  norm_num at h; linarith
 let C_2:V:=25*C_M*(C_pow:V)
 refine ⟨exp (2*C_2),exp_pos _,fun Pset hP N hPN α hα0 hα14 S hSI hSpf=>?_⟩
 have hpg:(∑ d∈S,((d.divisors.card:V)^M)*(ρ d:V)/(d:V)^(1 - α))<=∏ p∈Pset,∑ k∈range (N+1),(((p^k).divisors.card:V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α):=
  z46 (by simp [hρ1]) (fun a b hc=>by
    rw [Nat.Coprime.divisors_mul hc,card_map,card_attach,card_product,hρ_mult a b hc,ncm,ncm,ncm,mul_pow,mul_rpow (cn _) (cn _),← mul_div_mul_comm];congr 1;ring)
   (fun _=>dn (mn (pNn (cn _) _) (cn _)) (rn (cn _) _)) Pset hP (fun _=>range (N+1)) S (fun d hd=>(mI.mp (hSI hd)).1) hSpf fun d hd p hp=>by
    rw [mR]; by_cases hdv:p ∣ d
    · have h1:=nld (by have:=(mI.mp (hSI hd)).1;omega) (Nat.ordProj_dvd d p)
      have h2:=(nL2 (n:=d.factorization p)).le.trans (npl (hP p hp).two_le _)
      have:=(mI.mp (hSI hd)).2; omega
    · rw [fEz hdv]; omega
 have hfac:∀ p∈Pset,(∑ k∈range (N+1),(((p^k).divisors.card:V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α))<=exp ((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2)):=fun p hp=>by
  have hpr:=hP p hp; have hpp:(0:V)<(p:V):=by exact_mod_cast hpr.pos
  refine lTr ?_ (show 1+((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2))<=exp _ by linarith [a1e ((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2))])
  by_cases hN0:N=0; · subst hN0;simp [hρ1];positivity
  have htm0:(((p^0).divisors.card:V)^M)*(ρ (p^0):V)/((p^0:ℕ):V)^(1 - α)=1:=by simp [hρ1]
  have htm1:(((p^1).divisors.card:V)^M)*(ρ (p^1):V)/((p^1:ℕ):V)^(1 - α)=(2:V)^M*(ρ p:V)/(p:V)^(1 - α):=by
   rw [Nat.divisors_prime_pow hpr,card_map,card_range,pow_one];norm_num
  rw [show range (N+1)=insert 0 (insert 1 ((range (N+1)).filter (2<=·))) by ext k;simp only [mR,mem_insert,mf];omega,
   sum_insert (by simp),sum_insert (by simp),htm0,htm1]
  refine aLa le_rfl (aLa le_rfl ?_)
  have htm:∀ k∈(range (N+1)).filter (2<=·),(((p^k).divisors.card:V)^M)*(ρ (p^k):V)/((p^k:ℕ):V)^(1 - α)<=((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*((9/10:V)^(k-2)):=fun k hk=>by
   have hk2:2<=k:=(mf.mp hk).2
   rw [Nat.divisors_prime_pow hpr,card_map,card_range]
   have hnum:=mLm (hCM k) (show (ρ (p^k):V)<=(C_pow:V) by exact_mod_cast hρ_pp p k hpr) (cn _) (by positivity)
   have hden:(p:V)^((3:V)/2)*((2:V)^((3:V)/4))^(k-2)<=((p^k:ℕ):V)^(1 - α):=by
    rw [nCp,← rnc (p:V) k,← rmul hpp.le]
    refine lTr ?_ (rlex (by exact_mod_cast hpr.one_le) (mll (by linarith:(3:V)/4<=1 - α) (cn k)))
    have hsp:(p:V)^((k:V)*(3/4))=(p:V)^((3:V)/2)*((p:V)^((3:V)/4))^(k-2):=by
     rw [← rnc,← rmul hpp.le,← rpa hpp,Nat.cast_sub hk2]; congr 1; push_cast; ring
    rw [hsp]; exact mll (pL (by positivity) (rle (by norm_num) (by exact_mod_cast hpr.two_le) (by norm_num)) _) (rp hpp _).le
   have h32:(3/2:V)^k=(9/4:V)*(3/2:V)^(k-2):=by conv_lhs=>rw [show k=2+(k-2) by omega,pow_add];norm_num
   calc _ <= ((C_M*(3/2:V)^k)*(C_pow:V))/((p:V)^((3:V)/2)*((2:V)^((3:V)/4))^(k-2)):=div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*((3/2:V)/((2:V)^((3:V)/4)))^(k-2):=by rw [h32,div_pow (3/2:V)];ring
    _ <= _:=mll (pL (by positivity) hrat _) (by positivity)
  have hgs:∑ k∈(range (N+1)).filter (2<=·),(9/10:V)^(k-2)<=10:=by
   have hinj:Set.InjOn (·-2) (((range (N+1)).filter (2<=·)):Set ℕ):=fun a ha b hb h=>by
    simp only [mem_coe,mf] at ha hb; change a-2=b-2 at h; omega
   rw [← sum_image (f:=fun j=>(9/10:V)^j) hinj]
   refine (sln (t:=range (N+1)) (fun j hj=>by obtain ⟨k,hk,rfl⟩:=mem_image.mp hj;rw [mf,mR] at hk;exact mR.mpr (by omega)) fun _ _ _=>by positivity).trans ?_
   rw [geom_sum_eq (by norm_num:(9/10:V)≠ 1),div_le_iff_of_neg (by norm_num)]; linarith [show (0:V)<=(9/10:V)^(N+1) by positivity]
  calc _ <= ((9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2))*10:=((sls htm).trans_eq (sm _ _ _).symm).trans (mll hgs (by positivity))
   _ <= C_2/(p:V)^((3:V)/2):=by dsimp [C_2];rw [show (9/4:V)*C_M*(C_pow:V)/(p:V)^((3:V)/2)*10=(90/4*C_M*(C_pow:V))/(p:V)^((3:V)/2) by ring];exact ddr (by nlinarith [cn (α:=V) C_pow]) (by positivity)
 calc _ <= exp (∑ p∈Pset,((2:V)^M*(ρ p:V)/(p:V)^(1 - α)+C_2/(p:V)^((3:V)/2))):=
   (hpg.trans (pLp (fun _ _=>sN fun _ _=>by positivity) hfac)).trans_eq (Real.exp_sum _ _).symm
  _ = exp (∑ p∈Pset,C_2/(p:V)^((3:V)/2))*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)):=by rw [sA,exp_add,mCm,sm];congr 2;exact sc rfl fun _ _=>by ring
  _ <= exp (2*C_2)*exp ((2:V)^M*∑ p∈Pset,(ρ p:V)/(p:V)^(1 - α)):=mlr (eLe.mpr <| by
   have hs:=(sln (s:=Pset) (t:=Icc 2 N) (fun p hp=>mI.mpr ⟨(hP p hp).two_le,hPN p hp⟩) (f:=fun (n:ℕ)=>C_2*(1/(n:V)^((3:V)/2))) fun _ _ _=>by dsimp [C_2];positivity).trans_eq (sm _ _ _).symm
   have h1:(∑ p∈Pset,C_2/(p:V)^((3:V)/2))=∑ p∈Pset,C_2*(1/(p:V)^((3:V)/2)):=sc rfl fun _ _=>by ring
   rw [h1]; linarith [hs.trans (mll (hinv_rpow32 N) (by dsimp [C_2];positivity))]) (exp_pos _).le

theorem z52 (s:BoundingSieve) {y:V} (hy:1<=y) :
    let D_y:Finset ℕ:=s.prodPrimes.divisors.filter (fun (d:ℕ)=>(d:V)<=y)
    let S:=∑ l∈D_y,s.selbergTerms l
    0 < S ∧ s.siftedSum<=s.totalMass/S+∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|:=by
 intro D_y S
 have h1D:1∈D_y:=mf.mpr ⟨nom.mpr s.prodPrimes_ne_zero,by simpa using hy⟩
 have hst:∀ l∈s.prodPrimes.divisors,0<s.selbergTerms l:=fun l hl=>s.selbergTerms_pos (dmd hl)
 have hS_pos:0<S:=lTl zero_lt_one <| by
  have:=Finset.single_le_sum (fun l hl=>(hst l (mf.mp hl).1).le) h1D; rwa [s.selbergTerms_isMultiplicative.map_one] at this
 let w:ℕ->V:=fun d=>if d∈D_y then ((μ d:V)/(S*s.nu d))*∑ l∈D_y.filter (d∣·),s.selbergTerms l else 0
 have hw1:w 1=1:=by dsimp [w];rw [if_pos h1D,show D_y.filter (1∣·)=D_y by ext;simp,moebius_apply_one,Int.cast_one,s.nu_mult.map_one,mul_one,oDm hS_pos.ne']
 have hmain:s.mainSum (BoundingSieve.lambdaSquared w)=1/S:=by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
  have hin:∀ l∈s.prodPrimes.divisors,(∑ d∈s.prodPrimes.divisors,if l ∣ d then s.nu d*w d else 0)=if l∈D_y then ((μ l:V)*s.selbergTerms l)/S else 0:=fun l hl=>by
   have hlsq:=s.squarefree_of_dvd_prodPrimes (dmd hl)
   have hs1:(∑ d∈s.prodPrimes.divisors,if l ∣ d then s.nu d*w d else 0)=(1/S)*∑ d∈D_y.filter (l∣·),(μ d:V)*∑ m∈D_y.filter (d∣·),s.selbergTerms m:=by
    rw [sm,← sFt,← sum_subset (Finset.filter_subset_filter (l∣·) (fsF (fun (d:ℕ)=>(d:V)<=y) s.prodPrimes.divisors))]
    · refine sc rfl fun d hd=>?_
      have hdD:=(mf.mp hd).1; dsimp [w]; rw [if_pos hdD]; field_simp [hS_pos.ne',s.nu_ne_zero (dmd (mf.mp hdD).1)]
    · intro d hd hnot; dsimp [w]; rw [if_neg fun hD=>hnot (mf.mpr ⟨hD,(mf.mp hd).2⟩),mul_zero]
   have hsw:(∑ d∈D_y.filter (l∣·),(μ d:V)*∑ m∈D_y.filter (d∣·),s.selbergTerms m)=∑ m∈D_y.filter (l∣·),s.selbergTerms m*∑ d∈m.divisors.filter (l∣·),(μ d:V):=by
    have h1:(∑ d∈D_y.filter (l∣·),(μ d:V)*∑ m∈D_y.filter (d∣·),s.selbergTerms m)=∑ m∈D_y,∑ d∈D_y.filter (l∣·),if d ∣ m then (μ d:V)*s.selbergTerms m else 0:=by
     rw [sum_comm]; exact sc rfl fun d _=>by rw [sm,← sFt]
    rw [h1,← sum_subset (fsF (l∣·) D_y)]
    · refine sc rfl fun m hm=>?_
      have hmD:=(mf.mp hm).1; have hmd:=dmd (mf.mp hmD).1; have hmp:=nPos (nZd s.prodPrimes_ne_zero hmd)
      rw [← sFt,sm]; refine sc ?_ fun _ _=>mCm _ _
      ext d; simp only [D_y,mf,nmd]
      exact ⟨fun ⟨⟨_,hld⟩,hdm⟩=>⟨⟨hdm,hmp.ne'⟩,hld⟩,
       fun ⟨⟨hdm,_⟩,hld⟩=>⟨⟨⟨⟨dTr hdm hmd,s.prodPrimes_ne_zero⟩,lTr (by exact_mod_cast nld hmp hdm) (mf.mp hmD).2⟩,hld⟩,hdm⟩⟩
    · intro m hm hnot; exact sum_eq_zero fun d hd=>by split_ifs with hdm; exact (hnot (mf.mpr ⟨hm,dTr (mf.mp hd).2 hdm⟩)).elim; rfl
   have hmob:∀ m∈D_y.filter (l∣·),(∑ d∈m.divisors.filter (l∣·),(μ d:V))=if m=l then (μ l:V) else 0:=fun m hm=>by
    have hmsq:=s.squarefree_of_dvd_prodPrimes (dmd (mf.mp (mf.mp hm).1).1)
    have hlm:=(mf.mp hm).2; have hcop:=Nat.coprime_of_squarefree_mul ((nmdC hlm).symm ▸ hmsq)
    have hqne:m/l ≠ 0:=Nat.div_ne_zero_iff.mpr ⟨hlsq.ne_zero,nld (nPos hmsq.ne_zero) hlm⟩
    have hbij:(∑ d∈m.divisors.filter (l∣·),(μ d:V))=(μ l:V)*∑ r∈(m/l).divisors,(μ r:V):=by
     rw [sm]; refine sum_bij (fun d _=>d/l) (fun d hd=>by rw [mf,nmd] at hd;exact nmd.mpr ⟨Nat.div_dvd_div hd.2 hd.1.1,hqne⟩)
      (fun d₁ h₁ d₂ h₂ h=>by rw [← nmdC (mf.mp h₁).2,← nmdC (mf.mp h₂).2,h])
      (fun r hr=>⟨l*r,mf.mpr ⟨nmd.mpr ⟨by rw [← nmdC hlm];exact nMd l (dmd hr),hmsq.ne_zero⟩,dMR _ _⟩,nMc r (nPos hlsq.ne_zero)⟩)
      (fun d hd=>by rw [mf,nmd] at hd;have heq:=nmdC hd.2;rw [← heq,isMultiplicative_moebius.map_mul_of_coprime (hcop.coprime_dvd_right (Nat.div_dvd_div hd.2 hd.1.1)),Int.cast_mul,heq])
    have hZ:(∑ r∈(m/l).divisors,μ r)=if m/l=1 then 1 else 0:=by
     have h1:=congrArg (fun f:ArithmeticFunction ℤ=>f (m/l)) ArithmeticFunction.moebius_mul_coe_zeta
     rw [ArithmeticFunction.mul_apply,ArithmeticFunction.one_apply,Nat.sum_divisorsAntidiagonal (f:=fun r s=>μ r*(↑ArithmeticFunction.zeta:ArithmeticFunction ℤ) s)] at h1
     rwa [sc rfl fun r hr=>show μ r*(↑ArithmeticFunction.zeta:ArithmeticFunction ℤ) (m/l/r)=μ r by simp [ArithmeticFunction.zeta_apply,Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hr).ne',nld (nPos hqne) (dmd hr)⟩]] at h1
    rw [hbij,← Int.cast_sum,hZ]
    have hiff:m/l=1 ↔ m=l:=⟨fun h=>by rw [← nmdC hlm,h,mul_one],fun h=>by subst h;exact Nat.div_self (nPos hlsq.ne_zero)⟩
    split_ifs <;> simp_all
   rw [hs1,hsw,sc rfl fun m hm=>by rw [hmob m hm]]
   by_cases hlD:l∈D_y
   · rw [if_pos hlD,sum_eq_single l (fun _ _ h=>by rw [if_neg h,mul_zero]) (fun h=>(h (mf.mpr ⟨hlD,dvd_refl l⟩)).elim),if_pos rfl]; ring
   · rw [if_neg hlD,sum_eq_zero fun m hm=>by rw [if_neg (fun (h:m=l)=>hlD (h ▸ (mf.mp hm).1)),mul_zero],mul_zero]
  rw [sc rfl fun l hl=>by rw [hin l hl],← sum_subset (fsF _ _) (fun l _ h=>by rw [if_neg h];simp)]
  have htm:∀ l∈D_y,(s.selbergTerms l)⁻¹*(if l∈D_y then (μ l:V)*s.selbergTerms l/S else 0)^2=s.selbergTerms l/S^2:=fun l hl=>by
   have hld:=dmd (mf.mp hl).1
   have hmsq:(μ l:V)^2=1:=by rw [moebius_apply_of_squarefree (s.squarefree_of_dvd_prodPrimes hld)];push_cast;rw [← pow_mul,mCm,pow_mul];norm_num
   rw [if_pos hl,div_pow,mul_pow,hmsq,one_mul,sq (s.selbergTerms l)]; field_simp [(s.selbergTerms_pos hld).ne',hS_pos.ne']
  rw [sc rfl htm,← Finset.sum_div,sq S]; dsimp [S]; field_simp [hS_pos.ne']
 have hw1':∀ d:ℕ,|w d|<=1:=fun d=>by
  dsimp [w]; split_ifs with hdD; swap; simp
  have hdd:=dmd (mf.mp hdD).1; have hdsq:=s.squarefree_of_dvd_prodPrimes hdd
  have hnu:=s.nu_pos_of_dvd_prodPrimes hdd
  rw [abs_mul,abs_div,show |(μ d:V)|=1 by rw [moebius_apply_of_squarefree hdsq];simp,abs_of_pos (mul_pos hS_pos hnu),
   aOn (sN fun l hl=>(hst l (mf.mp (mf.mp hl).1).1).le),one_div_mul_eq_div,div_le_one (mul_pos hS_pos hnu),
   ← mul_le_mul_iff_right₀ (inv_pos.mpr hnu),mCm (s.nu d)⁻¹ (S*s.nu d),mul_assoc,mul_inv_cancel₀ hnu.ne',mul_one,mCm]
  let R:=s.prodPrimes.divisors.filter (fun r=>Nat.Coprime d r/\((d*r:ℕ):V)<=y)
  have hR:(∑ l∈D_y.filter (d∣·),s.selbergTerms l)=s.selbergTerms d*∑ r∈R,s.selbergTerms r:=by
   rw [sm]; refine sum_bij (fun l _=>l/d)
    (fun l hl=>by rw [mf] at hl;have hld:=dmd (mf.mp hl.1).1;exact mf.mpr ⟨nmd.mpr ⟨dTr (Nat.div_dvd_of_dvd hl.2) hld,s.prodPrimes_ne_zero⟩,Nat.coprime_of_squarefree_mul ((nmdC hl.2).symm ▸ s.squarefree_of_dvd_prodPrimes hld),by rw [nmdC hl.2];exact (mf.mp hl.1).2⟩)
    (fun l₁ h₁ l₂ h₂ h=>by rw [← nmdC (mf.mp h₁).2,← nmdC (mf.mp h₂).2,h])
    (fun r hr=>by rw [mf,nmd] at hr;exact ⟨d*r,mf.mpr ⟨mf.mpr ⟨nmd.mpr ⟨hr.2.1.mul_dvd_of_dvd_of_dvd hdd hr.1.1,s.prodPrimes_ne_zero⟩,hr.2.2⟩,dMR _ _⟩,nMc r (nPos hdsq.ne_zero)⟩)
    (fun l hl=>by rw [mf] at hl;conv_lhs=>rw [← nmdC hl.2];exact s.selbergTerms_isMultiplicative.map_mul_of_coprime (Nat.coprime_of_squarefree_mul ((nmdC hl.2).symm ▸ s.squarefree_of_dvd_prodPrimes (dmd (mf.mp hl.1).1))))
  rw [hR,mul_right_comm,← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdd,← sFt,sum_mul_sum,← sum_product']
  let K:=s.prodPrimes.divisors.filter (·∣d)
  have hinj:Set.InjOn (fun x:ℕ×ℕ=>x.1*x.2) ((K ×ˢ R:Finset (ℕ×ℕ)):Set (ℕ×ℕ)):=fun x₁ h₁ x₂ h₂ h=>by
   dsimp only at h; rw [mem_coe,mem_product] at h₁ h₂
   have h1d:=(mf.mp h₁.1).2; have h2d:=(mf.mp h₂.1).2
   have heq:=Nat.dvd_antisymm (((mf.mp h₂.2).2.1.coprime_dvd_left h1d).dvd_of_dvd_mul_right (h ▸ dMR _ _))
    (((mf.mp h₁.2).2.1.coprime_dvd_left h2d).dvd_of_dvd_mul_right (h.symm ▸ dMR _ _))
   exact Prod.ext heq (mul_left_cancel₀ (nZd hdsq.ne_zero h1d) (heq ▸ h))
  rw [sc rfl fun x hkr=>show s.selbergTerms x.1*s.selbergTerms x.2=s.selbergTerms (x.1*x.2) by rcases x with ⟨k,r⟩;simp only [mem_product,R,mf] at hkr;exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime (hkr.2.2.1.coprime_dvd_left hkr.1.2)).symm,
   ← sum_image (f:=s.selbergTerms) hinj]
  refine sln (fun m hm=>by
   obtain ⟨⟨k,r⟩,hkr,rfl⟩:=mem_image.mp hm; simp only [mem_product,K,R,mf,nmd] at hkr
   exact mf.mpr ⟨nmd.mpr ⟨(hkr.2.2.1.coprime_dvd_left hkr.1.2).mul_dvd_of_dvd_of_dvd hkr.1.1.1 hkr.2.1.1,s.prodPrimes_ne_zero⟩,
    (by exact_mod_cast Nat.mul_le_mul_right r (nld (nPos hdsq.ne_zero) hkr.1.2):((k*r:ℕ):V)<=((d*r:ℕ):V)).trans hkr.2.2.2⟩) fun l hl _=>(hst l (mf.mp hl).1).le
 have herr:s.errSum (BoundingSieve.lambdaSquared w)<=∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|:=by
  unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
  have h1:∀ d∈s.prodPrimes.divisors,|∑ d1∈d.divisors,∑ d2∈d.divisors,if d=Nat.lcm d1 d2 then w d1*w d2 else 0| <=
      ∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0:=fun d hd=>by
   have hsub:=Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero (dmd hd)
   have hnn:∀ a b,0<=if d=Nat.lcm a b then |w a| * |w b| else 0:=fun _ _=>by split_ifs <;> positivity
   exact ((aSa _ _).trans (sls fun _ _=>(aSa _ _).trans_eq (sc rfl fun _ _=>by split_ifs <;> simp [abs_mul]))).trans <|
    (sls fun d1 _=>sln hsub fun d2 _ _=>hnn d1 d2).trans (sln hsub fun d1 _ _=>sN fun d2 _=>hnn d1 d2)
  calc _ <= ∑ d∈s.prodPrimes.divisors,(∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,if d=Nat.lcm d1 d2 then |w d1| * |w d2| else 0)*|s.rem d|:=sls fun d hd=>mlr (h1 d hd) (abs_nonneg _)
   _ = ∑ d1∈s.prodPrimes.divisors,∑ d2∈s.prodPrimes.divisors,(|w d1| * |w d2|)*|s.rem (Nat.lcm d1 d2)|:=by
     simp_rw [sum_mul,ite_mul,zero_mul]; rw [sum_comm]; refine sc rfl fun d1 h1=>?_
     rw [sum_comm]; refine sc rfl fun d2 h2=>sum_ite_eq_of_mem' _ _ _ (nmd.mpr ⟨Nat.lcm_dvd (dmd h1) (dmd h2),s.prodPrimes_ne_zero⟩)
   _ <= _:=by
     rw [← sum_subset (fsF _ _) fun d1 _ h=>sum_eq_zero fun d2 _=>by dsimp [w];rw [if_neg h,abs_zero,zero_mul,zero_mul]]
     refine sls fun d1 _=>by
      rw [← sum_subset (fsF _ _) fun d2 _ h=>by dsimp [w];rw [if_neg h,abs_zero,mul_zero,zero_mul]]
      exact sls fun d2 _=>mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hw1' d1,hw1' d2,abs_nonneg (w d1),abs_nonneg (w d2)])
 have hs:=s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) (BoundingSieve.upperMoebius_lambdaSquared w hw1)
 rw [hmain,mul_one_div] at hs; exact ⟨hS_pos,by linarith⟩
lemma z76 (s : BoundingSieve) {y z : V} (hy : 1 ≤ y) (hz : exp 1 ≤ z)
  (hP_le_z : ∀ p ∈ s.prodPrimes.primeFactors, (p : V) ≤ z)
  (hrankin : y ^ (-(1 / log z)) * exp (2 * (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * log (p : V)) / log z) ≤ 1 / 2) :
  (1 / 2 : V) * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) ≤
    ∑ l ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : V) ≤ y), s.selbergTerms l := by
 have hlogz_ge1 : 1 ≤ log z := by rw [← log_exp 1]; exact lll (exp_pos 1) hz
 have hlogz_pos : 0 < log z := lTl zero_lt_one hlogz_ge1
 let β : V := 1 / log z
 have hβ_pos : 0 < β := one_div_pos.mpr hlogz_pos
 let P := s.prodPrimes
 have hst_p : ∀ p ∈ P.primeFactors, 1 + s.selbergTerms p = (1 - s.nu p)⁻¹ := fun p hp => by
  have hpr := ppf hp; have hlt1 := s.nu_lt_one_of_prime p hpr (dpf hp)
  rw [s.selbergTerms_apply, hpr.primeFactors, Finset.prod_singleton]; field_simp [(sPs.mpr hlt1).ne']; ring
 let S_inf : V := ∏ p ∈ P.primeFactors, (1 - s.nu p)⁻¹
 have hS_inf_eq : S_inf = ∑ l ∈ P.divisors, s.selbergTerms l := by
  rw [sum_divisors_sqf s.prodPrimes_squarefree s.selbergTerms_isMultiplicative.map_one
   (fun a b h => s.selbergTerms_isMultiplicative.map_mul_of_coprime h)]
  exact prod_congr rfl fun p hp => (hst_p p hp).symm
 have hS_inf_pos : 0 < S_inf := Finset.prod_pos fun p hp => inv_pos.mpr (sPs.mpr (s.nu_lt_one_of_prime p (ppf hp) (dpf hp)))
 have htail_le : (∑ l ∈ P.divisors.filter (fun (l : ℕ) => ¬ (l : V) ≤ y), s.selbergTerms l) ≤ (1 / 2 : V) * S_inf := by
  have h1 : (∑ l ∈ P.divisors.filter (fun (l : ℕ) => ¬ (l : V) ≤ y), s.selbergTerms l) ≤
    y ^ (-β) * ∑ l ∈ P.divisors, s.selbergTerms l * (l : V) ^ β := by
   rw [sm]
   refine (sls fun l hl => ?_).trans (sln (fsF _ _) fun l hl _ =>
    mn (rn (by linarith) _) (mn (s.selbergTerms_pos (dmd hl)).le (rn (cn _) _)))
   have hpow : 1 ≤ y ^ (-β) * (l : V) ^ β := by
    rw [rpow_neg (by linarith), inv_mul_eq_div, one_le_div (rp (by linarith) _)]
    exact rle (by linarith) (not_le.mp (mf.mp hl).2).le hβ_pos.le
   nlinarith [mll hpow (s.selbergTerms_pos (dmd (mf.mp hl).1)).le]
  have h2 : (∑ l ∈ P.divisors, s.selbergTerms l * (l : V) ^ β) =
    S_inf * ∏ p ∈ P.primeFactors, (1 + s.nu p * ((p : V) ^ β - 1)) := by
   rw [sum_divisors_sqf s.prodPrimes_squarefree (by simp [s.selbergTerms_isMultiplicative.map_one]) (fun a b hcop => by
    rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop, ncm, mul_rpow (cn _) (cn _)]; ring)]
   dsimp [S_inf]; rw [← prod_mul_distrib]; refine prod_congr rfl fun p hp => ?_
   have hpr := ppf hp; have hlt1 := s.nu_lt_one_of_prime p hpr (dpf hp)
   rw [s.selbergTerms_apply, hpr.primeFactors, Finset.prod_singleton]; field_simp [(sPs.mpr hlt1).ne']; ring
  have hprod_le : (∏ p ∈ P.primeFactors, (1 + s.nu p * ((p : V) ^ β - 1))) ≤
    exp (2 * (∑ p ∈ P.primeFactors, s.nu p * log (p : V)) / log z) := by
   calc ∏ p ∈ P.primeFactors, (1 + s.nu p * ((p : V) ^ β - 1))
       ≤ ∏ p ∈ P.primeFactors, exp (2 * (s.nu p * log (p : V)) / log z) := by
         refine pLp (fun p hp => by
           have := (s.nu_pos_of_prime p (ppf hp) (dpf hp)).le
           linarith [mn this (sNn.mpr (one_le_rpow (show (1 : V) ≤ (p : V) by exact_mod_cast (ppf hp).one_le) hβ_pos.le))]) fun p hp => ?_
         have hpr := ppf hp; have hp_pos : (0 : V) < (p : V) := by exact_mod_cast hpr.pos
         have hnu := (s.nu_pos_of_prime p hpr (dpf hp)).le
         have hu1 : β * log (p : V) ≤ 1 := by
          dsimp [β]; rw [one_div_mul_eq_div, div_le_one hlogz_pos]; exact lll hp_pos (hP_le_z p hp)
         have hp_exp : (p : V) ^ β - 1 ≤ 2 * (β * log (p : V)) := by
          rw [rpd hp_pos, mCm (log (p : V)) β]
          exact exp_sub_one_le_two_mul (mn hβ_pos.le (lnn (by exact_mod_cast hpr.one_le))) hu1
         have h1' : 1 + s.nu p * ((p : V) ^ β - 1) ≤ 1 + 2 * (s.nu p * log (p : V)) / log z := by
          have := mll hp_exp hnu; have : s.nu p * (2 * (β * log (p : V))) = 2 * (s.nu p * log (p : V)) / log z := by dsimp [β]; ring
          linarith
         exact h1'.trans (by linarith [a1e (2 * (s.nu p * log (p : V)) / log z)])
     _ = exp (∑ p ∈ P.primeFactors, 2 * (s.nu p * log (p : V)) / log z) := (Real.exp_sum _ _).symm
     _ = exp (2 * (∑ p ∈ P.primeFactors, s.nu p * log (p : V)) / log z) := by congr 1; rw [sm, Finset.sum_div]
  calc ∑ l ∈ P.divisors.filter (fun (l : ℕ) => ¬ (l : V) ≤ y), s.selbergTerms l
      ≤ y ^ (-β) * (S_inf * exp (2 * (∑ p ∈ P.primeFactors, s.nu p * log (p : V)) / log z)) :=
        h1.trans (mll (h2 ▸ mll hprod_le hS_inf_pos.le) (rn (by linarith) _))
    _ = (y ^ (-β) * exp (2 * (∑ p ∈ P.primeFactors, s.nu p * log (p : V)) / log z)) * S_inf := by ring
    _ ≤ (1 / 2 : V) * S_inf := mlr hrankin hS_inf_pos.le
 have := sFa P.divisors (fun (l : ℕ) => (l : V) ≤ y) (fun l => s.selbergTerms l)
 linarith [hS_inf_eq]
end
section
open scoped BigOperators Classical
open Finset Real
open _root_.Nat hiding log sqrt log_pos log_pow sqrt_pos sqrt_le_sqrt le_sqrt
lemma z81 {ε:V} (hε:0 < ε):∃ C_ε:V,0 < C_ε/\∀ m:ℕ,1<=m->(m.divisors.card:V)<=C_ε*(m:V)^ε:=by
 let B:ℕ:=⌈(2:V)^(1/ε)⌉₊
 let K:V:=max 1 ((2:V)^ε/(ε*log 2))
 have hK1:1<=K:=lml _ _
 refine ⟨K^B,pow_pos (lTl zero_lt_one hK1) B,fun m hm=>?_⟩
 have hm0:m ≠ 0:=by omega
 rw [z9 hm0,Nat.cast_prod,show (m:V)^ε=∏ p∈m.primeFactors,((p^m.factorization p:ℕ):V)^ε by
  conv_lhs=>rw [← (npff hm0).symm]
  rw [Nat.cast_prod,finsetProd_rpow _ _ (fun _ _=>cn _)],
  ← pFm m.primeFactors (·<=B),← pFm m.primeFactors (·<=B)]
 have hsm:∀ p∈m.primeFactors,((m.factorization p+1:ℕ):V)<=K*((p^m.factorization p:ℕ):V)^ε:=fun p hp=>by
  let k:=m.factorization p
  have hl2:0<log 2:=lpos (by norm_num)
  have hu:=a1e ((ε*log 2)*((k+1:ℕ):V))
  have hex:exp ((ε*log 2)*((k+1:ℕ):V))=(2:V)^ε*((2:V)^k)^ε:=by
   rw [show (ε*log 2)*((k+1:ℕ):V)=log 2*ε+log 2*((k:V)*ε) by push_cast;ring,exp_add,← rpd (by norm_num:(0:V)<2),← rpd (by norm_num:(0:V)<2),← rnc (2:V) k,← rmul (by norm_num)]
  have h1:((k+1:ℕ):V)<=((2:V)^ε/(ε*log 2))*((2:V)^k)^ε:=by rw [div_mul_eq_mul_div,lDi (mul_pos hε hl2)]; linarith
  exact h1.trans (mLm (lmr _ _) (by rw [nCp];exact rle (by positivity) (pL (by norm_num) (by exact_mod_cast (ppf hp).two_le) k) hε.le) (by positivity) (lTl zero_lt_one hK1).le)
 have hlg:∀ p∈m.primeFactors,B < p->((m.factorization p+1:ℕ):V)<=((p^m.factorization p:ℕ):V)^ε:=fun p _ hB=>by
  have h2p:(2:V)<=(p:V)^ε:=by
   have hB_le:(2:V)^(1/ε)<=(p:V):=(Nat.le_ceil _).trans (by exact_mod_cast hB.le)
   have h:=rle (by positivity) hB_le hε.le
   rwa [← rmul (by norm_num),oDm hε.ne',Real.rpow_one] at h
  have hk:m.factorization p+1<=2^m.factorization p:=by cases m.factorization p with | zero => norm_num | succ n => exact nL2
  exact ((by exact_mod_cast hk:(_:V)<=(2:V)^m.factorization p).trans (pL (by norm_num) h2p _)).trans_eq
   (by rw [nCp,← rnc,← rmul (cn _),← rnc,← rmul (cn _),mCm])
 have h1:(∏ p∈m.primeFactors.filter (·<=B),((m.factorization p+1:ℕ):V))<=K^B*∏ p∈m.primeFactors.filter (·<=B),((p^m.factorization p:ℕ):V)^ε:=
  ((pLp (fun _ _=>cn _) fun p hp=>hsm p (mf.mp hp).1).trans_eq (by rw [prod_mul_distrib,pCt])).trans
   (mlr (pLr hK1 <| (cLc fun p hp=>mI.mpr ⟨(ppf (mf.mp hp).1).one_le,(mf.mp hp).2⟩).trans (by simp)) (prod_nonneg fun _ _=>by positivity))
 have h2:(∏ p∈m.primeFactors.filter (fun p=>¬ p<=B),((m.factorization p+1:ℕ):V))<=∏ p∈m.primeFactors.filter (fun p=>¬ p<=B),((p^m.factorization p:ℕ):V)^ε:=
  pLp (fun _ _=>cn _) fun p hp=>hlg p (mf.mp hp).1 (by have:=(mf.mp hp).2;omega)
 exact (mLm h1 h2 (prod_nonneg fun _ _=>cn _) (by positivity)).trans_eq (by ring)

lemma z120 {ρ:ℕ->ℕ} {C_pow:ℕ} (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b)
    (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow) {m:ℕ} (hm:1<=m) : ρ m<=(m.divisors.card)^C_pow:=by
 have hm0:m ≠ 0:=by omega
 have hmul:ρ m=∏ p∈m.primeFactors,ρ (p^m.factorization p):=by
  conv_lhs=>rw [← (npff hm0).symm]
  have hp:∀ (T:Finset ℕ),(∀ p∈T,p.Prime)->ρ (∏ p∈T,p^m.factorization p)=∏ p∈T,ρ (p^m.factorization p):=fun T=>by
   induction T using Finset.induction_on with
   | empty=>intro;simp [hρ1]
   | insert a T ha ih=>intro hT;rw [pIn ha,pIn ha,hρ_mult _ _ (nCr fun b hb=>((ncpr (hT a (miS _ _)) (hT b (miO hb))).mpr fun h=>ha (h ▸ hb)).pow _ _),ih fun b hb=>hT b (miO hb)]
  exact hp m.primeFactors fun _ hp=>ppf hp
 rw [hmul,z9 hm0,← prod_pow]
 refine prod_le_prod' fun p hp=>?_
 have hpr:=ppf hp; have hv1:=(hpr.dvd_iff_one_le_factorization hm0).mp (dpf hp)
 exact (hρ_pp p _ hpr).trans ((nL2 (n:=C_pow)).le.trans (npl (by omega) C_pow))
def z128 (z:V) (m:ℕ):ℕ:=∏ p∈m.primeFactors.filter (fun (p:ℕ)=>(p:V)<=z),p^(m.factorization p)
def z130 (z:V) (m:ℕ):ℕ:=∏ p∈m.primeFactors.filter (fun (p:ℕ)=>¬ (p:V)<=z),p^(m.factorization p)
lemma z58 (z:V) {m:ℕ} (hm:1<=m):z128 z m*z130 z m=m/\Nat.Coprime (z128 z m) (z130 z m)/\1<=z128 z m/\1<=z130 z m/\(∀ p∈(z128 z m).primeFactors,(p:V)<=z)/\(∀ p∈(z130 z m).primeFactors,z < (p:V)):=by
 have hm0:m ≠ 0:=by omega
 have hmul:z128 z m*z130 z m=m:=by dsimp [z128,z130];rw [pFm];exact (npff hm0).symm
 have hcop:Nat.Coprime (z128 z m) (z130 z m):=Nat.Coprime.prod_left fun p hp=>nCr fun q hq=>((ncpr (ppf (mf.mp hp).1) (ppf (mf.mp hq).1)).mpr fun h=>(mf.mp hq).2 (h ▸ (mf.mp hp).2)).pow _ _
 have hpf:∀ (P:ℕ->Prop) [DecidablePred P] {p:ℕ}, p∈(∏ q∈m.primeFactors.filter P,q^(m.factorization q)).primeFactors -> P p:=fun P _ p hp=>by
  obtain ⟨q,hq,hpd⟩:=(ppf hp).prime.exists_mem_finset_dvd (dpf hp)
  exact ((npd (ppf hp) (ppf (mf.mp hq).1)).mp ((ppf hp).dvd_of_dvd_pow hpd)) ▸ (mf.mp hq).2
 exact ⟨hmul,hcop,n1.mpr fun h=>by rw [h,zero_mul] at hmul;omega,n1.mpr fun h=>by rw [h,mul_zero] at hmul;omega,fun _ hp=>hpf _ hp,fun _ hp=>not_le.mp (hpf _ hp)⟩
lemma log_log_le_sqrt {t:V} (ht:0<t) : log t <= sqrt t := by
 have hs:=sqrt_pos.mpr ht
 have h1:=ll1 (div_pos hs (by norm_num:(0:V)<2))
 rw [log_div hs.ne' (by norm_num)] at h1
 have hl2:log 2<1:=(log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_one_gt_d9])
 have h2:log t=2*log (sqrt t):=by
  conv_lhs => rw [← sq_sqrt ht.le, log_pow]
  push_cast; rfl
 linarith

lemma cnt_le_two {val ρ:ℕ->ℕ} {x:V} (hx:0<x)
    (hcnt:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N:V)/(m:V)+1)*(ρ m:V))
    {d:ℕ} (hd:d∈Icc 1 ⌊x⌋₊) : (((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V)<=2*x*((ρ d:V)/(d:V)):=by
 rw [mI] at hd
 have hdp:(0:V)<(d:V):=by exact_mod_cast (by omega : 0 < d)
 have hdx:(d:V)<=x:=(by exact_mod_cast hd.2:(d:V)<=(⌊x⌋₊:V)).trans (nfl hx.le)
 have h1:1<=x/(d:V):=(one_le_div hdp).mpr hdx
 have h2:(⌊x⌋₊:V)/(d:V)<=x/(d:V):=ddr (nfl hx.le) hdp.le
 exact ((hcnt ⌊x⌋₊ d hd.1).trans (mlr (by linarith:(⌊x⌋₊:V)/(d:V)+1<=2*(x/(d:V))) (cn _))).trans_eq (by ring)

lemma z87 {val ρ:ℕ->ℕ} {g C_f C_pow:ℕ} (hg:2<=g) (hval_pos:∀ n:ℕ,1<=val n)
    (hval_le:∀ n:ℕ,1<=n->val n<=C_f*n^g) (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b)
    (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow)
    (hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N:V)/(m:V)+1)*(ρ m:V))
    (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂) :
    ∃ (K1:ℕ) (C_W X_W:V),0 < C_W/\exp 2<=X_W/\∀ x:V,X_W<=x->(∑ n∈Icc 1 ⌊x⌋₊,((val n).divisors.card:V)^3)<=C_W*x*(log x)^K1:=by
 obtain ⟨C₂,hC₂p,hC₂⟩:=hM2
 let k:ℕ:=2*g+1; let u₁:ℕ:=4*k*3
 obtain ⟨C_tail,hCtp,hCt⟩:=z29 (M:=u₁) hρ1 hρ_mult hρ_pp z73
 let K1:ℕ:=2^u₁
 let C_W:V:=(k:V)^(2*k*3)*(2*C_tail*exp ((2:V)^u₁*C₂))
 refine ⟨K1,C_W,max (exp 2) (C_f:V),by dsimp [C_W,k];positivity,lml _ _,fun x hx=>?_⟩
 have hxe2:exp 2<=x:=(lml _ _).trans hx
 have hxCf:(C_f:V)<=x:=(lmr _ _).trans hx
 have hx2:2<=x:=lTr (by linarith [a1e (2:V)]) hxe2
 have hx0:0<x:=by linarith
 have hlxp:0<log x:=lpos (by linarith)
 have hsw:(∑ n∈Icc 1 ⌊x⌋₊,((val n).divisors.card:V)^3)<=(k:V)^(2*k*3)*∑ d∈Icc 1 ⌊x⌋₊,((d.divisors.card:V)^u₁)*(((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V):=by
  have hpt:∀ n∈Icc 1 ⌊x⌋₊,((val n).divisors.card:V)^3<=(k:V)^(2*k*3)*∑ d∈Icc 1 ⌊x⌋₊,if d ∣ val n then ((d.divisors.card:V)^u₁) else 0:=fun n hn=>by
   have hL:((val n).divisors.card:V)^3<=(k:V)^(2*k*3)*∑ d∈(val n).divisors.filter (fun d=>d^k<=val n),((d.divisors.card:V)^u₁):=by
    exact_mod_cast z94 (hval_pos n) (by dsimp [k];omega) (by norm_num)
   refine hL.trans (mll (by rw [← sFt];exact sln (fun d hd=>by
    rw [mf,nmd] at hd; rw [mI] at hn
    have hvn:(val n:V)<=x^k:=((show (val n:V)<=(C_f:V)*(n:V)^g by exact_mod_cast hval_le n hn.1).trans
     (mLm hxCf (pL (cn _) ((by exact_mod_cast hn.2:(n:V)<=(⌊x⌋₊:V)).trans (nfl hx0.le)) g) (by positivity) hx0.le)).trans
     (by rw [mCm,← pow_succ];exact pLr (by linarith) (by dsimp [k];omega))
    have hdx:(d:V)<=x:=by by_contra h;push Not at h;linarith [pow_lt_pow_left₀ h hx0.le (by dsimp [k];omega : k ≠ 0), (show (d:V)^k<=(val n:V) by exact_mod_cast hd.2)]
    exact mf.mpr ⟨mI.mpr ⟨nPos (nZd hd.1.2 hd.1.1),(nlf hx0.le).mpr hdx⟩,hd.1.1⟩) fun _ _ _=>by positivity) (by positivity))
  calc _ <= (k:V)^(2*k*3)*∑ n∈Icc 1 ⌊x⌋₊,∑ d∈Icc 1 ⌊x⌋₊,if d ∣ val n then ((d.divisors.card:V)^u₁) else 0:=by rw [sm];exact sls hpt
   _ = _:=by congr 1;rw [sum_comm];exact sc rfl fun d _=>by rw [← sFt,sCt,nSm,mCm]
 let Pset:=(Icc 1 ⌊x⌋₊).filter Nat.Prime
 have heul:=hCt Pset (fun p hp=>(mf.mp hp).2) (N:=⌊x⌋₊) (fun p hp=>(mI.mp (mf.mp hp).1).2) (α:=0) le_rfl (by norm_num) (Icc 1 ⌊x⌋₊) subset_rfl
  (fun d hd p hp=>mf.mpr ⟨mI.mpr ⟨(ppf hp).one_le,(nld (by have:=(mI.mp hd).1;omega) (dpf hp)).trans (mI.mp hd).2⟩,ppf hp⟩)
 simp only [sub_zero,rp1] at heul
 have hexp:exp ((2:V)^u₁*∑ p∈Pset,(ρ p:V)/(p:V))<=exp ((2:V)^u₁*C₂)*(log x)^K1:=by
  have h1:(2:V)^u₁*∑ p∈Pset,(ρ p:V)/(p:V)<=(2:V)^u₁*C₂+(K1:V)*log (log x):=by
   have hK:(K1:V)=(2:V)^u₁:=by dsimp [K1];push_cast;rfl
   rw [hK]; nlinarith [(aLe.mp (hC₂ x hx2)).2, pNn (by norm_num:(0:V)<=2) u₁]
  exact (eLe.mpr h1).trans_eq (by rw [exp_add,mCm (K1:V),← rpd hlxp,rnc])
 calc _ <= (k:V)^(2*k*3)*(2*x*∑ d∈Icc 1 ⌊x⌋₊,((d.divisors.card:V)^u₁)*(ρ d:V)/(d:V)):=
   (hsw.trans (mll (sls fun d hd=>mll (cnt_le_two hx0 hcnt_le hd) (by positivity)) (by positivity))).trans_eq (by congr 1;rw [sm];exact sc rfl fun _ _=>by ring)
  _ <= C_W*x*(log x)^K1:=by
   have:=mll (mll (heul.trans (mll hexp hCtp.le)) (by positivity:0<=2*x)) (by positivity:0<=(k:V)^(2*k*3))
   dsimp [C_W]; linarith

lemma z55 {val ρ:ℕ->ℕ} {K1 C_pow:ℕ} {C_W X_W:V} (hCWp:0 < C_W) (hval_pos:∀ n:ℕ,1<=val n)
    (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow)
    (hWolke:∀ x:V,X_W<=x->(∑ n∈Icc 1 ⌊x⌋₊,((val n).divisors.card:V)^3)<=C_W*x*(log x)^K1)
    (hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N:V)/(m:V)+1)*(ρ m:V))
    (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1)
    (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂)
    {h:V} (hhp:0 < h) (hh1:h<=1/100) (hh2:h<=1/(3*((K1:V)+1))) :
    ∃ C_sm X_sm:V,0 < C_sm/\max X_W 16<=X_sm/\∀ x:V,X_sm<=x ->
     let z:=exp (h*log x/log (log x))
     (∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>x^((1:V)/3) < (z128 z (val n):V)),(z126 (val n):V)^((3:V)/2))<=C_sm*x:=by
 obtain ⟨C1,hC1p,hC1⟩:=hM1; obtain ⟨C₂,_,hC₂⟩:=hM2
 obtain ⟨Ct0,hCt0p,hCt0⟩:=z29 (M:=0) hρ1 hρ_mult hρ_pp z73
 let L₀:V:=max 16 ((4/h)^2+16)
 let X_sm:V:=max (max X_W 16) (exp L₀)
 let C_cnt:V:=2*Ct0*exp (C₂+2+2*C1)
 refine ⟨sqrt (C_W*C_cnt),X_sm,sqrt_pos.mpr (by dsimp [C_cnt];positivity),lml _ _,?_⟩
 intro x hx z
 have hxXW:X_W<=x:=lTr (lml _ _) (lTr (lml _ _) hx)
 have hx16:16<=x:=lTr (lmr _ _) (lTr (lml _ _) hx)
 have hx0:0<x:=by linarith
 have hlxL:L₀<=log x:=by rw [← log_exp L₀];exact lll (exp_pos _) ((lmr _ _).trans hx)
 have hlx16:16<=log x:=(lml _ _).trans hlxL
 have hlxp:0<log x:=by linarith
 have hllx1:1<=log (log x):=by rw [← log_exp 1];exact lll (exp_pos 1) (by linarith [exp_one_lt_d9])
 have hllxp:0<log (log x):=by linarith
 have hlz_eq:log z=h*log x/log (log x):=log_exp _
 have hlz4:4<=log z:=by
  rw [hlz_eq,lDi hllxp]
  have hs:4/h<=sqrt (log x):=(le_sqrt (by positivity) hlxp.le).mpr (by linarith [(lmr _ _).trans hlxL])
  have hm:=mll (mlr hs (sqrt_nonneg (log x))) hhp.le
  rw [mul_self_sqrt hlxp.le,show h*(4/h*sqrt (log x))=4*sqrt (log x) by field_simp [hhp.ne']] at hm
  linarith [log_log_le_sqrt hlxp]
 have hlzp:0<log z:=by linarith
 have hz2:2<=z:=(log_le_log_iff (by norm_num) (exp_pos _)).mp (by linarith [(log_lt_iff_lt_exp (by norm_num:(0:V)<2)).mpr (by linarith [exp_one_gt_d9])])
 have hzx16:z<=x^((1:V)/6):=by
  rw [← log_le_log_iff (exp_pos _) (rp hx0 _),hlz_eq,log_rpow hx0]
  nlinarith [div_le_self (by positivity:0<=h*log x) hllx1]
 have hzx:z<=x:=hzx16.trans ((rlex (by linarith) (by norm_num)).trans_eq (rp1 x))
 let T:=(Icc 1 ⌊x⌋₊).filter (fun n=>x^((1:V)/3) < (z128 z (val n):V))
 have hcardT:(T.card:V)<=C_cnt*x*(log x)^(1 - 1/(3*h)):=by
  let Dm:=(Icc 1 ⌊x⌋₊).filter (fun (d:ℕ)=>x^((1:V)/3)<(d:V)/\(d:V)<=x^((1:V)/2)/\∀ p∈d.primeFactors,(p:V)<=z)
  have hsub:T ⊆ Dm.biUnion (fun d=>(Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)):=fun n hn=>by
   rw [mf] at hn; obtain ⟨hmul,_,ha1,_,hapf,_⟩:=z58 z (hval_pos n)
   let a:=z128 z (val n); let Alo:=a.divisors.filter (fun (d:ℕ)=>(d:V)<=x^((1:V)/3))
   have h1m:1∈Alo:=mf.mpr ⟨nom.mpr (by omega),by simpa using one_le_rpow (by linarith:(1:V)<=x) (by norm_num)⟩
   obtain ⟨d',hd',hmax⟩:=exists_max_image Alo id ⟨1,h1m⟩
   rw [mf,nmd] at hd'
   have hd'lt:d'<a:=by exact_mod_cast lLt hd'.2 hn.2
   have hd'p:0<d':=nPos (nZd (by omega) hd'.1.1)
   have hq2:2<=a/d':=by
    have:=nmdC hd'.1.1; by_contra hlt
    have h1:a/d'<=1:=by omega
    nlinarith
   let p:=(a/d').minFac
   have hpr:=Nat.minFac_prime (by omega : a/d' ≠ 1)
   have hdp:d'*p ∣ a:=by rw [← nmdC hd'.1.1];exact nMd d' (Nat.minFac_dvd _)
   have hpz:(p:V)<=z:=hapf p (nmp.mpr ⟨hpr,dTr (dvd_mul_left p d') hdp,by omega⟩)
   have hgt:x^((1:V)/3)<((d'*p:ℕ):V):=by
    by_contra hle;push Not at hle
    have hle':d'*p<=d':=hmax (d'*p) (mf.mpr ⟨nmd.mpr ⟨hdp,by omega⟩,hle⟩)
    have hlt:d'<d'*p:=lt_mul_of_one_lt_right hd'p hpr.one_lt; omega
   have hle:((d'*p:ℕ):V)<=x^((1:V)/2):=by
    push_cast; exact ((mLm hd'.2 hpz (cn _) (by positivity)).trans (mll hzx16 (by positivity))).trans_eq (by rw [← rpa hx0];norm_num)
   have hfl:d'*p<=⌊x⌋₊:=(nlf hx0.le).mpr (hle.trans ((rlex (by linarith) (by norm_num)).trans_eq (rp1 x)))
   exact mem_biUnion.mpr ⟨d'*p,mf.mpr ⟨mI.mpr ⟨nPos (nZd (by omega) hdp),hfl⟩,hgt,hle,fun q hq=>hapf q (nmp.mpr ⟨ppf hq,dTr (dpf hq) hdp,by omega⟩)⟩,
    mf.mpr ⟨hn.1,dTr hdp (hmul ▸ dMR a _)⟩⟩
  have hcs:(T.card:V)<=2*x*∑ d∈Dm,(ρ d:V)/(d:V):=
   ((by exact_mod_cast (cLc hsub).trans card_biUnion_le:(T.card:V)<=∑ d∈Dm,(((Icc 1 ⌊x⌋₊).filter (fun n=>d ∣ val n)).card:V)).trans
    (sls fun d hd=>cnt_le_two hx0 hcnt_le (mf.mp hd).1)).trans_eq (sm _ _ _).symm
  let α:V:=1/log z; have hαp:0<α:=one_div_pos.mpr hlzp
  let Pz:=(Icc 1 ⌊z⌋₊).filter Nat.Prime
  have hrk:(∑ d∈Dm,(ρ d:V)/(d:V))<=x^(-α/3)*∑ d∈Dm,((d.divisors.card:V)^(0:ℕ))*(ρ d:V)/(d:V)^(1 - α):=by
   rw [sm]; refine sls fun d hd=>?_
   have hdp:(0:V)<(d:V):=by exact_mod_cast (by have:=(mI.mp (mf.mp hd).1).1;omega : 0 < d)
   have h1:1<=x^(-α/3)*(d:V)^α:=by
    have hp:=rle (by positivity) (mf.mp hd).2.1.le hαp.le; rw [← rmul hx0.le] at hp
    rw [show x^(-α/3)=(x^((1:V)/3*α))⁻¹ by rw [← rpow_neg hx0.le];congr 1;ring,inv_mul_eq_div,one_le_div (rp hx0 _)]; exact hp
   have hrew:x^(-α/3)*(((d.divisors.card:V)^(0:ℕ))*(ρ d:V)/(d:V)^(1 - α))=((ρ d:V)/(d:V))*(x^(-α/3)*(d:V)^α):=by
    simp only [pow_zero,one_mul]; rw [rpow_sub hdp,rp1]; field_simp [hdp.ne',(rp hdp α).ne']
   rw [hrew]; exact le_mul_of_one_le_right (by positivity) h1
  have heul:=hCt0 Pz (fun p hp=>(mf.mp hp).2) (fun p hp=>(mI.mp (mf.mp hp).1).2.trans (Nat.floor_mono hzx)) hαp.le (oDl (by norm_num) hlz4)
   Dm (fsF _ _) (fun d hd p hp=>mf.mpr ⟨mI.mpr ⟨(ppf hp).one_le,(nlf (by linarith)).mpr ((mf.mp hd).2.2.2 p hp)⟩,ppf hp⟩)
  simp only [pow_zero,one_mul] at heul hrk
  have hps:(∑ p∈Pz,(ρ p:V)/(p:V)^(1 - α))<=log (log x)+C₂+2+2*C1:=by
   have htp:∀ p∈Pz,(ρ p:V)/(p:V)^(1 - α)<=(ρ p:V)/(p:V)+(2/log z)*((ρ p:V)*log (p:V)/(p:V)):=fun p hp=>by
    have hpr:=(mf.mp hp).2; have hpp:(0:V)<(p:V):=by exact_mod_cast hpr.pos
    have hu1:α*log (p:V)<=1:=by
     dsimp [α];rw [one_div_mul_eq_div,div_le_one hlzp]
     exact lll hpp ((by exact_mod_cast (mI.mp (mf.mp hp).1).2:(p:V)<=(⌊z⌋₊:V)).trans (nfl (by linarith)))
    have hpα:(p:V)^α - 1<=2*(α*log (p:V)):=by
     rw [rpd hpp,mCm (log (p:V)) α];exact exp_sub_one_le_two_mul (mn hαp.le (lnn (by exact_mod_cast hpr.one_le))) hu1
    rw [rpow_sub hpp,rp1,div_div_eq_mul_div,mul_div_right_comm]
    exact (mll (by linarith:(p:V)^α<=1+2*(α*log (p:V))) (dn (cn _) hpp.le)).trans_eq (by dsimp [α];ring)
   have hsum:=(sls htp).trans_eq (by rw [sA,← sm])
   have hM2':=(aLe.mp (hC₂ z hz2)).2; have hM1':=(aLe.mp (hC1 z (by linarith))).2
   have hll:log (log z)<=log (log x):=lll hlzp (lll (exp_pos _) hzx)
   have h2:(2/log z)*(log z+C1)<=2+2*C1:=by rw [show (2/log z)*(log z+C1)=2+2*C1/log z by field_simp [hlzp.ne']]; linarith [div_le_self (by positivity:(0:V)<=2*C1) (by linarith:1<=log z)]
   linarith [mll (by linarith:∑ p∈Pz,(ρ p:V)*log (p:V)/(p:V)<=log z+C1) (by positivity:(0:V)<=2/log z)]
  have hxp:x^(-α/3)=(log x)^(-(1/(3*h))):=by rw [rpd hx0,rpd hlxp];congr 1;dsimp [α];rw [hlz_eq];field_simp [hhp.ne',hllxp.ne',hlxp.ne']
  have heb:exp (∑ p∈Pz,(ρ p:V)/(p:V)^(1 - α))<=exp (C₂+2+2*C1)*log x:=
   (eLe.mpr (show ∑ p∈Pz,(ρ p:V)/(p:V)^(1 - α)<=log (log x)+(C₂+2+2*C1) by linarith)).trans_eq (by rw [exp_add,exp_log hlxp];ring)
  have hcomb:=(hcs.trans (mll (hrk.trans (mll (heul.trans (mll heb hCt0p.le)) (by positivity))) (by positivity)))
  refine hcomb.trans_eq ?_; rw [hxp]; dsimp [C_cnt]
  have hl1:log x*(log x)^(-(1/(3*h)))=(log x)^(1 - 1/(3*h)):=by
   conv_lhs => arg 1; rw [← rp1 (log x)]
   rw [← rpa hlxp,sub_eq_add_neg]
  rw [← hl1]; ring
 have hcs:=sum_mul_le_sqrt_mul_sqrt T (fun n=>(z126 (val n):V)^((3:V)/2)) (fun _=>(1:V))
 simp only [mul_one,one_pow,sCt,nSm] at hcs
 have hsq:(∑ n∈T,((z126 (val n):V)^((3:V)/2))^2)<=C_W*x*(log x)^K1:=
  ((sls fun n _=>by
    rw [← rnc _ 2,← rmul (cn _),show (3:V)/2*(2:ℕ)=3 by norm_num,show (3:V)=(3:ℕ) by norm_num,rnc]
    exact pL (cn _) (by exact_mod_cast z33 (val n)) 3).trans (sln (fsF _ _) fun _ _ _=>by positivity)).trans (hWolke x hxXW)
 have hpl1:(log x)^K1*(log x)^(1 - 1/(3*h))<=1:=by
  rw [← rnc,← rpa hlxp]; refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
  have h1:3*((K1:V)+1)<=1/h:=by rw [lDi hhp]; have:=mll hh2 (by positivity:0<=3*((K1:V)+1)); rwa [mul_one_div_cancel (by positivity)] at this
  have h2:(K1:V)+1<=1/(3*h):=by rw [show (1:V)/(3*h)=(1/h)/3 by ring,lDi (by norm_num)];linarith
  linarith
 have hpr:(∑ n∈T,((z126 (val n):V)^((3:V)/2))^2)*(T.card:V)<=(C_W*C_cnt)*x^2:=by
  have h1:=(mLm hsq hcardT (cn _) (by positivity)).trans_eq (show C_W*x*(log x)^K1*(C_cnt*x*(log x)^(1 - 1/(3*h)))=(C_W*C_cnt*x^2)*((log x)^K1*(log x)^(1 - 1/(3*h))) by ring)
  exact h1.trans ((mll hpl1 (by dsimp [C_cnt];positivity)).trans_eq (by ring))
 exact (hcs.trans_eq (sqrt_mul (sN fun _ _=>sq_nonneg _) _).symm).trans ((sqrt_le_sqrt hpr).trans_eq (by rw [sqrt_mul (by dsimp [C_cnt];positivity),sqrt_sq hx0.le]))

set_option maxHeartbeats 400000 in
lemma z105 {val ρ:ℕ->ℕ} {g C_pow:ℕ} {h:V} (hg:2<=g) (hCpow:1<=C_pow) (hhp:0 < h) (hval_pos:∀ n:ℕ,1<=val n)
    (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g)
    (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow)
    (hcnt_abs:∀ (N m:ℕ),1<=m -> |(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V) - (N:V)*(ρ m:V)/(m:V)| <= (ρ m:V))
    (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1)
    (hM_prod:∃ c₁:V,0 < c₁/\∀ z:V,(max (g+2) 3:V)<=z->c₁*log z<=∏ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(1 - (ρ p:V)/(p:V))⁻¹)
    (hPf_prod:∃ C_pf:V,0 < C_pf/\∀ x:V,16<=x->∀ a:ℕ,1<=a->(a:V)<=x->(∏ p∈a.primeFactors.filter (fun p=>g < p),(1 - (ρ p:V)/(p:V))⁻¹)<=C_pf*log (log x)) :
    ∃ (C_sieve C_err X_s:V),0 < C_sieve/\0 < C_err/\16<=X_s/\∀ x:V,X_s<=x ->
     let z:=exp (h*log x/log (log x))
     ∀ a d:ℕ,1<=a->(a:V)<=x^((1:V)/3)->(∀ p∈a.primeFactors,(p:V)<=z)->1<=d->(d:V)<=x^((1:V)/3)->(∀ p∈d.primeFactors,z < (p:V))->
      (((Icc 1 ⌊x⌋₊).filter (fun n=>z128 z (val n)=a/\d ∣ z130 z (val n))).card:V)<=C_sieve*(x*(log (log x))^2/log x)*((ρ a:V)/(a:V))*((ρ d:V)/(d:V))+C_err*x^((7:V)/48):=by
 obtain ⟨C1,hC1p,hC1⟩:=hM1; obtain ⟨c₁,hc1p,hc₁⟩:=hM_prod; obtain ⟨C_pf,hCpfp,hCpf⟩:=hPf_prod
 let ε_e:V:=1/(48*(C_pow:V))
 have hεp:0<ε_e:=by dsimp [ε_e];positivity
 obtain ⟨C_ε,hCεp,hCε⟩:=z81 hεp
 let C_sieve:V:=2*C_pf/(c₁*h); let C_err:V:=C_ε^C_pow*C_ε^C_pow+1
 let M_ll:V:=max 1 (16*h*(2+2*C1+log 2)); let L_z:V:=max 1 (log (max (g+2) 3:V))
 let L_s:V:=max (exp M_ll) ((L_z/h)^2+16); let X_s:V:=max 16 (exp L_s)
 refine ⟨C_sieve,C_err,X_s,by dsimp [C_sieve];positivity,by dsimp [C_err];positivity,lml _ _,?_⟩
 intro x hx z a d ha1 ha_le ha_pf hd1 hd_le hd_pf
 have hx16:16<=x:=(lml _ _).trans hx; have hx0:0<x:=by linarith
 have hlxL:L_s<=log x:=by rw [← log_exp L_s];exact lll (exp_pos _) ((lmr _ _).trans hx)
 have hlx16:16<=log x:=lTr (by linarith [sq_nonneg (L_z/h), lmr (exp M_ll) ((L_z/h)^2+16)]) hlxL
 have hlxp:0<log x:=by linarith
 have hllM:M_ll<=log (log x):=by rw [← log_exp M_ll];exact lll (exp_pos _) ((lml _ _).trans hlxL)
 have hll1:1<=log (log x):=(lml _ _).trans hllM; have hllp:0<log (log x):=by linarith
 have hlz_eq:log z=h*log x/log (log x):=log_exp _
 have hlzLz:L_z<=log z:=by
  have hLz:0<L_z:=lTl zero_lt_one (lml _ _)
  rw [hlz_eq,lDi hllp]
  have hs:L_z/h<=sqrt (log x):=(le_sqrt (by positivity) hlxp.le).mpr (by linarith [(lmr _ _).trans hlxL])
  have hm:=mll (mlr hs (sqrt_nonneg (log x))) hhp.le
  rw [mul_self_sqrt hlxp.le,show h*(L_z/h*sqrt (log x))=L_z*sqrt (log x) by field_simp [hhp.ne']] at hm
  nlinarith [log_log_le_sqrt hlxp]
 have hlz1:1<=log z:=(lml _ _).trans hlzLz; have hlzp:0<log z:=by linarith
 have hze:exp 1<=z:=(log_le_log_iff (exp_pos 1) (exp_pos _)).mp (by rw [log_exp];exact hlz1)
 have hzmax:(max (g+2) 3:V)<=z:=(log_le_log_iff (by positivity) (exp_pos _)).mp ((lmr _ _).trans hlzLz)
 let N:ℕ:=⌊x⌋₊; let y:V:=x^((1:V)/16)
 have hy1:1<=y:=one_le_rpow (by linarith) (by norm_num)
 let P_set:=(Icc (g+1) ⌊z⌋₊).filter (fun p=>p.Prime/\¬ p ∣ a/\0 < ρ p)
 let P:ℕ:=∏ p∈P_set,p
 have hPp:=prod_primes_sqf_pf (P_set:=P_set) fun p hp=>(mf.mp hp).2.1
 have hcop_ad:Nat.Coprime a d:=Nat.coprime_iff_gcd_eq_one.mpr (by
  by_contra hne; let p:=(Nat.gcd a d).minFac; have hp:=Nat.minFac_prime hne
  linarith [ha_pf p (nmp.mpr ⟨hp,dTr (Nat.minFac_dvd _) (Nat.gcd_dvd_left a d),by omega⟩),
   hd_pf p (nmp.mpr ⟨hp,dTr (Nat.minFac_dvd _) (Nat.gcd_dvd_right a d),by omega⟩)])
 have hcop_Pad:Nat.Coprime P (a*d):=Nat.Coprime.prod_left fun p hp=>by
  rw [mf,mI] at hp
  exact (hp.2.1.coprime_iff_not_dvd.mpr hp.2.2.1).mul_right (hp.2.1.coprime_iff_not_dvd.mpr fun hdv=>by
   linarith [hd_pf p (nmp.mpr ⟨hp.2.1,hdv,by omega⟩), (by exact_mod_cast hp.1.2:(p:V)<=(⌊z⌋₊:V)).trans (nfl (exp_pos _).le)])
 let Aad:=(Icc 1 N).filter (fun n=>a*d ∣ val n)
 let nu_fn:ArithmeticFunction V:=⟨fun e=>if e=0 then 0 else (ρ e:V)/(e:V),by simp⟩
 have hnum:nu_fn.IsMultiplicative:=⟨by simp [nu_fn,hρ1],fun {m n} hc=>by
  by_cases hm0:m=0; · simp [nu_fn,hm0]
  by_cases hn0:n=0; · simp [nu_fn,hn0]
  simp only [nu_fn,ArithmeticFunction.coe_mk,if_neg (mul_ne_zero hm0 hn0),if_neg hm0,if_neg hn0]
  rw [hρ_mult m n hc,ncm,ncm];ring⟩
 let s:BoundingSieve:={
  support:=Aad.image val, prodPrimes:=P, prodPrimes_squarefree:=hPp.1,
  weights:=fun v=>((Aad.filter (fun n=>val n=v)).card:V), weights_nonneg:=fun _=>cn _,
  totalMass:=(N:V)*(ρ (a*d):V)/((a*d:ℕ):V), nu:=nu_fn, nu_mult:=hnum,
  nu_pos_of_prime:=fun p hp hdv=>by
   have hm:p∈P_set:=hPp.2 ▸ nmp.mpr ⟨hp,hdv,hPp.1.ne_zero⟩
   simp only [nu_fn,ArithmeticFunction.coe_mk,if_neg hp.ne_zero]
   exact div_pos (by exact_mod_cast (mf.mp hm).2.2.2) (by exact_mod_cast hp.pos),
  nu_lt_one_of_prime:=fun p hp hdv=>by
   have hm:p∈P_set:=hPp.2 ▸ nmp.mpr ⟨hp,hdv,hPp.1.ne_zero⟩
   simp only [nu_fn,ArithmeticFunction.coe_mk,if_neg hp.ne_zero]; rw [div_lt_one (by exact_mod_cast hp.pos)]
   exact_mod_cast lLt (hρ_prime p hp) (by have:=(mI.mp (mf.mp hm).1).1;omega) }
 have hfib_eq:∀ (Q:ℕ->Prop) [DecidablePred Q], (∑ v∈s.support,if Q v then s.weights v else 0)=((Aad.filter (fun n=>Q (val n))).card:V):=fun Q _=>by
  dsimp [s]; rw [← sFt,card_eq_sum_card_fiberwise (t:=(Aad.image val).filter Q) (f:=val) fun n hn=>mf.mpr ⟨mem_image_of_mem val (mf.mp hn).1,(mf.mp hn).2⟩,Nat.cast_sum]
  exact sc rfl fun v hv=>by congr 2;ext n;simp only [mf];exact ⟨fun ⟨h,rfl⟩=>⟨⟨h,(mf.mp hv).2⟩,rfl⟩,fun ⟨⟨h,_⟩,rfl⟩=>⟨h,rfl⟩⟩
 have hNad:(((Icc 1 N).filter (fun n=>z128 z (val n)=a/\d ∣ z130 z (val n))).card:V)<=s.siftedSum:=by
  rw [BoundingSieve.siftedSum,hfib_eq (Nat.Coprime P)]
  refine Nat.cast_le.mpr (cLc fun n hn=>?_)
  obtain ⟨hnI,hsm,hdv⟩:=mf.mp hn; obtain ⟨hmul,_,_,hb1,_,hbpf⟩:=z58 z (hval_pos n)
  refine mf.mpr ⟨mf.mpr ⟨hnI,by rw [← hmul,hsm];exact nMd a hdv⟩,Nat.Coprime.prod_left fun p hp=>?_⟩
  rw [mf,mI] at hp; refine hp.2.1.coprime_iff_not_dvd.mpr fun hdv'=>?_
  rw [← hmul,hsm] at hdv'
  rcases hp.2.1.dvd_mul.mp hdv' with h1|h2
  · exact hp.2.2.1 h1
  · linarith [hbpf p (nmp.mpr ⟨hp.2.1,h2,by omega⟩), (by exact_mod_cast hp.1.2:(p:V)<=(⌊z⌋₊:V)).trans (nfl (exp_pos _).le)]
 obtain ⟨hSp,hselb⟩:=z52 s hy1
 let D_y:=P.divisors.filter (fun (e:ℕ)=>(e:V)<=y)
 let S:=∑ l∈D_y,s.selbergTerms l
 have hS_ge:(c₁*h/(2*C_pf))*(log x/(log (log x))^2)<=S:=by
  have hrk:y^(-(1/log z))*exp (2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z)<=1/2:=by
   have hsp:(∑ p∈P.primeFactors,s.nu p*log (p:V))<=log z+C1:=by
    have hsub:P.primeFactors ⊆ (Icc 1 ⌊z⌋₊).filter Nat.Prime:=by rw [hPp.2];exact fun p hp=>by rw [mf,mI] at hp;exact mf.mpr ⟨mI.mpr ⟨hp.2.1.one_le,hp.1.2⟩,hp.2.1⟩
    rw [sc rfl fun p hp=>show s.nu p*log (p:V)=(ρ p:V)*log (p:V)/(p:V) by simp only [s,nu_fn,ArithmeticFunction.coe_mk,if_neg (ppf hp).ne_zero];ring]
    have hle:=sln (f:=fun p=>(ρ p:V)*log (p:V)/(p:V)) hsub fun p hp _=>dn (mn (cn _) (lnn (by exact_mod_cast (mf.mp hp).2.one_le:(1:V)<=(p:V)))) (cn _)
    linarith [(aLe.mp (hC1 z (lTr (by linarith [a1e (1:V)]) hze))).2]
   have hea:2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z<=2+2*C1:=by
    have h1:2*(log z+C1)/log z=2+2*C1/log z:=by field_simp [hlzp.ne']
    linarith [ddr (by linarith:2*(∑ p∈P.primeFactors,s.nu p*log (p:V))<=2*(log z+C1)) hlzp.le, div_le_self (by positivity:(0:V)<=2*C1) hlz1]
   have hyp:y^(-(1/log z))=exp (-(log (log x)/(16*h))):=by dsimp [y];rw [← rmul hx0.le,rpd hx0,hlz_eq];congr 1;field_simp [hhp.ne',hllp.ne',hlxp.ne']
   rw [hyp,← exp_add]
   have hllb:2+2*C1+log 2<=log (log x)/(16*h):=by rw [lDi (by positivity)]; linarith [(lmr (1:V) _).trans hllM]
   exact (eLe.mpr (show -(log (log x)/(16*h))+2*(∑ p∈P.primeFactors,s.nu p*log (p:V))/log z<=-log 2 by linarith)).trans_eq (by rw [exp_neg,exp_log (by norm_num),one_div])
  have hPz:∀ p∈P.primeFactors,(p:V)<=z:=fun p hp=>by rw [hPp.2,mf,mI] at hp;exact (by exact_mod_cast hp.1.2:(p:V)<=(⌊z⌋₊:V)).trans (nfl (exp_pos _).le)
  have hR:=z76 s hy1 hze hPz hrk
  have hpall:(∏ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(1 - (ρ p:V)/(p:V))⁻¹)<=(∏ p∈P.primeFactors,(1 - s.nu p)⁻¹)*(C_pf*log (log x)):=by
   let Qa:=(Icc (g+1) ⌊z⌋₊).filter Nat.Prime
   rw [← pFm Qa (fun p=>¬ p ∣ a)]
   have hf1:(∏ p∈Qa.filter (fun p=>¬ p ∣ a),(1 - (ρ p:V)/(p:V))⁻¹)=∏ p∈P.primeFactors,(1 - s.nu p)⁻¹:=by
    rw [hPp.2,← prod_subset (s₁:=P_set) (fun p hp=>by simp only [P_set,Qa,mf] at hp ⊢;exact ⟨⟨hp.1,hp.2.1⟩,hp.2.2.1⟩)]
    · exact prod_congr rfl fun p hp=>by simp only [s,nu_fn,ArithmeticFunction.coe_mk,if_neg (mf.mp hp).2.1.ne_zero]
    · intro p hp hnot; simp only [P_set,Qa,mf] at hp hnot
      have h0:ρ p=0:=by by_contra hne;exact hnot ⟨hp.1.1,hp.1.2,hp.2,nPos hne⟩
      simp [h0]
   have hf2:(∏ p∈Qa.filter (fun p=>¬ ¬ p ∣ a),(1 - (ρ p:V)/(p:V))⁻¹)<=C_pf*log (log x):=by
    have hsub:Qa.filter (fun p=>¬ ¬ p ∣ a) ⊆ a.primeFactors.filter (fun p=>g < p):=fun p hp=>by
     simp only [Qa,mf,mI,not_not] at hp; exact mf.mpr ⟨nmp.mpr ⟨hp.1.2,hp.2,by omega⟩,by omega⟩
    have hge1:∀ p∈a.primeFactors.filter (fun p=>g < p),(1:V)<=(1 - (ρ p:V)/(p:V))⁻¹:=fun p hp=>by
     rw [mf] at hp; have hpr:=ppf hp.1
     exact (one_le_inv₀ (sPs.mpr ((div_lt_one (by exact_mod_cast hpr.pos)).mpr (by exact_mod_cast lLt (hρ_prime p hpr) hp.2)))).mpr (by linarith [show (0:V)<=(ρ p:V)/(p:V) by positivity])
    have hle:(∏ p∈Qa.filter (fun p=>¬ ¬ p ∣ a),(1 - (ρ p:V)/(p:V))⁻¹)<=∏ p∈a.primeFactors.filter (fun p=>g < p),(1 - (ρ p:V)/(p:V))⁻¹:=by
     rw [← prod_sdiff hsub]
     exact le_mul_of_one_le_left (prod_nonneg fun p hp=>by linarith [hge1 p (hsub hp)])
      ((prod_const_one (s:=a.primeFactors.filter (fun p=>g < p) \ Qa.filter (fun p=>¬ ¬ p ∣ a))).symm.trans_le (pLp (fun _ _=>zero_le_one) fun p hp=>hge1 p (mSd.mp hp).1))
    exact hle.trans (hCpf x hx16 a ha1 (ha_le.trans ((rlex (by linarith) (by norm_num)).trans_eq (rp1 x))))
   rw [hf1]; exact mll hf2 (prod_nonneg fun p hp=>inv_nonneg.mpr (sPs.mpr (s.nu_lt_one_of_prime p (ppf hp) (dpf hp))).le)
  have hpg:(c₁*h/C_pf)*(log x/(log (log x))^2)<=∏ p∈P.primeFactors,(1 - s.nu p)⁻¹:=by
   have h2:=(hc₁ z hzmax).trans hpall; rw [hlz_eq] at h2
   have hd:=ddr h2 (mul_pos hCpfp hllp).le; rw [mul_div_cancel_right₀ _ (mul_pos hCpfp hllp).ne'] at hd
   exact lTr (le_of_eq (by field_simp [hCpfp.ne',hllp.ne'])) hd
  exact ((by ring:(c₁*h/(2*C_pf))*(log x/(log (log x))^2)=(1/2:V)*((c₁*h/C_pf)*(log x/(log (log x))^2))) ▸ mll hpg (by norm_num)).trans hR
 have hmain:s.totalMass/S<=C_sieve*(x*(log (log x))^2/log x)*((ρ a:V)/(a:V))*((ρ d:V)/(d:V)):=by
  have htm:s.totalMass<=x*((ρ a:V)/(a:V))*((ρ d:V)/(d:V)):=by
   dsimp [s]; rw [hρ_mult a d hcop_ad,ncm,ncm]
   have h1:=mlr (nfl hx0.le) (show (0:V)<=((ρ a:V)/(a:V))*((ρ d:V)/(d:V)) by positivity)
   calc (N:V)*((ρ a:V)*(ρ d:V))/((a:V)*(d:V))=(N:V)*(((ρ a:V)/(a:V))*((ρ d:V)/(d:V))):=by ring
    _ <= x*(((ρ a:V)/(a:V))*((ρ d:V)/(d:V))):=h1
    _ = _:=by ring
  have hd:=div_le_div₀ (by positivity) htm (show 0<(c₁*h/(2*C_pf))*(log x/(log (log x))^2) by positivity) hS_ge
  refine hd.trans_eq ?_; dsimp [C_sieve]; field_simp [hc1p.ne',hhp.ne',hCpfp.ne',hlxp.ne',hllp.ne']
 have herr:(∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|)<=C_err*x^((7:V)/48):=by
  have hρ_bd:∀ {m:ℕ} {c:V},1<=m->(m:V)<=x^c->(ρ m:V)<=C_ε^C_pow*x^(c/48):=fun {m c} hm1 hmc=>by
   have h1:=((show (ρ m:V)<=(m.divisors.card:V)^C_pow by exact_mod_cast z120 hρ1 hρ_mult hρ_pp hm1).trans (pL (cn _) (hCε m hm1) C_pow)).trans_eq (mul_pow _ _ _)
   exact h1.trans ((mll (pL (by positivity) (rle (cn _) hmc hεp.le) C_pow) (by positivity)).trans_eq
    (by congr 1;rw [← rnc,← rmul (by positivity),← rmul hx0.le];congr 1;dsimp [ε_e];field_simp [(ncp.mpr hCpow).ne']))
  have hρ_ad:(ρ (a*d):V)<=C_ε^C_pow*x^((1:V)/72):=
   (hρ_bd (c:=(2:V)/3) (Nat.mul_pos (by omega) (by omega)) (by rw [ncm];exact (mLm ha_le hd_le (cn _) (by positivity)).trans_eq (by rw [← rpa hx0];norm_num))).trans_eq (by norm_num)
  have hrem:∀ e:ℕ,e ∣ P->|s.rem e|<=(ρ e:V)*(ρ (a*d):V):=fun e heP=>by
   have he0:e ≠ 0:=nZd hPp.1.ne_zero heP; have hce:=hcop_Pad.coprime_dvd_left heP
   have hms:s.multSum e=(((Icc 1 N).filter (fun n=>e*(a*d) ∣ val n)).card:V):=by
    rw [BoundingSieve.multSum,hfib_eq (e∣·)]; congr 2; ext n; simp only [Aad,mf]
    exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨h1,hce.mul_dvd_of_dvd_of_dvd h3 h2⟩,fun ⟨h1,h2⟩=>⟨⟨h1,dTr (dvd_mul_left _ _) h2⟩,dTr (dMR _ _) h2⟩⟩
   have hnm:s.nu e*s.totalMass=(N:V)*(ρ (e*(a*d)):V)/((e*(a*d):ℕ):V):=by
    simp only [s,nu_fn,ArithmeticFunction.coe_mk,if_neg he0]; rw [hρ_mult e (a*d) hce]; simp only [ncm,div_eq_mul_inv,mul_inv]; ring
   rw [BoundingSieve.rem,hms,hnm]
   exact (hcnt_abs N (e*(a*d)) (Nat.mul_pos (nPos he0) (Nat.mul_pos (by omega) (by omega)))).trans_eq (by rw [hρ_mult e (a*d) hce,ncm])
  have htm:∀ d₁∈D_y,∀ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|<=C_err*x^((1:V)/48):=fun d₁ h₁ d₂ h₂=>by
   have hd1:=dmd (mf.mp h₁).1; have hd2:=dmd (mf.mp h₂).1; have hlcm:=Nat.lcm_dvd hd1 hd2
   have hl1:1<=Nat.lcm d₁ d₂:=nPos (nZd hPp.1.ne_zero hlcm)
   have hll:((Nat.lcm d₁ d₂:ℕ):V)<=x^((1:V)/8):=
    ((show ((Nat.lcm d₁ d₂:ℕ):V)<=(d₁:V)*(d₂:V) by exact_mod_cast nld (Nat.mul_pos (nPos (nZd hPp.1.ne_zero hd1)) (nPos (nZd hPp.1.ne_zero hd2))) (Nat.lcm_dvd_mul d₁ d₂)).trans
     (mLm (mf.mp h₁).2 (mf.mp h₂).2 (cn _) (by positivity))).trans_eq (by dsimp [y];rw [← rpa hx0];norm_num)
   have hρl:(ρ (Nat.lcm d₁ d₂):V)<=C_ε^C_pow*x^((1:V)/384):=(hρ_bd hl1 hll).trans_eq (by norm_num)
   have hxp:x^((1:V)/384)*x^((1:V)/72)<=x^((1:V)/48):=by rw [← rpa hx0];exact rlex (by linarith) (by norm_num)
   have h1:=((hrem _ hlcm).trans (mLm hρl hρ_ad (cn _) (by positivity))).trans_eq
    (show (C_ε^C_pow*x^((1:V)/384))*(C_ε^C_pow*x^((1:V)/72))=(C_ε^C_pow*C_ε^C_pow)*(x^((1:V)/384)*x^((1:V)/72)) by ring)
   have h2:=h1.trans (mll hxp (by positivity))
   exact h2.trans (mlr (by dsimp [C_err];linarith) (rp hx0 _).le)
  have hDy:(D_y.card:V)<=x^((1:V)/16):=
   (show (D_y.card:V)<=(⌊y⌋₊:V) by exact_mod_cast (cLc fun e he=>by rw [mf,nmd] at he;exact mI.mpr ⟨nPos (nZd he.1.2 he.1.1),(nlf (by positivity)).mpr he.2⟩).trans (by simp)).trans (nfl (by positivity))
  have h1:(∑ d₁∈D_y,∑ d₂∈D_y,|s.rem (Nat.lcm d₁ d₂)|)<=((D_y.card:V)*(D_y.card:V))*(C_err*x^((1:V)/48)):=
   (sls fun d₁ h₁=>sls fun d₂ h₂=>htm d₁ h₁ d₂ h₂).trans_eq (by simp only [sCt,nSm];ring)
  exact h1.trans ((mlr (mLm hDy hDy (cn _) (by positivity)) (by positivity)).trans_eq (by rw [show x^((1:V)/16)*x^((1:V)/16)*(C_err*x^((1:V)/48))=C_err*(x^((1:V)/16)*x^((1:V)/16)*x^((1:V)/48)) by ring,← rpa hx0,← rpa hx0];congr 2;norm_num))
 exact hNad.trans (hselb.trans (aLa hmain herr))

set_option maxHeartbeats 600000 in
theorem z92 {val ρ:ℕ->ℕ} {g C_f C_pow:ℕ} (hg:2<=g) (hCf:1<=C_f) (hCpow:1<=C_pow)
    (hval_pos:∀ n:ℕ,1<=val n) (hval_le:∀ n:ℕ,1<=n->val n<=C_f*n^g)
    (hρ1:ρ 1=1) (hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b) (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g)
    (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow)
    (hcnt_abs:∀ (N m:ℕ),1<=m -> |(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V) - (N:V)*(ρ m:V)/(m:V)| <= (ρ m:V))
    (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1)
    (hM2:∃ C₂:V,0 < C₂/\∀ x:V,2<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V)) - log (log x)| <= C₂)
    (hM_prod:∃ c₁:V,0 < c₁/\∀ z:V,(max (g+2) 3:V)<=z->c₁*log z<=∏ p∈(Icc (g+1) ⌊z⌋₊).filter Nat.Prime,(1 - (ρ p:V)/(p:V))⁻¹)
    (hPf_prod:∃ C_pf:V,0 < C_pf/\∀ x:V,16<=x->∀ a:ℕ,1<=a->(a:V)<=x->(∏ p∈a.primeFactors.filter (fun p=>g < p),(1 - (ρ p:V)/(p:V))⁻¹)<=C_pf*log (log x))
    (hLemma22:∃ C22:V,0 < C22/\∀ x:V,exp 1<=x->(∑ n∈Icc 1 ⌊x⌋₊,((z126 n:V)^((3:V)/2))*(ρ n:V)/(n:V))<=C22*(log x)^((2:V)^((3:V)/2) - 29/20)) :
    ∃ (C_T:V) (M_T:ℕ) (X_T:V),0 < C_T/\16<=X_T/\∀ x:V,X_T<=x->(∑ n∈Icc 1 ⌊x⌋₊,(z126 (val n):V)^((3:V)/2))<=C_T*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
 have hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N:V)/(m:V)+1)*(ρ m:V):=fun N m hm=>by
  linarith [(aLe.mp (hcnt_abs N m hm)).2, show (N:V)*(ρ m:V)/(m:V)+(ρ m:V)=((N:V)/(m:V)+1)*(ρ m:V) by ring]
 obtain ⟨K1,C_W,X_W,hCWp,_,hWolke⟩:=z87 hg hval_pos hval_le hρ1 hρ_mult hρ_pp hcnt_le hM2
 let h:V:=min (1/100) (1/(3*((K1:V)+1)))
 have hhp:0<h:=lt_min (by norm_num) (by positivity)
 obtain ⟨C_sm,X_sm,hCsmp,hXsm,hSmooth⟩:=z55 hCWp hval_pos hρ1 hρ_mult hρ_pp hWolke hcnt_le hM1 hM2 hhp (min_le_left _ _) (min_le_right _ _)
 obtain ⟨C_sieve,C_err,X_s,hCsp,hCep,_,hSieveAD⟩:=z105 hg hCpow hhp hval_pos hρ1 hρ_mult hρ_prime hρ_pp hcnt_abs hM1 hM_prod hPf_prod
 let k:ℕ:=3*g+1; let u:ℕ:=4*k*2
 obtain ⟨Ctu,hCtup,hCtu⟩:=z29 (M:=u) hρ1 hρ_mult hρ_pp z73
 obtain ⟨C₂,_,hC₂⟩:=hM2; obtain ⟨C22,hC22p,hC22⟩:=hLemma22
 let ε_w:V:=1/(48*((u:V)+2)); have hεp:0<ε_w:=by dsimp [ε_w];positivity
 obtain ⟨C_w,hCwp,hCw⟩:=z81 hεp
 let M_T:ℕ:=2+2^u; let C_rough:V:=Ctu*(exp (2*C₂)/h)^(2^u)
 let C_main:V:=(k:V)^(2*k*2)*C_sieve*C22*C_rough; let C_errmain:V:=(k:V)^(2*k*2)*(C_w^2*C_w^u*C_err)
 let C_T:V:=C_sm+C_main+C_errmain; let L_t:V:=max (exp 1) ((1/h)^2+16)
 let X_T:V:=max (max X_sm X_s) (max ((C_f:V)^3) (exp L_t))
 have hXT16:16<=X_T:=lTr ((lmr X_W 16).trans hXsm) ((lml _ _).trans (lml _ _))
 refine ⟨C_T,M_T,X_T,by dsimp [C_T,C_main,C_rough,C_errmain,k];positivity,hXT16,fun x hx=>?_⟩
 have hxsm:X_sm<=x:=((lml _ _).trans (lml _ _)).trans hx
 have hxs:X_s<=x:=((lmr _ _).trans (lml _ _)).trans hx
 have hxCf3:(C_f:V)^3<=x:=((lml _ _).trans (lmr _ _)).trans hx
 have hx16:16<=x:=hXT16.trans hx; have hx0:0<x:=by linarith
 have hlxL:L_t<=log x:=by rw [← log_exp L_t];exact lll (exp_pos _) (((lmr _ _).trans (lmr _ _)).trans hx)
 have hlxe:exp 1<=log x:=(lml _ _).trans hlxL; have hlxp:0<log x:=lTl (exp_pos 1) hlxe
 have hll1:1<=log (log x):=by rw [← log_exp 1];exact lll (exp_pos 1) hlxe
 have hllp:0<log (log x):=by linarith
 have hγp:0<(2:V)^((3:V)/2) - 29/20 - 1:=by
  have h8:(8:V)=((2:V)^((3:V)/2))^2:=by rw [← rnc,← rmul (by norm_num)];norm_num
  nlinarith [rp (by norm_num:(0:V)<2) ((3:V)/2), show ((282:V)/100)^2<8 by norm_num]
 have hpg1:1<=(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hll1) (one_le_rpow (by linarith [a1e (1:V)]) hγp.le)
 let z:V:=exp (h*log x/log (log x)); have hlz_eq:log z=h*log x/log (log x):=log_exp _
 have hlz1:1<=log z:=by
  rw [hlz_eq,one_le_div hllp]
  have hs:1/h<=sqrt (log x):=(le_sqrt (by positivity) hlxp.le).mpr (by linarith [(lmr _ _).trans hlxL])
  have hm:=mll (mlr hs (sqrt_nonneg (log x))) hhp.le
  rw [mul_self_sqrt hlxp.le,show h*(1/h*sqrt (log x))=sqrt (log x) by field_simp [hhp.ne']] at hm
  linarith [log_log_le_sqrt hlxp]
 have hz2:2<=z:=(log_le_log_iff (by norm_num) (exp_pos _)).mp (by linarith [(log_lt_iff_lt_exp (by norm_num:(0:V)<2)).mpr (by linarith [exp_one_gt_d9])])
 have hzx:z<=x:=(log_le_log_iff (exp_pos _) hx0).mp (by rw [hlz_eq];have:=min_le_left (1/100:V) (1/(3*((K1:V)+1)));nlinarith [div_le_self (by positivity:0<=h*log x) hll1])
 rw [← sFa (Icc 1 ⌊x⌋₊) (fun n=>x^((1:V)/3) < (z128 z (val n):V))]
 have hTail:(∑ n∈(Icc 1 ⌊x⌋₊).filter (fun n=>x^((1:V)/3) < (z128 z (val n):V)),(z126 (val n):V)^((3:V)/2))<=C_sm*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=
  ((hSmooth x hxsm).trans (le_mul_of_one_le_right (by positivity) hpg1)).trans_eq (by ring)
 let Sm:=(Icc 1 ⌊x⌋₊).filter (fun n=>¬ x^((1:V)/3) < (z128 z (val n):V))
 let As:=(Icc 1 ⌊x^((1:V)/3)⌋₊).filter (fun (a:ℕ)=>∀ p∈a.primeFactors,(p:V)<=z)
 let Ds:=(Icc 1 ⌊x^((1:V)/3)⌋₊).filter (fun (d:ℕ)=>∀ p∈d.primeFactors,z < (p:V))
 have hSw:(∑ n∈Sm,(z126 (val n):V)^((3:V)/2))<=(k:V)^(2*k*2)*∑ a∈As,(z126 a:V)^((3:V)/2)*∑ d∈Ds,((d.divisors.card:V)^u)*(((Icc 1 ⌊x⌋₊).filter (fun n=>z128 z (val n)=a/\d ∣ z130 z (val n))).card:V):=by
  have hpt:∀ n∈Sm,(z126 (val n):V)^((3:V)/2)<=(k:V)^(2*k*2)*∑ a∈As,(z126 a:V)^((3:V)/2)*∑ d∈Ds,if z128 z (val n)=a/\d ∣ z130 z (val n) then ((d.divisors.card:V)^u) else 0:=fun n hn=>by
   simp only [Sm,mf,mI,not_lt] at hn
   obtain ⟨hmul,_,ha1,hb1,hapf,hbpf⟩:=z58 z (hval_pos n)
   have haM:z128 z (val n)∈As:=mf.mpr ⟨mI.mpr ⟨ha1,(nlf (by positivity)).mpr hn.2⟩,hapf⟩
   have hbn:(z130 z (val n):V)<=x^((g:V)+1/3):=by
    have hCf1:(C_f:V)<=x^((1:V)/3):=by have hp:=rle (by positivity) hxCf3 (by norm_num:(0:V)<=1/3);rw [← rnc,← rmul (by positivity)] at hp;norm_num at hp;exact hp
    have h1:(z130 z (val n):V)<=(C_f:V)*(n:V)^g:=((show (z130 z (val n):V)<=(val n:V) by exact_mod_cast (Nat.le_mul_of_pos_left _ (by omega : 0 < z128 z (val n))).trans_eq hmul).trans (by exact_mod_cast hval_le n hn.1.1))
    exact (h1.trans (mLm hCf1 (pL (cn _) ((by exact_mod_cast hn.1.2:(n:V)<=(⌊x⌋₊:V)).trans (nfl hx0.le)) g) (by positivity) (by positivity))).trans_eq (by rw [← rnc,← rpa hx0];congr 1;ring)
   have hΔb:(z126 (val n):V)^((3:V)/2)<=(z126 (z128 z (val n)):V)^((3:V)/2)*((z130 z (val n)).divisors.card:V)^2:=by
    have h1:(z126 (val n):V)^((3:V)/2)<=(z126 (z128 z (val n)):V)^((3:V)/2)*((z130 z (val n)).divisors.card:V)^((3:V)/2):=by
     rw [← mul_rpow (cn _) (cn _),← ncm]; exact rle (cn _) (by exact_mod_cast (hmul ▸ z103 ha1 hb1)) (by norm_num)
    exact h1.trans (mll (by rw [← rnc];exact rlex (by exact_mod_cast card_pos.mpr ⟨1,nom.mpr (by omega)⟩) (by norm_num)) (rn (cn _) _))
   have hLan:((z130 z (val n)).divisors.card:V)^2<=(k:V)^(2*k*2)*∑ d∈(z130 z (val n)).divisors.filter (fun d=>d^k<=z130 z (val n)),((d.divisors.card:V)^u):=by
    exact_mod_cast z94 hb1 (by dsimp [k];omega) (by norm_num)
   have hsd:(∑ d∈(z130 z (val n)).divisors.filter (fun d=>d^k<=z130 z (val n)),((d.divisors.card:V)^u))<=∑ d∈Ds,if z128 z (val n)=z128 z (val n)/\d ∣ z130 z (val n) then ((d.divisors.card:V)^u) else 0:=by
    rw [← sFt]; refine sln (fun d hd=>?_) fun _ _ _=>by positivity
    rw [mf,nmd] at hd
    have hdk:(d:V)^k<=(x^((1:V)/3))^k:=((show (d:V)^k<=(z130 z (val n):V) by exact_mod_cast hd.2).trans hbn).trans_eq (by rw [← rnc,← rmul hx0.le];congr 1;dsimp [k];push_cast;ring)
    have hdx:(d:V)<=x^((1:V)/3):=by by_contra h;push Not at h;linarith [pow_lt_pow_left₀ h (by positivity) (by dsimp [k];omega : k ≠ 0)]
    exact mf.mpr ⟨mf.mpr ⟨mI.mpr ⟨nPos (nZd hd.1.2 hd.1.1),(nlf (by positivity)).mpr hdx⟩,fun p hp=>hbpf p (nmp.mpr ⟨ppf hp,dTr (dpf hp) hd.1.1,by omega⟩)⟩,rfl,hd.1.1⟩
   have hsa:=single_le_sum (f:=fun a=>(z126 a:V)^((3:V)/2)*∑ d∈Ds,if z128 z (val n)=a/\d ∣ z130 z (val n) then ((d.divisors.card:V)^u) else 0)
    (fun _ _=>mn (rn (cn _) _) (sN fun _ _=>by split_ifs <;> positivity)) haM
   exact ((hΔb.trans (mll (hLan.trans (mll hsd (by positivity))) (rn (cn _) _))).trans_eq (by ring)).trans (mll hsa (by positivity))
  have h1:(∑ n∈Sm,(z126 (val n):V)^((3:V)/2))<=(k:V)^(2*k*2)*∑ a∈As,(z126 a:V)^((3:V)/2)*∑ d∈Ds,((d.divisors.card:V)^u)*((Sm.filter (fun n=>z128 z (val n)=a/\d ∣ z130 z (val n))).card:V):=
   (sls hpt).trans_eq <| by
    rw [← sm]; congr 1; rw [sum_comm]; refine sc rfl fun a _=>by rw [← sm]; congr 1; rw [sum_comm]; exact sc rfl fun d _=>by rw [← sFt,sCt,nSm,mCm]
  exact h1.trans (mll (sls fun a _=>mll (sls fun d _=>mll (Nat.cast_le.mpr (cLc fun n hn=>by simp only [Sm,mf] at hn ⊢;exact ⟨hn.1.1,hn.2⟩)) (pNn (cn _) _)) (rn (cn _) _)) (pNn (cn _) _))
 have hPlug:(∑ a∈As,(z126 a:V)^((3:V)/2)*∑ d∈Ds,((d.divisors.card:V)^u)*(((Icc 1 ⌊x⌋₊).filter (fun n=>z128 z (val n)=a/\d ∣ z130 z (val n))).card:V)) <=
     (C_sieve*(x*(log (log x))^2/log x))*(∑ a∈As,(z126 a:V)^((3:V)/2)*((ρ a:V)/(a:V)))*(∑ d∈Ds,((d.divisors.card:V)^u)*((ρ d:V)/(d:V))) +
     (C_err*x^((7:V)/48))*(∑ a∈As,(z126 a:V)^((3:V)/2))*(∑ d∈Ds,((d.divisors.card:V)^u)):=by
  refine (sls fun a ha=>mll (sls fun d hd=>mll (hSieveAD x hxs a d (mI.mp (mf.mp ha).1).1
   ((by exact_mod_cast (mI.mp (mf.mp ha).1).2:(a:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))) (mf.mp ha).2
   (mI.mp (mf.mp hd).1).1 ((by exact_mod_cast (mI.mp (mf.mp hd).1).2:(d:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))) (mf.mp hd).2) (by positivity)) (by positivity)).trans_eq ?_
  simp_rw [mul_add,sA]; simp_rw [mul_add,sA]; congr 1
  · rw [mul_assoc,sum_mul_sum,sm];exact sc rfl fun _ _=>by rw [sm,sm];exact sc rfl fun _ _=>by ring
  · rw [mul_assoc,sum_mul_sum,sm];exact sc rfl fun _ _=>by rw [sm,sm];exact sc rfl fun _ _=>by ring
 have h13x:x^((1:V)/3)<=x:=(rlex (by linarith) (by norm_num)).trans_eq (rp1 x)
 have hA_sum:(∑ a∈As,(z126 a:V)^((3:V)/2)*((ρ a:V)/(a:V)))<=C22*(log x)^((2:V)^((3:V)/2) - 29/20):=
  ((sc rfl fun _ _=>by ring).trans_le (sln (fun a ha=>by rw [mf,mI] at ha;exact mI.mpr ⟨ha.1.1,ha.1.2.trans (Nat.floor_mono h13x)⟩) fun _ _ _=>by positivity)).trans
   (hC22 x (lTr (lt_trans exp_one_lt_d9 (by norm_num)).le hx16))
 have hD_sum:(∑ d∈Ds,((d.divisors.card:V)^u)*((ρ d:V)/(d:V)))<=C_rough*(log (log x))^(2^u):=by
  let Pr:=(Icc (⌊z⌋₊+1) ⌊x⌋₊).filter Nat.Prime
  have hDsub:Ds ⊆ Icc 1 ⌊x⌋₊:=fun d hd=>by rw [mf,mI] at hd;exact mI.mpr ⟨hd.1.1,hd.1.2.trans (Nat.floor_mono h13x)⟩
  have heul:=hCtu Pr (fun p hp=>(mf.mp hp).2) (N:=⌊x⌋₊) (fun p hp=>(mI.mp (mf.mp hp).1).2) (α:=0) le_rfl (by norm_num) Ds hDsub fun d hd p hp=>by
   have hgt:=(mf.mp hd).2 p hp
   have hpgt:⌊z⌋₊+1<=p:=by by_contra h;linarith [(by exact_mod_cast (by omega : p<=⌊z⌋₊):(p:V)<=(⌊z⌋₊:V)).trans (nfl (by linarith))]
   exact mf.mpr ⟨mI.mpr ⟨hpgt,(nld (by have:=(mI.mp (hDsub hd)).1;omega) (dpf hp)).trans (mI.mp (hDsub hd)).2⟩,ppf hp⟩
  simp only [sub_zero,rp1] at heul
  have hsr:(∑ p∈Pr,(ρ p:V)/(p:V))<=log (log (log x))+log (1/h)+2*C₂:=by
   have hsp:(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)/(p:V))=(∑ p∈(Icc 1 ⌊z⌋₊).filter Nat.Prime,(ρ p:V)/(p:V))+∑ p∈Pr,(ρ p:V)/(p:V):=by
    have hfl:=Nat.floor_mono hzx
    rw [← sum_union (dLr.mpr fun p h1 h2=>by simp only [Pr,mf,mI] at h1 h2;omega)]
    refine sc ?_ fun _ _=>rfl; ext p; simp only [Pr,mem_union,mf,mI]
    exact ⟨fun ⟨⟨h1,h2⟩,hp⟩=>if h:p<=⌊z⌋₊ then Or.inl ⟨⟨h1,h⟩,hp⟩ else Or.inr ⟨⟨by omega,h2⟩,hp⟩,
     fun h=>h.elim (fun ⟨⟨h1,h2⟩,hp⟩=>⟨⟨h1,h2.trans hfl⟩,hp⟩) (fun ⟨⟨h1,h2⟩,hp⟩=>⟨⟨by omega,h2⟩,hp⟩)⟩
   have hld:log (log x) - log (log z)=log (log (log x))+log (1/h):=by
    rw [← log_div hlxp.ne' (by linarith:log z ≠ 0),hlz_eq,show log x/(h*log x/log (log x))=log (log x)*(1/h) by field_simp [hlxp.ne',hhp.ne',hllp.ne'],log_mul hllp.ne' (by positivity)]
   linarith [(aLe.mp (hC₂ x (by linarith))).2, (aLe.mp (hC₂ z hz2)).1]
  have hexp:exp ((2:V)^u*∑ p∈Pr,(ρ p:V)/(p:V))<=(exp (2*C₂)/h)^(2^u)*(log (log x))^(2^u):=by
   have h1:(2:V)^u*∑ p∈Pr,(ρ p:V)/(p:V)<=((2^u:ℕ):V)*(log (log (log x))+log (exp (2*C₂)/h)):=by
    rw [log_div (exp_pos _).ne' hhp.ne',log_exp]; push_cast
    have hst:=mll hsr (pNn (by norm_num:(0:V)<=2) u); rw [one_div,log_inv] at hst; linarith
   exact (eLe.mpr h1).trans_eq (by rw [exp_nat_mul,exp_add,exp_log hllp,exp_log (by positivity),mul_pow];ring)
  exact ((sc rfl fun _ _=>by ring).trans_le (heul.trans (mll hexp hCtup.le))).trans_eq (by dsimp [C_rough];ring)
 have hPowErr:∀ (S:Finset ℕ) (p:ℕ), S ⊆ Icc 1 ⌊x^((1:V)/3)⌋₊ -> (∑ m∈S,((m.divisors.card:V)^p))<=C_w^p*x^((1:V)/3+(p:V)*ε_w):=fun S p hS=>by
  have hpt:∀ m∈S,((m.divisors.card:V)^p)<=C_w^p*x^((p:V)*ε_w):=fun m hm=>by
   have hI:=mI.mp (hS hm); have hmx:(m:V)<=x:=((by exact_mod_cast hI.2:(m:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))).trans h13x
   exact ((pL (cn _) (hCw m hI.1) p).trans_eq (mul_pow _ _ _)).trans
    ((mll (pL (by positivity) (rle (cn _) hmx hεp.le) p) (by positivity)).trans_eq (by congr 1;rw [← rnc,← rmul hx0.le];congr 1;ring))
  have hc:(S.card:V)<=x^((1:V)/3):=(by exact_mod_cast (cLc hS).trans (by simp):(S.card:V)<=(⌊x^((1:V)/3)⌋₊:V)).trans (nfl (by positivity))
  exact (((sls hpt).trans_eq (by rw [sCt,nSm])).trans (mlr hc (by positivity))).trans_eq (by rw [rpa hx0];ring)
 have hA_err:(∑ a∈As,(z126 a:V)^((3:V)/2))<=C_w^2*x^((1:V)/3+2*ε_w):=
  (sls fun a ha=>((rle (cn _) (by exact_mod_cast z33 a : (z126 a:V)<=(a.divisors.card:V)) (by norm_num)).trans
   (by rw [← rnc];exact rlex (by exact_mod_cast card_pos.mpr ⟨1,nom.mpr (by have:=(mI.mp (mf.mp ha).1).1;omega)⟩) (by norm_num)))).trans
    ((hPowErr As 2 (fsF _ _)).trans_eq (by push_cast;rfl))
 have hD_err:=hPowErr Ds u (fsF _ _)
 have hMT:(k:V)^(2*k*2)*((C_sieve*(x*(log (log x))^2/log x))*(∑ a∈As,(z126 a:V)^((3:V)/2)*((ρ a:V)/(a:V)))*(∑ d∈Ds,((d.divisors.card:V)^u)*((ρ d:V)/(d:V)))) <=
     C_main*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
  have h1:=mll (mll (mLm hA_sum hD_sum (sN fun _ _=>by positivity) (by positivity)) (by positivity:0<=C_sieve*(x*(log (log x))^2/log x))) (by positivity:0<=(k:V)^(2*k*2))
  rw [mul_assoc (C_sieve*(x*(log (log x))^2/log x))]
  refine h1.trans_eq ?_
  have hld:(log x)^((2:V)^((3:V)/2) - 29/20)/log x=(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by conv_rhs=>rw [rpow_sub hlxp,rp1]
  have hllp':(log (log x))^2*(log (log x))^(2^u)=(log (log x))^M_T:=by dsimp [M_T];rw [pow_add]
  dsimp [C_main]; rw [← hllp',← hld]; ring
 have hET:(k:V)^(2*k*2)*((C_err*x^((7:V)/48))*(∑ a∈As,(z126 a:V)^((3:V)/2))*(∑ d∈Ds,((d.divisors.card:V)^u))) <=
     C_errmain*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1):=by
  have hxp:x^((7:V)/48)*x^((1:V)/3+2*ε_w)*x^((1:V)/3+(u:V)*ε_w)<=x:=by
   rw [← rpa hx0,← rpa hx0]; conv_rhs=>rw [← rp1 x]
   refine rlex (by linarith) ?_
   have:(2+(u:V))*ε_w=1/48:=by dsimp [ε_w];field_simp [(by positivity:(u:V)+2≠0)];ring
   linarith
  have h1:=mll (mll (mLm hA_err hD_err (sN fun _ _=>by positivity) (by positivity)) (by positivity:0<=C_err*x^((7:V)/48))) (by positivity:0<=(k:V)^(2*k*2))
  rw [mul_assoc (C_err*x^((7:V)/48))]
  have h2:=h1.trans_eq (show (k:V)^(2*k*2)*(C_err*x^((7:V)/48)*(C_w^2*x^((1:V)/3+2*ε_w)*(C_w^u*x^((1:V)/3+(u:V)*ε_w))))=C_errmain*(x^((7:V)/48)*x^((1:V)/3+2*ε_w)*x^((1:V)/3+(u:V)*ε_w)) by dsimp [C_errmain];ring)
  exact ((h2.trans (mll hxp (by dsimp [C_errmain,k];positivity))).trans (le_mul_of_one_le_right (by dsimp [C_errmain,k];positivity) hpg1)).trans_eq (by ring)
 have hcomb:=hSw.trans (mll hPlug (by positivity)); rw [mul_add] at hcomb
 dsimp [C_T]; linarith

end
section
open scoped BigOperators Classical
open Finset Real Polynomial Filter Asymptotics
open _root_.Nat hiding log sqrt log_pos log_pow sqrt_pos sqrt_le_sqrt le_sqrt
lemma theta_le (M:ℕ) : ∑ p∈(Icc 1 M).filter Nat.Prime, log (p:V) <= (log 4+4)*(M:V) := by
 rw [sc rfl fun p hp=>(ArithmeticFunction.vonMangoldt_apply_prime (mf.mp hp).2).symm]
 exact (sln (fun p hp=>by rw [mf,mI] at hp;rw [nFn,mem_Ioc];omega)
  fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg).trans (Chebyshev.psi_le_const_mul_self (cn M))
lemma z44 {f:ℤ[X]} (hf:Irreducible f) (hd:2<=f.natDegree) (m:ℤ):f.eval m ≠ 0:=fun h => by
 obtain ⟨q,hq⟩:=Polynomial.dvd_iff_isRoot.mpr h
 have hq0:q ≠ 0:=fun h0=>hf.ne_zero (by simp [hq,h0])
 have hd1:=Polynomial.natDegree_X_sub_C m
 rcases hf.isUnit_or_isUnit hq with hu|hu
 · have:=Polynomial.natDegree_eq_zero_of_isUnit hu; omega
 · have:=Polynomial.natDegree_eq_zero_of_isUnit hu
   have:=Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero m) hq0
   rw [← hq] at this; omega
lemma z102 {f:ℤ[X]} (hf0:f ≠ 0) (hd:2<=f.natDegree):
    ∃ (C_f N_low:ℕ), 1<=C_f/\1<=N_low/\
      (∀ n:ℕ, 1<=n -> (f.eval (n:ℤ)).natAbs<=C_f*n^f.natDegree)/\
      (∀ n:ℕ, N_low<=n -> ((n:V)^f.natDegree)/2<=((f.eval (n:ℤ)).natAbs:V)):=by
 let g:=f.natDegree
 let A:ℕ:=∑ i∈range g, (f.coeff i).natAbs
 refine ⟨f.leadingCoeff.natAbs+A+1, 2*A+2, by omega, by omega, ?_, ?_⟩
 · intro n hn
   have hev:f.eval (n:ℤ)=f.leadingCoeff*(n:ℤ)^g+∑ i∈range g, f.coeff i*(n:ℤ)^i:=by
    rw [Polynomial.eval_eq_sum_range,sum_range_succ,add_comm,Polynomial.leadingCoeff]
   have hlow:(∑ i∈range g, f.coeff i*(n:ℤ)^i).natAbs<=A*n^g:=by
    have h1:((∑ i∈range g, f.coeff i*(n:ℤ)^i).natAbs:ℤ)<=∑ i∈range g, ((f.coeff i).natAbs:ℤ)*(n:ℤ)^g:=
     (show ((∑ i∈range g, f.coeff i*(n:ℤ)^i).natAbs:ℤ)<=∑ i∈range g, |f.coeff i*(n:ℤ)^i| by rw [← Int.abs_eq_natAbs]; exact aSa _ _).trans <|
      sls fun i hi=>by
       rw [abs_mul,Int.abs_eq_natAbs,aOn (pNn (Int.natCast_nonneg n) _)]
       exact mll (by exact_mod_cast npr hn (mR.mp hi).le) (Int.natCast_nonneg _)
    rw [← sum_mul, ← Nat.cast_sum] at h1; exact_mod_cast h1
   have htri:(f.eval (n:ℤ)).natAbs<=f.leadingCoeff.natAbs*n^g+A*n^g:=by
    rw [hev]; refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ hlow)
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
   exact htri.trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega))
 · intro n hn
   have hn1:1<=n:=by omega
   have hn0:(0:V)<(n:V):=by exact_mod_cast (by omega : 0 < n)
   have hev:((f.eval (n:ℤ):ℤ):V)=(f.leadingCoeff:V)*(n:V)^g+∑ i∈range g, (f.coeff i:V)*(n:V)^i:=by
    have h:f.eval (n:ℤ)=f.leadingCoeff*(n:ℤ)^g+∑ i∈range g, f.coeff i*(n:ℤ)^i:=by
     rw [Polynomial.eval_eq_sum_range,sum_range_succ,add_comm,Polynomial.leadingCoeff]
    exact_mod_cast h
   have hlow:|∑ i∈range g, (f.coeff i:V)*(n:V)^i| <= (A:V)*(n:V)^(g-1):=
    (aSa _ _).trans <| (sls fun i hi=>show |(f.coeff i:V)*(n:V)^i| <= ((f.coeff i).natAbs:V)*(n:V)^(g-1) from by
     rw [abs_mul,aOn (pNn hn0.le _),← Int.cast_abs,Int.abs_eq_natAbs,iCn]
     exact mll (pLr (by exact_mod_cast hn1) (by have:=mR.mp hi;omega)) (cn _)).trans_eq
     (by rw [← sum_mul,← Nat.cast_sum])
   have hlc:(n:V)^g<=|(f.leadingCoeff:V)*(n:V)^g|:=by
    rw [abs_mul,aOn (pNn hn0.le _),← Int.cast_abs,Int.abs_eq_natAbs,iCn]
    have h1:(1:V)<=(f.leadingCoeff.natAbs:V):=by exact_mod_cast Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)
    nlinarith [pNn hn0.le g]
   have hpow:(n:V)^g=(n:V)*(n:V)^(g-1):=by conv_lhs=>rw [show g=(g-1)+1 by omega, _root_.pow_succ']
   have h2A:2*(A:V)<=(n:V):=by exact_mod_cast (by omega : 2*A<=n)
   have habs:((f.eval (n:ℤ)).natAbs:V)=|((f.eval (n:ℤ):ℤ):V)|:=by rw [← Int.cast_abs,Int.abs_eq_natAbs,iCn]
   rw [habs,hev]; nlinarith [abs_sub_abs_le_abs_add ((f.leadingCoeff:V)*(n:V)^g) (∑ i∈range g, (f.coeff i:V)*(n:V)^i), pNn hn0.le (g-1)]
lemma z116 (N:ℕ) (hN:1<=N):(N:V)*log (N:V) - (N:V)<=∑ n∈Icc 1 N,log (n:V):=by
 induction N with
 | zero=>omega
 | succ k ih =>
  by_cases hk:k=0
  · subst hk;simp
  have hk_pos:(0:V)<(k:V):=by exact_mod_cast (by omega : 0 < k)
  have hk1_pos:(0:V)<((k+1:ℕ):V):=by exact_mod_cast (by omega : 0 < k+1)
  rw [sIt (by omega : 1<=k+1)]
  have hstep:(k:V)*(log ((k+1:ℕ):V) - log (k:V))<=1:=by
   rw [← log_div hk1_pos.ne' hk_pos.ne']
   have h1:=ll1 (div_pos hk1_pos hk_pos)
   have h2:((k+1:ℕ):V)/(k:V) - 1 = 1/(k:V):=by push_cast;field_simp [hk_pos.ne'];ring
   have h3:=mll (by linarith:log (((k+1:ℕ):V)/(k:V))<=1/(k:V)) hk_pos.le
   rwa [mul_one_div_cancel hk_pos.ne'] at h3
  have:=ih (by omega); push_cast at hstep ⊢; linarith
lemma z17 {val ρ Δ:ℕ->ℕ} (hval_pos:∀ n:ℕ,1<=val n)
    (hΔ_Ioc:∀ (m:ℕ) (y:V),1<=m->0 < y->(m.divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card<=Δ m)
    (hcnt_abs:∀ (N m:ℕ),1<=m -> |(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V) - (N:V)*(ρ m:V)/(m:V)| <= (ρ m:V))
    (hDyadic:∃ (S0:ℕ) (c₀ X0:V),1<=S0/\0 < c₀/\1<=X0/\∀ x:V,X0<=x->∃ s∈Icc 1 S0,c₀*x<=∑ m∈Ioc ⌊x/(2*(s:V))⌋₊ ⌊x/(s:V)⌋₊,(ρ m:V))
    (hThm3:∃ (C_T:V) (M_T:ℕ) (X_T:V),0 < C_T/\16<=X_T/\∀ x:V,X_T<=x->(∑ n∈Icc 1 ⌊x⌋₊,(Δ (val n):V)^((3:V)/2))<=C_T*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)) :
    ∃ (S0:ℕ) (c_H X_H:V),1<=S0/\0 < c_H/\16<=X_H/\∀ x:V,X_H<=x->∃ y:V,x/(8*(S0:V))<=y/\y<=x/8/\
      c_H*x*(log x)^(-(9:V)/10)<=(((Icc 1 ⌊x⌋₊).filter (fun n=>∃ d∈(val n).divisors,y < (d:V)/\(d:V)<=2*y)).card:V):=by
 obtain ⟨S0,c₀,X0,hS0,hc₀,_,hDy⟩:=hDyadic
 obtain ⟨C_T,M_T,X_T,hCT,hXT16,hT3⟩:=hThm3
 have hexp:(2:V)^((3:V)/2) - 29/20 - 1 - 9/20 <= -(1:V)/20:=by
  have h8:(8:V)=((2:V)^((3:V)/2))^2:=by rw [← rnc,← rmul (by norm_num)];norm_num
  nlinarith [rp (by norm_num:(0:V)<2) ((3:V)/2), show (8:V)<((283:V)/100)^2 by norm_num]
 let r:V:=1/(40*((M_T:V)+1))
 let C_ll:V:=(1/r)^M_T
 let L_H:V:=max 4 ((8*C_T*C_ll/c₀)^40+1)
 let X_H:V:=max (max (max X_T (4*X0)) (16*(S0:V))) (exp L_H)
 refine ⟨S0,c₀/8,X_H,hS0,by positivity,lTr hXT16 (by simp [X_H]),fun x hx=>?_⟩
 have hx_XT:X_T<=x:=lTr (by simp [X_H]) hx
 have hx_4X0:4*X0<=x:=lTr (by simp [X_H]) hx
 have hx_16S:16*(S0:V)<=x:=lTr (by simp [X_H]) hx
 have hx_exp:exp L_H<=x:=lTr (by simp [X_H]) hx
 have hx_pos:0<x:=by linarith [hXT16.trans hx_XT]
 have hlogx_L:L_H<=log x:=by rw [← log_exp L_H];exact lll (exp_pos _) hx_exp
 have hlogx4:4<=log x:=lTr (lml _ _) hlogx_L
 have hlogx_pos:0<log x:=by linarith
 obtain ⟨s,hs,hsum_rho⟩:=hDy (x/4) (by linarith)
 rw [mI] at hs
 have hs_pos:(0:V)<(s:V):=by exact_mod_cast (by omega : 0 < s)
 let y:V:=x/(8*(s:V))
 have hy_lo:x/(8*(S0:V))<=y:=dLl hx_pos.le (by positivity) (mll (by exact_mod_cast hs.2) (by norm_num))
 have hy_hi:y<=x/8:=by
  dsimp [y];rw [show x/8=x/(8*1) by ring]
  exact dLl hx_pos.le (by norm_num) (mll (by exact_mod_cast hs.1) (by norm_num))
 have hy_pos:0<y:=by dsimp [y];positivity
 refine ⟨y,hy_lo,hy_hi,?_⟩
 rw [show (x/4)/(2*(s:V))=y by dsimp [y];ring, show (x/4)/(s:V)=2*y by dsimp [y];ring] at hsum_rho
 let cnt:=fun n=>((val n).divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card
 let D_sum:V:=∑ n∈Icc 1 ⌊x⌋₊, (cnt n:V)
 have hD_ge:(c₀/4)*x<=D_sum:=by
  have hswap:D_sum=∑ m∈Ioc ⌊y⌋₊ ⌊2*y⌋₊, (((Icc 1 ⌊x⌋₊).filter (fun n=>m ∣ val n)).card:V):=by
   have hpt:∀ n∈Icc 1 ⌊x⌋₊, (cnt n:V)=∑ m∈Ioc ⌊y⌋₊ ⌊2*y⌋₊, if m ∣ val n then (1:V) else 0:=fun n _=>by
    dsimp [cnt];rw [← sFt,sCt,nSm,mul_one];congr 1;congr 1;ext m;simp only [mf,nmd,mem_Ioc]
    have hvn0:val n ≠ 0:=by have:=hval_pos n;omega
    exact ⟨fun ⟨⟨hd,_⟩,h1,h2⟩=>⟨⟨(Nat.floor_lt hy_pos.le).mpr h1,(nlf (by linarith)).mpr h2⟩,hd⟩,
     fun ⟨⟨h1,h2⟩,hd⟩=>⟨⟨hd,hvn0⟩,(Nat.floor_lt hy_pos.le).mp h1,(by exact_mod_cast h2:(m:V)<=(⌊2*y⌋₊:V)).trans (nfl (by linarith))⟩⟩
   dsimp [D_sum];rw [sc rfl hpt,sum_comm]
   exact sc rfl fun m _=>by rw [← sFt,sCt,nSm,mul_one]
  rw [hswap]; refine (by linarith:(c₀/4)*x<=∑ m∈Ioc ⌊y⌋₊ ⌊2*y⌋₊, (ρ m:V)).trans (sls fun m hm=>?_)
  rw [mem_Ioc] at hm
  have hm_le:(m:V)<=x/4:=((by exact_mod_cast hm.2:(m:V)<=(⌊2*y⌋₊:V)).trans (nfl (by linarith))).trans (by linarith)
  have hm1:1<=m:=by omega
  have hm_pos:(0:V)<(m:V):=by exact_mod_cast (by omega : 0 < m)
  have h2:(2:V)<=(⌊x⌋₊:V)/(m:V):=by rw [lDi hm_pos];linarith [Nat.lt_floor_add_one x, hXT16.trans hx_XT]
  have hlo:=(aLe.mp (hcnt_abs ⌊x⌋₊ m hm1)).1
  have h1:=mlr h2 (cn (ρ m)); rw [← mul_div_right_comm] at h1; linarith
 let H_set:=(Icc 1 ⌊x⌋₊).filter (fun n=>∃ d∈(val n).divisors,y < (d:V)/\(d:V)<=2*y)
 let T_lo:=(Icc 1 ⌊x⌋₊).filter (fun n=>(Δ (val n):V)<=(log x)^((9:V)/10))
 let T_hi:=(Icc 1 ⌊x⌋₊).filter (fun n=>¬ (Δ (val n):V)<=(log x)^((9:V)/10))
 have hD_lo:(∑ n∈T_lo,(cnt n:V))<=(H_set.card:V)*(log x)^((9:V)/10):=by
  have h1:(∑ n∈T_lo,(cnt n:V))<=∑ n∈Icc 1 ⌊x⌋₊, if n∈H_set then (log x)^((9:V)/10) else 0:=
   (sls fun n hn=>by
    split_ifs with hm
    · exact (by exact_mod_cast hΔ_Ioc (val n) y (hval_pos n) hy_pos:(cnt n:V)<=(Δ (val n):V)).trans (mf.mp hn).2
    · have hem:cnt n=0:=card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun d hd=>
       hm (mf.mpr ⟨(mf.mp hn).1,⟨d,(mf.mp hd).1,(mf.mp hd).2⟩⟩)
      simp [hem]).trans (sln (fsF _ _) fun _ _ _=>by split_ifs <;> positivity)
  refine h1.trans_eq ?_;rw [← sFt,sCt,nSm,show (Icc 1 ⌊x⌋₊).filter (· ∈ H_set)=H_set by ext n;simp [H_set]]
 have hD_hi:(∑ n∈T_hi,(cnt n:V))<=(c₀/8)*x:=by
  have hll:(log (log x))^M_T<=C_ll*(log x)^((1:V)/40):=by
   have h1:log (log x)<=(1/r)*(log x)^r:=by
    have:=log_le_rpow_div hlogx_pos.le (by dsimp [r];positivity:0<r)
    linarith [show (log x)^r/r=(1/r)*(log x)^r by ring]
   have h2:=pL (lnn (by linarith)) h1 M_T
   rw [mul_pow,← rnc ((log x)^r),← rmul hlogx_pos.le] at h2
   refine h2.trans (mll (rlex (by linarith) ?_) (by dsimp [C_ll,r];positivity))
   dsimp [r];rw [one_div_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have hsm:C_T*C_ll*(log x)^(-(1:V)/40)<=c₀/8:=by
   have hge:(8*C_T*C_ll/c₀)^40<=log x:=by linarith [lTr (lmr (4:V) _) hlogx_L]
   have hp:=rle (by dsimp [C_ll,r];positivity) hge (by norm_num:(0:V)<=1/40)
   rw [← rnc,← rmul (by dsimp [C_ll,r];positivity)] at hp; norm_num at hp
   rw [show -(1:V)/40=-(1/40) by ring,rpow_neg hlogx_pos.le,mul_inv_le_iff₀ (rp hlogx_pos _)]
   linarith [(div_le_iff₀ hc₀).mp hp]
  have hpt:∀ n∈T_hi, (cnt n:V)<=(log x)^(-(9:V)/20)*(Δ (val n):V)^((3:V)/2):=fun n hn=>by
   have hgt:(log x)^((9:V)/10)<(Δ (val n):V):=not_le.mp (mf.mp hn).2
   have hΔp:(0:V)<(Δ (val n):V):=lt_trans (by positivity) hgt
   have h1:(cnt n:V)<=(Δ (val n):V):=by exact_mod_cast hΔ_Ioc (val n) y (hval_pos n) hy_pos
   have hp:=rle (by positivity) hgt.le (by norm_num:(0:V)<=1/2)
   rw [← rmul hlogx_pos.le] at hp; norm_num at hp
   have h2:=mll (mll hp hΔp.le) (rn hlogx_pos.le (-(9:V)/20))
   have hl:(log x)^(-(9:V)/20)*((Δ (val n):V)*(log x)^((9:V)/20))=(Δ (val n):V):=by
    rw [mul_left_comm,← rpa hlogx_pos];norm_num
   have hr:(Δ (val n):V)*(Δ (val n):V)^((1:V)/2)=(Δ (val n):V)^((3:V)/2):=by
    conv_lhs=>arg 1;rw [← rp1 (Δ (val n):V)]
    rw [← rpa hΔp];norm_num
   rw [hl,hr] at h2; exact h1.trans h2
  calc ∑ n∈T_hi,(cnt n:V) <= (log x)^(-(9:V)/20)*∑ n∈T_hi,(Δ (val n):V)^((3:V)/2):=by rw [sm];exact sls hpt
   _ <= (log x)^(-(9:V)/20)*(C_T*x*(log (log x))^M_T*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)):=
       mll ((sln (fsF _ _) fun _ _ _=>by positivity).trans (hT3 x hx_XT)) (by positivity)
   _ = C_T*x*(log (log x))^M_T*((log x)^(-(9:V)/20)*(log x)^((2:V)^((3:V)/2) - 29/20 - 1)):=by ring
   _ <= C_T*x*(C_ll*(log x)^((1:V)/40))*(log x)^(-(1:V)/20):=
       mLm (mll hll (by positivity)) (by rw [← rpa hlogx_pos];exact rlex (by linarith) (by linarith)) (by positivity) (by positivity)
   _ = (C_T*C_ll*(log x)^(-(1:V)/40))*x:=by
       have:(log x)^((1:V)/40)*(log x)^(-(1:V)/20)=(log x)^(-(1:V)/40):=by rw [← rpa hlogx_pos];congr 1;ring
       rw [show C_T*x*(C_ll*(log x)^((1:V)/40))*(log x)^(-(1:V)/20)=C_T*C_ll*((log x)^((1:V)/40)*(log x)^(-(1:V)/20))*x by ring,this]
   _ <= (c₀/8)*x:=mlr hsm hx_pos.le
 have hsp:=sFa (Icc 1 ⌊x⌋₊) (fun n=>(Δ (val n):V)<=(log x)^((9:V)/10)) (fun n=>(cnt n:V))
 have hmul:=mlr (by linarith:(c₀/8)*x<=(H_set.card:V)*(log x)^((9:V)/10)) (rn hlogx_pos.le (-(9:V)/10))
 have hrhs:(H_set.card:V)*(log x)^((9:V)/10)*(log x)^(-(9:V)/10)=(H_set.card:V):=by rw [mul_assoc,← rpa hlogx_pos];norm_num
 linarith
lemma z57 {val ρ:ℕ->ℕ} {g C_f C_pow:ℕ} (hg:2<=g) (hCf:1<=C_f) (hval_pos:∀ n:ℕ,1<=val n)
    (hval_le:∀ n:ℕ,1<=n->val n<=C_f*n^g) (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g)
    (hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow)
    (hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun n=>m ∣ val n)).card:V)<=((N/m:ℕ)+1:V)*(ρ m:V))
    (hM1:∃ C1:V,0 < C1/\∀ x:V,1<=x -> |(∑ p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(ρ p:V)*log (p:V)/(p:V)) - log x| <= C1)
    (hlog_sq:∀ N:ℕ,(∑ n∈Icc 2 N,log (n:V)/((n:V)^2))<=4) :
    ∃ C_6:V,0 < C_6/\∀ N:ℕ,2<=N->(∑ n∈Icc 1 N,log (z128 (N:V) (val n):V))<=(N:V)*log (N:V)+C_6*(N:V):=by
 obtain ⟨C1,hC1p,hC1⟩:=hM1
 let C_6:V:=C1+(g:V)*(log 4+4)+8*(C_pow:V)+(C_pow:V)*(log (C_f:V)+2*(g:V))+(C_pow:V)*((C_f:V)+2*(g:V))*(log 4+4)+1
 refine ⟨C_6,by dsimp [C_6];have:=lpos (by norm_num:(1:V)<4);have:=lnn (show (1:V)<=(C_f:V) by exact_mod_cast hCf);positivity,fun N hN2=>?_⟩
 have hN_pos:(0:V)<(N:V):=by exact_mod_cast (by omega : 0 < N)
 let K_max:ℕ:=C_f*N^g
 let P_N:=(Icc 1 N).filter Nat.Prime
 have hK_ge:N<=K_max:=by calc N=1*N^1:=by ring
  _ <= C_f*N^g:=Nat.mul_le_mul hCf (npr (by omega) (by omega))
 have hexpand:(∑ n∈Icc 1 N,log (z128 (N:V) (val n):V))=∑ p∈P_N,log (p:V)*∑ k∈(Icc 1 K_max).filter (fun k=>p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V):=by
  have hpt:∀ n∈Icc 1 N,log (z128 (N:V) (val n):V)=∑ p∈P_N,log (p:V)*∑ k∈(Icc 1 K_max).filter (fun k=>p^k<=K_max),if p^k ∣ val n then (1:V) else 0:=fun n hn=>by
   have hvn1:=hval_pos n
   have hvn_le:val n<=K_max:=(hval_le n (mI.mp hn).1).trans (nML C_f (npl (mI.mp hn).2 g))
   dsimp [z128]
   rw [Nat.cast_prod,log_prod fun p hp=>Nat.cast_ne_zero.mpr (pow_ne_zero _ (ppf (mf.mp hp).1).ne_zero)]
   have hsub:(val n).primeFactors.filter (fun (p:ℕ)=>(p:V)<=(N:V)) ⊆ P_N:=fun p hp=>by
    rw [mf] at hp; have hpr:=ppf hp.1
    exact mf.mpr ⟨mI.mpr ⟨hpr.one_le,by exact_mod_cast hp.2⟩,hpr⟩
   rw [← sum_subset hsub]
   · refine sc rfl fun p hp=>?_
     have hpr:=ppf (mf.mp hp).1
     rw [nCp,log_pow,mCm,← sFt,sCt,nSm,mul_one];congr 2
     have hf:((Icc 1 K_max).filter (fun k=>p^k<=K_max)).filter (fun k=>p^k ∣ val n)=Icc 1 ((val n).factorization p):=by
      ext k;simp only [mf,mI]
      exact ⟨fun ⟨⟨⟨hk1,_⟩,_⟩,hd⟩=>⟨hk1,(hpr.pow_dvd_iff_le_factorization (by omega)).mp hd⟩,
       fun ⟨hk1,hkl⟩=>have hd:=(hpr.pow_dvd_iff_le_factorization (by omega)).mpr hkl
        have hpk:=(nld (by omega) hd).trans hvn_le
        ⟨⟨⟨hk1,((nL2 (n:=k)).le.trans (npl hpr.two_le k)).trans hpk⟩,hpk⟩,hd⟩⟩
     rw [hf,Nat.card_Icc];omega
   · intro p hp hnot
     have hpr:=(mf.mp hp).2
     have hnd:¬ p ∣ val n:=fun hd=>hnot (mf.mpr ⟨nmp.mpr ⟨hpr,hd,by omega⟩,by exact_mod_cast (mI.mp (mf.mp hp).1).2⟩)
     rw [sum_eq_zero fun k hk=>if_neg fun hd=>hnd (dTr (dvd_pow_self p (by have:=(mI.mp (mf.mp hk).1).1;omega)) hd),mul_zero]
  rw [sc rfl hpt,sum_comm]
  refine sc rfl fun p _=>by rw [← sm,sum_comm];exact congrArg _ (sc rfl fun k _=>by rw [← sFt,sCt,nSm,mul_one])
 rw [hexpand]
 have hsplit:∀ p∈P_N,∑ k∈(Icc 1 K_max).filter (fun k=>p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V) =
     (((Icc 1 N).filter (fun n=>p ∣ val n)).card:V) + ∑ k∈(Icc 2 K_max).filter (fun k=>p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V):=fun p hp=>by
  have hpK:p^1<=K_max:=by rw [pow_one];exact (mI.mp (mf.mp hp).1).2.trans hK_ge
  have h1K:1<=K_max:=by omega
  rw [show (Icc 1 K_max).filter (fun k=>p^k<=K_max)=insert 1 ((Icc 2 K_max).filter (fun k=>p^k<=K_max)) by
    ext k;simp only [mem_insert,mf,mI];constructor
    · rintro ⟨⟨hk1,hkK⟩,hpk⟩; rcases eq_or_ne k 1 with rfl|hne; exact Or.inl rfl; exact Or.inr ⟨⟨by omega,hkK⟩,hpk⟩
    · rintro (rfl|⟨⟨hk2,hkK⟩,hpk⟩); exact ⟨⟨le_rfl,h1K⟩,hpK⟩; exact ⟨⟨by omega,hkK⟩,hpk⟩,
   sum_insert (by simp),pow_one]
 rw [sc rfl fun p hp=>by rw [hsplit p hp,mul_add],sA]
 have hS1:(∑ p∈P_N,log (p:V)*(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V))<=(N:V)*log (N:V)+(C1+(g:V)*(log 4+4))*(N:V):=by
  have h1:=sls (s:=P_N) fun (p:ℕ) hp=>show log (p:V)*(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V)<=(N:V)*((ρ p:V)*log (p:V)/(p:V))+(g:V)*log (p:V) from by
   have hpr:=(mf.mp hp).2
   have hc:=(hcnt_le N p hpr.one_le).trans (mlr (aLa (Nat.cast_div_le (m:=N) (n:=p)) le_rfl) (cn _))
   have hρ:(ρ p:V)<=(g:V):=by exact_mod_cast hρ_prime p hpr
   have hl:0<=log (p:V):=lnn (by exact_mod_cast hpr.one_le)
   have hm:=mll hc hl
   have hrg:=mlr hρ hl
   linarith [show log (p:V)*(((N:V)/(p:V)+1)*(ρ p:V))=(N:V)*((ρ p:V)*log (p:V)/(p:V))+(ρ p:V)*log (p:V) by ring]
  rw [sA,← sm,← sm] at h1
  have hM:=(aLe.mp (hC1 (N:V) (by exact_mod_cast (by omega : 1<=N)))).2
  rw [nFn] at hM
  nlinarith [mll (by linarith:∑ p∈P_N,(ρ p:V)*log (p:V)/(p:V)<=log (N:V)+C1) hN_pos.le, mll (theta_le N) (cn g)]
 have hS23:(∑ p∈P_N,log (p:V)*∑ k∈(Icc 2 K_max).filter (fun k=>p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V)) <=
     (8*(C_pow:V)+(C_pow:V)*(log (C_f:V)+2*(g:V))+(C_pow:V)*((C_f:V)+2*(g:V))*(log 4+4))*(N:V):=by
  have hterm:∀ p∈P_N,log (p:V)*∑ k∈(Icc 2 K_max).filter (fun k=>p^k<=K_max),(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V) <=
      2*(C_pow:V)*(N:V)*(log (p:V)/(p:V)^2) + (C_pow:V)*(((Icc 2 K_max).filter (fun k=>p^k<=K_max)).card:V)*log (p:V):=fun p hp=>by
   have hpr:=(mf.mp hp).2
   have hp_pos:(0:V)<(p:V):=by exact_mod_cast hpr.pos
   have hln:0<=log (p:V):=lnn (by exact_mod_cast hpr.one_le)
   let Ks:=(Icc 2 K_max).filter (fun k=>p^k<=K_max)
   have h1:∑ k∈Ks,(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V) <= (C_pow:V)*(N:V)/(p:V)^2*∑ k∈Ks,(1/2:V)^(k-2) + (Ks.card:V)*(C_pow:V):=by
    rw [sm,show (Ks.card:V)*(C_pow:V)=∑ _k∈Ks,(C_pow:V) by simp,← sA]
    refine sls fun k hk=>?_
    have hk2:2<=k:=(mI.mp (mf.mp hk).1).1
    have hpk:(p:V)^2*(2:V)^(k-2)<=((p^k:ℕ):V):=by
     conv_rhs=>rw [nCp,show k=2+(k-2) by omega,pow_add]
     exact mll (pL (by norm_num) (by exact_mod_cast hpr.two_le) _) (sq_nonneg _)
    have hc:=(hcnt_le N (p^k) (pow_pos hpr.pos k)).trans
     (mLm (aLa (Nat.cast_div_le (m:=N) (n:=p^k)) le_rfl) (show (ρ (p^k):V)<=(C_pow:V) by exact_mod_cast hρ_pp p k hpr) (cn _) (by positivity))
    have hd:(N:V)/((p^k:ℕ):V)*(C_pow:V)<=(C_pow:V)*(N:V)/(p:V)^2*(1/2:V)^(k-2):=by
     rw [one_div_pow]; calc (N:V)/((p^k:ℕ):V)*(C_pow:V) = (C_pow:V)*(N:V)/((p^k:ℕ):V):=by ring
      _ <= (C_pow:V)*(N:V)/((p:V)^2*(2:V)^(k-2)):=dLl (by positivity) (by positivity) hpk
      _ = (C_pow:V)*(N:V)/(p:V)^2*(1/(2:V)^(k-2)):=by ring
    linarith
   have hgeom:∑ k∈Ks,(1/2:V)^(k-2)<=2:=by
    have hinj:Set.InjOn (fun k:ℕ=>k-2) (Ks:Set ℕ):=fun a ha b hb h=>by
     simp only [Ks,mem_coe,mf,mI] at ha hb; change a-2=b-2 at h; omega
    rw [← sum_image (f:=fun j=>(1/2:V)^j) hinj]
    refine (sln (t:=range (K_max+1)) (fun j hj=>by
     obtain ⟨k,hk,rfl⟩:=mem_image.mp hj
     exact mR.mpr (by have:=(mI.mp (mf.mp hk).1).2; omega))
     fun _ _ _=>by positivity).trans ?_
    rw [geom_sum_eq (by norm_num:(1/2:V)≠ 1),div_le_iff_of_neg (by norm_num)]
    linarith [show (0:V)<=(1/2:V)^(K_max+1) by positivity]
   have hgeom2:(C_pow:V)*(N:V)/(p:V)^2*∑ k∈Ks,(1/2:V)^(k-2) <= (C_pow:V)*(N:V)/(p:V)^2*2:=mll hgeom (by positivity)
   have h2:=mll (by linarith:∑ k∈Ks,(((Icc 1 N).filter (fun n=>p^k ∣ val n)).card:V) <= (C_pow:V)*(N:V)/(p:V)^2*2+(Ks.card:V)*(C_pow:V)) hln
   linarith [show log (p:V)*((C_pow:V)*(N:V)/(p:V)^2*2+(Ks.card:V)*(C_pow:V))=2*(C_pow:V)*(N:V)*(log (p:V)/(p:V)^2)+(C_pow:V)*(Ks.card:V)*log (p:V) by ring]
  refine (sls hterm).trans ?_; rw [sA,← sm]
  have hA:2*(C_pow:V)*(N:V)*∑ p∈P_N,log (p:V)/(p:V)^2<=8*(C_pow:V)*(N:V):=by
   have hsub:P_N ⊆ Icc 2 N:=fun p hp=>by rw [mf,mI] at hp;exact mI.mpr ⟨hp.2.two_le,hp.1.2⟩
   have hs:=(sln hsub fun n hn _=>dn (lnn (by exact_mod_cast (by have:=(mI.mp hn).1;omega : 1<=n))) (sq_nonneg _)).trans (hlog_sq N)
   nlinarith [mll hs (show 0<=2*(C_pow:V)*(N:V) by positivity)]
  have hB1:(∑ p∈P_N.filter (fun p=>p^2<=N),(C_pow:V)*(((Icc 2 K_max).filter (fun k=>p^k<=K_max)).card:V)*log (p:V))<=(C_pow:V)*(log (C_f:V)+2*(g:V))*(N:V):=by
   have hpt:∀ p∈P_N.filter (fun p=>p^2<=N),(C_pow:V)*(((Icc 2 K_max).filter (fun k=>p^k<=K_max)).card:V)*log (p:V)<=(C_pow:V)*(log (C_f:V)+(g:V)*log (N:V)):=fun p hp=>by
    have hpr:=(mf.mp (mf.mp hp).1).2
    let Ks:=(Icc 2 K_max).filter (fun k=>p^k<=K_max)
    have hkl:(Ks.card:V)*log (p:V)<=log (C_f:V)+(g:V)*log (N:V):=by
     by_cases hne:Ks.Nonempty
     · obtain ⟨km,hkm,hmax⟩:=exists_max_image Ks id hne
       have hc:Ks.card<=km:=(cLc fun k hk=>mI.mpr ⟨by have:=(mI.mp (mf.mp hk).1).1;omega,hmax k hk⟩).trans (by simp)
       have hl:=lll (pow_pos (by exact_mod_cast hpr.pos) km) (show (p:V)^km<=(C_f:V)*(N:V)^g by exact_mod_cast (mf.mp hkm).2)
       rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hl
       exact (mlr (by exact_mod_cast hc) (lnn (by exact_mod_cast hpr.one_le))).trans hl
     · rw [fNe.mp hne,card_empty,nC0,zero_mul]
       exact add_nonneg (lnn (by exact_mod_cast hCf)) (mn (cn _) (lnn (by exact_mod_cast (by omega : 1<=N))))
    nlinarith [mll hkl (cn C_pow)]
   have hcs:((P_N.filter (fun p=>p^2<=N)).card:V)<=sqrt (N:V):=by
    have hc:(P_N.filter (fun p=>p^2<=N)).card<=Nat.sqrt N:=
     (cLc fun p hp=>mI.mpr ⟨(mf.mp (mf.mp hp).1).2.one_le,Nat.le_sqrt.mpr (by rw [← sq];exact (mf.mp hp).2)⟩).trans (by simp)
    exact (by exact_mod_cast hc:(_:V)<=(Nat.sqrt N:V)).trans ((le_sqrt (cn _) hN_pos.le).mpr (by exact_mod_cast (by rw [sq];exact Nat.sqrt_le N)))
   have hsl:sqrt (N:V)*log (N:V)<=2*(N:V):=by
    have hl:=log_le_rpow_div hN_pos.le (by norm_num:(0:V)<1/2); rw [← sqrt_eq_rpow] at hl
    have:=mll (by linarith:log (N:V)<=2*sqrt (N:V)) (sqrt_nonneg (N:V))
    nlinarith [mul_self_sqrt hN_pos.le]
   have hsqN:sqrt (N:V)<=(N:V):=Real.sqrt_le_iff.mpr ⟨hN_pos.le,by nlinarith [show (1:V)<=(N:V) by exact_mod_cast (by omega : 1<=N)]⟩
   have hsum:=(sls hpt).trans_eq (by rw [sCt,nSm])
   have hlCf:0<=log (C_f:V):=lnn (by exact_mod_cast hCf)
   have hlN:0<=log (N:V):=lnn (by exact_mod_cast (by omega : 1<=N))
   have h2:=mlr hcs (mn (cn C_pow) (add_nonneg hlCf (mn (cn g) hlN)))
   have h3:=mll (aLa (mlr hsqN hlCf) (mll hsl (cn g))) (cn C_pow)
   linarith
  have hB2:(∑ p∈P_N.filter (fun p=>¬ p^2<=N),(C_pow:V)*(((Icc 2 K_max).filter (fun k=>p^k<=K_max)).card:V)*log (p:V))<=(C_pow:V)*((C_f:V)+2*(g:V))*(log 4+4)*(N:V):=by
   have hpt:∀ p∈P_N.filter (fun p=>¬ p^2<=N),(C_pow:V)*(((Icc 2 K_max).filter (fun k=>p^k<=K_max)).card:V)*log (p:V)<=((C_pow:V)*((C_f:V)+2*(g:V)))*log (p:V):=fun p hp=>by
    have hpr:=(mf.mp (mf.mp hp).1).2
    have hp2:N<p^2:=not_le.mp (mf.mp hp).2
    have hc:((Icc 2 K_max).filter (fun k=>p^k<=K_max)).card<=C_f+2*g:=
     (cLc fun k hk=>mI.mpr ⟨by have:=(mI.mp (mf.mp hk).1).1;omega,
      (Nat.pow_le_pow_iff_right hpr.one_lt).mp <| ((mf.mp hk).2.trans <|
       Nat.mul_le_mul ((nL2 (n:=C_f)).le.trans (npl hpr.two_le _))
        (by rw [pow_mul];exact npl hp2.le g)).trans_eq (pow_add p C_f (2*g)).symm⟩).trans (by simp)
    exact mlr (mll (by exact_mod_cast hc) (cn _)) (lnn (by exact_mod_cast hpr.one_le))
   calc _ <= ∑ p∈P_N,((C_pow:V)*((C_f:V)+2*(g:V)))*log (p:V):=(sls hpt).trans (sln (fsF _ _) fun p hp _=>mn (by positivity) (lnn (by exact_mod_cast (mf.mp hp).2.one_le)))
    _ = ((C_pow:V)*((C_f:V)+2*(g:V)))*∑ p∈P_N,log (p:V):=(sm _ _ _).symm
    _ <= (C_pow:V)*((C_f:V)+2*(g:V))*(log 4+4)*(N:V):=by nlinarith [mll (theta_le N) (show 0<=(C_pow:V)*((C_f:V)+2*(g:V)) by positivity)]
  have hsp:=sFa P_N (fun p=>p^2<=N) (fun p=>(C_pow:V)*(((Icc 2 K_max).filter (fun k=>p^k<=K_max)).card:V)*log (p:V))
  linarith
 dsimp [C_6];linarith
lemma z108 {l:List ℕ} {L U:ℕ} (h:∀ p∈l,L < p/\p<=U):L^l.length<=l.prod/\l.prod<=U^l.length:=by
 induction l with
 | nil=>simp
 | cons a t ih =>
  have ha:=h a lMs; have ht:=ih fun p hp=>h p (lMo _ hp)
  simp only [List.length_cons,List.prod_cons,_root_.pow_succ']; exact ⟨Nat.mul_le_mul ha.1.le ht.1,Nat.mul_le_mul ha.2 ht.2⟩
set_option maxHeartbeats 600000 in
theorem z12 (f:ℤ[X]) (hf:Irreducible f) (hd:2<=f.natDegree) {ρ:ℕ->ℕ}
    (hρ_prime:∀ p:ℕ,p.Prime->ρ p<=f.natDegree)
    (hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun (n:ℕ)=>m ∣ (f.eval (n:ℤ)).natAbs)).card:V)<=((N/m:ℕ)+1:V)*(ρ m:V))
    (hNagell:∃ C_6:V,0 < C_6/\∀ N:ℕ,2<=N->(∑ n∈Icc 1 N,log (z128 (N:V) (f.eval (n:ℤ)).natAbs:V))<=(N:V)*log (N:V)+C_6*(N:V))
    (hDivisorInt:∃ (S0:ℕ) (c_H X_H:V),1<=S0/\0 < c_H/\16<=X_H/\∀ x:V,X_H<=x->∃ y:V,x/(8*(S0:V))<=y/\y<=x/8/\
      c_H*x*(log x)^(-(9:V)/10)<=(((Icc 1 ⌊x⌋₊).filter (fun (n:ℕ)=>∃ d∈(f.eval (n:ℤ)).natAbs.divisors,y < (d:V)/\(d:V)<=2*y)).card:V)) :
    ∃ c > (0:V),(fun n:ℕ ↦ (n:V)*exp ((log (n:V))^c)) =O[atTop] fun n ↦ (Erdos976.F f n:V):=by
 let g:=f.natDegree
 let val:ℕ->ℕ:=fun n=>(f.eval (n:ℤ)).natAbs
 have hval_pos:∀ n:ℕ,1<=val n:=fun n=>Int.natAbs_pos.mpr (z44 hf hd (n:ℤ))
 obtain ⟨C_f,N_low,hCf,hNlow,hval_hi,hval_lo⟩:=z102 hf.ne_zero hd
 obtain ⟨C_6,hC6,hNag⟩:=hNagell
 obtain ⟨S0,c_H,X_H,hS0,hcH,hXH16,hInt⟩:=hDivisorInt
 let C_2:ℕ:=8*S0*C_f+2
 let C_const:V:=C_6+(g:V)+log 2+2*(g:V)*(log 4+4)*(C_2:V)+2*(N_low:V)
 let T₀:V:=max 2 (((g:V)+C_const+1)/c_H+1)
 let N_final:ℕ:=max (max ⌈X_H⌉₊ (N_low+2)) (⌈exp (T₀^20)⌉₊+2)
 refine ⟨(1:V)/20,by norm_num,Asymptotics.isBigO_iff.mpr ⟨1,Filter.eventually_atTop.mpr ⟨N_final,fun N hN=>?_⟩⟩⟩
 have hN_XH:X_H<=(N:V):=(Nat.le_ceil X_H).trans (by exact_mod_cast lTr (by simp [N_final]) hN)
 have hN16:16<=(N:V):=hXH16.trans hN_XH
 have hN_pos:(0:V)<(N:V):=by linarith
 have hN2:2<=N:=by exact_mod_cast (by linarith:(2:V)<=(N:V))
 have hlogN_T:T₀^20<=log (N:V):=by
  rw [← log_exp (T₀^20)];exact lll (exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast lTr (by omega:⌈exp (T₀^20)⌉₊<=⌈exp (T₀^20)⌉₊+2) (lTr (lmr _ _) hN)))
 have hT02:2<=T₀:=lml _ _
 have hlogN_pos:0<log (N:V):=lTl (by positivity) hlogN_T
 let T:V:=(log (N:V))^((1:V)/20)
 have hT_ge:T₀<=T:=by
  have hp:=rle (by positivity) hlogN_T (by norm_num:(0:V)<=1/20)
  rw [← rnc,← rmul (by positivity)] at hp; norm_num at hp; exact hp
 suffices hF:(N:V)*exp T<=(Erdos976.F f N:V) by
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (cn _),one_mul]; exact hF
 by_contra hF_lt; push Not at hF_lt
 obtain ⟨y,hy_lo,hy_hi,hS_card⟩:=hInt (N:V) hN_XH; rw [nFn] at hS_card
 let S:=(Icc 1 N).filter (fun n=>∃ d∈(val n).divisors,y < (d:V)/\(d:V)<=2*y)
 let P_mid:=(Icc (N+1) (C_2*N)).filter Nat.Prime
 let E:=(Icc 1 N).filter (fun n=>∃ p∈P_mid,p ∣ val n)
 have hcard_E:(E.card:V)<=(g:V)*(log 4+4)*(C_2:V)*((N:V)/log (N:V)):=by
  have hPmid:(P_mid.card:V)<=(log 4+4)*(C_2:V)*(N:V)/log (N:V):=by
   have h1:(P_mid.card:V)*log (N:V)<=∑ p∈P_mid,log (p:V):=by
    rw [← nSm,← sCt]
    exact sls fun p hp=>lll hN_pos (by exact_mod_cast (by have:=(mI.mp (mf.mp hp).1).1;omega : N<=p))
   have h2:(∑ p∈P_mid,log (p:V))<=(log 4+4)*(C_2:V)*(N:V):=
    ((sln (fun p hp=>by rw [mf,mI] at hp ⊢;exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩)
      fun p hp _=>lnn (by exact_mod_cast (mf.mp hp).2.one_le)).trans (theta_le (C_2*N))).trans_eq (by rw [ncm];ring)
   rw [lDi hlogN_pos]; linarith
  have hE_sum:(E.card:V)<=∑ p∈P_mid,(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V):=by
   exact_mod_cast (cLc fun n hn=>by
    obtain ⟨hn1,p,hp,hd⟩:=mf.mp hn; exact mem_biUnion.mpr ⟨p,hp,mf.mpr ⟨hn1,hd⟩⟩).trans card_biUnion_le
  have hpt:∀ p∈P_mid,(((Icc 1 N).filter (fun n=>p ∣ val n)).card:V)<=(g:V):=fun p hp=>by
   rw [mf,mI] at hp
   have h1:=hcnt_le N p hp.2.one_le; rw [Nat.div_eq_of_lt (by omega),nC0,zero_add,one_mul] at h1
   exact h1.trans (by exact_mod_cast hρ_prime p hp.2)
  have h3:(P_mid.card:V)*(g:V)<=(g:V)*(log 4+4)*(C_2:V)*((N:V)/log (N:V)):=(mlr hPmid (cn g)).trans_eq (by ring)
  exact (hE_sum.trans ((sls hpt).trans_eq (by rw [sCt,nSm]))).trans h3
 have hprod0:(∏ m∈Icc 1 N,f.eval (m:ℤ)).natAbs ≠ 0:=Int.natAbs_ne_zero.mpr (prod_ne_zero_iff.mpr fun m _=>z44 hf hd m)
 have hleF:∀ n∈Icc 1 N,∀ p:ℕ,p.Prime->p ∣ val n->p<=Erdos976.F f N:=fun n hn p hp hd=>
  Nat.le_maxPrimeFac hprod0 hp (dTr hd (Int.natAbs_dvd_natAbs.mpr (dPm _ hn)))
 let Good:=(Icc N_low N) \ E
 let Bad:=(Icc 1 N) \ Good
 have hGood_sub:Good ⊆ Icc 1 N:=fun n hn=>by rw [mSd,mI] at hn;exact mI.mpr ⟨by omega,hn.1.2⟩
 have hB_rng:∀ n∈Good, (C_2*N)^(z130 (N:V) (val n)).primeFactorsList.length <= z130 (N:V) (val n) /\
     z130 (N:V) (val n) <= (Erdos976.F f N)^(z130 (N:V) (val n)).primeFactorsList.length:=fun n hn=>by
  have hI:=hGood_sub hn; obtain ⟨hmul,_,_,hB1,_,hBpf⟩:=z58 (N:V) (hval_pos n)
  let B:=z130 (N:V) (val n)
  have hbd:∀ p∈B.primeFactorsList,C_2*N<p/\p<=Erdos976.F f N:=fun p hp=>by
   have hpr:=Nat.prime_of_mem_primeFactorsList hp; have hpB:=Nat.dvd_of_mem_primeFactorsList hp
   have hpv:=dTr hpB (hmul ▸ dvd_mul_left B _)
   have hpN:N<p:=by exact_mod_cast hBpf p (nmp.mpr ⟨hpr,hpB,by omega⟩)
   refine ⟨by by_contra hle;exact (mSd.mp hn).2 (mf.mpr ⟨hI,p,mf.mpr ⟨mI.mpr ⟨by omega,by omega⟩,hpr⟩,hpv⟩),hleF n hI p hpr hpv⟩
  have h2:=z108 hbd; rwa [Nat.prod_primeFactorsList (by omega : B ≠ 0)] at h2
 have hB_bd:∀ n∈Good, ∀ k:ℕ, (z130 (N:V) (val n)).primeFactorsList.length<=k -> (z130 (N:V) (val n):V)<=((N:V)*exp T)^k:=fun n hn k hk=>
  ((by exact_mod_cast (hB_rng n hn).2:(z130 (N:V) (val n):V)<=(Erdos976.F f N:V)^(z130 (N:V) (val n)).primeFactorsList.length).trans
   (pL (cn _) hF_lt.le _)).trans (pLr (by nlinarith [one_le_exp (rn hlogN_pos.le ((1:V)/20))]) hk)
 have hlogA:∀ n∈Good,((g:V)*log (n:V) - ((g-1:ℕ):V)*log (N:V)) - (log 2+((g-1:ℕ):V)*T) + (if n∈S then log (N:V) else 0) <= log (z128 (N:V) (val n):V):=fun n hn=>by
  have hn_I:=mI.mp (mSd.mp hn).1
  obtain ⟨hmul,_,hA1,hB1,_,hBpf⟩:=z58 (N:V) (hval_pos n)
  let A:=z128 (N:V) (val n); let B:=z130 (N:V) (val n)
  have hAB:A*B<=C_f*N^g:=hmul.le.trans ((hval_hi n (by omega)).trans (nML C_f (npl hn_I.2 g)))
  have hlog_eq:log (val n:V)=log (A:V)+log (B:V):=by
   conv_lhs=>rw [← hmul]
   rw [ncm,log_mul (by exact_mod_cast (by omega : A ≠ 0)) (by exact_mod_cast (by omega : B ≠ 0))]
  have hlv:(g:V)*log (n:V) - log 2<=log (val n:V):=by
   have hn0:(0:V)<(n:V):=by exact_mod_cast (by omega : 0 < n)
   have h1:=lll (by positivity) (hval_lo n hn_I.1)
   rwa [log_div (pow_pos hn0 g).ne' (by norm_num),log_pow] at h1
  have hBl:=(hB_rng n hn).1
  split_ifs with hnS
  · have hΩ:B.primeFactorsList.length<=g-2:=by
     by_contra hgt
     obtain ⟨d,hdv,hdg,hdl⟩:=(mf.mp hnS).2
     have hdN:d<=N:=by exact_mod_cast hdl.trans (by linarith:(2*y:V)<=(N:V))
     have hcop:Nat.Coprime d B:=Nat.coprime_iff_gcd_eq_one.mpr (by
      by_contra hne
      let p:=(Nat.gcd d B).minFac
      have hp:=Nat.minFac_prime hne
      have h1:p<=N:=(nld (nPD hdv) (dTr (Nat.minFac_dvd _) (Nat.gcd_dvd_left d B))).trans hdN
      have h2:N<p:=by exact_mod_cast hBpf p (nmp.mpr ⟨hp,dTr (Nat.minFac_dvd _) (Nat.gcd_dvd_right d B),by omega⟩)
      omega)
     have hAgt:(N:V)/(8*(S0:V))<(A:V):=lLt hy_lo (lTl hdg (by exact_mod_cast nld (by omega) (hcop.dvd_of_dvd_mul_right (hmul.symm ▸ (nmd.mp hdv).1))))
     have h1:((C_2*N:ℕ):V)^(g-1)<=(B:V):=by exact_mod_cast (npr (Nat.mul_pos (by omega) (by omega)) (by omega : g-1<=B.primeFactorsList.length)).trans hBl
     have h2:(N:V)/(8*(S0:V))*(B:V)<(C_f:V)*((N:V)*(N:V)^(g-1)):=by
      have hpg:(N:V)^g=(N:V)*(N:V)^(g-1):=by conv_lhs=>rw [show g=(g-1)+1 by omega,_root_.pow_succ']
      rw [← hpg]; exact (mul_lt_mul_of_pos_right hAgt (by exact_mod_cast (by omega : 0 < B))).trans_le (by exact_mod_cast hAB)
     have h3:(8*(S0:V)*(C_f:V))*(N:V)^(g-1)<=((C_2*N:ℕ):V)^(g-1):=by
      rw [ncm,mul_pow]
      refine mlr ((show 8*(S0:V)*(C_f:V)<=(C_2:V) by dsimp [C_2];push_cast;linarith).trans
       (by exact_mod_cast Nat.le_self_pow (by omega : g-1 ≠ 0) C_2)) (pNn hN_pos.le _)
     have h4:(B:V)<(8*(S0:V)*(C_f:V))*(N:V)^(g-1):=
      ((lt_div_iff₀' (by positivity:(0:V)<(N:V)/(8*(S0:V)))).mpr h2).trans_eq (by field_simp [hN_pos.ne',(by positivity:(S0:V)≠0)])
     linarith
    have hlB:=lll (by exact_mod_cast (by omega : 0 < B)) (hB_bd n hn (g-2) hΩ)
    rw [log_pow,log_mul hN_pos.ne' (exp_pos _).ne',log_exp] at hlB
    have hcast:((g-2:ℕ):V)+1=((g-1:ℕ):V):=by exact_mod_cast (by omega : (g-2)+1=g-1)
    nlinarith [rn hlogN_pos.le ((1:V)/20)]
  · have hΩ:B.primeFactorsList.length<=g-1:=by
     by_contra hgt
     have h1:(C_2*N)^g<=B:=(npr (Nat.mul_pos (by omega) (by omega)) (by omega : g<=B.primeFactorsList.length)).trans hBl
     have h2:B<=C_f*N^g:=(Nat.le_mul_of_pos_left B (by omega : 0 < A)).trans hAB
     have h3:C_f*N^g<(C_2*N)^g:=by
      rw [mul_pow];exact Nat.mul_lt_mul_of_pos_right (lTl (by dsimp [C_2];nlinarith) (Nat.le_self_pow (by omega) C_2)) (pow_pos (by omega) g)
     omega
    have hlB:=lll (by exact_mod_cast (by omega : 0 < B)) (hB_bd n hn (g-1) hΩ)
    rw [log_pow,log_mul hN_pos.ne' (exp_pos _).ne',log_exp] at hlB; linarith
 have hBad_card:(Bad.card:V)<=(N_low:V)+(E.card:V):=by
  have h1:Bad.card<=(Icc 1 N_low).card+E.card:=(cLc fun n hn=>by
   rw [mSd,mI] at hn;rw [mem_union]
   by_cases h:n<=N_low; exact Or.inl (mI.mpr ⟨hn.1.1,h⟩)
   right; by_contra hne; exact hn.2 (mSd.mpr ⟨mI.mpr ⟨by omega,hn.1.2⟩,hne⟩)).trans (card_union_le _ _)
  rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : Bad.card<=N_low+E.card)
 have hsum_Bad:(∑ n∈Bad,((g:V)*log (n:V) - ((g-1:ℕ):V)*log (N:V)))<=(Bad.card:V)*log (N:V):=
  (sls fun (n:ℕ) hn=>show (g:V)*log (n:V) - ((g-1:ℕ):V)*log (N:V) <= log (N:V) from by
   have hI:=mI.mp (mSd.mp hn).1
   have hl:log (n:V)<=log (N:V):=lll (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hI.2)
   have hc:((g-1:ℕ):V)+1=(g:V):=by exact_mod_cast (by omega : (g-1)+1=g)
   nlinarith [cn (α:=V) g]).trans_eq (by rw [sCt,nSm])
 have hsum_all:(N:V)*log (N:V) - (g:V)*(N:V)<=∑ n∈Icc 1 N,((g:V)*log (n:V) - ((g-1:ℕ):V)*log (N:V)):=by
  rw [sum_sub_distrib,← sm,sCt,Nat.card_Icc,nSm,show ((N+1-1:ℕ):V)=(N:V) by simp]
  have hc:((g-1:ℕ):V)+1=(g:V):=by exact_mod_cast (by omega : (g-1)+1=g)
  have hst:=mll (z116 N (by omega)) (cn (α:=V) g)
  rw [← hc] at hst ⊢; nlinarith
 have hsum_sp:(∑ n∈Good,((g:V)*log (n:V) - ((g-1:ℕ):V)*log (N:V)))+(∑ n∈Bad,((g:V)*log (n:V) - ((g-1:ℕ):V)*log (N:V)))=∑ n∈Icc 1 N,((g:V)*log (n:V) - ((g-1:ℕ):V)*log (N:V)):=by
  rw [← sum_union disjoint_sdiff_self_right,union_sdiff_of_subset hGood_sub]
 have hSG:(S.card:V) - (Bad.card:V)<=((Good.filter (fun n=>n∈S)).card:V):=by
  have hc:S.card<=(Good.filter (fun n=>n∈S)).card+Bad.card:=(cLc fun n hn=>by
   rw [mem_union]; by_cases hG:n∈Good; exact Or.inl (mf.mpr ⟨hG,hn⟩); exact Or.inr (mSd.mpr ⟨(mf.mp hn).1,hG⟩)).trans (card_union_le _ _)
  have hcR:(S.card:V)<=((Good.filter (fun n=>n∈S)).card:V)+(Bad.card:V):=by exact_mod_cast hc
  linarith
 have hsumA:(N:V)*log (N:V) - (g:V)*(N:V) - 2*(Bad.card:V)*log (N:V) - (N:V)*(log 2+((g-1:ℕ):V)*T) + (S.card:V)*log (N:V)<=∑ n∈Icc 1 N,log (z128 (N:V) (val n):V):=by
  have h1:=(sls hlogA).trans (sln hGood_sub fun n _ _=>lnn (by exact_mod_cast (z58 (N:V) (hval_pos n)).2.2.1))
  rw [sA,sum_sub_distrib,sCt,nSm,← sFt,sCt,nSm] at h1
  have hGc:(Good.card:V)<=(N:V):=by exact_mod_cast (cLc hGood_sub).trans (by simp)
  have hcn:0<=log 2+((g-1:ℕ):V)*T:=add_nonneg (lnn (by norm_num)) (mn (cn _) (rn hlogN_pos.le _))
  have h2:=mlr hGc hcn; have h3:=mlr hSG hlogN_pos.le
  linarith [h1, hsum_sp, hsum_all, hsum_Bad, h2, h3]
 have hBad_log:2*(Bad.card:V)*log (N:V)<=(2*(N_low:V)+2*(g:V)*(log 4+4)*(C_2:V))*(N:V):=by
  have h1:(E.card:V)*log (N:V)<=(g:V)*(log 4+4)*(C_2:V)*(N:V):=(mlr hcard_E hlogN_pos.le).trans_eq (by field_simp [hlogN_pos.ne'])
  have h2:=mlr hBad_card hlogN_pos.le
  have h3:=mll (by linarith [ll1 hN_pos]:log (N:V)<=(N:V)) (cn (α:=V) N_low)
  linarith
 have hS_log:c_H*(N:V)*T^2<=(S.card:V)*log (N:V):=by
  have hT2:(log (N:V))^(-(9:V)/10)*log (N:V)=T^2:=by
   dsimp [T]; conv_lhs=>arg 2;rw [← rp1 (log (N:V))]
   rw [← rpa hlogN_pos,← rnc,← rmul hlogN_pos.le];norm_num
  have:=mlr hS_card hlogN_pos.le
  linarith [show c_H*(N:V)*(log (N:V))^(-(9:V)/10)*log (N:V)=c_H*(N:V)*T^2 by rw [← hT2];ring]
 have hcontra:c_H*T^2<=(g:V)*T+C_const:=by
  have hcomb:=hsumA.trans (hNag N hN2)
  have hg1:((g-1:ℕ):V)<=(g:V):=by exact_mod_cast Nat.sub_le g 1
  have hcm:c_H*(N:V)*T^2<=(N:V)*((g:V)*T+C_const):=by
   have h1:=mll (mlr hg1 (rn hlogN_pos.le ((1:V)/20))) hN_pos.le
   dsimp [C_const]; linarith
  have hd:=ddr hcm hN_pos.le
  rwa [show c_H*(N:V)*T^2/(N:V)=c_H*T^2 by field_simp [hN_pos.ne'],mul_div_cancel_left₀ _ hN_pos.ne'] at hd
 have hCc:0<C_const:=by dsimp [C_const];have:=lpos (by norm_num:(1:V)<2);have:=lpos (by norm_num:(1:V)<4);positivity
 have hT_big:((g:V)+C_const+1)/c_H<T:=by linarith [lTr (lmr (2:V) _) hT_ge]
 have hmc:(g:V)+C_const+1<c_H*T:=by linarith [(div_lt_iff₀ hcH).mp hT_big]
 nlinarith [mul_lt_mul_of_pos_right hmc (by linarith : 0 < T), lTr hT02 hT_ge]
end
section FinalGlue
open scoped BigOperators Classical nonZeroDivisors
open Finset Filter Real Polynomial NumberField
open _root_.Nat hiding log sqrt log_pos log_pow sqrt_pos sqrt_le_sqrt le_sqrt
private lemma z14 (K:Type*) [Field K] [NumberField K] {n:ℕ} (hn:1<=n):z115 K n=z117 K n:=by
 refine Nat.card_congr <| Equiv.ofBijective (fun I=>⟨⟨I.1,mNZ (fun h0=>by
   have h:=I.2;rw [h0,Ideal.zero_eq_bot,Ideal.absNorm_bot] at h;omega)⟩,I.2⟩)
  ⟨fun _ _ h=>Subtype.ext (congrArg (fun x=>x.1.1) h), fun ⟨⟨I,_⟩,hI⟩=>⟨⟨I,hI⟩,rfl⟩⟩
private lemma z19 (m:ℕ) (y:V) (_hm:1<=m) (hy:0 < y):(m.divisors.filter (fun (d:ℕ)=>y < (d:V)/\(d:V)<=2*y)).card<=z126 m:=
 lTr (cLc fun d hd=>by
  rw [mf] at hd ⊢; refine ⟨hd.1,by rw [exp_log hy];exact hd.2.1,?_⟩
  rw [exp_add,exp_log hy]; linarith [mll (by linarith [a1e (1:V)]:(2:V)<=exp 1) hy.le,hd.2.2]) (z35 m (log y))
private lemma z83 (f:ℤ[X]) (N m:ℕ) (hm:1<=m) :
  |(((Icc 1 N).filter (fun (n:ℕ)=>m ∣ (f.eval (n:ℤ)).natAbs)).card:V) - (N:V)*(z129 f m:V)/(m:V)| <= (z129 f m:V):=by
 rw [show (Icc 1 N).filter (fun (n:ℕ)=>m ∣ (f.eval (n:ℤ)).natAbs)=(Icc 1 N).filter (fun (n:ℕ)=>(m:ℤ) ∣ f.eval (n:ℤ)) by ext n;simp only [mf,Int.natCast_dvd]]
 obtain ⟨hlo,hhi⟩:=z60 f (by omega : 0 < m) N
 let c := ((Icc 1 N).filter (fun (n:ℕ)=>(m:ℤ) ∣ f.eval (n:ℤ))).card
 have hloR:((N/m:ℕ):V)*(z129 f m:V)<=(c:V):=by exact_mod_cast hlo
 have hhiR:(c:V)<=(((N/m:ℕ):V)+1)*(z129 f m:V):=by exact_mod_cast hhi
 have hm_pos:(0:V)<(m:V):=by exact_mod_cast (by omega : 0 < m)
 have hdiv_le:((N/m:ℕ):V)<=(N:V)/(m:V):=Nat.cast_div_le
 have hdiv_gt:(N:V)/(m:V) - 1 < ((N/m:ℕ):V):=by
  have hlt:(N:V)<(((N/m:ℕ):V)+1)*(m:V):=by exact_mod_cast (by have:=Nat.div_add_mod N m;have:=Nat.mod_lt N (by omega : 0 < m);nlinarith : N < (N/m+1)*m)
  linarith [(div_lt_iff₀ hm_pos).mpr hlt]
 rw [aLe]; constructor
 · have:=mlr hdiv_gt.le (cn (z129 f m)); linarith [show ((N:V)/(m:V)-1)*(z129 f m:V)=(N:V)*(z129 f m:V)/(m:V)-(z129 f m:V) by ring]
 · have:=mlr (by linarith:((N/m:ℕ):V)+1<=(N:V)/(m:V)+1) (cn (z129 f m)); linarith [show ((N:V)/(m:V)+1)*(z129 f m:V)=(N:V)*(z129 f m:V)/(m:V)+(z129 f m:V) by ring]
lemma main_proof (f:ℤ[X]) (hf:Irreducible f) (hd:2<=f.natDegree):∃ c > (0:V),(fun n:ℕ ↦ (n:V)*exp ((log (n:V))^c)) =O[atTop] fun n ↦ (Erdos976.F f n:V):=by
 let g:=f.natDegree
 let val:ℕ->ℕ:=fun n=>(f.eval (n:ℤ)).natAbs
 let ρ:ℕ->ℕ:=z129 f
 have hval_pos:∀ n:ℕ,1<=val n:=fun n =>
  Int.natAbs_pos.mpr (z44 hf hd (n:ℤ))
 obtain ⟨C_f,N_low,hCf,_,hval_hi,_⟩:=z102 hf.ne_zero hd
 have hρ1:ρ 1=1:=z121 f
 have hρ_mult:∀ a b:ℕ,Nat.Coprime a b->ρ (a*b)=ρ a*ρ b:=fun _ _ h =>
  z85 f h
 have hρ_prime:∀ p:ℕ,p.Prime->ρ p<=g:=fun _ hp =>
  z40 hf (by omega) hp
 obtain ⟨C_pow,hCpow_pos,hCpow_ge1⟩:=z15 hf (by omega)
 have hρ_pp:∀ p k:ℕ,p.Prime->ρ (p^k)<=C_pow:=fun p k hp=>by
  by_cases hk0:k=0
  . subst hk0;simp [ρ,z121];omega
  . exact hCpow_ge1 p k hp (by omega)
 have hcnt_abs:∀ (N m:ℕ),1<=m ->
   |(((Icc 1 N).filter (fun (n:ℕ)=>m ∣ val n)).card:V) - (N:V)*(ρ m:V)/(m:V)| <= (ρ m:V) :=
  z83 f
 have hcnt_le:∀ (N m:ℕ),1<=m->(((Icc 1 N).filter (fun (n:ℕ)=>m ∣ val n)).card:V)<=((N/m:ℕ)+1:V)*(ρ m:V):=fun N m hm=>by
  have heq:(Icc 1 N).filter (fun (n:ℕ)=>m ∣ val n)=(Icc 1 N).filter (fun (n:ℕ)=>(m:ℤ) ∣ f.eval (n:ℤ)):=by
   ext n;simp only [mf,val,Int.natCast_dvd]
  rw [heq];exact_mod_cast (z60 f (by omega) N).2
 obtain ⟨K,hFieldK,hNFK,D1,hD₁_pos,_,heq_K0⟩:=z0 hf hd
 have heq_K:∀ p:ℕ,p.Prime->¬ p ∣ D1->@z115 K hFieldK hNFK p=ρ p:=fun p hp hnd=>by
  rw [@z14 K hFieldK hNFK p hp.one_le]
  exact heq_K0 p hp hnd

 have hI_asymp:=@z21 K hFieldK hNFK
 have hM1_K:=@z63 K hFieldK hNFK hI_asymp
 have hM1:=z104 (by omega:1<=D1) heq_K hM1_K
 have hM2:=z86 hM1
 have hM_prod:=z95 hρ_prime hM2
 have hPf_prod:=z16 hρ_prime hM2
 have h211:=z49 hM1
 have h212:=z47 hρ_prime h211
  (rp (by norm_num:(0:V) < 2) ((3:V)/2))
 have hDyadic:=z30 hρ1 hρ_mult hρ_prime hM1 hM2
 have hLemma22:=z90 hρ1 hρ_mult hρ_prime hρ_pp h211 h212
 have hThm3:=z92 (val:=val) (ρ:=ρ) (g:=g) (C_f:=C_f) (C_pow:=C_pow) hd hCf (by omega:1<=C_pow)
  hval_pos hval_hi hρ1 hρ_mult hρ_prime hρ_pp hcnt_abs hM1 hM2 hM_prod hPf_prod hLemma22
 have hNagell:=z57 (val:=val) (ρ:=ρ)
  (g:=g) (C_f:=C_f) (C_pow:=C_pow) hd hCf hval_pos hval_hi hρ_prime hρ_pp hcnt_le hM1
  z82
 have hDivInt:=z17 (val:=val) (ρ:=ρ) (Δ:=z126)
  hval_pos z19 hcnt_abs hDyadic hThm3
 exact z12 f hf hd (ρ:=ρ)
  hρ_prime hcnt_le hNagell hDivInt
end FinalGlue
end
end Erdos976Proof
theorem OMA.solution : type_of% @Erdos976.erdos_976.variants.tenenbaum := by
 exact Erdos976Proof.main_proof
